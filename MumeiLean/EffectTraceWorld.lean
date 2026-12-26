/-!
# World-parameterized finite line-read effect model

An independent model of the finite trace classifier in mumei
(`mumei-core/src/effect_trace.rs` and `effect_trace/world.rs`), using the
vocabulary of `schema/effect-trace-check.schema.json` (mumei#2079, mumei#2117).

`classify` is executable, so `EffectTraceWorld/Check.lean` can compare it with
reports emitted by the Rust checker. The theorems state what a `checked`
verdict of this model implies. They are about the model on finite traces: they
say nothing about unobserved executions, and they reach the Rust classifier
only as far as the conformance comparison does.

Failure details, report identifiers and input representation rules are not
modelled here.
-/

namespace MumeiLean.EffectTraceWorld

inductive Scheduler where
  | uninterrupted | externalKill
  deriving DecidableEq, Repr

inductive Resources where
  | available | unspecified
  deriving DecidableEq, Repr

inductive ServiceResponse where
  | successOnly | successOrError
  deriving DecidableEq, Repr

structure World where
  scheduler : Scheduler
  resources : Resources
  serviceResponse : ServiceResponse
  deriving DecidableEq, Repr

inductive Invariant where
  | requestPrecedesResponse | responseRequiresRequest
  | atMostOneResponsePerRequest | noRequestAfterEof
  deriving DecidableEq, Repr

inductive Postcondition where
  | normalTermination | eofObserved | noUnresolvedRequests
  deriving DecidableEq, Repr

structure Profile where
  invariants : List Invariant
  postconditions : List Postcondition
  world : Option World

inductive Termination where
  | normal | abnormal | externalIntervention | incompleteCapture
  deriving DecidableEq, Repr

inductive Kind where
  | request | response | internal | other
  deriving DecidableEq, Repr

inductive Effect where
  | lineRead | internal | other
  deriving DecidableEq, Repr

inductive ResponseStatus where
  | ok | eof | error | other
  deriving DecidableEq, Repr

/-- One trace event, with the JSON payload reduced to what the classifier reads. -/
structure Event where
  sequence : Nat
  observable : Bool
  kind : Kind
  effect : Effect
  requestId : Option String
  /-- The `path` string of `arguments`, if there is one. -/
  path : Option String
  /-- `arguments` is exactly one non-empty `path` and `result` is null. -/
  requestShape : Bool
  /-- `result.status`. -/
  status : ResponseStatus
  /-- `result` matches its status and `arguments` is null. -/
  responseShape : Bool

structure Trace where
  runtimeObserved : Bool
  /-- `observation_kind` is `finite_runtime_observation`. -/
  runtimeKind : Bool
  captureComplete : Bool
  termination : Termination
  events : List Event

inductive Failure where
  | unsupportedEffectEvent | eventOrderViolation | observabilityMismatch
  | malformedDomainEvent | duplicateRequestId | multipleFilePaths
  | requestAfterEof | responseWithoutRequest | responseBeforeRequest
  | duplicateResponse | unresolvedRequest | terminalPostconditionViolated
  | abnormalTermination | killPrefixTerminalPostconditions | worldSchedulerMismatch
  | worldResourcesUnspecified | worldUncoveredResponses
  | runtimeObservationAbsent | captureIncomplete | externalIntervention
  deriving DecidableEq, Repr

inductive Status where
  | checked | unchecked | unsupported | inconsistent
  deriving DecidableEq, Repr

inductive EffectKind where
  | request | commit | errorResponse
  deriving DecidableEq, Repr

inductive UncoveredKind where
  | errorResponse | noResponse | aborted
  deriving DecidableEq, Repr

structure Observation where
  projectionAvailable : Bool
  effects : List (Nat × EffectKind)
  uncovered : List (Nat × UncoveredKind)
  terminalEvaluated : Bool
  deriving DecidableEq, Repr

structure Report where
  status : Status
  failures : List Failure
  world : Option Observation

abbrev Positions := List (String × Nat)

def Positions.insert (positions : Positions) (id : String) (sequence : Nat) : Positions :=
  (id, sequence) :: positions.filter (·.1 != id)

structure Scan where
  failures : List Failure := []
  lastSequence : Option Nat := none
  requests : Positions := []
  responses : Positions := []
  eofSequence : Option Nat := none
  path : Option String := none

def captureIncomplete (t : Trace) : Bool :=
  !t.captureComplete || t.termination == .incompleteCapture

def runtimePresent (t : Trace) : Bool :=
  t.runtimeObserved && t.runtimeKind

/-- A declared world forces the three correlation invariants. -/
def hasInvariant (p : Profile) (i : Invariant) : Bool :=
  p.invariants.contains i || (p.world.isSome && i != .noRequestAfterEof)

/-- Positions of every request-kind event, however it is classified later. -/
def declaredRequests (t : Trace) : Positions :=
  t.events.foldl (init := []) fun acc e =>
    match e.kind, e.requestId with
    | .request, some id => Positions.insert acc id e.sequence
    | _, _ => acc

private def flag (condition : Bool) (failure : Failure) : List Failure :=
  if condition then [failure] else []

private def scanRequest (p : Profile) (s : Scan) (e : Event) (id : String) : Scan :=
  let otherPath := match s.path, e.path with
    | some first, some path => first != path
    | _, _ => false
  let afterEof := match s.eofSequence with
    | some eof => decide (eof < e.sequence)
    | none => false
  { s with
    failures := s.failures
      ++ flag (!e.requestShape) .malformedDomainEvent
      ++ flag otherPath .multipleFilePaths
      ++ flag (s.requests.lookup id).isSome .duplicateRequestId
      ++ flag (hasInvariant p .noRequestAfterEof && afterEof) .requestAfterEof
    path := s.path <|> e.path
    requests := Positions.insert s.requests id e.sequence }

private def scanResponse (p : Profile) (declared : Positions) (incomplete : Bool)
    (s : Scan) (e : Event) (id : String) : Scan :=
  let ordering := match declared.lookup id with
    | none => flag (hasInvariant p .responseRequiresRequest && !incomplete)
        .responseWithoutRequest
    | some request =>
        flag (hasInvariant p .requestPrecedesResponse && decide (e.sequence ≤ request))
          .responseBeforeRequest
  { s with
    failures := s.failures
      ++ flag (!e.responseShape) .malformedDomainEvent
      ++ ordering
      ++ flag (hasInvariant p .atMostOneResponsePerRequest && (s.responses.lookup id).isSome)
          .duplicateResponse
    responses := Positions.insert s.responses id e.sequence
    eofSequence := s.eofSequence <|> if e.status = .eof then some e.sequence else none }

def scanStep (p : Profile) (declared : Positions) (incomplete : Bool)
    (s : Scan) (e : Event) : Scan :=
  let ordered := match s.lastSequence with
    | some previous => decide (previous < e.sequence)
    | none => true
  let s := { s with
    failures := s.failures ++ flag (!ordered) .eventOrderViolation
    lastSequence := some e.sequence }
  let fail (failure : Failure) : Scan := { s with failures := s.failures ++ [failure] }
  if !e.observable then
    if e.kind = .request ∨ e.kind = .response then fail .observabilityMismatch
    else if e.kind ≠ .internal ∨ e.effect ≠ .internal then fail .unsupportedEffectEvent
    else s
  else if e.effect = .internal ∨ e.kind = .internal then fail .observabilityMismatch
  else if e.effect ≠ .lineRead ∨ (e.kind ≠ .request ∧ e.kind ≠ .response) then
    fail .unsupportedEffectEvent
  else match e.requestId with
    | none => fail .malformedDomainEvent
    | some id =>
      if e.kind = .request then scanRequest p s e id
      else scanResponse p declared incomplete s e id

def scan (p : Profile) (t : Trace) : Scan :=
  t.events.foldl (scanStep p (declaredRequests t) (captureIncomplete t)) {}

private def projectEvent (e : Event) : Option (Nat × EffectKind) :=
  if !e.observable then none
  else match e.kind with
    | .request => some (e.sequence, .request)
    | .response => some (e.sequence, if e.status = .error then .errorResponse else .commit)
    | _ => none

/-- Request sequences of observable error responses. The fallback sequence is
unreachable when projection is available: every response then has a request. -/
private def errorResponses (s : Scan) (t : Trace) : List (Nat × UncoveredKind) :=
  t.events.filterMap fun e =>
    if e.observable ∧ e.kind = .response ∧ e.status = .error then
      e.requestId.map fun id => ((s.requests.lookup id).getD e.sequence, UncoveredKind.errorResponse)
    else none

def pendingRequests (s : Scan) : Positions :=
  s.requests.filter fun r => (s.responses.lookup r.1).isNone

def observe (w : World) (p : Profile) (t : Trace) (s : Scan) : List Failure × Observation :=
  let interrupted := t.termination == .externalIntervention
  let expectsKill := w.scheduler == .externalKill
  let canProject := s.failures.isEmpty && !captureIncomplete t && runtimePresent t
  let uncovered :=
    if canProject then
      ((if w.serviceResponse = .successOnly then errorResponses s t else [])
        ++ (pendingRequests s).map fun (r : String × Nat) =>
            (r.2, if interrupted then UncoveredKind.aborted else UncoveredKind.noResponse)).mergeSort
        fun a b => decide (a.1 ≤ b.1)
    else []
  let added :=
    flag (!p.postconditions.isEmpty && (interrupted || expectsKill))
        .killPrefixTerminalPostconditions
      ++ flag (canProject && interrupted != expectsKill) .worldSchedulerMismatch
      ++ flag (w.resources == .unspecified) .worldResourcesUnspecified
      ++ flag (!uncovered.isEmpty) .worldUncoveredResponses
  let terminalKindAllowed := match t.termination with
    | .normal => true
    | .abnormal => !p.postconditions.contains .normalTermination
    | _ => false
  (added,
    { projectionAvailable := canProject
      effects := if canProject then t.events.filterMap projectEvent else []
      uncovered
      terminalEvaluated := canProject && !p.postconditions.isEmpty && terminalKindAllowed
        && (s.failures ++ added).isEmpty })

private def terminalFailures (p : Profile) (s : Scan) (evaluated : Bool) : List Failure :=
  (if evaluated && p.postconditions.contains .noUnresolvedRequests then
      (pendingRequests s).map fun _ => .unresolvedRequest
    else [])
  ++ flag (evaluated && p.postconditions.contains .eofObserved && s.eofSequence.isNone)
      .terminalPostconditionViolated

/-- Failures that depend only on the capture and termination metadata. -/
def captureFailures (p : Profile) (t : Trace) : List Failure :=
  flag (!runtimePresent t) .runtimeObservationAbsent
  ++ flag (captureIncomplete t) .captureIncomplete
  ++ flag (t.termination == .externalIntervention) .externalIntervention
  ++ flag (t.termination == .abnormal && p.postconditions.contains .normalTermination)
      .abnormalTermination

private def Failure.isInconsistency : Failure → Bool
  | .unsupportedEffectEvent | .worldResourcesUnspecified | .worldUncoveredResponses
  | .runtimeObservationAbsent | .captureIncomplete | .externalIntervention => false
  | _ => true

def statusOf (failures : List Failure) : Status :=
  if failures.contains .unsupportedEffectEvent then .unsupported
  else if failures.any Failure.isInconsistency then .inconsistent
  else if !failures.isEmpty then .unchecked
  else .checked

def classify (p : Profile) (t : Trace) : Report :=
  let s := scan p t
  let world := p.world.map fun w => observe w p t s
  let added := (world.map (·.1)).getD []
  let evaluated := match world with
    | some (_, observation) => observation.terminalEvaluated
    | none => t.captureComplete && (t.termination == .normal || t.termination == .abnormal)
  let failures := s.failures ++ added ++ terminalFailures p s evaluated ++ captureFailures p t
  { status := statusOf failures, failures, world := world.map (·.2) }

/-! ## What a `checked` verdict implies -/

theorem statusOf_checked {failures : List Failure} :
    statusOf failures = .checked ↔ failures = [] := by
  cases failures with
  | nil => simp [statusOf]
  | cons head tail =>
    simp only [statusOf, List.isEmpty_cons, Bool.not_false, if_true]
    split
    · simp
    · split <;> simp

private theorem flag_eq_nil {c : Bool} {f : Failure} : flag c f = [] ↔ c = false := by
  cases c <;> simp [flag]

theorem classify_status (p : Profile) (t : Trace) :
    (classify p t).status = statusOf (classify p t).failures := rfl

theorem checked_no_failures {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked) : (classify p t).failures = [] :=
  statusOf_checked.mp h

private theorem checked_parts {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked) :
    (scan p t).failures = [] ∧ captureFailures p t = [] := by
  have h := checked_no_failures h
  simp only [classify, List.append_eq_nil] at h
  exact ⟨h.1.1.1, h.2⟩

/-- Clean runs only: observed at runtime, completely captured, not interrupted. -/
theorem checked_is_clean_capture {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked) :
    runtimePresent t = true ∧ captureIncomplete t = false
      ∧ t.termination ≠ .externalIntervention := by
  have h := (checked_parts h).2
  simp only [captureFailures, List.append_eq_nil, flag_eq_nil] at h
  obtain ⟨⟨⟨hr, hc⟩, hk⟩, _⟩ := h
  exact ⟨by simpa using hr, hc, by simpa using hk⟩

theorem checked_normal_termination {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked)
    (required : Postcondition.normalTermination ∈ p.postconditions) :
    t.termination = .normal := by
  have capture := checked_is_clean_capture h
  have h := (checked_parts h).2
  simp only [captureFailures, List.append_eq_nil, flag_eq_nil] at h
  have habnormal := h.2
  cases ht : t.termination with
  | normal => rfl
  | abnormal => simp [ht, required] at habnormal
  | externalIntervention => exact absurd ht capture.2.2
  | incompleteCapture => simp [captureIncomplete, ht] at capture

/-- A kill prefix, or a kill world, never carries a terminal postcondition. -/
theorem kill_prefix_rejects_postconditions {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (hp : p.postconditions ≠ [])
    (hk : t.termination = .externalIntervention ∨ w.scheduler = .externalKill) :
    Failure.killPrefixTerminalPostconditions ∈ (classify p t).failures
      ∧ (classify p t).status ≠ .checked
      ∧ ∀ o, (classify p t).world = some o → o.terminalEvaluated = false := by
  have hadded : Failure.killPrefixTerminalPostconditions ∈ (observe w p t (scan p t)).1 := by
    have hcond : (!p.postconditions.isEmpty &&
        (t.termination == .externalIntervention || w.scheduler == .externalKill)) = true := by
      rcases hk with hk | hk <;> simp [hk, hp]
    simp only [observe, hcond, flag, if_true]
    simp
  have hmem : Failure.killPrefixTerminalPostconditions ∈ (classify p t).failures := by
    simp [classify, hw, hadded]
  refine ⟨hmem, fun h => ?_, fun o ho => ?_⟩
  · rw [checked_no_failures h] at hmem
    cases hmem
  · simp only [classify, hw, Option.map_some', Option.some.injEq] at ho
    subst ho
    have heq : (observe w p t (scan p t)).2.terminalEvaluated
        = (((scan p t).failures.isEmpty && !captureIncomplete t && runtimePresent t)
          && !p.postconditions.isEmpty
          && (match t.termination with
            | .normal => true
            | .abnormal => !p.postconditions.contains .normalTermination
            | _ => false)
          && ((scan p t).failures ++ (observe w p t (scan p t)).1).isEmpty) := rfl
    have hne : ((scan p t).failures ++ (observe w p t (scan p t)).1).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨_, List.mem_append_right _ hadded⟩
    rw [heq, hne, Bool.and_false]

private theorem checked_world_parts {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked) :
    (observe w p t (scan p t)).1 = [] := by
  have h := checked_no_failures h
  simp only [classify, hw, Option.map_some', Option.getD_some, List.append_eq_nil] at h
  exact h.1.1.2

/-- A `checked` world verdict is projected, fully covered, and matches its world. -/
theorem checked_world {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked) :
    w.scheduler = .uninterrupted ∧ w.resources = .available
      ∧ (observe w p t (scan p t)).2.projectionAvailable = true
      ∧ (observe w p t (scan p t)).2.uncovered = [] := by
  have hadded := checked_world_parts hw h
  have hscan := (checked_parts h).1
  have clean := checked_is_clean_capture h
  have hcan : ((scan p t).failures.isEmpty && !captureIncomplete t && runtimePresent t)
      = true := by
    simp [hscan, clean.1, clean.2.1]
  have hk : (t.termination == Termination.externalIntervention) = false := by
    simpa using clean.2.2
  simp only [observe, List.append_eq_nil, flag_eq_nil, hcan, hk, Bool.true_and,
    if_true] at hadded ⊢
  obtain ⟨⟨⟨_, hs⟩, hr⟩, hu⟩ := hadded
  refine ⟨?_, ?_, trivial, by simpa using hu⟩
  · cases hsched : w.scheduler <;> simp [hsched] at hs ⊢
  · cases hres : w.resources <;> simp [hres] at hr ⊢

private theorem checked_uncovered {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked) :
    (if w.serviceResponse = .successOnly then errorResponses (scan p t) t else []) = []
      ∧ pendingRequests (scan p t) = [] := by
  have covered := (checked_world hw h).2.2.2
  have hscan := (checked_parts h).1
  have clean := checked_is_clean_capture h
  have hcan : ((scan p t).failures.isEmpty && !captureIncomplete t && runtimePresent t)
      = true := by
    simp [hscan, clean.1, clean.2.1]
  simp only [observe, hcan, if_true] at covered
  have hlength := congrArg List.length covered
  simp only [List.length_mergeSort, List.length_append, List.length_map, List.length_nil,
    Nat.add_eq_zero_iff, List.length_eq_zero] at hlength
  exact hlength

/-- Under a world, every accepted request has a response, whatever the profile declares. -/
theorem checked_world_all_answered {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked) :
    ∀ r ∈ (scan p t).requests, ((scan p t).responses.lookup r.1).isSome = true := by
  intro r hr
  have hpending := (checked_uncovered hw h).2
  have := List.filter_eq_nil_iff.mp hpending r hr
  cases hl : (scan p t).responses.lookup r.1 <;> simp [hl] at this ⊢

/-- A success-only world never checks an observable error response. -/
theorem checked_success_only_no_error {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked)
    (success : w.serviceResponse = .successOnly) :
    ∀ e ∈ t.events, e.observable = true → e.kind = .response → e.requestId.isSome = true →
      e.status ≠ .error := by
  intro e he hobs hkind hid herror
  have herrors := (checked_uncovered hw h).1
  simp only [success, if_true, errorResponses, List.filterMap_eq_nil_iff] at herrors
  have := herrors e he
  obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hid
  simp [hobs, hkind, herror, hid] at this

theorem checked_eof_observed {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked)
    (required : Postcondition.eofObserved ∈ p.postconditions) :
    (scan p t).eofSequence.isSome = true := by
  have hall := checked_no_failures h
  have clean := checked_is_clean_capture h
  have hcomplete : t.captureComplete = true := by
    cases hc : t.captureComplete <;> simp [captureIncomplete, hc] at clean ⊢
  cases hw : p.world with
  | none =>
    have hterm : (t.termination == .normal || t.termination == .abnormal) = true := by
      cases ht : t.termination <;> simp [captureIncomplete, ht] at clean ⊢
    simp only [classify, hw, Option.map_none', Option.getD_none, hcomplete, hterm,
      Bool.and_self, List.append_eq_nil, terminalFailures, flag_eq_nil] at hall
    have := hall.1.2.2
    cases he : (scan p t).eofSequence <;> simp [he, required] at this ⊢
  | some w =>
    have hadded := checked_world_parts hw h
    have hscan := (checked_parts h).1
    have covered := (checked_world hw h).2.2.1
    have hevaluated : (observe w p t (scan p t)).2.terminalEvaluated = true := by
      have hne : p.postconditions ≠ [] := List.ne_nil_of_mem required
      have habnormal : t.termination = .abnormal →
          p.postconditions.contains .normalTermination = false := by
        intro ht
        cases hc : p.postconditions.contains .normalTermination with
        | false => rfl
        | true =>
          have := checked_normal_termination h (by simpa using hc)
          simp [ht] at this
      have hkind : (match t.termination with
          | .normal => true
          | .abnormal => !p.postconditions.contains .normalTermination
          | _ => false) = true := by
        cases ht : t.termination with
        | normal => rfl
        | abnormal => simpa using habnormal ht
        | externalIntervention => exact absurd ht clean.2.2
        | incompleteCapture => simp [captureIncomplete, ht] at clean
      have hcan : (observe w p t (scan p t)).2.projectionAvailable
          = ((scan p t).failures.isEmpty && !captureIncomplete t && runtimePresent t) := rfl
      rw [hcan] at covered
      have heq : (observe w p t (scan p t)).2.terminalEvaluated
          = (((scan p t).failures.isEmpty && !captureIncomplete t && runtimePresent t)
            && !p.postconditions.isEmpty
            && (match t.termination with
              | .normal => true
              | .abnormal => !p.postconditions.contains .normalTermination
              | _ => false)
            && ((scan p t).failures ++ (observe w p t (scan p t)).1).isEmpty) := rfl
      rw [heq, covered, hkind, hscan, hadded]
      simp [hne]
    simp only [classify, hw, Option.map_some', Option.getD_some, hevaluated,
      List.append_eq_nil, terminalFailures, flag_eq_nil] at hall
    have := hall.1.2.2
    cases he : (scan p t).eofSequence <;> simp [he, required] at this ⊢

/-- With or without a world, a declared `no_unresolved_requests` holds. -/
theorem checked_no_unresolved_requests {p : Profile} {t : Trace}
    (h : (classify p t).status = .checked)
    (required : Postcondition.noUnresolvedRequests ∈ p.postconditions) :
    ∀ r ∈ (scan p t).requests, ((scan p t).responses.lookup r.1).isSome = true := by
  cases hw : p.world with
  | some w => exact checked_world_all_answered hw h
  | none =>
    intro r hr
    have hall := checked_no_failures h
    have clean := checked_is_clean_capture h
    have hcomplete : t.captureComplete = true := by
      cases hc : t.captureComplete <;> simp [captureIncomplete, hc] at clean ⊢
    have hterm : (t.termination == .normal || t.termination == .abnormal) = true := by
      cases ht : t.termination <;> simp [captureIncomplete, ht] at clean ⊢
    simp only [classify, hw, Option.map_none', Option.getD_none, hcomplete, hterm,
      Bool.and_self, List.append_eq_nil, terminalFailures, flag_eq_nil] at hall
    have hpending : pendingRequests (scan p t) = [] := by
      have := hall.1.2.1
      simpa [required] using this
    have := List.filter_eq_nil_iff.mp hpending r hr
    cases hl : (scan p t).responses.lookup r.1 <;> simp [hl] at this ⊢

/-! ## Relation between worlds -/

def Profile.allowErrors (p : Profile) (w : World) : Profile :=
  { p with world := some { w with serviceResponse := .successOrError } }

private theorem scan_allowErrors {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) : scan (p.allowErrors w) t = scan p t := by
  have hinv : hasInvariant (p.allowErrors w) = hasInvariant p := by
    funext i
    simp [hasInvariant, Profile.allowErrors, hw]
  have hstep : scanStep (p.allowErrors w) = scanStep p := by
    funext declared incomplete s e
    unfold scanStep scanRequest scanResponse
    rw [hinv]
  unfold scan
  rw [hstep]

/-- Widening the service response model preserves every `checked` verdict. -/
theorem checked_allowErrors {p : Profile} {t : Trace} {w : World}
    (hw : p.world = some w) (h : (classify p t).status = .checked) :
    (classify (p.allowErrors w) t).status = .checked := by
  have herrors := (checked_uncovered hw h).1
  have hobserve : observe { w with serviceResponse := .successOrError } (p.allowErrors w) t
      (scan p t) = observe w p t (scan p t) := by
    cases hs : w.serviceResponse with
    | successOrError =>
      have : ({ w with serviceResponse := .successOrError } : World) = w := by
        cases w
        simp_all
      rw [this]
      rfl
    | successOnly =>
      simp only [hs, if_true] at herrors
      simp [observe, Profile.allowErrors, hs, herrors]
  have hworld : (p.allowErrors w).world = some { w with serviceResponse := .successOrError } :=
    rfl
  have hterminal : terminalFailures (p.allowErrors w) = terminalFailures p := rfl
  have hcapture : captureFailures (p.allowErrors w) t = captureFailures p t := rfl
  have hsame : (classify (p.allowErrors w) t).failures = (classify p t).failures := by
    simp only [classify, scan_allowErrors hw, hworld, hw, Option.map_some', hobserve,
      hterminal, hcapture]
  rw [classify_status, hsame]
  exact h

end MumeiLean.EffectTraceWorld
