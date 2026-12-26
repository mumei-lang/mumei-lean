import Lean.Data.Json
import MumeiLean.EffectTraceWorld

/-!
# Conformance runner for `MumeiLean.EffectTraceWorld`

`lake env lean --run MumeiLean/EffectTraceWorld/Check.lean <corpus.json>`
classifies every corpus case with the Lean model and compares the result with
the recorded Rust report (without failure details, identifiers and constant
text). Decoding fails closed on unknown keys and values. Duplicate JSON keys and
the size limit are left to the Rust decoder, so only inputs it accepted should
be compared.
-/

open Lean MumeiLean.EffectTraceWorld

namespace MumeiLean.EffectTraceWorld.Check

abbrev M := Except String

def corpusSchema := "mumei.effect-trace-world-corpus/v1"

def boundary := "finite runtime observation only: checked means this trace satisfies the declared narrow profile, not that all executions satisfy it deductively; profile-external behavior, OS/filesystem semantics, runtime capture completeness, loader behavior and producer authenticity remain outside the check unless separately evidenced"

/-- Rust `char::is_whitespace`, which `str::trim` uses. -/
def isRustWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680
    || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F
    || n == 0x205F || n == 0x3000

def nonEmpty (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: rest => !isRustWhitespace first && !isRustWhitespace ((first :: rest).getLast!)

def keys (j : Json) : M (List String) := do
  let object ← j.getObj?
  pure (object.fold (init := []) fun acc key _ => key :: acc)

def closed (j : Json) (required : List String) (optional : List String := []) : M Unit := do
  let present ← keys j
  for key in required do
    unless present.contains key do throw s!"missing key {key}"
  for key in present do
    unless required.contains key || optional.contains key do throw s!"unknown key {key}"

def field (j : Json) (key : String) : M Json := j.getObjVal? key

def str (j : Json) (key : String) : M String := do (← field j key).getStr?

def flag (j : Json) (key : String) : M Bool := do (← field j key).getBool?

def array (j : Json) (key : String) : M (List Json) := do
  pure (← (← field j key).getArr?).toList

def requireStr (j : Json) (key expected : String) : M Unit := do
  unless (← str j key) == expected do throw s!"unexpected {key}"

def requireNonEmpty (j : Json) (key : String) : M String := do
  let value ← str j key
  unless nonEmpty value do throw s!"empty or padded {key}"
  pure value

def optNonEmpty (j : Json) (key : String) : M (Option String) := do
  if (← field j key).isNull then pure none
  else some <$> requireNonEmpty j key

def enum {α} (table : List (String × α)) (name : String) : M α :=
  match table.lookup name with
  | some value => pure value
  | none => throw s!"unknown value {name}"

def schedulers : List (String × Scheduler) :=
  [("uninterrupted", .uninterrupted), ("external_kill", .externalKill)]
def resourceWorlds : List (String × Resources) :=
  [("available", .available), ("unspecified", .unspecified)]
def serviceResponses : List (String × ServiceResponse) :=
  [("success_only", .successOnly), ("success_or_error", .successOrError)]
def invariants : List (String × Invariant) :=
  [("request_precedes_response", .requestPrecedesResponse),
    ("response_requires_request", .responseRequiresRequest),
    ("at_most_one_response_per_request", .atMostOneResponsePerRequest),
    ("no_request_after_eof", .noRequestAfterEof)]
def postconditions : List (String × Postcondition) :=
  [("normal_termination", .normalTermination), ("eof_observed", .eofObserved),
    ("no_unresolved_requests", .noUnresolvedRequests)]
def terminations : List (String × Termination) :=
  [("normal", .normal), ("abnormal", .abnormal),
    ("external_intervention", .externalIntervention),
    ("incomplete_capture", .incompleteCapture)]

def decodeWorld (j : Json) : M World := do
  closed j ["scheduler", "resources", "service_response"]
  pure {
    scheduler := ← enum schedulers (← str j "scheduler")
    resources := ← enum resourceWorlds (← str j "resources")
    serviceResponse := ← enum serviceResponses (← str j "service_response") }

def decodeRules {α} [BEq α] (table : List (String × α)) (j : Json) (key : String) :
    M (List α) := do
  let names ← (← array j key).mapM Json.getStr?
  unless names.eraseDups.length == names.length do throw s!"duplicate {key}"
  names.mapM (enum table)

def validateAssumptions (j : Json) : M Unit := do
  closed j ["os", "runtime", "loader"]
  for key in ["os", "runtime", "loader"] do
    let values ← (← array j key).mapM Json.getStr?
    unless !values.isEmpty && values.all nonEmpty do throw s!"invalid assumptions.{key}"

def validateRecheck (j : Json) : M Unit := do
  closed j ["state", "procedure", "reason"]
  let procedure ← optNonEmpty j "procedure"
  let _ ← requireNonEmpty j "reason"
  let available ← enum [("available", true), ("unavailable", false)] (← str j "state")
  unless procedure.isSome == available do throw "consumer_recheck state and procedure disagree"

def decodeProfile (j : Json) : M Profile := do
  closed j ["schema_version", "profile_id", "effect_domain", "operation", "event_vocabulary",
    "always_invariants", "terminal_postconditions", "assumptions", "consumer_recheck",
    "boundary"] ["world"]
  requireStr j "schema_version" "mumei.effect-trace-profile/v1"
  requireStr j "effect_domain" "single_file_line_read.v1"
  requireStr j "operation" "read_all_lines"
  requireStr j "boundary" boundary
  let _ ← requireNonEmpty j "profile_id"
  validateAssumptions (← field j "assumptions")
  validateRecheck (← field j "consumer_recheck")
  let vocabulary ← field j "event_vocabulary"
  closed vocabulary ["request", "response", "internal"]
  requireStr vocabulary "request" "file_line_read_request"
  requireStr vocabulary "response" "file_line_read_response"
  requireStr vocabulary "internal" "internal_state_transition"
  let world ← match j.getObjVal? "world" with
    | .ok value => some <$> decodeWorld value
    | .error _ => pure none
  pure {
    invariants := ← decodeRules invariants j "always_invariants"
    postconditions := ← decodeRules postconditions j "terminal_postconditions"
    world }

def requestShape (arguments result : Json) : Bool :=
  result.isNull && match keys arguments, str arguments "path" with
    | .ok [_], .ok path => nonEmpty path
    | _, _ => false

def responseStatus (result : Json) : ResponseStatus :=
  match str result "status" with
  | .ok "ok" => .ok
  | .ok "eof" => .eof
  | .ok "error" => .error
  | _ => .other

def responseShape (arguments result : Json) : Bool :=
  arguments.isNull && match responseStatus result, keys result with
    | .ok, .ok present => present.length == 2 && (str result "line").isOk
    | .eof, .ok present => present.length == 1
    | .error, .ok present =>
      present.length == 2 && match str result "error" with
        | .ok error => nonEmpty error
        | .error _ => false
    | _, _ => false

def decodeEvent (j : Json) : M Event := do
  closed j ["sequence", "visibility", "kind", "effect", "request_id", "arguments", "result"]
  let sequence ← (← field j "sequence").getNat?
  unless sequence < 2 ^ 64 do throw "sequence exceeds u64"
  let observable ← enum [("observable", true), ("internal", false)] (← str j "visibility")
  let kind := match ← requireNonEmpty j "kind" with
    | "file_line_read_request" => Kind.request
    | "file_line_read_response" => .response
    | "internal_state_transition" => .internal
    | _ => .other
  let effect := match ← requireNonEmpty j "effect" with
    | "file_line_read" => Effect.lineRead
    | "internal" => .internal
    | _ => .other
  let requestId ← optNonEmpty j "request_id"
  let arguments ← field j "arguments"
  let result ← field j "result"
  pure {
    sequence, observable, kind, effect, requestId
    path := (str arguments "path").toOption
    requestShape := requestShape arguments result
    status := responseStatus result
    responseShape := responseShape arguments result }

def decodeTrace (j : Json) : M Trace := do
  closed j ["schema_version", "trace_id", "subject", "capture", "events", "termination",
    "boundary"]
  requireStr j "schema_version" "mumei.effect-trace/v1"
  requireStr j "boundary" boundary
  let _ ← requireNonEmpty j "trace_id"
  let subject ← field j "subject"
  closed subject ["kind", "identity"]
  let _ ← requireNonEmpty subject "kind"
  let _ ← requireNonEmpty subject "identity"
  let capture ← field j "capture"
  closed capture ["observation_kind", "runtime_observed", "capture_complete", "producer"]
  let _ ← requireNonEmpty capture "producer"
  let runtimeKind ← enum [("finite_runtime_observation", true), ("static_inference", false),
    ("agent_generated_claim", false)] (← str capture "observation_kind")
  let termination ← field j "termination"
  closed termination ["kind", "detail"]
  let _ ← optNonEmpty termination "detail"
  let events ← array j "events"
  unless events.length ≤ 1024 do throw "too many events"
  pure {
    runtimeKind
    runtimeObserved := ← flag capture "runtime_observed"
    captureComplete := ← flag capture "capture_complete"
    termination := ← enum terminations (← str termination "kind")
    events := ← events.mapM decodeEvent }

def failureName : Failure → String
  | .unsupportedEffectEvent => "unsupported_effect_event"
  | .eventOrderViolation => "event_order_violation"
  | .observabilityMismatch => "observability_mismatch"
  | .malformedDomainEvent => "malformed_domain_event"
  | .duplicateRequestId => "duplicate_request_id"
  | .multipleFilePaths => "multiple_file_paths"
  | .requestAfterEof => "request_after_eof"
  | .responseWithoutRequest => "response_without_request"
  | .responseBeforeRequest => "response_before_request"
  | .duplicateResponse => "duplicate_response"
  | .unresolvedRequest => "unresolved_request"
  | .terminalPostconditionViolated => "terminal_postcondition_violated"
  | .abnormalTermination => "abnormal_termination"
  | .killPrefixTerminalPostconditions => "kill_prefix_terminal_postconditions"
  | .worldSchedulerMismatch => "world_scheduler_mismatch"
  | .worldResourcesUnspecified => "world_resources_unspecified"
  | .worldUncoveredResponses => "world_uncovered_responses"
  | .runtimeObservationAbsent => "runtime_observation_absent"
  | .captureIncomplete => "capture_incomplete"
  | .externalIntervention => "external_intervention"

def statusName : Status → String
  | .checked => "checked"
  | .unchecked => "unchecked"
  | .unsupported => "unsupported"
  | .inconsistent => "inconsistent"

def effectName : EffectKind → String
  | .request => "request"
  | .commit => "commit"
  | .errorResponse => "error_response"

def uncoveredNames : UncoveredKind → String × String
  | .errorResponse => ("error_response", "model_unsupported")
  | .noResponse => ("no_response", "incomplete_execution")
  | .aborted => ("aborted", "incomplete_execution")

def nameOf {α} [BEq α] (table : List (String × α)) (value : α) : String :=
  ((table.find? (·.2 == value)).map (·.1)).getD ""

def encodeWorld (w : World) (o : Observation) : Json :=
  Json.mkObj [
    ("parameters", Json.mkObj [
      ("scheduler", nameOf schedulers w.scheduler),
      ("resources", nameOf resourceWorlds w.resources),
      ("service_response", nameOf serviceResponses w.serviceResponse)]),
    ("environment_premise_ids", Json.arr #["io.trace-capture-fidelity"]),
    ("projection_available", o.projectionAvailable),
    ("observed_effects", Json.arr (o.effects.map fun (sequence, kind) =>
      Json.mkObj [("sequence", toJson sequence), ("kind", effectName kind)]).toArray),
    ("uncovered_responses", Json.arr (o.uncovered.map fun (sequence, kind) =>
      Json.mkObj [("request_sequence", toJson sequence), ("kind", (uncoveredNames kind).1),
        ("classification", (uncoveredNames kind).2)]).toArray),
    ("terminal_postconditions_evaluated", o.terminalEvaluated)]

def encodeReport (p : Profile) (t : Trace) : Json :=
  let report := classify p t
  let observable := (t.events.filter (·.observable)).length
  Json.mkObj [
    ("status", statusName report.status),
    ("failures", Json.arr (report.failures.map fun f => Json.str (failureName f)).toArray),
    ("runtime_observation_present", runtimePresent t),
    ("total_event_count", toJson t.events.length),
    ("observable_event_count", toJson observable),
    ("internal_event_count", toJson (t.events.length - observable)),
    ("world", match p.world, report.world with
      | some w, some o => encodeWorld w o
      | _, _ => Json.null)]

/-- Replace the top-level keys of `base` with those of `overrides`. -/
def override (base overrides : Json) : M Json := do
  let entries ← overrides.getObj?
  pure (entries.fold (init := base) fun acc key value => acc.setObjVal! key value)

def checkCase (corpus case : Json) : M (Option String) := do
  closed case ["name", "trace", "profile", "expected"]
  let name ← str case "name"
  let traceName ← str case "trace"
  let overrides ← field (← field corpus "traces") traceName
  let profile ← decodeProfile (← override (← field corpus "base_profile") (← field case "profile"))
  let trace ← decodeTrace (← override (← field corpus "base_trace") overrides)
  let expected ← field case "expected"
  let actual := encodeReport profile trace
  pure <| if actual == expected then none else
    some s!"{name}: rust={expected.compress} lean={actual.compress}"

def run (path : String) : IO UInt32 := do
  let source ← IO.FS.readFile path
  let corpus : M (Json × List Json) := do
    let corpus ← Json.parse source
    closed corpus ["schema_version", "base_profile", "base_trace", "traces", "cases"]
    requireStr corpus "schema_version" corpusSchema
    pure (corpus, ← array corpus "cases")
  match corpus with
  | .error error =>
    IO.eprintln s!"invalid corpus: {error}"
    pure 2
  | .ok (_, []) =>
    IO.eprintln "invalid corpus: no cases"
    pure 2
  | .ok (corpus, cases) =>
    let mut mismatches := 0
    for case in cases do
      match checkCase corpus case with
      | .ok none => pure ()
      | .ok (some mismatch) =>
        mismatches := mismatches + 1
        IO.eprintln mismatch
      | .error error =>
        mismatches := mismatches + 1
        IO.eprintln s!"{(str case "name").toOption.getD "?"}: undecodable: {error}"
    IO.println s!"effect trace world conformance: {cases.length} cases, {mismatches} mismatches"
    pure (if mismatches = 0 then 0 else 1)

end MumeiLean.EffectTraceWorld.Check

def main (args : List String) : IO UInt32 :=
  match args with
  | [path] => MumeiLean.EffectTraceWorld.Check.run path
  | _ => do
    IO.eprintln "usage: Check.lean <corpus.json>"
    pure 2
