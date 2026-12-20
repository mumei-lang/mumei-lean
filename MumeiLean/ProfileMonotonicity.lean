import MumeiLean.ExactStepModel

/-!
# Profile inclusion and subset sufficiency

Inclusion preserves old runs; narrow closure prevents new runs on old
instructions. Neither condition alone gives equivalence.
-/

namespace MumeiLean.ProfileMonotonicity

inductive EvidenceLevel where
  | unverified | assumed | checked | proven

private def EvidenceLevel.rank : EvidenceLevel → Nat
  | .unverified => 0
  | .assumed => 1
  | .checked => 2
  | .proven => 3

def EvidenceLevel.le (a b : EvidenceLevel) : Prop := a.rank ≤ b.rank

inductive NondetWidth where
  | deterministic
  | bounded (maxBranches : Nat)
  | unbounded

/-- Compare promised upper bounds per step. Determinism permits at most one
successor; unbounded means no finite bound is promised. -/
def NondetWidth.le : NondetWidth → NondetWidth → Prop
  | _, .unbounded => True
  | .unbounded, _ => False
  | .deterministic, .deterministic => True
  | .deterministic, .bounded b => 1 ≤ b
  | .bounded a, .deterministic => a ≤ 1
  | .bounded a, .bounded b => a ≤ b

/-- Width and premise evidence are profile commitments, not properties inferred
from the step relation by the transfer lemmas. -/
structure Profile (State Instr Obs : Type) where
  inScope : Instr → Prop
  step : State → Instr → State → Prop
  observe : State → Obs
  nondetWidth : NondetWidth
  premiseEvidence : EvidenceLevel

variable {State Instr Obs : Type}

inductive ExecTrace (p : Profile State Instr Obs) : State → List Instr → State → Prop where
  | nil (s : State) : ExecTrace p s [] s
  | cons {s mid s' : State} {i : Instr} {prog : List Instr} :
      p.inScope i → p.step s i mid → ExecTrace p mid prog s' → ExecTrace p s (i :: prog) s'

def ProgramInScope (p : Profile State Instr Obs) (prog : List Instr) : Prop :=
  ∀ i ∈ prog, p.inScope i

structure ProfileInclusion (pNarrow pWide : Profile State Instr Obs) : Prop where
  scope (i : Instr) : pNarrow.inScope i → pWide.inScope i
  step {s s' : State} {i : Instr} : pNarrow.inScope i → pNarrow.step s i s' → pWide.step s i s'
  observe_eq (s : State) : pNarrow.observe s = pWide.observe s
  width_le : NondetWidth.le pNarrow.nondetWidth pWide.nondetWidth
  evidence_le : EvidenceLevel.le pWide.premiseEvidence pNarrow.premiseEvidence

def NarrowClosed (pNarrow pWide : Profile State Instr Obs) : Prop :=
  ∀ s i s', pNarrow.inScope i → pWide.step s i s' → pNarrow.step s i s'

variable {pNarrow pWide : Profile State Instr Obs} {s s' : State} {i : Instr} {prog : List Instr}

theorem inclusion_preserves_step (h : ProfileInclusion pNarrow pWide)
    (scope : pNarrow.inScope i) (step : pNarrow.step s i s') : pWide.step s i s' :=
  h.step scope step

theorem inclusion_preserves_trace (h : ProfileInclusion pNarrow pWide)
    (trace : ExecTrace pNarrow s prog s') : ExecTrace pWide s prog s' := by
  induction trace with
  | nil s => exact .nil s
  | cons scope step _ ih => exact .cons (h.scope _ scope) (inclusion_preserves_step h scope step) ih

theorem subset_sufficiency_step (h : NarrowClosed pNarrow pWide)
    (scope : pNarrow.inScope i) (step : pWide.step s i s') : pNarrow.step s i s' :=
  h s i s' scope step

theorem subset_sufficiency_trace (h : NarrowClosed pNarrow pWide)
    (scope : ProgramInScope pNarrow prog)
    (trace : ExecTrace pWide s prog s') : ExecTrace pNarrow s prog s' := by
  induction trace with
  | nil s => exact .nil s
  | @cons s mid s' i prog _ step _ ih =>
    have head := scope i (.head _)
    exact .cons head (subset_sufficiency_step h head step) (ih fun j hj => scope j (.tail i hj))

/-- The reverse direction also needs closure and a wholly narrow program;
one-way inclusion does not rule out additional runs on old instructions. -/
theorem inclusion_and_closure_equiv_on_narrow (inclusion : ProfileInclusion pNarrow pWide)
    (closed : NarrowClosed pNarrow pWide) (scope : ProgramInScope pNarrow prog) :
    ExecTrace pNarrow s prog s' ↔ ExecTrace pWide s prog s' :=
  ⟨inclusion_preserves_trace inclusion, subset_sufficiency_trace closed scope⟩

open ExactStepModel

private def aluScope : ExactStepModel.Instr → Prop
  | .addImm .. | .movReg .. | .cmpZero .. => True
  | .chooseNonDet .. | .unsupported .. => False

def narrowAluProfile : Profile ExactStepModel.State ExactStepModel.Instr Observation where
  inScope := aluScope
  step := fun s i s' => aluScope i ∧ RelStep s i s'
  observe := ExactStepModel.observe observationGranularity
  nondetWidth := .deterministic
  premiseEvidence := .proven

def wideExactProfile : Profile ExactStepModel.State ExactStepModel.Instr Observation where
  inScope := fun i => stepExactness i = .exact
  step := RelStep
  observe := ExactStepModel.observe observationGranularity
  nondetWidth := .unbounded
  premiseEvidence := .proven

theorem narrow_to_wide_inclusion : ProfileInclusion narrowAluProfile wideExactProfile where
  scope i h := by
    cases i <;> first | rfl | exact False.elim h
  step _ h := h.2
  observe_eq _ := rfl
  width_le := True.intro
  evidence_le := Nat.le_refl _

theorem narrow_to_wide_closed : NarrowClosed narrowAluProfile wideExactProfile :=
  fun _ _ _ scope step => ⟨scope, step⟩

theorem narrow_to_wide_trace {s s' : ExactStepModel.State} {prog : List ExactStepModel.Instr}
    (trace : ExecTrace narrowAluProfile s prog s') : ExecTrace wideExactProfile s prog s' :=
  inclusion_preserves_trace narrow_to_wide_inclusion trace

theorem wide_to_narrow_trace {s s' : ExactStepModel.State} {prog : List ExactStepModel.Instr}
    (scope : ProgramInScope narrowAluProfile prog)
    (trace : ExecTrace wideExactProfile s prog s') : ExecTrace narrowAluProfile s prog s' :=
  subset_sufficiency_trace narrow_to_wide_closed scope trace

def wideLeakyProfile : Profile ExactStepModel.State ExactStepModel.Instr Observation :=
  { wideExactProfile with
    step := fun s i s' => RelStep s i s' ∨ (i = .movReg .r0 .r0 ∧ s' = s) }

def wideDroppingProfile : Profile ExactStepModel.State ExactStepModel.Instr Observation :=
  { wideExactProfile with
    step := fun s i s' => RelStep s i s' ∧ i ≠ .movReg .r0 .r0 }

private def start : ExactStepModel.State :=
  let zeroWord : Word := BitVec.ofNatLt 0 (by decide)
  ⟨zeroWord, BitVec.ofNatLt 7 (by decide), true, zeroWord⟩

private def advanced : ExactStepModel.State := { start with pc := BitVec.ofNatLt 1 (by decide) }

theorem counterexample_inclusion_without_closure :
    ProfileInclusion narrowAluProfile wideLeakyProfile ∧
      ¬ NarrowClosed narrowAluProfile wideLeakyProfile ∧
      (∃ s i s', narrowAluProfile.inScope i ∧ wideLeakyProfile.step s i s' ∧
        ¬ narrowAluProfile.step s i s') := by
  have leak : wideLeakyProfile.step start (.movReg .r0 .r0) start := .inr ⟨rfl, rfl⟩
  have notNarrow : ¬ narrowAluProfile.step start (.movReg .r0 .r0) start := by
    intro step
    obtain ⟨_, replay⟩ := rel_implies_replay step.2
    have pcEq : some (1 : Nat) = some 0 :=
      congrArg (Option.map fun (s : ExactStepModel.State) => s.pc.toNat) replay
    exact Nat.noConfusion (Option.some.inj pcEq)
  exact ⟨{ narrow_to_wide_inclusion with step := fun _ h => .inl h.2 },
    fun closed => notNarrow (closed start (.movReg .r0 .r0) start True.intro leak),
    ⟨start, .movReg .r0 .r0, start, True.intro, leak, notNarrow⟩⟩

theorem counterexample_closure_without_inclusion :
    NarrowClosed narrowAluProfile wideDroppingProfile ∧
      ¬ ProfileInclusion narrowAluProfile wideDroppingProfile ∧
      (∃ s i s', narrowAluProfile.inScope i ∧ narrowAluProfile.step s i s' ∧
        ¬ wideDroppingProfile.step s i s') := by
  have step : narrowAluProfile.step start (.movReg .r0 .r0) advanced :=
    ⟨True.intro, .movReg .r0 .r0⟩
  have dropped : ¬ wideDroppingProfile.step start (.movReg .r0 .r0) advanced := fun h => h.2 rfl
  exact ⟨fun _ _ _ scope h => ⟨scope, h.1⟩,
    fun inclusion => dropped (inclusion.step True.intro step),
    ⟨start, .movReg .r0 .r0, advanced, True.intro, step, dropped⟩⟩

end MumeiLean.ProfileMonotonicity
