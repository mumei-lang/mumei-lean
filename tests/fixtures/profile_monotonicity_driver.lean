import MumeiLean.ProfileMonotonicity

open MumeiLean.ExactStepModel MumeiLean.ProfileMonotonicity

example : EvidenceLevel.le .unverified .assumed := by unfold EvidenceLevel.le; decide
example : EvidenceLevel.le .assumed .checked := by unfold EvidenceLevel.le; decide
example : EvidenceLevel.le .checked .proven := by unfold EvidenceLevel.le; decide
example : ¬ EvidenceLevel.le .proven .checked := by unfold EvidenceLevel.le; decide
example : NondetWidth.le .deterministic (.bounded 1) := by unfold NondetWidth.le; decide
example : ¬ NondetWidth.le .deterministic (.bounded 0) := by unfold NondetWidth.le; decide
example : NondetWidth.le (.bounded 0) .deterministic := by unfold NondetWidth.le; decide
example : NondetWidth.le (.bounded 2) (.bounded 3) := by unfold NondetWidth.le; decide
example : ¬ NondetWidth.le (.bounded 3) (.bounded 2) := by unfold NondetWidth.le; decide
example : ¬ NondetWidth.le .unbounded (.bounded 3) := fun h => h

private def start : State := ⟨0, 7, true, 0⟩
private def afterAdd : State := ⟨1, 7, true, 1⟩
private def afterMove : State := ⟨1, 1, true, 2⟩
private def afterCompare : State := ⟨1, 1, false, 3⟩
private def aluProgram : List Instr := [.addImm .r0 1, .movReg .r1 .r0, .cmpZero .r1]

private theorem alu_in_scope : ProgramInScope narrowAluProfile aluProgram := by
  intro i hi
  unfold aluProgram at hi
  cases hi with
  | head => exact True.intro
  | tail _ hi =>
    cases hi with
    | head => exact True.intro
    | tail _ hi =>
      cases hi with
      | head => exact True.intro
      | tail _ hi => nomatch hi

private theorem alu_trace : ExecTrace narrowAluProfile start aluProgram afterCompare :=
  .cons (mid := afterAdd) True.intro ⟨True.intro, .addImm .r0 1⟩
    (.cons (mid := afterMove) True.intro ⟨True.intro, .movReg .r1 .r0⟩
      (.cons True.intro ⟨True.intro, .cmpZero .r1⟩ (.nil _)))

example : ExecTrace wideExactProfile start aluProgram afterCompare :=
  narrow_to_wide_trace alu_trace

example : ExecTrace narrowAluProfile start aluProgram afterCompare :=
  wide_to_narrow_trace alu_in_scope (narrow_to_wide_trace alu_trace)

example : narrowAluProfile.observe afterCompare = wideExactProfile.observe afterCompare :=
  narrow_to_wide_inclusion.observe_eq afterCompare

example : ExecTrace narrowAluProfile start [] start :=
  wide_to_narrow_trace (fun _ h => nomatch h) (.nil _)

example : ExecTrace wideExactProfile start [] start := narrow_to_wide_trace (.nil _)

example : ExecTrace narrowAluProfile start aluProgram afterCompare ↔
    ExecTrace wideExactProfile start aluProgram afterCompare :=
  inclusion_and_closure_equiv_on_narrow narrow_to_wide_inclusion narrow_to_wide_closed alu_in_scope

example : ExecTrace wideExactProfile start [.chooseNonDet .r0] ⟨2, 7, true, 1⟩ :=
  .cons rfl (.chooseNonDet .r0 2) (.nil _)

example : ExecTrace wideExactProfile start [.chooseNonDet .r0] ⟨5, 7, true, 1⟩ :=
  .cons rfl (.chooseNonDet .r0 5) (.nil _)

example : ¬ ProgramInScope narrowAluProfile [.chooseNonDet .r0] :=
  fun scope => scope _ (.head _)

example : ¬ ExecTrace narrowAluProfile start [.chooseNonDet .r0] ⟨2, 7, true, 1⟩ := by
  intro trace
  cases trace with
  | cons scope _ _ => exact scope

example : ¬ ExecTrace wideExactProfile start [.unsupported "unknown"] start := by
  intro trace
  cases trace with
  | cons scope _ _ => cases scope

#print axioms inclusion_preserves_step
#print axioms inclusion_preserves_trace
#print axioms subset_sufficiency_step
#print axioms subset_sufficiency_trace
#print axioms inclusion_and_closure_equiv_on_narrow
#print axioms narrow_to_wide_inclusion
#print axioms narrow_to_wide_closed
#print axioms narrow_to_wide_trace
#print axioms wide_to_narrow_trace
#print axioms counterexample_inclusion_without_closure
#print axioms counterexample_closure_without_inclusion
