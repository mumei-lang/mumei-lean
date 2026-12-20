import MumeiLean.ExactStepModel

open MumeiLean.ExactStepModel

private def start : State := ⟨0, 7, true, 0⟩
private def maxWord : Word := 18446744073709551615

example : execStep 0 start (.addImm .r0 (-1)) = some ⟨maxWord, 7, true, 1⟩ := by decide
example : execStep 0 ⟨maxWord, 7, true, maxWord⟩ (.addImm .r0 1) =
    some ⟨0, 7, true, 0⟩ := by decide
example : execStep 21 start (.movReg .r1 .r0) = some ⟨0, 0, true, 1⟩ := by decide
example : execStep 0 start (.cmpZero .r1) = some ⟨0, 7, false, 1⟩ := by decide
example : execStep 0 ⟨0, 7, false, 0⟩ (.cmpZero .r0) = some ⟨0, 7, true, 1⟩ := by decide

example : RelStep start (.chooseNonDet .r0) ⟨2, 7, true, 1⟩ := .chooseNonDet .r0 2
example : RelStep start (.chooseNonDet .r0) ⟨5, 7, true, 1⟩ := .chooseNonDet .r0 5
example : execStep 2 start (.chooseNonDet .r0) = some ⟨2, 7, true, 1⟩ := by decide
example : execStep 5 start (.chooseNonDet .r0) = some ⟨5, 7, true, 1⟩ := by decide
example : execStep 5 start (.chooseNonDet .r0) ≠ some ⟨2, 7, true, 1⟩ := by decide
example : (execStep 5 start (.chooseNonDet .r0)).map (observe observationGranularity) =
    some ⟨(5, 7), true, 1⟩ := by decide

example : stepExactness (.chooseNonDet .r0) = .exact := rfl
example : stepExactness (.unsupported "unknown") = .unsupported := rfl
example : (execStep 5 start (.unsupported "unknown")).map (observe observationGranularity) =
    none := rfl
example : ¬ RelStep start (.unsupported "unknown") start :=
  (unsupported_not_exact "unknown" 5 start start).2.2

#print axioms exec_implies_rel
#print axioms rel_implies_replay
#print axioms unsupported_not_exact
#print axioms observe_agrees_under_replay
