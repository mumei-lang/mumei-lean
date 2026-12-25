import MumeiLean.Basic

/-!
# Translator profile boundary witnesses

Kernel-checked counterexamples for the divergences listed by
`scripts/profile_boundary_audit.py`. They are audit witnesses only: they are
not bridge lemmas and are not part of `bridge_lemma_catalog.json`.
-/

namespace MumeiLean.ProfileBoundary

theorem int_add_leaves_i64_range :
    mumei_i64_in_range 9223372036854775807 ∧
      ¬ mumei_i64_in_range (9223372036854775807 + 1) := by
  unfold mumei_i64_in_range
  omega

/-- Lean `Int` `/` and `%` are Euclidean; source `i64` truncates toward zero. -/
theorem int_div_mod_differ_from_truncation :
    (-7 : Int) / 2 = -4 ∧ Int.tdiv (-7) 2 = -3 ∧
      (-7 : Int) % 2 = 1 ∧ Int.tmod (-7) 2 = -1 := by
  decide

theorem int_div_zero (x : Int) : x / 0 = 0 := Int.ediv_zero x

theorem bitvec_sdiv_zero : BitVec.sdiv (1 : BitVec 64) 0 = 0 := by decide

theorem bitvec_overshift : (1 : BitVec 64) <<< 64 = 0 := by decide

theorem negative_index_reads_head : [(5 : Int)].get! (-1 : Int).toNat = 5 := by decide

theorem mumei_len_can_be_negative : mumei_len (-1) < 0 := by decide

theorem call_argument_regroups : mumei_abs 1 - 2 ≠ mumei_abs (1 - 2) := by decide

theorem exists_body_escapes_range :
    (∃ i : Int, 0 ≤ i ∧ i < 0 ∧ False ∨ True) ∧
      ¬ ∃ i : Int, 0 ≤ i ∧ i < 0 ∧ (False ∨ True) :=
  ⟨⟨0, Or.inr trivial⟩, fun ⟨_, h0, h1, _⟩ => by omega⟩

end MumeiLean.ProfileBoundary
