/-
Audit-only structural lemma pilot: narrow arithmetic expression fragment.
This module proves substitution/evaluation invariance only for a binder-free
expression model. It is not a correctness proof about the production translator.
-/

namespace MumeiLean.StructuralLemmas

inductive Expr where
  | const : Nat → Expr
  | var : String → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
deriving Repr, DecidableEq

def Env := String → Nat
def Subst := String → Expr

def eval (env : Env) : Expr → Nat
  | .const n => n
  | .var x => env x
  | .add a b => eval env a + eval env b
  | .mul a b => eval env a * eval env b

def subst (σ : Subst) : Expr → Expr
  | .const n => .const n
  | .var x => σ x
  | .add a b => .add (subst σ a) (subst σ b)
  | .mul a b => .mul (subst σ a) (subst σ b)

theorem subst_eval_invariant (env : Env) (σ : Subst) (e : Expr) :
    eval env (subst σ e) = eval (fun x => eval env (σ x)) e := by
  induction e with
  | const n => rfl
  | var x => rfl
  | add a b iha ihb => simp [eval, subst, iha, ihb]
  | mul a b iha ihb => simp [eval, subst, iha, ihb]

theorem subst_congr (σ τ : Subst) (e : Expr) (h : ∀ x, σ x = τ x) :
    subst σ e = subst τ e := by
  induction e with
  | const n => rfl
  | var x => simp [subst, h x]
  | add a b iha ihb => simp [subst, iha, ihb]
  | mul a b iha ihb => simp [subst, iha, ihb]

end MumeiLean.StructuralLemmas
