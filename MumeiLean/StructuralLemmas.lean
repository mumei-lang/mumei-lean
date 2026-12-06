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

/-- Model-only rendered syntax artifact for the narrow pilot fragment.
    This is intentionally not the production renderer. -/
inductive Rendered where
  | nat : Nat → Rendered
  | var : String → Rendered
  | node : String → Rendered → Rendered → Rendered
deriving Repr, DecidableEq

def render : Expr → Rendered
  | .const n => .nat n
  | .var x => .var x
  | .add a b => .node "add" (render a) (render b)
  | .mul a b => .node "mul" (render a) (render b)

theorem render_injective (a b : Expr) (h : render a = render b) : a = b := by
  induction a generalizing b with
  | const n =>
      cases b <;> simp [render] at h
      exact congrArg Expr.const h
  | var x =>
      cases b <;> simp [render] at h
      exact congrArg Expr.var h
  | add a b iha ihb =>
      cases b <;> simp [render] at h
      case add x y =>
        obtain ⟨h₁, h₂⟩ := h
        rw [iha x h₁, ihb y h₂]
  | mul a b iha ihb =>
      cases b <;> simp [render] at h
      case mul x y =>
        obtain ⟨h₁, h₂⟩ := h
        rw [iha x h₁, ihb y h₂]

theorem rendered_digest_stable {α : Type} (digest : Rendered → α) (a b : Expr)
    (h : render a = render b) : digest (render a) = digest (render b) := by
  exact congrArg digest h

end MumeiLean.StructuralLemmas
