import MumeiLean.StructuralLemmas

/-
Audit-only structural lemmas, phase 2: Boolean propositional fragment,
comparisons over arithmetic expressions, and conditional arithmetic
expressions — all binder-free. This module is not a correctness proof about
the production translator.

Design stratification (no mutual recursion, honest restriction documented):
- comparisons operate on the phase-1 arithmetic fragment
  (`MumeiLean.StructuralLemmas.Expr`);
- conditional arithmetic (`CExpr`) may branch on any Boolean condition, but
  the compared operands inside a condition stay in the phase-1 fragment —
  conditionals cannot nest inside comparisons.
-/

namespace MumeiLean.StructuralLemmas.Boolean

open _root_.MumeiLean.StructuralLemmas (Expr Env Subst eval subst subst_eval_invariant subst_congr)

/-- Boolean fragment: constants, comparisons over phase-1 arithmetic,
    and propositional connectives. No quantifiers. -/
inductive BExpr where
  | bconst : Bool → BExpr
  | beq : Expr → Expr → BExpr
  | blt : Expr → Expr → BExpr
  | band : BExpr → BExpr → BExpr
  | bnot : BExpr → BExpr
deriving Repr, DecidableEq

def evalB (env : Env) : BExpr → Bool
  | .bconst b => b
  | .beq a b => eval env a == eval env b
  | .blt a b => eval env a < eval env b
  | .band a b => evalB env a && evalB env b
  | .bnot a => !evalB env a

def substB (σ : Subst) : BExpr → BExpr
  | .bconst b => .bconst b
  | .beq a b => .beq (subst σ a) (subst σ b)
  | .blt a b => .blt (subst σ a) (subst σ b)
  | .band a b => .band (substB σ a) (substB σ b)
  | .bnot a => .bnot (substB σ a)

theorem subst_eval_bool_invariant (env : Env) (σ : Subst) (b : BExpr) :
    evalB env (substB σ b) = evalB (fun x => eval env (σ x)) b := by
  induction b with
  | bconst c => rfl
  | beq a c => simp [evalB, substB, subst_eval_invariant]
  | blt a c => simp [evalB, substB, subst_eval_invariant]
  | band a c iha ihc => simp [evalB, substB, iha, ihc]
  | bnot a iha => simp [evalB, substB, iha]

theorem subst_bool_congr (σ τ : Subst) (b : BExpr) (h : ∀ x, σ x = τ x) :
    substB σ b = substB τ b := by
  induction b with
  | bconst c => rfl
  | beq a c => simp [substB, subst_congr σ τ _ h]
  | blt a c => simp [substB, subst_congr σ τ _ h]
  | band a c iha ihc => simp [substB, iha, ihc]
  | bnot a iha => simp [substB, iha]

/-- Conditional arithmetic fragment: phase-1 shape plus a conditional node
    branching on Boolean conditions. -/
inductive CExpr where
  | const : Nat → CExpr
  | var : String → CExpr
  | add : CExpr → CExpr → CExpr
  | mul : CExpr → CExpr → CExpr
  | ite : BExpr → CExpr → CExpr → CExpr
deriving Repr, DecidableEq

/-- Embedding of phase-1 arithmetic into the conditional fragment.
    Substitution variables map to phase-1 arithmetic expressions: conditions
    stay conditional-free by construction (documented fragment restriction). -/
def ofExpr : Expr → CExpr
  | .const n => .const n
  | .var x => .var x
  | .add a b => .add (ofExpr a) (ofExpr b)
  | .mul a b => .mul (ofExpr a) (ofExpr b)

def evalC (env : Env) : CExpr → Nat
  | .const n => n
  | .var x => env x
  | .add a b => evalC env a + evalC env b
  | .mul a b => evalC env a * evalC env b
  | .ite c a b => if evalB env c then evalC env a else evalC env b

theorem evalC_ofExpr (env : Env) (e : Expr) : evalC env (ofExpr e) = eval env e := by
  induction e with
  | const n => rfl
  | var x => rfl
  | add a b iha ihb => simp [evalC, ofExpr, eval, iha, ihb]
  | mul a b iha ihb => simp [evalC, ofExpr, eval, iha, ihb]


def substC (σ : Subst) : CExpr → CExpr
  | .const n => .const n
  | .var x => ofExpr (σ x)
  | .add a b => .add (substC σ a) (substC σ b)
  | .mul a b => .mul (substC σ a) (substC σ b)
  | .ite c a b => .ite (substB σ c) (substC σ a) (substC σ b)

theorem subst_eval_if_invariant (env : Env) (σ : Subst) (e : CExpr) :
    evalC env (substC σ e) = evalC (fun x => eval env (σ x)) e := by
  induction e with
  | const n => rfl
  | var x => simp [evalC, substC, evalC_ofExpr]
  | add a b iha ihb => simp [evalC, substC, iha, ihb]
  | mul a b iha ihb => simp [evalC, substC, iha, ihb]
  | ite c a b iha ihb =>
      simp only [evalC, substC]
      rw [subst_eval_bool_invariant env σ c, iha, ihb]

/-- Model-only renderer for the conditional fragment. -/
inductive CRendered where
  | nat : Nat → CRendered
  | var : String → CRendered
  | node : String → List CRendered → CRendered
deriving Repr

/-- Arithmetic renderer mirroring the phase-1 model renderer, embedded in
    CRendered so Boolean conditions render their operands in full — an
    erased-operand renderer would make injectivity false. -/
def renderA : Expr → CRendered
  | .const n => .nat n
  | .var x => .var x
  | .add a b => .node "add" [renderA a, renderA b]
  | .mul a b => .node "mul" [renderA a, renderA b]

def renderB : BExpr → CRendered
  | .bconst b => .node "bool" [.nat (if b then 1 else 0)]
  | .beq a b => .node "beq" [renderA a, renderA b]
  | .blt a b => .node "blt" [renderA a, renderA b]
  | .band a b => .node "band" [renderB a, renderB b]
  | .bnot a => .node "bnot" [renderB a]

theorem renderA_injective (a b : Expr) (h : renderA a = renderA b) : a = b := by
  induction a generalizing b with
  | const n =>
      cases b <;> simp [renderA] at h
      exact congrArg Expr.const h
  | var x =>
      cases b <;> simp [renderA] at h
      exact congrArg Expr.var h
  | add x y ihx ihy =>
      cases b <;> simp [renderA] at h
      case add u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [ihx u h₁, ihy v h₂]
  | mul x y ihx ihy =>
      cases b <;> simp [renderA] at h
      case mul u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [ihx u h₁, ihy v h₂]

theorem renderB_injective (a b : BExpr) (h : renderB a = renderB b) : a = b := by
  induction a generalizing b with
  | bconst c =>
      cases b with
      | bconst c' =>
          cases c <;> cases c' <;> simp [renderB] at h ⊢
      | beq x y => simp [renderB] at h
      | blt x y => simp [renderB] at h
      | band x y => simp [renderB] at h
      | bnot x => simp [renderB] at h
  | beq x y =>
      cases b <;> simp [renderB] at h
      case beq u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [renderA_injective x u h₁, renderA_injective y v h₂]
  | blt x y =>
      cases b <;> simp [renderB] at h
      case blt u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [renderA_injective x u h₁, renderA_injective y v h₂]
  | band x y ihx ihy =>
      cases b <;> simp [renderB] at h
      case band u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [ihx u h₁, ihy v h₂]
  | bnot x ihx =>
      cases b <;> simp [renderB] at h
      case bnot u =>
        rw [ihx u h]

def renderC : CExpr → CRendered
  | .const n => .nat n
  | .var x => .var x
  | .add a b => .node "add" [renderC a, renderC b]
  | .mul a b => .node "mul" [renderC a, renderC b]
  | .ite c a b => .node "ite" [renderB c, renderC a, renderC b]

/-- Render compositionality: equal child renders imply equal parent renders. -/
theorem render_add_compositional (a a' b b' : CExpr)
    (ha : renderC a = renderC a') (hb : renderC b = renderC b') :
    renderC (.add a b) = renderC (.add a' b') := by
  simp [renderC, ha, hb]

theorem render_mul_compositional (a a' b b' : CExpr)
    (ha : renderC a = renderC a') (hb : renderC b = renderC b') :
    renderC (.mul a b) = renderC (.mul a' b') := by
  simp [renderC, ha, hb]

theorem render_if_injective (a b : CExpr) (h : renderC a = renderC b) : a = b := by
  induction a generalizing b with
  | const n =>
      cases b <;> simp [renderC] at h
      exact congrArg CExpr.const h
  | var x =>
      cases b <;> simp [renderC] at h
      exact congrArg CExpr.var h
  | add x y ihx ihy =>
      cases b <;> simp [renderC] at h
      case add u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [ihx u h₁, ihy v h₂]
  | mul x y ihx ihy =>
      cases b <;> simp [renderC] at h
      case mul u v =>
        obtain ⟨h₁, h₂⟩ := h
        rw [ihx u h₁, ihy v h₂]
  | ite c x y ihx ihy =>
      cases b <;> simp [renderC] at h
      case ite c' u v =>
        obtain ⟨hc, h₁, h₂⟩ := h
        rw [renderB_injective c c' hc, ihx u h₁, ihy v h₂]

end MumeiLean.StructuralLemmas.Boolean
