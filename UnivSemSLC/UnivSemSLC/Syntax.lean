/-
Copyright (c) 2026 Brian G. Milnes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian G. Milnes
-/

module

public import Cslib.Foundations.Data.HasFresh
public import Cslib.Foundations.Syntax.HasSubstitution

/-! # Syntax of the stochastic λ-calculus

The untyped λ-calculus with binary probabilistic choice `M ⊕ N`, from §II of
Azevedo de Amorim, Kozen, Mardare, Panangaden, Roberts, "Universal Semantics for
the Stochastic λ-Calculus", LICS 2021
(`papers/Amorim2021-UniversalSemanticsStochasticLambda.pdf`).

The paper's capsules (§II.A) are replaced by the locally nameless
representation, following CSLib's
`Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean` and
`Untyped/LcAt.lean`: the same definitions, names and notation, with a `choice`
case added to each.

## References

* [A. Chargueraud, *The Locally Nameless Representation*][Chargueraud2012]
-/

@[expose] public section

namespace UnivSemSLC

open Cslib

universe u

variable {Var : Type u}

/-- `Exp`: locally nameless λ-terms with probabilistic choice, with free
variables over `Var`. -/
inductive Term (Var : Type u)
/-- Bound variables that appear under a lambda abstraction, using a de Bruijn index. -/
| bvar : ℕ → Term Var
/-- Free variables. -/
| fvar : Var → Term Var
/-- Lambda abstraction, introducing a new bound variable. -/
| abs : Term Var → Term Var
/-- Function application. -/
| app : Term Var → Term Var → Term Var
/-- Probabilistic choice `M ⊕ N`. -/
| choice : Term Var → Term Var → Term Var
deriving DecidableEq

namespace Term

/-- Variable opening of the ith bound variable. -/
@[scoped grind =]
def openRec (i : ℕ) (sub : Term Var) : Term Var → Term Var
| bvar i' => if i = i' then sub else bvar i'
| fvar x => fvar x
| app l r => app (openRec i sub l) (openRec i sub r)
| choice l r => choice (openRec i sub l) (openRec i sub r)
| abs M => abs <| openRec (i + 1) sub M

@[inherit_doc]
scoped notation:68 e "⟦" i " ↝ " sub "⟧" => Term.openRec i sub e

lemma openRec_bvar : (bvar i')⟦i ↝ s⟧ = if i = i' then s else bvar i' := by rfl

lemma openRec_fvar : (fvar x)⟦i ↝ s⟧ = fvar x := by rfl

lemma openRec_app : (app l r)⟦i ↝ s⟧ = app (l⟦i ↝ s⟧) (r⟦i ↝ s⟧) := by rfl

lemma openRec_choice : (choice l r)⟦i ↝ s⟧ = choice (l⟦i ↝ s⟧) (r⟦i ↝ s⟧) := by rfl

lemma openRec_abs : M.abs⟦i ↝ s⟧ = M⟦i + 1 ↝ s⟧.abs := by rfl

/-- Variable opening of the closest binding. -/
@[scoped grind =]
def open' {X} (e u) := @Term.openRec X 0 u e

@[inherit_doc]
scoped infixr:80 " ^ " => Term.open'

/-- Variable closing, replacing a free `fvar x` with `bvar k`. -/
@[scoped grind =]
def closeRec [DecidableEq Var] (k : ℕ) (x : Var) : Term Var → Term Var
| fvar x' => if x = x' then bvar k else fvar x'
| bvar i => bvar i
| app l r => app (closeRec k x l) (closeRec k x r)
| choice l r => choice (closeRec k x l) (closeRec k x r)
| abs t => abs <| closeRec (k + 1) x t

@[inherit_doc]
scoped notation:68 e "⟦" k " ↜ " x "⟧" => Term.closeRec k x e

/-- Variable closing of the closest binding. -/
@[scoped grind =]
def close {Var} [DecidableEq Var] (e u) := @Term.closeRec Var _ 0 u e

@[inherit_doc]
scoped infixr:80 " ^* " => Term.close

/-- Substitution of a term for a free variable. -/
@[scoped grind =]
def subst [DecidableEq Var] (m : Term Var) (x : Var) (sub : Term Var) : Term Var :=
  match m with
  | bvar i => bvar i
  | fvar x' => if x = x' then sub else fvar x'
  | app l r => app (l.subst x sub) (r.subst x sub)
  | choice l r => choice (l.subst x sub) (r.subst x sub)
  | abs M => abs <| M.subst x sub

/-- `Term.subst` is a substitution for terms. Gives access to the notation `m[x := n]`. -/
instance instHasSubstitutionTerm [DecidableEq Var] :
    HasSubstitution (Term Var) Var (Term Var) where
  subst := Term.subst

/-- `FV M`, the free variables of a term. -/
@[simp, scoped grind =]
def fv [DecidableEq Var] : Term Var → Finset Var
| bvar _ => {}
| fvar x => {x}
| abs e => e.fv
| app l r => l.fv ∪ r.fv
| choice l r => l.fv ∪ r.fv

section

variable [DecidableEq Var] {x : Var}

lemma closeRec_bvar : (bvar i)⟦k ↜ x⟧ = bvar i := by rfl

lemma closeRec_fvar : (fvar x')⟦k ↜ x⟧ = if x = x' then bvar k else fvar x' := by rfl

lemma closeRec_app : (app l r)⟦k ↜ x⟧ = app (l⟦k ↜ x⟧) (r⟦k ↜ x⟧) := by rfl

lemma closeRec_choice : (choice l r)⟦k ↜ x⟧ = choice (l⟦k ↜ x⟧) (r⟦k ↜ x⟧) := by rfl

lemma closeRec_abs : t.abs⟦k ↜ x⟧ = t⟦k + 1 ↜ x⟧.abs := by rfl

variable {n : Term Var}

lemma subst_bvar : (bvar i : Term Var)[x := n] = bvar i := by rfl

lemma subst_fvar : (fvar x')[x := n] = if x = x' then n else fvar x' := by rfl

lemma subst_app {l r : Term Var} : (app l r)[x := n] = app (l[x := n]) (r[x := n]) := by rfl

lemma subst_choice {l r : Term Var} :
    (choice l r)[x := n] = choice (l[x := n]) (r[x := n]) := by rfl

lemma subst_abs {M : Term Var} : M.abs[x := n] = M[x := n].abs := by rfl

lemma subst_def (m : Term Var) (x : Var) (n : Term Var) : m.subst x n = m[x := n] := by rfl

attribute [scoped grind =] subst_bvar subst_fvar subst_app subst_choice subst_abs subst_def

end

/-- `LcAt k M` is satisfied when all bound indices of `M` are smaller than `k`
plus the number of binders above them. -/
@[simp, scoped grind =]
def LcAt (k : ℕ) : Term Var → Bool
| bvar i => i < k
| fvar _ => true
| app t₁ t₂ => LcAt k t₁ && LcAt k t₂
| choice t₁ t₂ => LcAt k t₁ && LcAt k t₂
| abs t => LcAt (k + 1) t

/-- A locally closed term, defined with cofinite quantification. -/
inductive LC : Term Var → Prop
| fvar (x : Var) : LC (fvar x)
| abs (L : Finset Var) (e : Term Var) : (∀ x ∉ L, LC (e ^ fvar x)) → LC (abs e)
| app {l r} : l.LC → r.LC → LC (app l r)
| choice {l r} : l.LC → r.LC → LC (choice l r)

attribute [scoped grind .] LC.fvar LC.app LC.choice

/-- `IsAbs m` holds when `m` is an abstraction, `m ∈ Λ`. -/
@[scoped grind]
inductive IsAbs : Term Var → Prop
| abs (m : Term Var) : IsAbs (abs m)

instance (m : Term Var) : Decidable (IsAbs m) := by
  cases m
  case abs => exact isTrue (.abs _)
  all_goals exact isFalse (by intro h; cases h)

/-- Values are locally closed abstractions. -/
inductive Value : Term Var → Prop
| abs (e : Term Var) : e.abs.LC → e.abs.Value

end Term

end UnivSemSLC
