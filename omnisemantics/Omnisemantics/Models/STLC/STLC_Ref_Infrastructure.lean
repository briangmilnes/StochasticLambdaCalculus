/-
Safety for STLC with references: infrastructure.

Lean port of `RocqDevelopments/formalmetacoq/ln/STLC_Ref_Infrastructure.v` (Arthur Charguéraud).

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `fv t : vars` | `fv t : Finset var` | |
| 2 | notation `[z ~> u] t` | `subst z u t` | |
| 3 | tactics `gather_vars`, `pick_fresh`, `apply_fresh` (TLC `LibLN`) | `Cslib.HasFresh.fresh_exists` applied to an explicit union of the finite sets in scope | each use names its avoided set |
| 4 | `case_nat`, `case_var`, `autos*`, `inversion*`, `jauto` | `split_ifs`, `simp`, `cases`, explicit terms | |
| 5 | `Hint Constructors`, `Hint Resolve`, `Hint Extern` (regularity automation) | none | the lemmas are applied explicitly |
| 6 | `sto_ok_binds` by `env_ind` and `binds_cases` | induction on `sto_ok`, `List.dlookup_cons_eq`/`_ne` | |
| 7 | `red_regular` states `term (fst c)`, `sto_ok (snd c)` | `c.1`, `c.2` | |
-/
import Omnisemantics.Models.STLC.STLC_Ref_Definitions

namespace Omni.Models.STLC_Ref

open Cslib LambdaCalculus.LocallyNameless

/-! ## Additional definitions used in the proofs -/

/-- Free variables of a term. -/
def fv : trm → vars
  | trm_bvar _ => ∅
  | trm_fvar x => {x}
  | trm_abs t1 => fv t1
  | trm_app t1 t2 => fv t1 ∪ fv t2
  | trm_unit => ∅
  | trm_int _ => ∅
  | trm_loc _ => ∅
  | trm_ref t1 => fv t1
  | trm_get t1 => fv t1
  | trm_set t1 t2 => fv t1 ∪ fv t2
  | trm_rand t1 => fv t1

/-- Substitution of `u` for the name `z`. -/
def subst (z : var) (u : trm) : trm → trm
  | trm_bvar i => trm_bvar i
  | trm_fvar x => if x = z then u else trm_fvar x
  | trm_abs t1 => trm_abs (subst z u t1)
  | trm_app t1 t2 => trm_app (subst z u t1) (subst z u t2)
  | trm_unit => trm_unit
  | trm_int n => trm_int n
  | trm_loc l => trm_loc l
  | trm_ref t1 => trm_ref (subst z u t1)
  | trm_get t1 => trm_get (subst z u t1)
  | trm_set t1 t2 => trm_set (subst z u t1) (subst z u t2)
  | trm_rand t1 => trm_rand (subst z u t1)

/-- The body of an abstraction. -/
def body (t : trm) : Prop := ∃ L : vars, ∀ x, x ∉ L → term (open' t (trm_fvar x))

/-! ## Properties of substitution -/

/-- Substitution on indices is the identity on well-formed terms (core lemma). -/
theorem open_rec_term_core : ∀ (t : trm) (j : ℕ) (v : trm) (i : ℕ) (u : trm), i ≠ j →
    open_rec j v t = open_rec i u (open_rec j v t) → t = open_rec i u t := by
  intro t
  induction t with
  | trm_bvar n =>
    intro j v i u Neq Equ
    by_cases hj : j = n
    · subst hj
      simp only [open_rec, Neq, ↓reduceIte]
    · simp only [open_rec, hj, ↓reduceIte] at Equ
      exact Equ
  | trm_fvar x => intros; rfl
  | trm_abs t1 ih =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_abs.injEq] at Equ ⊢
    exact ih (j + 1) v (i + 1) u (by omega) Equ
  | trm_app t1 t2 ih1 ih2 =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_app.injEq] at Equ ⊢
    exact ⟨ih1 j v i u Neq Equ.1, ih2 j v i u Neq Equ.2⟩
  | trm_unit => intros; rfl
  | trm_int n => intros; rfl
  | trm_loc l => intros; rfl
  | trm_ref t1 ih =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_ref.injEq] at Equ ⊢
    exact ih j v i u Neq Equ
  | trm_get t1 ih =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_get.injEq] at Equ ⊢
    exact ih j v i u Neq Equ
  | trm_set t1 t2 ih1 ih2 =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_set.injEq] at Equ ⊢
    exact ⟨ih1 j v i u Neq Equ.1, ih2 j v i u Neq Equ.2⟩
  | trm_rand t1 ih =>
    intro j v i u Neq Equ
    simp only [open_rec, trm.trm_rand.injEq] at Equ ⊢
    exact ih j v i u Neq Equ

/-- Substitution on indices is the identity on well-formed terms. -/
theorem open_rec_term {t : trm} (u : trm) (H : term t) : ∀ k, t = open_rec k u t := by
  induction H with
  | term_var x => intro k; rfl
  | term_abs L t1 _ ih =>
    intro k
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
    simp only [open_rec, trm.trm_abs.injEq]
    exact open_rec_term_core t1 0 (trm_fvar x) (k + 1) u (by omega) (ih x hx (k + 1))
  | term_app t1 t2 _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1, ← ih2]
  | term_trm_unit => intro k; rfl
  | term_int n => intro k; rfl
  | term_loc l => intro k; rfl
  | term_ref t1 _ ih => intro k; simp only [open_rec]; rw [← ih]
  | term_get t1 _ ih => intro k; simp only [open_rec]; rw [← ih]
  | term_set t1 t2 _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1, ← ih2]
  | term_rand t1 _ ih => intro k; simp only [open_rec]; rw [← ih]

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh (x : var) (t u : trm) (H : x ∉ fv t) : subst x u t = t := by
  induction t with
  | trm_fvar y =>
    simp only [fv, Finset.mem_singleton] at H
    have H' : y ≠ x := fun e => H e.symm
    simp only [subst, H', ↓reduceIte]
  | trm_abs t1 ih => simp only [subst, ih (by simpa [fv] using H)]
  | trm_app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at H
    simp only [subst, ih1 H.1, ih2 H.2]
  | trm_ref t1 ih => simp only [subst, ih (by simpa [fv] using H)]
  | trm_get t1 ih => simp only [subst, ih (by simpa [fv] using H)]
  | trm_set t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at H
    simp only [subst, ih1 H.1, ih2 H.2]
  | trm_rand t1 ih => simp only [subst, ih (by simpa [fv] using H)]
  | _ => rfl

theorem subst_open_rec (x : var) (u t2 : trm) (Hu : term u) : ∀ (t1 : trm) (k : ℕ),
    subst x u (open_rec k t2 t1) = open_rec k (subst x u t2) (subst x u t1) := by
  intro t1
  induction t1 with
  | trm_bvar i => intro k; simp only [open_rec, subst]; split_ifs <;> rfl
  | trm_fvar y =>
    intro k
    simp only [open_rec, subst]
    split_ifs
    · exact open_rec_term _ Hu k
    · rfl
  | trm_abs t1 ih => intro k; simp only [open_rec, subst, ih]
  | trm_app t1 t2 ih1 ih2 => intro k; simp only [open_rec, subst, ih1, ih2]
  | trm_ref t1 ih => intro k; simp only [open_rec, subst, ih]
  | trm_get t1 ih => intro k; simp only [open_rec, subst, ih]
  | trm_set t1 t2 ih1 ih2 => intro k; simp only [open_rec, subst, ih1, ih2]
  | trm_rand t1 ih => intro k; simp only [open_rec, subst, ih]
  | _ => intro k; rfl

/-- Substitution distributes over `open'`. -/
theorem subst_open (x : var) (u t1 t2 : trm) (Hu : term u) :
    subst x u (open' t1 t2) = open' (subst x u t1) (subst x u t2) :=
  subst_open_rec x u t2 Hu t1 0

/-- Substitution and opening with a distinct name commute. -/
theorem subst_open_var (x y : var) (u t : trm) (Neq : y ≠ x) (Wu : term u) :
    open' (subst x u t) (trm_fvar y) = subst x u (open' t (trm_fvar y)) := by
  rw [subst_open x u t (trm_fvar y) Wu]
  simp only [subst, Neq, ↓reduceIte]

/-- Opening with `u` is opening with a fresh name `x`, then substituting `u` for `x`. -/
theorem subst_intro (x : var) (t u : trm) (Fr : x ∉ fv t) (Wu : term u) :
    open' t u = subst x u (open' t (trm_fvar x)) := by
  rw [subst_open x u t (trm_fvar x) Wu, subst_fresh x t u Fr]
  simp only [subst, ↓reduceIte]

/-! ## Terms are stable under substitution -/

theorem subst_term (t : trm) (z : var) (u : trm) (Hu : term u) (Ht : term t) :
    term (subst z u t) := by
  induction Ht with
  | term_var x =>
    simp only [subst]; split_ifs
    · exact Hu
    · exact .term_var x
  | term_abs L t1 _ ih =>
    refine .term_abs (L ∪ {z}) _ fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var z y u t1 hy.2 Hu]
    exact ih y hy.1
  | term_app _ _ _ _ ih1 ih2 => exact .term_app _ _ ih1 ih2
  | term_trm_unit => exact .term_trm_unit
  | term_int n => exact .term_int n
  | term_loc l => exact .term_loc l
  | term_ref _ _ ih => exact .term_ref _ ih
  | term_get _ _ ih => exact .term_get _ ih
  | term_set _ _ _ _ ih1 ih2 => exact .term_set _ _ ih1 ih2
  | term_rand _ _ ih => exact .term_rand _ ih

/-! ## Terms are stable under opening -/

theorem term_abs_to_body (t1 : trm) (H : term (trm_abs t1)) : body t1 := by
  cases H with
  | term_abs L _ h => exact ⟨L, h⟩

theorem body_to_term_abs (t1 : trm) (H : body t1) : term (trm_abs t1) := by
  obtain ⟨L, h⟩ := H
  exact .term_abs L t1 h

/-- Opening a body with a term gives a term. -/
theorem open_term (t u : trm) (H : body t) (Hu : term u) : term (open' t u) := by
  obtain ⟨L, h⟩ := H
  obtain ⟨y, hy⟩ := HasFresh.fresh_exists (L ∪ fv t)
  simp only [Finset.mem_union, not_or] at hy
  rw [subst_intro y t u hy.2 Hu]
  exact subst_term _ y u Hu (h y hy.1)

/-! ## Well-formedness of stores -/

theorem sto_ok_binds (mu : sto) (l : loc) (t : trm) (Ok : sto_ok mu) (B : binds l t mu) :
    term t := by
  induction Ok with
  | sto_ok_empty => simp [binds] at B
  | sto_ok_push mu l1 t1 _ ht1 ih =>
    unfold binds at B ih
    by_cases h : l = l1
    · subst h
      rw [List.dlookup_cons_eq] at B
      cases B
      exact ht1
    · rw [List.dlookup_cons_ne _ _ (by simpa using h)] at B
      exact ih B

/-! ## Regularity of relations -/

theorem ok_of_ok_push {E : env} {x : var} {U : typ} (H : ok (push E x U)) : ok E := by
  unfold ok at H ⊢
  exact (List.nodupKeys_cons.1 H).2

/-- A typing judgment holds only for a well-formed environment and a locally closed term. -/
theorem typing_regular (E : env) (P : phi) (e : trm) (T : typ) (H : typing E P e T) :
    ok E ∧ term e := by
  induction H with
  | typing_var _ _ x _ hok _ => exact ⟨hok, .term_var x⟩
  | typing_abs L E Y U T t1 _ ih =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
    exact ⟨ok_of_ok_push (ih x hx).1, .term_abs L t1 fun y hy => (ih y hy).2⟩
  | typing_app _ _ _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, .term_app _ _ ih1.2 ih2.2⟩
  | typing_unit _ _ hok => exact ⟨hok, .term_trm_unit⟩
  | typing_int _ _ n hok => exact ⟨hok, .term_int n⟩
  | typing_loc _ _ l _ hok _ => exact ⟨hok, .term_loc l⟩
  | typing_ref _ _ _ _ _ ih => exact ⟨ih.1, .term_ref _ ih.2⟩
  | typing_get _ _ _ _ _ ih => exact ⟨ih.1, .term_get _ ih.2⟩
  | typing_set _ _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, .term_set _ _ ih1.2 ih2.2⟩
  | typing_rand _ _ _ _ ih => exact ⟨ih.1, .term_rand _ ih.2⟩

/-- Values are locally closed. -/
theorem value_regular (e : trm) (H : value e) : term e := by
  cases H with
  | value_abs t1 h => exact h
  | value_unit => exact .term_trm_unit
  | value_int n => exact .term_int n
  | value_loc l => exact .term_loc l

/-- A reduction holds only between well-formed configurations. -/
theorem red_regular (c c' : conf) (H : red c c') :
    (term c.1 ∧ term c'.1) ∧ (sto_ok c.2 ∧ sto_ok c'.2) := by
  induction H with
  | red_beta mu t1 t2 hmu ht1 hv2 =>
    exact ⟨⟨.term_app _ _ ht1 (value_regular _ hv2),
      open_term _ _ (term_abs_to_body _ ht1) (value_regular _ hv2)⟩, hmu, hmu⟩
  | red_ref mu t1 l hmu hv1 _ =>
    exact ⟨⟨.term_ref _ (value_regular _ hv1), .term_loc l⟩, hmu,
      .sto_ok_push _ _ _ hmu (value_regular _ hv1)⟩
  | red_get mu l t hmu hb =>
    exact ⟨⟨.term_get _ (.term_loc l), sto_ok_binds mu l t hmu hb⟩, hmu, hmu⟩
  | red_set mu l t2 hmu hv2 =>
    exact ⟨⟨.term_set _ _ (.term_loc l) (value_regular _ hv2), .term_trm_unit⟩, hmu,
      .sto_ok_push _ _ _ hmu (value_regular _ hv2)⟩
  | red_app_1 _ _ _ _ _ ht2 _ ih =>
    exact ⟨⟨.term_app _ _ ih.1.1 ht2, .term_app _ _ ih.1.2 ht2⟩, ih.2⟩
  | red_app_2 _ _ _ _ _ hv1 _ ih =>
    exact ⟨⟨.term_app _ _ (value_regular _ hv1) ih.1.1,
      .term_app _ _ (value_regular _ hv1) ih.1.2⟩, ih.2⟩
  | red_ref_1 _ _ _ _ _ ih => exact ⟨⟨.term_ref _ ih.1.1, .term_ref _ ih.1.2⟩, ih.2⟩
  | red_get_1 _ _ _ _ _ ih => exact ⟨⟨.term_get _ ih.1.1, .term_get _ ih.1.2⟩, ih.2⟩
  | red_set_1 _ _ _ _ _ _ ht2 ih =>
    exact ⟨⟨.term_set _ _ ih.1.1 ht2, .term_set _ _ ih.1.2 ht2⟩, ih.2⟩
  | red_set_2 _ _ _ _ _ hv1 _ ih =>
    exact ⟨⟨.term_set _ _ (value_regular _ hv1) ih.1.1,
      .term_set _ _ (value_regular _ hv1) ih.1.2⟩, ih.2⟩
  | red_rand mu n m hmu _ => exact ⟨⟨.term_rand _ (.term_int n), .term_int m⟩, hmu, hmu⟩
  | red_rand_1 _ _ _ _ _ ih => exact ⟨⟨.term_rand _ ih.1.1, .term_rand _ ih.1.2⟩, ih.2⟩

end Omni.Models.STLC_Ref
