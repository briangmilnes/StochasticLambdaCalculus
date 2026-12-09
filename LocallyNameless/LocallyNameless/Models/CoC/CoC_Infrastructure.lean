/-
The Calculus of Constructions: free variables, substitution, closing, the properties of the
operations on terms, the properties of relations, and the regularity lemmas. Arthur's
counterpart is `ln/CoC_Infrastructure.v` (Charguéraud, April 2007; 583 lines, 35 lemmas).

Definitions:

| # | Arthur (Rocq)                     | Lean                                   |
| - | --------------------------------- | -------------------------------------- |
| 1 | `fv`                              | `fv : trm → Finset Atom`               |
| 2 | `subst z u t`, `[z ~> u] t`        | `subst z u t`                          |
| 3 | `close_var_rec k z t`             | `close_var_rec k z t`                  |
| 4 | `close_var z t`                   | `close_var z t`                        |
| 5 | `contains_terms E`                | `contains_terms E`                     |
| 6 | `simulated R1 R2`, `simulated_by`  | `simulated R1 R2` (`LibRelation.lean`) |
| 7 | `red_regular` … `red_through`      | `red_regular` … `red_through`, for CoC's `trm` |
| 8 | `gather_vars`, `pick_fresh`, `apply_fresh`, `cross`, `Hint`, `Scheme typing_induct` | not needed: proofs name the cofinite set explicitly, and `induction … using typing.rec` is the mutual scheme (no custom tactics, user decision) |

Lemmas (35):

| #  | Arthur (Rocq)              | Lean                       | Note |
| -- | -------------------------- | -------------------------- | ---- |
| 1  | `open_rec_term_core`       | `open_rec_term_core`       | |
| 2  | `open_rec_term`            | `open_rec_term`            | |
| 3  | `subst_fresh`              | `subst_fresh`              | |
| 4  | `subst_open`               | `subst_open`               | |
| 5  | `subst_open_var`           | `subst_open_var`           | |
| 6  | `subst_intro`              | `subst_intro`              | hypothesis `term u` dropped (proved at every level by `subst_intro_rec`) |
| 7  | `subst_term`               | `subst_term`               | |
| 8  | `open_term`                | `open_term`                | |
| 9  | `term_abs1`                | `term_abs1`                | |
| 10 | `body_abs2`                | `body_abs2`                | |
| 11 | `body_prod2`               | `body_prod2`               | |
| 12 | `term_abs_prove`           | `term_abs_prove`           | |
| 13 | `term_prod_prove`          | `term_prod_prove`          | |
| 14 | `body_prove`               | `body_prove`               | |
| 15 | `body_subst`               | `body_subst`               | |
| 16 | `open_var_inj`             | `open_var_inj`             | proved from `close_open_var` |
| 17 | `close_var_rec_open`       | `close_var_rec_open`       | |
| 18 | `close_var_fresh`          | `close_var_fresh`          | |
| 19 | `close_var_body`           | `close_var_body`           | |
| 20 | `close_var_open`           | `close_var_open`           | |
| 21 | `close_var_spec`           | `close_var_spec`           | |
| 22 | `red_regular_beta`         | `red_regular_beta`         | |
| 23 | `red_regular_beta_star`    | `red_regular_beta_star`    | on `star_ lc beta` |
| 24 | `red_regular_conv`         | `red_regular_conv`         | |
| 25 | `red_regular_less`         | `red_regular_less`         | |
| 26 | `regular_typing`           | `regular_typing`           | |
| 27 | `ok_from_wf`               | `ok_from_wf`               | |
| 28 | `wf_push_inv`              | `wf_push_inv`              | |
| 29 | `term_from_binds_in_wf`    | `term_from_binds_in_wf`    | |
| 30 | `wf_left`                  | `wf_left`                  | |
| 31 | `fv_open_var`              | `fv_open_var`              | hypothesis `x <> y` dropped (follows from `fv_open_rec_sub`) |
| 32 | `typing_fresh`             | `typing_fresh`             | generalized from `typing E T (trm_type i)` to `typing E t T`, which is what Arthur's induction proves |
| 33 | `notin_fv_from_wf`         | `notin_fv_from_wf`         | |
| 34 | `notin_fv_from_binds`      | `notin_fv_from_binds`      | |
| 35 | `notin_fv_from_binds'`     | `notin_fv_from_binds'`     | |

Added helpers: `subst_intro_rec`, `subst_open_rec`, `close_open_var_rec`, `close_open_var`,
`fv_open_rec_sub`, `lc_wf_cons_inv` (the inversion of `wf (E & x ~ U)` that Arthur repeats
inline as `inversions W; false (empty_push_inv _); destruct (eq_push_inv _)`), and the
`HOIST` lemma `binds_not_middle_inv` (TLC `LibEnv`).

`red_rename` takes its freshness hypotheses before the reduction, as in
`Models/Lambda/Lambda_Infrastructure.lean`; Arthur's `CoC_Infrastructure.v` takes them after.
-/
import LocallyNameless.Models.CoC.CoC_Definitions

namespace LN.CoC

open trm

/-! ## HOIST: to LibEnv -/

/-- TLC `binds_not_middle_inv`: a binding of `x ≠ z` in `E & z ~ w & F` is in `F` or in `E`. -/
theorem binds_not_middle_inv {A : Type} {x z : Atom} {v w : A} {E F : env A}
    (h : binds x v (E & z ~ w & F)) (hxz : x ≠ z) :
    binds x v F ∨ (x ∉ dom F ∧ binds x v E) := by
  rcases binds_concat_inv h with h | ⟨hF, h⟩
  · exact Or.inl h
  · rcases binds_push_inv h with ⟨e, _⟩ | ⟨_, h⟩
    · exact absurd e hxz
    · exact Or.inr ⟨hF, h⟩

/-! ## Additional definitions used in the proofs -/

/-- Free variables of a term. -/
@[simp] def fv : trm → Finset Atom
  | bvar _       => ∅
  | fvar x       => {x}
  | .type _      => ∅
  | app t1 t2    => fv t1 ∪ fv t2
  | .abs t1 t2   => fv t1 ∪ fv t2
  | .prod t1 t2  => fv t1 ∪ fv t2

/-- `[z ~> u] t`. -/
@[simp] def subst (z : Atom) (u : trm) : trm → trm
  | bvar i       => bvar i
  | fvar x       => if x = z then u else fvar x
  | .type n      => .type n
  | app t1 t2    => app (subst z u t1) (subst z u t2)
  | .abs t1 t2   => .abs (subst z u t1) (subst z u t2)
  | .prod t1 t2  => .prod (subst z u t1) (subst z u t2)

/-- Abstracting the name `z` as the bound variable of index `k`. -/
@[simp] def close_var_rec (k : ℕ) (z : Atom) : trm → trm
  | bvar i       => bvar i
  | fvar x       => if x = z then bvar k else fvar x
  | .type n      => .type n
  | app t1 t2    => app (close_var_rec k z t1) (close_var_rec k z t2)
  | .abs t1 t2   => .abs (close_var_rec k z t1) (close_var_rec (k + 1) z t2)
  | .prod t1 t2  => .prod (close_var_rec k z t1) (close_var_rec (k + 1) z t2)

/-- `close_var z t ≡ close_var_rec 0 z t`. -/
def close_var (z : Atom) (t : trm) : trm := close_var_rec 0 z t

/-- An environment binds only terms. -/
def contains_terms (E : env trm) : Prop := ∀ x U, binds x U E → lc U

/-! ## Properties of relations -/

/-- `red_regular R`: `R` relates only terms. -/
def red_regular (R : Relation trm) : Prop := ∀ t t', R t t' → lc t ∧ lc t'

/-- `red_refl R`: `R` is reflexive on terms. -/
def red_refl (R : Relation trm) : Prop := ∀ t, lc t → R t t

/-- `red_in R`: substituting `R`-related terms into a term gives related terms. -/
def red_in (R : Relation trm) : Prop :=
  ∀ t x u u', lc t → R u u' → R (subst x u t) (subst x u' t)

/-- `red_all R`: substitution of `R`-related terms into `R`-related terms. -/
def red_all (R : Relation trm) : Prop :=
  ∀ x t t', R t t' → ∀ u u', R u u' → R (subst x u t) (subst x u' t')

/-- `red_out R`: `R` is stable under substitution of a term. -/
def red_out (R : Relation trm) : Prop :=
  ∀ x u t t', lc u → R t t' → R (subst x u t) (subst x u t')

/-- `red_rename R`: an `R` step between openings by a fresh `x` holds for every `y`. -/
def red_rename (R : Relation trm) : Prop :=
  ∀ x t t' y, x ∉ fv t → x ∉ fv t' → R (t ^ fvar x) (t' ^ fvar x) →
    R (t ^ fvar y) (t' ^ fvar y)

/-- `red_through R`: `R` passes through opening. -/
def red_through (R : Relation trm) : Prop :=
  ∀ x t1 t2 u1 u2, x ∉ fv t1 → x ∉ fv u1 → R (t1 ^ fvar x) (u1 ^ fvar x) → R t2 u2 →
    R (t1 ^ t2) (u1 ^ u2)

/-! ## Properties of substitution -/

/-- Opening at `i` is the identity on a term that opening at `j ≠ i` made invariant. -/
theorem open_rec_term_core (t : trm) {j : ℕ} {v : trm} {i : ℕ} {u : trm} (hij : i ≠ j)
    (h : open_rec j v t = open_rec i u (open_rec j v t)) : t = open_rec i u t := by
  induction t generalizing i j with
  | bvar n =>
    by_cases hn : n = j
    · subst hn; simp [hij.symm]
    · simpa [hn] using h
  | fvar y => rfl
  | type n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [open_rec, app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | abs t1 t2 ih1 ih2 =>
    simp only [open_rec, abs.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 (by omega) h.2⟩
  | prod t1 t2 ih1 ih2 =>
    simp only [open_rec, prod.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 (by omega) h.2⟩

/-- Opening is the identity on a term. -/
theorem open_rec_term {t : trm} (u : trm) (h : lc t) : ∀ k, t = open_rec k u t := by
  induction h with
  | var x => intro k; rfl
  | app _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1 k, ← ih2 k]
  | type n => intro k; rfl
  | @abs t1 t2 L _ _ ih1 ih2 =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [open_rec, abs.injEq]
    exact ⟨ih1 k, open_rec_term_core t2 (j := 0) (v := fvar x) (by omega) (ih2 x hx (k + 1))⟩
  | @prod t1 t2 L _ _ ih1 ih2 =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [open_rec, prod.injEq]
    exact ⟨ih1 k, open_rec_term_core t2 (j := 0) (v := fvar x) (by omega) (ih2 x hx (k + 1))⟩

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh {x : Atom} {u : trm} {t : trm} (h : x ∉ fv t) : subst x u t = t := by
  induction t with
  | bvar i => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | type n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | abs t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | prod t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]

/-- Substitution distributes over opening, at every level. -/
theorem subst_open_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (open_rec k v t) = open_rec k (subst x u v) (subst x u t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_rec_term _ hu]
  | type n => rfl
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | abs t1 t2 ih1 ih2 => simp [ih1 k, ih2 (k + 1)]
  | prod t1 t2 ih1 ih2 => simp [ih1 k, ih2 (k + 1)]

/-- Substitution distributes over opening: `[x ~> u](t1 ^^ t2) = ([x ~> u]t1) ^^ ([x ~> u]t2)`. -/
theorem subst_open {x : Atom} {u : trm} (hu : lc u) (t1 t2 : trm) :
    subst x u (t1 ^ t2) = subst x u t1 ^ subst x u t2 :=
  subst_open_rec 0 hu t2 t1

/-- Substitution and opening with a distinct name commute. -/
theorem subst_open_var {x y : Atom} {u : trm} (t : trm) (hyx : y ≠ x) (hu : lc u) :
    subst x u t ^ fvar y = subst x u (t ^ fvar y) := by
  rw [subst_open hu]; simp [hyx]

/-- Subst intro at every level, without `lc u`. -/
theorem subst_intro_rec (k : ℕ) {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    open_rec k u t = subst x u (open_rec k (fvar x) t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | type n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | abs t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 (k + 1) h.2]
  | prod t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 (k + 1) h.2]

/-- `t ^^ u = [x ~> u](t ^ x)` when `x ∉ fv t`. -/
theorem subst_intro {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    t ^ u = subst x u (t ^ fvar x) :=
  subst_intro_rec 0 u h

/-! ## Lifting operations to terms -/

/-- Terms are stable under substitution. -/
theorem subst_term {t : trm} {z : Atom} {u : trm} (hu : lc u) (ht : lc t) :
    lc (subst z u t) := by
  induction ht with
  | var y => by_cases hy : y = z <;> simp [hy, hu, lc.var]
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | type n => exact lc.type n
  | @abs t1 t2 L _ _ ih1 ih2 =>
    refine lc.abs (L ∪ {z}) ih1 fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hu]
    exact ih2 y hy.1
  | @prod t1 t2 L _ _ ih1 ih2 =>
    refine lc.prod (L ∪ {z}) ih1 fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hu]
    exact ih2 y hy.1

/-- Opening a body with a term gives a term. -/
theorem open_term {t u : trm} (ht : body t) (hu : lc u) : lc (t ^ u) := by
  obtain ⟨L, h⟩ := ht
  obtain ⟨y, hy⟩ := exists_fresh (L ∪ fv t)
  simp only [Finset.mem_union, not_or] at hy
  rw [subst_intro u hy.2]
  exact subst_term hu (h y hy.1)

/-! ## Properties of body -/

theorem term_abs1 {t2 t1 : trm} (h : lc (.abs t1 t2)) : lc t1 := by
  cases h with
  | abs _ h1 _ => exact h1

theorem body_abs2 {t1 t2 : trm} (h : lc (.abs t1 t2)) : body t2 := by
  cases h with
  | abs L _ h2 => exact ⟨L, h2⟩

theorem body_prod2 {t1 t2 : trm} (h : lc (.prod t1 t2)) : body t2 := by
  cases h with
  | prod L _ h2 => exact ⟨L, h2⟩

theorem term_abs_prove {t1 t2 : trm} (h1 : lc t1) (h2 : body t2) : lc (.abs t1 t2) := by
  obtain ⟨L, h2⟩ := h2
  exact lc.abs L h1 h2

theorem term_prod_prove {t1 t2 : trm} (h1 : lc t1) (h2 : body t2) : lc (.prod t1 t2) := by
  obtain ⟨L, h2⟩ := h2
  exact lc.prod L h1 h2

theorem body_prove {t : trm} (L : Finset Atom) (h : ∀ x ∉ L, lc (t ^ fvar x)) : body t :=
  ⟨L, h⟩

theorem body_subst {x : Atom} {t u : trm} (hu : lc u) (ht : body t) : body (subst x u t) := by
  obtain ⟨L, h⟩ := ht
  refine ⟨{x} ∪ L, fun y hy => ?_⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
  rw [subst_open_var t hy.1 hu]
  exact subst_term hu (h y hy.2)

/-! ## Additional results on primitive operations -/

/-- Closing undoes opening with a fresh name, at every level. -/
theorem close_open_var_rec (k : ℕ) (x : Atom) (t : trm) (h : x ∉ fv t) :
    close_var_rec k x (open_rec k (fvar x) t) = t := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | type n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | abs t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 (k + 1) h.2]
  | prod t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 (k + 1) h.2]

theorem close_open_var {x : Atom} {t : trm} (h : x ∉ fv t) : close_var x (t ^ fvar x) = t :=
  close_open_var_rec 0 x t h

/-- Opening with a fresh name is injective. -/
theorem open_var_inj {x : Atom} {t1 t2 : trm} (h1 : x ∉ fv t1) (h2 : x ∉ fv t2)
    (h : t1 ^ fvar x = t2 ^ fvar x) : t1 = t2 := by
  rw [← close_open_var h1, ← close_open_var h2, h]

/-- Closing commutes with opening, under freshness conditions. -/
theorem close_var_rec_open {x y z : Atom} {t1 : trm} {i j : ℕ} (hij : i ≠ j) (hyx : y ≠ x)
    (hy : y ∉ fv t1) :
    open_rec i (fvar y) (open_rec j (fvar z) (close_var_rec j x t1)) =
      open_rec j (fvar z) (close_var_rec j x (open_rec i (fvar y) t1)) := by
  induction t1 generalizing i j with
  | bvar n =>
    by_cases hni : n = i
    · subst hni; simp [hij, hyx]
    · by_cases hnj : n = j
      · subst hnj; simp [hni]
      · simp [hni, hnj]
  | fvar w =>
    have hwy : w ≠ y := fun e => hy (by simp [e])
    by_cases hw : w = x
    · subst hw; simp
    · simp [hw]
  | type n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [ih1 hij hy.1, ih2 hij hy.2]
  | abs t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [ih1 hij hy.1, ih2 (i := i + 1) (j := j + 1) (by omega) hy.2]
  | prod t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [ih1 hij hy.1, ih2 (i := i + 1) (j := j + 1) (by omega) hy.2]

theorem close_var_fresh (x : Atom) (t : trm) : x ∉ fv (close_var x t) := by
  unfold close_var
  generalize 0 = k
  induction t generalizing k with
  | bvar i => simp
  | fvar y =>
    by_cases hy : y = x
    · simp [hy]
    · simp [hy, Ne.symm hy]
  | type n => simp
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs t1 t2 ih1 ih2 => simp only [close_var_rec, fv, Finset.mem_union, not_or]; exact ⟨ih1 k, ih2 (k + 1)⟩
  | prod t1 t2 ih1 ih2 => simp only [close_var_rec, fv, Finset.mem_union, not_or]; exact ⟨ih1 k, ih2 (k + 1)⟩

/-- Closing a term gives a body. -/
theorem close_var_body {x : Atom} {t : trm} (h : lc t) : body (close_var x t) := by
  have key : ∀ y, y ≠ x → ∀ k, lc (open_rec k (fvar y) (close_var_rec k x t)) := by
    induction h with
    | var w =>
      intro y _ k
      by_cases hw : w = x <;> simp [hw, lc.var]
    | app _ _ ih1 ih2 => intro y hy k; exact lc.app (ih1 y hy k) (ih2 y hy k)
    | type n => intro y _ k; exact lc.type n
    | @abs t1 t2 L _ _ ih1 ih2 =>
      intro y hy k
      refine lc.abs (L ∪ {x} ∪ fv t2) (ih1 y hy k) fun z hz => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
      simp only [hpow_eq_open_trm, open_trm]
      rw [close_var_rec_open (by omega) hz.1.2 hz.2]
      exact ih2 z hz.1.1 y hy (k + 1)
    | @prod t1 t2 L _ _ ih1 ih2 =>
      intro y hy k
      refine lc.prod (L ∪ {x} ∪ fv t2) (ih1 y hy k) fun z hz => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
      simp only [hpow_eq_open_trm, open_trm]
      rw [close_var_rec_open (by omega) hz.1.2 hz.2]
      exact ih2 z hz.1.1 y hy (k + 1)
  refine ⟨{x}, fun y hy => ?_⟩
  simp only [Finset.mem_singleton] at hy
  exact key y hy 0

/-- Closing is a right inverse of opening with the same name. -/
theorem close_var_open {x : Atom} {t : trm} (h : lc t) : t = close_var x t ^ fvar x := by
  have key : ∀ k, t = open_rec k (fvar x) (close_var_rec k x t) := by
    induction h with
    | var w => intro k; by_cases hw : w = x <;> simp [hw]
    | app _ _ ih1 ih2 => intro k; simp only [open_rec, close_var_rec]; rw [← ih1 k, ← ih2 k]
    | type n => intro k; rfl
    | @abs t1 t2 L _ _ ih1 ih2 =>
      intro k
      simp only [open_rec, close_var_rec, abs.injEq]
      refine ⟨ih1 k, ?_⟩
      obtain ⟨y, hy⟩ := exists_fresh
        (L ∪ {x} ∪ fv t2 ∪ fv (open_rec (k + 1) (fvar x) (close_var_rec (k + 1) x t2)))
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
      refine open_var_inj hy.1.2 hy.2 ?_
      simp only [hpow_eq_open_trm, open_trm]
      rw [close_var_rec_open (by omega) hy.1.1.2 hy.1.2]
      exact ih2 y hy.1.1.1 (k + 1)
    | @prod t1 t2 L _ _ ih1 ih2 =>
      intro k
      simp only [open_rec, close_var_rec, prod.injEq]
      refine ⟨ih1 k, ?_⟩
      obtain ⟨y, hy⟩ := exists_fresh
        (L ∪ {x} ∪ fv t2 ∪ fv (open_rec (k + 1) (fvar x) (close_var_rec (k + 1) x t2)))
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
      refine open_var_inj hy.1.2 hy.2 ?_
      simp only [hpow_eq_open_trm, open_trm]
      rw [close_var_rec_open (by omega) hy.1.1.2 hy.1.2]
      exact ih2 y hy.1.1.1 (k + 1)
  exact key 0

/-- A term is `u ^ x` for a body `u` with `x` fresh. -/
theorem close_var_spec {t : trm} (x : Atom) (h : lc t) :
    ∃ u, t = u ^ fvar x ∧ body u ∧ x ∉ fv u :=
  ⟨close_var x t, close_var_open h, close_var_body h, close_var_fresh x t⟩

/-! ## Regularity: relations are restricted to terms -/

theorem red_regular_beta : red_regular beta := by
  intro t t' h
  induction h with
  | red h1 hu => exact ⟨lc.app h1 hu, open_term (body_abs2 h1) hu⟩
  | app1 h2 _ ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app2 h1 _ ih => exact ⟨lc.app h1 ih.1, lc.app h1 ih.2⟩
  | abs1 hb _ ih => exact ⟨term_abs_prove ih.1 hb, term_abs_prove ih.2 hb⟩
  | abs2 L h1 _ ih =>
    exact ⟨lc.abs L h1 fun x hx => (ih x hx).1, lc.abs L h1 fun x hx => (ih x hx).2⟩
  | prod1 hb _ ih => exact ⟨term_prod_prove ih.1 hb, term_prod_prove ih.2 hb⟩
  | prod2 L h1 _ ih =>
    exact ⟨lc.prod L h1 fun x hx => (ih x hx).1, lc.prod L h1 fun x hx => (ih x hx).2⟩

theorem red_regular_beta_star : red_regular (star_ lc beta) := by
  intro t t' h
  induction h with
  | refl h => exact ⟨h, h⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | step h => exact red_regular_beta _ _ h

theorem red_regular_conv : red_regular conv := by
  intro t t' h
  induction h with
  | refl h => exact ⟨h, h⟩
  | sym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | step h => exact red_regular_beta _ _ h

theorem red_regular_less : red_regular less := by
  intro t t' h
  induction h with
  | conv h => exact red_regular_conv _ _ h
  | univ _ => exact ⟨lc.type _, lc.type _⟩
  | prod L hc _ ih =>
    exact ⟨lc.prod L (red_regular_conv _ _ hc).1 fun x hx => (ih x hx).1,
      lc.prod L (red_regular_conv _ _ hc).2 fun x hx => (ih x hx).2⟩
  | refl h => exact ⟨h, h⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem regular_typing {E : env trm} {t T : trm} (h : typing E t T) :
    wf E ∧ ok E ∧ contains_terms E ∧ lc t ∧ lc T := by
  induction h using typing.rec (motive_2 := fun E _ => ok E ∧ contains_terms E) with
  | type hw ih => exact ⟨hw, ih.1, ih.2, lc.type _, lc.type _⟩
  | var hw hb ih => exact ⟨hw, ih.1, ih.2, lc.var _, ih.2 _ _ hb⟩
  | prod L _ _ _ ih1 ih2 =>
    exact ⟨ih1.1, ih1.2.1, ih1.2.2.1, lc.prod L ih1.2.2.2.1 fun x hx => (ih2 x hx).2.2.2.1,
      lc.type _⟩
  | abs L _ _ ih1 ih2 =>
    have hP := ih1.2.2.2.1
    cases hP with
    | prod _ hU _ =>
      exact ⟨ih1.1, ih1.2.1, ih1.2.2.1, lc.abs L hU fun x hx => (ih2 x hx).2.2.2.1,
        ih1.2.2.2.1⟩
  | app _ _ ih1 ih2 =>
    exact ⟨ih1.1, ih1.2.1, ih1.2.2.1, lc.app ih1.2.2.2.1 ih2.2.2.2.1,
      open_term (body_prod2 ih1.2.2.2.2) ih2.2.2.2.1⟩
  | sub _ _ _ _ ih2 ih3 => exact ⟨ih2.1, ih2.2.1, ih2.2.2.1, ih2.2.2.2.1, ih3.2.2.2.1⟩
  | nil => exact ⟨ok.nil, fun x U hb => absurd hb binds_empty_inv⟩
  | cons hx _ ih =>
    refine ⟨ok_push ih.2.1 hx, fun y V hb => ?_⟩
    rcases binds_push_inv hb with ⟨_, rfl⟩ | ⟨_, hb⟩
    · exact ih.2.2.2.1
    · exact ih.2.2.1 _ _ hb

theorem ok_from_wf {E : env trm} (h : wf E) : ok E := by
  cases h with
  | nil => exact ok.nil
  | cons hx ht => exact ok_push (regular_typing ht).2.1 hx

/-- The inversion of `wf (E & x ~ U)`: Arthur's inline
`inversions W; false (empty_push_inv _); destruct (eq_push_inv _)`. -/
theorem lc_wf_cons_inv {E : env trm} {x : Atom} {U : trm} (h : wf (E & x ~ U)) :
    ∃ i, x ∉ dom E ∧ typing E U (.type i) := by
  cases h with
  | cons hx ht => exact ⟨_, hx, ht⟩

theorem wf_push_inv {E : env trm} {x : Atom} {U : trm} (h : wf (E & x ~ U)) :
    wf E ∧ lc U := by
  obtain ⟨_, _, ht⟩ := lc_wf_cons_inv h
  exact ⟨(regular_typing ht).1, (regular_typing ht).2.2.2.1⟩

theorem term_from_binds_in_wf {x : Atom} {E : env trm} {U : trm} (hw : wf E)
    (hb : binds x U E) : lc U := by
  induction E using env_ind with
  | h0 => exact absurd hb binds_empty_inv
  | h1 E y V ih =>
    obtain ⟨hwE, hV⟩ := wf_push_inv hw
    rcases binds_push_inv hb with ⟨_, rfl⟩ | ⟨_, hb⟩
    · exact hV
    · exact ih hwE hb

theorem wf_left {E F : env trm} (h : wf (E & F)) : wf E := by
  induction F using env_ind with
  | h0 => exact h
  | h1 F y V ih =>
    rw [concat_assoc] at h
    exact ih (wf_push_inv h).1

/-! ## Some freshness results -/

/-- Opening does not remove free variables. -/
theorem fv_open_rec_sub (k : ℕ) (u t : trm) : fv t ⊆ fv (open_rec k u t) := by
  induction t generalizing k with
  | bvar i => simp
  | fvar y => simp
  | type n => simp
  | app t1 t2 ih1 ih2 => exact Finset.union_subset_union (ih1 k) (ih2 k)
  | abs t1 t2 ih1 ih2 => exact Finset.union_subset_union (ih1 k) (ih2 (k + 1))
  | prod t1 t2 ih1 ih2 => exact Finset.union_subset_union (ih1 k) (ih2 (k + 1))

theorem fv_open_var {y x : Atom} {t : trm} (h : x ∉ fv (t ^ fvar y)) : x ∉ fv t :=
  fun hx => h (fv_open_rec_sub 0 (fvar y) t hx)

theorem typing_fresh {E : env trm} {t T : trm} {x : Atom} (h : typing E t T)
    (hx : x ∉ dom E) : x ∉ fv t := by
  induction h using typing.rec (motive_2 := fun _ _ => True) with
  | type _ _ => simp
  | var _ hb _ =>
    simp only [fv, Finset.mem_singleton]
    rintro rfl
    exact hx (binds_dom hb)
  | @prod k L i E U T _ _ _ ih1 ih2 =>
    obtain ⟨y, hy⟩ := exists_fresh (L ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have hxy : x ∉ dom (E & y ~ U) := by
      simp only [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hx, fun e => hy.2 e.symm⟩
    simp only [fv, Finset.mem_union, not_or]
    exact ⟨ih1 hx, fv_open_var (ih2 y hy.1 hxy)⟩
  | @abs i L E U t T _ _ ih1 ih2 =>
    obtain ⟨y, hy⟩ := exists_fresh (L ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have hxy : x ∉ dom (E & y ~ U) := by
      simp only [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hx, fun e => hy.2 e.symm⟩
    have h1 := ih1 hx
    simp only [fv, Finset.mem_union, not_or] at h1 ⊢
    exact ⟨h1.1, fv_open_var (ih2 y hy.1 hxy)⟩
  | app _ _ ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or]
    exact ⟨ih1 hx, ih2 hx⟩
  | sub _ _ _ _ ih2 _ => exact ih2 hx
  | nil => trivial
  | cons _ _ _ => trivial

theorem notin_fv_from_wf {E F : env trm} {x : Atom} {V : trm} (h : wf (E & x ~ V & F)) :
    x ∉ fv V := by
  obtain ⟨_, hx, ht⟩ := lc_wf_cons_inv (wf_left h)
  exact typing_fresh ht hx

theorem notin_fv_from_binds {x y : Atom} {U : trm} {E : env trm} (hw : wf E)
    (hb : binds y U E) (hx : x ∉ dom E) : x ∉ fv U := by
  induction E using env_ind with
  | h0 => exact absurd hb binds_empty_inv
  | h1 E z V ih =>
    obtain ⟨_, _, ht⟩ := lc_wf_cons_inv hw
    have hxE : x ∉ dom E := by
      simp only [dom_concat, Finset.mem_union, not_or] at hx
      exact hx.1
    rcases binds_push_inv hb with ⟨_, rfl⟩ | ⟨_, hb⟩
    · exact typing_fresh ht hxE
    · exact ih (wf_push_inv hw).1 hb hxE

theorem notin_fv_from_binds' {E F : env trm} {x : Atom} {V : trm} {y : Atom} {U : trm}
    (h : wf (E & x ~ V & F)) (hb : binds y U E) : x ∉ fv U := by
  have hw := wf_left h
  obtain ⟨_, hx, _⟩ := lc_wf_cons_inv hw
  exact notin_fv_from_binds (wf_push_inv hw).1 hb hx

end LN.CoC
