/-
Correctness of the CPS transformation: properties of opening, substitution and closing, the
size induction principle, the fixed-point equation of `cps`, and the regularity lemmas.
The counterpart in Charguéraud's Rocq development is `ln/CPS_Infrastructure.v` (January 2009).

Definitions and tactics:

| # | Rocq                                            | Lean                               |
| - | ----------------------------------------------- | ---------------------------------- |
| 1 | `[[x ~> y]] t` (renaming notation)              | `subst x (fvar y) t`               |
| 2 | `trm_size`                                      | `trm_size`, in `CPS_Definitions.lean` (needed for the termination of `cps`) |
| 3 | `gather_vars`, `pick_fresh`, `apply_fresh`, `exists_fresh`, `calc_open`, `name_var_gen`, `Hint`s | not needed: Lean proofs name the cofinite set explicitly and unfold `open_rec` with `simp` (no custom tactics, a design decision of this port) |

Lemmas (32 `Lemma` lines; row 15 is inside a Rocq comment):

| #  | Rocq                   | Lean                   | Note |
| -- | ---------------------- | ---------------------- | ---- |
| 1  | `term_abs_to_body`     | `term_abs_to_body`     | |
| 2  | `body_to_term_abs`     | `body_to_term_abs`     | |
| 3  | `subst_fresh`          | `subst_fresh`          | |
| 4  | `open_rec_term_ind`    | `open_rec_term_ind`    | |
| 5  | `open_rec_term`        | `open_rec_term`        | |
| 6  | `open_fresh`           | `open_fresh`           | proved at every level by `open_rec_fresh` |
| 7  | `open_var_inj`         | `open_var_inj`         | proved by closing (`close_open_var_rec`), not by the Rocq proof's 25-case induction |
| 8  | `subst_open`           | `subst_open`           | proved at every level by `subst_open_rec` |
| 9  | `subst_open_var`       | `subst_open_var`       | |
| 10 | `subst_intro`          | `subst_intro`          | hypothesis `term u` dropped: not needed (proved at every level by `subst_intro_rec`) |
| 11 | `subst_term`           | `subst_term`           | |
| 12 | `open_term`            | `open_term`            | |
| 13 | `body_subst`           | `body_subst`           | |
| 14 | `close_var_fresh`      | `close_var_fresh`      | |
| 15 | `close_var_fresh_ind`  | `close_var_fresh_ind`  | in a Rocq comment ("todo: prove and use"); proved here, at every level, and used for rows 16–17 as the comment proposes |
| 16 | `close_var_notin`      | `close_var_notin`      | |
| 17 | `close_var_notin_keep` | `close_var_notin_keep` | |
| 18 | `close_var_open_ind`   | `close_var_open_ind`   | |
| 19 | `close_var_open`       | `close_var_open`       | |
| 20 | `close_var_body`       | `close_var_body`       | |
| 21 | `close_var_spec`       | `close_var_spec`       | |
| 22 | `close_var_subst`      | `close_var_subst`      | |
| 23 | `close_var_rename`     | `close_var_rename`     | |
| 24 | `trm_size_rename`      | `trm_size_rename`      | |
| 25 | `trm_size_open`        | `trm_size_open`        | |
| 26 | `term_size`            | `term_size`            | |
| 27 | `cps_fix`              | `cps_fix`              | the unfolding equation of the well-founded definition |
| 28 | `cps_term`             | `cps_term`             | |
| 29 | `cps_term_abs`         | `cps_term_abs`         | |
| 30 | `cpsval_term`          | `cpsval_term`          | |
| 31 | `value_regular`        | `value_regular`        | |
| 32 | `eval_regular`         | `eval_regular`         | |

Lean helpers with no Rocq counterpart: `open_rec_fresh`, `subst_open_rec`, `subst_intro_rec`,
`close_open_var_rec` (the level-`k` forms of rows 6, 8, 10, and the left inverse used for
row 7), `open_var_term` (any name opens a body to a term), and `lc_abs_app_bvar0`, which
replaces the `calc_open`/`Hint Extern (term (trm_abs _))` automation that the Rocq proof of
`cps_term` relies on.
-/
import LocallyNameless.Models.CPS.CPS_Definitions

namespace LN.CPS

open trm

/-! ## Properties of local closure -/

theorem term_abs_to_body {t1 : trm} (h : lc (abs t1)) : body t1 := by
  cases h with
  | abs L h => exact ⟨L, h⟩

theorem body_to_term_abs {t1 : trm} (h : body t1) : lc (abs t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.abs L h

/-! ## Properties of open and subst -/

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) : subst x u t = t := by
  induction t with
  | bvar i => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | abs t ih => simp [ih (by simpa using h)]

/-- Opening at `i` is the identity on a term that opening at `j ≠ i` made invariant. -/
theorem open_rec_term_ind (t : trm) {j : ℕ} {v : trm} {i : ℕ} {u : trm} (hij : i ≠ j)
    (h : open_rec i u (open_rec j v t) = open_rec j v t) : open_rec i u t = t := by
  induction t generalizing i j with
  | bvar n =>
    by_cases hn : n = j
    · subst hn; simp [hij.symm]
    · simpa [hn] using h
  | fvar y => rfl
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [open_rec, app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | abs t ih =>
    simp only [open_rec, abs.injEq] at h ⊢
    exact ih (by omega) h

/-- Opening a locally closed term is the identity. -/
theorem open_rec_term {t : trm} (u : trm) (h : lc t) : ∀ k, open_rec k u t = t := by
  induction h with
  | var x => intro k; rfl
  | cst n => intro k; rfl
  | app _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [ih1 k, ih2 k]
  | @abs t L _ ih =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [open_rec, abs.injEq]
    exact open_rec_term_ind t (j := 0) (v := fvar x) (by omega) (ih x hx (k + 1))

theorem open_rec_fresh {x y : Atom} {t : trm} (k : ℕ) (h : x ∉ fv t) (hxy : x ≠ y) :
    x ∉ fv (open_rec k (fvar y) t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi, hxy]
  | fvar z => simpa using h
  | cst n => simp
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp only [open_rec, fv, Finset.mem_union, not_or]
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | abs t ih => exact ih (k + 1) (by simpa using h)

/-- Opening with a name `y ≠ x` keeps `x` fresh. -/
theorem open_fresh {x y : Atom} {t : trm} (h : x ∉ fv t) (hxy : x ≠ y) :
    x ∉ fv (t ^ fvar y) :=
  open_rec_fresh 0 h hxy

/-- Closing undoes opening with a fresh name, at every level. -/
theorem close_open_var_rec (k : ℕ) {x : Atom} {t : trm} (h : x ∉ fv t) :
    close_var_rec k x (open_rec k (fvar x) t) = t := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | abs t ih => simp [ih (k + 1) (by simpa using h)]

/-- Opening with a fresh name is injective. -/
theorem open_var_inj {x : Atom} {t1 t2 : trm} (h1 : x ∉ fv t1) (h2 : x ∉ fv t2)
    (h : t1 ^ fvar x = t2 ^ fvar x) : t1 = t2 := by
  have e := congrArg (close_var_rec 0 x) h
  simp only [hpow_eq_open_trm, open_trm] at e
  rwa [close_open_var_rec 0 h1, close_open_var_rec 0 h2] at e

theorem subst_open_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (open_rec k v t) = open_rec k (subst x u v) (subst x u t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, open_rec_term _ hu]
  | cst n => rfl
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | abs t ih => simp [ih (k + 1)]

/-- Substitution distributes over opening. -/
theorem subst_open {x : Atom} {u : trm} (hu : lc u) (t1 t2 : trm) :
    subst x u (t1 ^ t2) = subst x u t1 ^ subst x u t2 :=
  subst_open_rec 0 hu t2 t1

/-- Substitution commutes with opening by a distinct name. -/
theorem subst_open_var {x y : Atom} {u : trm} (t : trm) (hyx : y ≠ x) (hu : lc u) :
    subst x u t ^ fvar y = subst x u (t ^ fvar y) := by
  rw [subst_open hu]; simp [hyx]

theorem subst_intro_rec (k : ℕ) {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    open_rec k u t = subst x u (open_rec k (fvar x) t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | abs t ih => simp [ih (k + 1) (by simpa using h)]

/-- Opening decomposes as opening with a fresh name followed by substitution. -/
theorem subst_intro {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    t ^ u = subst x u (t ^ fvar x) :=
  subst_intro_rec 0 u h

/-- Substitution preserves local closure. -/
theorem subst_term {t : trm} {z : Atom} {u : trm} (hu : lc u) (ht : lc t) :
    lc (subst z u t) := by
  induction ht with
  | var y => by_cases hy : y = z <;> simp [hy, hu, lc.var]
  | cst n => exact lc.cst n
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | @abs t L _ ih =>
    refine lc.abs (L ∪ {z}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t hy.2 hu]
    exact ih y hy.1

/-- Opening a body with a term gives a term. -/
theorem open_term {t u : trm} (ht : body t) (hu : lc u) : lc (t ^ u) := by
  obtain ⟨L, h⟩ := ht
  obtain ⟨y, hy⟩ := exists_fresh (L ∪ fv t)
  simp only [Finset.mem_union, not_or] at hy
  rw [subst_intro u hy.2]
  exact subst_term hu (h y hy.1)

/-- Every name, not only a fresh one, opens a body to a term. -/
theorem open_var_term {t : trm} (ht : body t) (x : Atom) : lc (t ^ fvar x) :=
  open_term ht (lc.var x)

/-- Substitution preserves bodies. -/
theorem body_subst {t u : trm} {x : Atom} (ht : body t) (hu : lc u) : body (subst x u t) := by
  obtain ⟨L, h⟩ := ht
  refine ⟨L ∪ {x}, fun y hy => ?_⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
  rw [subst_open_var t hy.2 hu]
  exact subst_term hu (h y hy.1)

/-! ## Properties of close_var -/

/-- Closing on a fresh name is the identity. -/
theorem close_var_fresh {x : Atom} {t : trm} (i : ℕ) (h : x ∉ fv t) :
    close_var_rec i x t = t := by
  induction t generalizing i with
  | bvar n => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 i h.1, ih2 i h.2]
  | abs t ih => simp [ih (i + 1) (by simpa using h)]

/-- `close_var_fresh_ind`, commented out in the Rocq file, at every level:
`fv (close_var x t) = fv t \ {x}`. -/
theorem close_var_fresh_ind (k : ℕ) (x : Atom) (t : trm) :
    fv (close_var_rec k x t) = fv t \ {x} := by
  induction t generalizing k with
  | bvar n => simp
  | fvar y =>
    by_cases h : y = x
    · subst h; simp
    · simp only [close_var_rec, h, ↓reduceIte, fv]
      ext z; simp only [Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · exact fun h' => h'.1
  | cst n => simp
  | app t1 t2 ih1 ih2 => simp [ih1, ih2, Finset.union_sdiff_distrib]
  | abs t ih => simp [ih]

/-- Closing on `x` leaves no occurrence of `x`. -/
theorem close_var_notin (x : Atom) (t : trm) : x ∉ fv (close_var x t) := by
  simp [close_var, close_var_fresh_ind]

theorem close_var_notin_keep {x : Atom} (y : Atom) {t : trm} (h : x ∉ fv t) :
    x ∉ fv (close_var y t) := by
  simp [close_var, close_var_fresh_ind, h]

/-- The technical lemma of the Rocq file: opening at `i` commutes with closing and reopening at `j`. -/
theorem close_var_open_ind {x y z : Atom} (t1 : trm) {i j : ℕ} (hij : i ≠ j) (hyx : y ≠ x)
    (hy : y ∉ fv t1) :
    open_rec i (fvar y) (open_rec j (fvar z) (close_var_rec j x t1))
      = open_rec j (fvar z) (close_var_rec j x (open_rec i (fvar y) t1)) := by
  induction t1 generalizing i j with
  | bvar n =>
    by_cases hj : n = j
    · subst hj; simp [hij.symm]
    · by_cases hi : n = i
      · subst hi; simp [hj, hyx]
      · simp [hi, hj]
  | fvar w => by_cases hw : w = x <;> simp [hw]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [ih1 hij hy.1, ih2 hij hy.2]
  | abs t ih => simp [ih (by omega : i + 1 ≠ j + 1) (by simpa using hy)]

/-- `close_var` is the inverse of opening with a variable, on terms. -/
theorem close_var_open (x : Atom) {t : trm} (h : lc t) : t = close_var x t ^ fvar x := by
  simp only [hpow_eq_open_trm, open_trm, close_var]
  suffices ∀ j, t = open_rec j (fvar x) (close_var_rec j x t) from this 0
  induction h with
  | var y => intro j; by_cases hy : y = x <;> simp [hy]
  | cst n => intro j; rfl
  | app _ _ ih1 ih2 => intro j; simp only [open_rec, close_var_rec]; rw [← ih1 j, ← ih2 j]
  | @abs t1 L _ ih =>
    intro j
    simp only [close_var_rec, open_rec, abs.injEq]
    obtain ⟨y, hy⟩ :=
      exists_fresh (L ∪ fv t1 ∪ fv (open_rec (j + 1) (fvar x) (close_var_rec (j + 1) x t1)) ∪ {x})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨⟨hyL, hyt⟩, hyr⟩, hyx⟩ := hy
    refine open_var_inj hyt hyr ?_
    simp only [hpow_eq_open_trm, open_trm]
    rw [close_var_open_ind t1 (by omega : 0 ≠ j + 1) hyx hyt]
    exact ih y hyL (j + 1)

/-- Closing a term gives a body. -/
theorem close_var_body (x : Atom) {t : trm} (h : lc t) : body (close_var x t) := by
  refine ⟨{x}, fun y hy => ?_⟩
  simp only [Finset.mem_singleton] at hy
  simp only [hpow_eq_open_trm, open_trm, close_var]
  suffices ∀ j, lc (open_rec j (fvar y) (close_var_rec j x t)) from this 0
  induction h with
  | var z => intro j; by_cases hz : z = x <;> simp [hz, lc.var]
  | cst n => intro j; exact lc.cst n
  | app _ _ ih1 ih2 => intro j; exact lc.app (ih1 j) (ih2 j)
  | @abs t1 L _ ih =>
    intro j
    refine lc.abs (L ∪ fv t1 ∪ {x}) fun z hz => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
    obtain ⟨⟨hzL, hzt⟩, hzx⟩ := hz
    simp only [hpow_eq_open_trm, open_trm]
    rw [close_var_open_ind t1 (by omega : 0 ≠ j + 1) hzx hzt]
    exact ih z hzL (j + 1)

/-- Abstract specification of `close_var`. -/
theorem close_var_spec {t : trm} (x : Atom) (h : lc t) :
    ∃ u, t = u ^ fvar x ∧ body u ∧ x ∉ fv u :=
  ⟨close_var x t, close_var_open x h, close_var_body x h, close_var_notin x t⟩

/-- `close_var` commutes with substitution for fresh names. -/
theorem close_var_subst {x z : Atom} (t : trm) {u : trm} (hx : x ∉ fv u) (hxz : x ≠ z) :
    close_var x (subst z u t) = subst z u (close_var x t) := by
  simp only [close_var]
  generalize 0 = i
  induction t generalizing i with
  | bvar n => rfl
  | fvar w =>
    by_cases hw : w = z
    · subst hw; simp [hxz.symm, close_var_fresh i hx]
    · by_cases hwx : w = x
      · subst hwx; simp [hw]
      · simp [hw, hwx]
  | cst n => rfl
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs t ih => simp [ih]

/-- `close_var` and renaming. -/
theorem close_var_rename {y : Atom} (x : Atom) {t : trm} (hy : y ∉ fv t) :
    close_var y (subst x (fvar y) t) = close_var x t := by
  simp only [close_var]
  generalize 0 = i
  induction t generalizing i with
  | bvar n => rfl
  | fvar w =>
    by_cases hw : w = x
    · simp [hw]
    · have : w ≠ y := fun e => hy (by simp [e])
      simp [hw, this]
  | cst n => rfl
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [ih1 hy.1, ih2 hy.2]
  | abs t ih => simp [ih (by simpa using hy)]

/-! ## Size of a term -/

theorem trm_size_rename (x y : Atom) (t : trm) :
    trm_size (subst x (fvar y) t) = trm_size t := by
  induction t with
  | bvar n => rfl
  | fvar w => by_cases hw : w = x <;> simp [hw]
  | cst n => rfl
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs t ih => simp [ih]

theorem trm_size_open (x : Atom) (t : trm) : trm_size (t ^ fvar x) = trm_size t :=
  trm_size_open_rec 0 x t

/-- Induction on locally closed terms by size: the hypothesis for `abs t1` holds for every
opening of every term of the size of `t1` by a fresh name. -/
theorem term_size (P : trm → Prop)
    (hvar : ∀ x, P (fvar x))
    (hcst : ∀ n, P (cst n))
    (happ : ∀ t1 t2, lc t1 → P t1 → lc t2 → P t2 → P (app t1 t2))
    (habs : ∀ t1, body t1 →
      (∀ t2 x, x ∉ fv t2 → trm_size t2 = trm_size t1 → lc (t2 ^ fvar x) → P (t2 ^ fvar x)) →
      P (abs t1)) :
    ∀ t, lc t → P t := by
  suffices ∀ n t, trm_size t < n → lc t → P t from fun t => this _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t hn ht
    cases ht with
    | var x => exact hvar x
    | cst k => exact hcst k
    | app h1 h2 =>
      simp only [trm_size] at hn
      exact happ _ _ h1 (ih _ (by omega) h1) h2 (ih _ (by omega) h2)
    | @abs t1 L h =>
      refine habs t1 ⟨L, h⟩ fun t2 x _ hs hl => ih _ ?_ hl
      simp only [trm_size] at hn
      rw [trm_size_open, hs]; omega

/-! ## Fixed-point equation for the CPS transformation -/

theorem cps_fix (t : trm) : cps t = Cps cps t := by
  rw [cps.eq_def]; cases t <;> rfl

/-! ## Regularity lemmas -/

/-- Lean helper (Rocq: `calc_open` and `Hint Extern (term (trm_abs _))`):
`λ. (0 T)` is a term when `T` is. -/
theorem lc_abs_app_bvar0 {T : trm} (h : lc T) : lc (abs (app (bvar 0) T)) :=
  lc.abs ∅ fun y _ => by
    simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte, open_rec_term _ h]
    exact lc.app (lc.var y) h

theorem cps_term {t : trm} (h : lc t) : lc (cps t) := by
  refine term_size (fun t => lc (cps t)) ?_ ?_ ?_ ?_ t h
  · intro x; rw [cps_fix]; exact lc_abs_app_bvar0 (lc.var x)
  · intro n; rw [cps_fix]; exact lc_abs_app_bvar0 (lc.cst n)
  · intro t1 t2 _ ih1 _ ih2
    rw [cps_fix]
    refine lc.abs ∅ fun y _ => ?_
    simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte, open_rec_term _ ih1,
      open_rec_term _ ih2, Nat.reduceEqDiff]
    refine lc.app ih1 (lc.abs ∅ fun z _ => ?_)
    simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte, open_rec_term _ ih2,
      Nat.reduceEqDiff]
    refine lc.app ih2 (lc.abs ∅ fun w _ => ?_)
    simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte]
    exact lc.app (lc.app (lc.var z) (lc.var w)) (lc.var y)
  · intro t1 hb ih
    rw [cps_fix]
    have hx := fresh_not_mem (fv t1)
    have hc : lc (cps (t1 ^ fvar (fresh (fv t1)))) :=
      ih t1 _ hx rfl (open_var_term hb _)
    exact lc_abs_app_bvar0 (body_to_term_abs (close_var_body _ hc))

theorem cps_term_abs {t1 : trm} (h : lc (abs t1)) : lc (abs (cps_abs_body t1)) :=
  body_to_term_abs (close_var_body _ (cps_term (open_var_term (term_abs_to_body h) _)))

theorem value_regular {t : trm} (h : value t) : lc t := by
  cases h with
  | cst n => exact lc.cst n
  | abs h => exact h

theorem cpsval_term {v : trm} (h : value v) : lc (cpsval v) := by
  cases h with
  | cst n => exact lc.cst n
  | abs h => exact cps_term_abs h

theorem eval_regular {t v : trm} (h : eval t v) : lc t ∧ lc v := by
  induction h with
  | val hv => exact ⟨value_regular hv, value_regular hv⟩
  | red _ _ _ ih1 ih2 ih3 => exact ⟨lc.app ih1.1 ih2.1, ih3.2⟩

end LN.CPS
