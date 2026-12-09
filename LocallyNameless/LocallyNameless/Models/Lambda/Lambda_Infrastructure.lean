/-
Charguéraud 2012, §3.2–§3.8, §4.5, §5.1, §5.2: free variables and substitution, properties of
the operations on locally nameless terms, parallel reduction, and the regularity lemmas of the
reductions. Arthur's counterpart is `ln/Lambda_Infrastructure.v`.

Definitions:

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | free variables (§3.5)           | fv(t)                   | `fv t : Finset Atom`          |
| 2  | freshness (§3.5)                | x # t                   | `x ∉ fv t`                    |
| 3  | closed term (§3.5)              | closed t                | `closed t`                    |
| 4  | substitution (§3.5)             | [x → u] t               | `subst x u t`                 |
| 5  | parallel reduction (§5.1)       | t ⇉ t'                  | `para`                        |

Multi-substitution (end of §3.5) is described but not defined in the paper; it is not here.

Lemmas:

| #  | Paper lemma (section)         | Paper statement                                   | Lean                    |
| -- | ------------------------------- | ------------------------------------------------- | ----------------------- |
| 1  | close open var (§3.2)           | \x (t^x) = t when x # t                           | `close_open_var`        |
| 2  | open close var (§3.2)           | (\x t)^x = t when lc t                            | `open_close_var`        |
| 3  | lc from lc at (§3.3)            | lc t ⇔ lc at 0 t                                  | `lc_iff_lc_at`          |
| 4  | lc abs iff body (§3.4)          | lc (abs t) ⇔ body t                               | `lc_abs_iff_body`       |
| 5  | open var lc (§3.4)              | body t ⇒ lc (t^x)                                 | `open_var_lc`           |
| 6  | close var lc (§3.4)             | lc t ⇒ body (\x t)                                | `close_var_lc`          |
| 7  | open var fv (§3.5)              | fv(t^x) ⊆ fv(t) ∪ {x}                             | `open_var_fv`           |
| 8  | close var fv (§3.5)             | fv(\x t) = fv(t) \ {x}                            | `close_var_fv`          |
| 9  | subst lc (§3.5)                 | lc t ∧ lc u ⇒ lc ([x → u] t)                      | `subst_lc`              |
| 10 | subst body (§3.5)               | body t ∧ lc u ⇒ body ([x → u] t)                  | `subst_body`            |
| 11 | subst open var (§3.5)           | [x → u](t^y) = ([x → u] t)^y when x ≠ y ∧ lc u    | `subst_open_var`        |
| 12 | subst close var (§3.5)          | [x → u](\y t) = \y([x → u] t) when x ≠ y ∧ y # u  | `subst_close_var`       |
| 13 | subst fresh (§3.5)              | x # t ⇒ [x → u] t = t                             | `subst_fresh`           |
| 14 | open lc (§3.6)                  | body t ∧ lc u ⇒ lc (t^u)                          | `open_lc`               |
| 15 | subst intro (§3.7)              | t^u = [x → u](t^x) when x # t                     | `subst_intro`           |
| 16 | subst open (§3.7)               | [x → u](t^v) = ([x → u] t)^([x → u] v) when lc u  | `subst_open`            |
| 17 | close var rename (§3.7)         | \x t = \y([x → y] t) when y # t                   | `close_var_rename`      |
| 18 | subst as close open (§3.7)      | [x → u] t = (\x t)^u                              | `subst_as_close_open`, needs `lc t` |
| 19 | open rec lc (§3.8)              | lc u ⇒ ∀ k, {k → v} u = u                         | `open_rec_lc`           |

Regularity lemmas of the reductions:

| #  | Paper (section)                  | Paper notation | Lean           | Regularity lemma      |
| -- | -------------------------------- | -------------- | -------------- | --------------------- |
| 1  | full β-reduction (§4.5)          | t −→ t'        | `beta`         | `beta_regular`        |
| 2  | values (§5.1)                    | value t        | `value`        | `value_regular`       |
| 3  | call-by-value reduction (§5.1)   | t −→cbv t'     | `cbv`          | `cbv_regular`         |
| 4  | parallel reduction (§5.1)        | t ⇉ t'         | `para`         | `para_regular`        |
| 5  | reflexive-transitive β (§5.2)    | t −→∗ t'       | `beta_star`    | `beta_star_regular`   |

The paper states only `beta regular` (§4.5); rows 2–5 are the analogous statements, and §5.1
says parallel reduction needs no local-closure premise. `bigstep_regular` is in
`Models/BigStep/BigStep_Definitions.lean`.

Differences from the paper:

1. Row 18 is false as the paper states it, with no hypothesis. `subst_as_close_open_false`
   proves the counterexample t = bvar 0: [x → u](bvar 0) = bvar 0, but (\x (bvar 0))^u = u.
   `subst_as_close_open` adds the hypothesis `lc t`.
2. Row 15 is proved without `lc u`, as the paper's footnote 1 says it can be.
3. §3.8 proves rows 2, 6, and 19 by induction on `lc` with two technical lemmas, and
   mentions induction on `lc at k` as an alternative. This file takes the alternative: it
   proves row 3 first and then proves rows 2, 6, and 19 by structural induction at level k.
-/
import LocallyNameless.Models.Lambda.Lambda_Definitions

namespace LN

open trm

/-! ## Free variables and substitution (§3.5) -/

/-- `fv(t)`. -/
def fv : trm → Finset Atom
  | bvar _    => ∅
  | fvar x    => {x}
  | .abs t    => fv t
  | app t1 t2 => fv t1 ∪ fv t2

/-- `closed t ≡ fv(t) = ∅`. -/
def closed (t : trm) : Prop := fv t = ∅

/-- `[z → u] t`. -/
def subst (z : Atom) (u : trm) : trm → trm
  | bvar i    => bvar i
  | fvar y    => if y = z then u else fvar y
  | .abs t    => abs (subst z u t)
  | app t1 t2 => app (subst z u t1) (subst z u t2)

/-! ## Simp lemmas for the definitions -/

section simp_lemmas
variable {k : ℕ} {u t t1 t2 : trm} {x y z : Atom} {i : ℕ}

@[simp] theorem open_rec_bvar : open_rec k u (bvar i) = if i = k then u else bvar i := rfl
@[simp] theorem open_rec_fvar : open_rec k u (fvar y) = fvar y := rfl
@[simp] theorem open_rec_abs : open_rec k u (abs t) = abs (open_rec (k + 1) u t) := rfl
@[simp] theorem open_rec_app :
    open_rec k u (app t1 t2) = app (open_rec k u t1) (open_rec k u t2) := rfl

@[simp] theorem close_rec_bvar : close_rec k x (bvar i) = bvar i := rfl
@[simp] theorem close_rec_fvar : close_rec k x (fvar y) = if x = y then bvar k else fvar y := rfl
@[simp] theorem close_rec_abs : close_rec k x (abs t) = abs (close_rec (k + 1) x t) := rfl
@[simp] theorem close_rec_app :
    close_rec k x (app t1 t2) = app (close_rec k x t1) (close_rec k x t2) := rfl

@[simp] theorem subst_bvar : subst z u (bvar i) = bvar i := rfl
@[simp] theorem subst_fvar : subst z u (fvar y) = if y = z then u else fvar y := rfl
@[simp] theorem subst_abs : subst z u (abs t) = abs (subst z u t) := rfl
@[simp] theorem subst_app : subst z u (app t1 t2) = app (subst z u t1) (subst z u t2) := rfl

@[simp] theorem fv_bvar : fv (bvar i) = ∅ := rfl
@[simp] theorem fv_fvar : fv (fvar x) = {x} := rfl
@[simp] theorem fv_abs : fv (abs t) = fv t := rfl
@[simp] theorem fv_app : fv (app t1 t2) = fv t1 ∪ fv t2 := rfl

@[simp] theorem lc_at_bvar : lc_at k (bvar i) ↔ i < k := Iff.rfl
@[simp] theorem lc_at_fvar : lc_at k (fvar x) ↔ True := Iff.rfl
@[simp] theorem lc_at_abs : lc_at k (abs t) ↔ lc_at (k + 1) t := Iff.rfl
@[simp] theorem lc_at_app : lc_at k (app t1 t2) ↔ lc_at k t1 ∧ lc_at k t2 := Iff.rfl

end simp_lemmas

/-! ## Structural lemmas (first category of §3.8) -/

/-- Close open var (§3.2), at every level. -/
theorem close_open_var_rec (k : ℕ) (x : Atom) (t : trm) (h : x ∉ fv t) :
    close_rec k x (open_rec k (fvar x) t) = t := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : x ≠ y := by simpa [eq_comm] using h
    simp [this]
  | abs t ih => simp [ih (k + 1) (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]

/-- Close open var (§3.2): `\x (t^x) = t` when `x # t`. -/
theorem close_open_var {x : Atom} {t : trm} (h : x ∉ fv t) : close_var x (t ^fvar x) = t :=
  close_open_var_rec 0 x t h

theorem fv_open_rec (k : ℕ) (u t : trm) : fv (open_rec k u t) ⊆ fv t ∪ fv u := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => simp
  | abs t ih => simpa using ih (k + 1)
  | app t1 t2 ih1 ih2 =>
    intro a ha
    simp only [open_rec_app, fv_app, Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · rcases Finset.mem_union.1 (ih1 k ha) with h | h <;> simp [h]
    · rcases Finset.mem_union.1 (ih2 k ha) with h | h <;> simp [h]

/-- Open var fv (§3.5): `fv(t^x) ⊆ fv(t) ∪ {x}`. -/
theorem open_var_fv (t : trm) (x : Atom) : fv (t ^fvar x) ⊆ fv t ∪ {x} :=
  fv_open_rec 0 (fvar x) t

theorem fv_close_rec (k : ℕ) (x : Atom) (t : trm) : fv (close_rec k x t) = fv t \ {x} := by
  induction t generalizing k with
  | bvar i => simp
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · simp only [close_rec_fvar, h, ↓reduceIte, fv_fvar]
      ext a
      simp only [Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨rfl, Ne.symm h⟩
      · exact fun h' => h'.1
  | abs t ih => simpa using ih (k + 1)
  | app t1 t2 ih1 ih2 => simp [ih1, ih2, Finset.union_sdiff_distrib]

/-- Close var fv (§3.5): `fv(\x t) = fv(t) \ {x}`. -/
theorem close_var_fv (x : Atom) (t : trm) : fv (close_var x t) = fv t \ {x} :=
  fv_close_rec 0 x t

/-- Subst fresh (§3.5): `x # t ⇒ [x → u] t = t`. -/
theorem subst_fresh {x : Atom} {u t : trm} (h : x ∉ fv t) : subst x u t = t := by
  induction t with
  | bvar i => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | abs t ih => simp [ih (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]

/-- Subst intro (§3.7), at every level, without `lc u` (footnote 1). -/
theorem subst_intro_rec (k : ℕ) {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    open_rec k u t = subst x u (open_rec k (fvar x) t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | abs t ih => simp [ih (k + 1) (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]

/-- Subst intro (§3.7): `t^u = [x → u](t^x)` when `x # t`. -/
theorem subst_intro {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    t ^u = subst x u (t ^fvar x) :=
  subst_intro_rec 0 u h

theorem close_rec_fresh (k : ℕ) {x : Atom} {t : trm} (h : x ∉ fv t) : close_rec k x t = t := by
  induction t generalizing k with
  | bvar i => rfl
  | fvar y =>
    have : x ≠ y := by simpa [eq_comm] using h
    simp [this]
  | abs t ih => simp [ih (k + 1) (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]

/-- Subst close var (§3.5), at every level. -/
theorem subst_close_rec (k : ℕ) {x y : Atom} {u : trm} (t : trm) (hxy : x ≠ y)
    (hy : y ∉ fv u) : subst x u (close_rec k y t) = close_rec k y (subst x u t) := by
  induction t generalizing k with
  | bvar i => rfl
  | fvar z =>
    by_cases hz : y = z
    · subst hz; simp [Ne.symm hxy]
    · by_cases hzx : z = x
      · subst hzx; simp [hz, close_rec_fresh k hy]
      · simp [hz, hzx]
  | abs t ih => simp [ih (k + 1)]
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]

/-- Subst close var (§3.5): `[x → u](\y t) = \y([x → u] t)` when `x ≠ y ∧ y # u`. -/
theorem subst_close_var {x y : Atom} {u : trm} (t : trm) (hxy : x ≠ y) (hy : y ∉ fv u) :
    subst x u (close_var y t) = close_var y (subst x u t) :=
  subst_close_rec 0 t hxy hy

/-- Close var rename (§3.7), at every level. -/
theorem close_rec_rename (k : ℕ) {x y : Atom} {t : trm} (hy : y ∉ fv t) :
    close_rec k x t = close_rec k y (subst x (fvar y) t) := by
  induction t generalizing k with
  | bvar i => rfl
  | fvar z =>
    have hyz : y ≠ z := by simpa [eq_comm] using hy
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz, Ne.symm hz, hyz]
  | abs t ih => simp [ih (k + 1) (by simpa using hy)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hy
    simp [ih1 k hy.1, ih2 k hy.2]

/-- Close var rename (§3.7): `\x t = \y([x → y] t)` when `y # t`. -/
theorem close_var_rename {x y : Atom} {t : trm} (hy : y ∉ fv t) :
    close_var x t = close_var y (subst x (fvar y) t) :=
  close_rec_rename 0 hy

/-! ## Closed at level k (§3.3) -/

theorem size_open_rec_fvar (k : ℕ) (x : Atom) (t : trm) :
    size (open_rec k (fvar x) t) = size t := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi, size]
  | fvar y => rfl
  | abs t ih => simp [size, ih]
  | app t1 t2 ih1 ih2 => simp [size, ih1, ih2]

/-- Opening at level `k` removes the need for level `k + 1`, for any argument `u`. -/
theorem lc_at_of_open_rec {k : ℕ} {u t : trm} (h : lc_at k (open_rec k u t)) :
    lc_at (k + 1) t := by
  induction t generalizing k with
  | bvar i =>
    by_cases hi : i = k
    · simp [hi]
    · simp [hi] at h; simp; omega
  | fvar y => simp
  | abs t ih => exact ih (k := k + 1) h
  | app t1 t2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

/-- Opening level `k` with a variable lowers the level from `k + 1` to `k`. -/
theorem lc_at_open_rec {k : ℕ} {x : Atom} {t : trm} (h : lc_at (k + 1) t) :
    lc_at k (open_rec k (fvar x) t) := by
  induction t generalizing k with
  | bvar i =>
    by_cases hi : i = k
    · simp [hi]
    · simp at h; simp [hi]; omega
  | fvar y => simp
  | abs t ih => exact ih (k := k + 1) h
  | app t1 t2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

theorem lc_at_zero_of_lc {t : trm} (h : lc t) : lc_at 0 t := by
  induction h with
  | var x => trivial
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh L
    exact lc_at_of_open_rec (ih x hx)

theorem lc_of_lc_at_zero : ∀ t : trm, lc_at 0 t → lc t
  | bvar i, h => absurd h (Nat.not_lt_zero i)
  | fvar x, _ => lc.var x
  | app t1 t2, h => lc.app (lc_of_lc_at_zero t1 h.1) (lc_of_lc_at_zero t2 h.2)
  | .abs t, h => lc.abs ∅ fun x _ => lc_of_lc_at_zero (t ^fvar x) (lc_at_open_rec h)
termination_by t => size t
decreasing_by
  all_goals first
    | (simp only [size]; omega)
    | (simp only [hpow_eq_open_trm, open_trm, size_open_rec_fvar, size]; omega)

/-- Lc from lc at (§3.3): `lc t ⇔ lc at 0 t`. -/
theorem lc_iff_lc_at (t : trm) : lc t ↔ lc_at 0 t :=
  ⟨lc_at_zero_of_lc, lc_of_lc_at_zero t⟩

/-- `body t ⇔ lc at 1 t`. -/
theorem body_iff_lc_at (t : trm) : body t ↔ lc_at 1 t := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨x, hx⟩ := exists_fresh L
    exact lc_at_of_open_rec (lc_at_zero_of_lc (h x hx))
  · intro h
    exact ⟨∅, fun x _ => lc_of_lc_at_zero _ (lc_at_open_rec h)⟩

/-- Lc abs iff body (§3.4): `lc (abs t) ⇔ body t`. -/
theorem lc_abs_iff_body (t : trm) : lc (abs t) ↔ body t := by
  rw [lc_iff_lc_at, body_iff_lc_at, lc_at_abs]

theorem lc_at_mono {j k : ℕ} {t : trm} (h : lc_at j t) (hjk : j ≤ k) : lc_at k t := by
  induction t generalizing j k with
  | bvar i => simp at h ⊢; omega
  | fvar y => simp
  | abs t ih => exact ih (j := j + 1) h (by omega)
  | app t1 t2 ih1 ih2 => exact ⟨ih1 h.1 hjk, ih2 h.2 hjk⟩

/-- Opening at a level `k ≥ j` does not change a term closed at level `j`. -/
theorem open_rec_lc_at {j k : ℕ} {v t : trm} (h : lc_at j t) (hjk : j ≤ k) :
    open_rec k v t = t := by
  induction t generalizing j k with
  | bvar i =>
    simp at h
    have : i ≠ k := by omega
    simp [this]
  | fvar y => rfl
  | abs t ih => simp [ih (j := j + 1) (k := k + 1) h (by omega)]
  | app t1 t2 ih1 ih2 => simp [ih1 h.1 hjk, ih2 h.2 hjk]

/-- Open rec lc (§3.8): `lc u ⇒ ∀ k, {k → v} u = u`. -/
theorem open_rec_lc {u : trm} (h : lc u) (k : ℕ) (v : trm) : open_rec k v u = u :=
  open_rec_lc_at (lc_at_zero_of_lc h) (Nat.zero_le k)

theorem open_close_rec {k : ℕ} {x : Atom} {t : trm} (h : lc_at k t) :
    open_rec k (fvar x) (close_rec k x t) = t := by
  induction t generalizing k with
  | bvar i =>
    simp at h
    have : i ≠ k := by omega
    simp [this]
  | fvar y => by_cases hy : x = y <;> simp [hy]
  | abs t ih => simp [ih (k := k + 1) h]
  | app t1 t2 ih1 ih2 => simp [ih1 h.1, ih2 h.2]

/-- Open close var (§3.2): `(\x t)^x = t` when `lc t`. -/
theorem open_close_var {x : Atom} {t : trm} (h : lc t) : close_var x t ^fvar x = t :=
  open_close_rec (lc_at_zero_of_lc h)

theorem lc_at_close_rec {k : ℕ} {x : Atom} {t : trm} (h : lc_at k t) :
    lc_at (k + 1) (close_rec k x t) := by
  induction t generalizing k with
  | bvar i => simp at h ⊢; omega
  | fvar y => by_cases hy : x = y <;> simp [hy]
  | abs t ih => exact ih (k := k + 1) h
  | app t1 t2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

/-- Close var lc (§3.4): `lc t ⇒ body (\x t)`. -/
theorem close_var_lc {t : trm} (x : Atom) (h : lc t) : body (close_var x t) :=
  (body_iff_lc_at _).2 (lc_at_close_rec (lc_at_zero_of_lc h))

/-- Open var lc (§3.4): `body t ⇒ lc (t^x)`. -/
theorem open_var_lc {t : trm} (h : body t) (x : Atom) : lc (t ^fvar x) :=
  lc_of_lc_at_zero _ (lc_at_open_rec ((body_iff_lc_at t).1 h))

/-! ## Substitution and opening (§3.5, §3.7) -/

/-- Subst open (§3.7), at every level. -/
theorem subst_open_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (open_rec k v t) = open_rec k (subst x u v) (subst x u t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, open_rec_lc hu]
  | abs t ih => simp [ih (k + 1)]
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]

/-- Subst open (§3.7): `[x → u](t^v) = ([x → u] t)^([x → u] v)` when `lc u`. -/
theorem subst_open {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (t ^v) = subst x u t ^subst x u v :=
  subst_open_rec 0 hu v t

/-- Subst open var (§3.5): `[x → u](t^y) = ([x → u] t)^y` when `x ≠ y ∧ lc u`. -/
theorem subst_open_var {x y : Atom} {u : trm} (t : trm) (hxy : x ≠ y) (hu : lc u) :
    subst x u (t ^fvar y) = subst x u t ^fvar y := by
  rw [subst_open hu]; simp [Ne.symm hxy]

/-- Subst lc (§3.5): `lc t ∧ lc u ⇒ lc ([x → u] t)`. -/
theorem subst_lc {x : Atom} {t u : trm} (ht : lc t) (hu : lc u) : lc (subst x u t) := by
  induction ht with
  | var y => by_cases hy : y = x <;> simp [hy, hu, lc.var]
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | @abs t L _ ih =>
    refine lc.abs (L ∪ {x}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t (Ne.symm hy.2) hu]
    exact ih y hy.1

/-- Subst body (§3.5): `body t ∧ lc u ⇒ body ([x → u] t)`. -/
theorem subst_body {x : Atom} {t u : trm} (ht : body t) (hu : lc u) : body (subst x u t) := by
  rw [← lc_abs_iff_body] at ht ⊢
  exact subst_lc (t := abs t) ht hu

/-- Open lc (§3.6): `body t ∧ lc u ⇒ lc (t^u)`. -/
theorem open_lc {t u : trm} (ht : body t) (hu : lc u) : lc (t ^u) := by
  obtain ⟨x, hx⟩ := exists_fresh (fv t)
  rw [subst_intro u hx]
  exact subst_lc (open_var_lc ht x) hu

/-- Subst as close open (§3.7), at every level, for a term closed at that level. -/
theorem subst_as_close_open_rec {k : ℕ} (x : Atom) (u : trm) {t : trm} (h : lc_at k t) :
    subst x u t = open_rec k u (close_rec k x t) := by
  induction t generalizing k with
  | bvar i =>
    simp at h
    have : i ≠ k := by omega
    simp [this]
  | fvar y =>
    by_cases hy : y = x
    · subst hy; simp
    · have : x ≠ y := fun h => hy h.symm
      simp [hy, this]
  | abs t ih => simp [ih (k := k + 1) h]
  | app t1 t2 ih1 ih2 => simp [ih1 h.1, ih2 h.2]

/-- Subst as close open (§3.7): `[x → u] t = (\x t)^u`, under the added hypothesis `lc t`. -/
theorem subst_as_close_open (x : Atom) (u : trm) {t : trm} (h : lc t) :
    subst x u t = close_var x t ^u :=
  subst_as_close_open_rec x u (lc_at_zero_of_lc h)

/-- Subst as close open (§3.7) without a hypothesis, as the paper states it, is false. -/
theorem subst_as_close_open_false :
    ¬ ∀ (x : Atom) (u t : trm), subst x u t = close_var x t ^u := by
  intro h
  have := h 0 (fvar 0) (bvar 0)
  simp [close_var, open_trm] at this

/-! ## Regularity of full β-reduction (§4.5) -/

/-- Beta regular (§4.5): `t −→ t' ⇒ lc t ∧ lc t'`. -/
theorem beta_regular {t t' : trm} (h : beta t t') : lc t ∧ lc t' := by
  induction h with
  | reduce hb hu => exact ⟨lc.app ((lc_abs_iff_body _).2 hb) hu, open_lc hb hu⟩
  | app_1 _ h2 ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 h1 _ ih => exact ⟨lc.app h1 ih.1, lc.app h1 ih.2⟩
  | abs L _ ih => exact ⟨lc.abs L fun x hx => (ih x hx).1, lc.abs L fun x hx => (ih x hx).2⟩

/-! ## Regularity of call-by-value reduction (§5.1) -/

theorem value_regular {t : trm} (h : value t) : lc t := by
  cases h with
  | abs hb => exact (lc_abs_iff_body _).2 hb

theorem cbv_regular {t t' : trm} (h : cbv t t') : lc t ∧ lc t' := by
  induction h with
  | reduce hb hu =>
    exact ⟨lc.app ((lc_abs_iff_body _).2 hb) (value_regular hu), open_lc hb (value_regular hu)⟩
  | app_1 _ h2 ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 h1 _ ih => exact ⟨lc.app (value_regular h1) ih.1, lc.app (value_regular h1) ih.2⟩

/-! ## Parallel reduction (§5.1) -/

inductive para : trm → trm → Prop
  | var (x : Atom) : para (fvar x) (fvar x)
  | reduce {t1 t1' t2 t2' : trm} (L : Finset Atom) :
      (∀ x ∉ L, para (t1 ^ fvar x) (t1' ^ fvar x)) → para t2 t2' →
      para (app (abs t1) t2) (t1' ^ t2')
  | abs {t t' : trm} (L : Finset Atom) :
      (∀ x ∉ L, para (t ^ fvar x) (t' ^ fvar x)) → para (abs t) (abs t')
  | app {t1 t1' t2 t2' : trm} : para t1 t1' → para t2 t2' → para (app t1 t2) (app t1' t2')

theorem para_regular {t t' : trm} (h : para t t') : lc t ∧ lc t' := by
  induction h with
  | var x => exact ⟨lc.var x, lc.var x⟩
  | reduce L _ _ ih1 ih2 =>
    exact ⟨lc.app (lc.abs L fun x hx => (ih1 x hx).1) ih2.1,
      open_lc ⟨L, fun x hx => (ih1 x hx).2⟩ ih2.2⟩
  | abs L _ ih => exact ⟨lc.abs L fun x hx => (ih x hx).1, lc.abs L fun x hx => (ih x hx).2⟩
  | app _ _ ih1 ih2 => exact ⟨lc.app ih1.1 ih2.1, lc.app ih1.2 ih2.2⟩

/-! ## Regularity of multiple-step reductions (§5.2) -/

theorem beta_star_regular {t t' : trm} (h : beta_star t t') : lc t ∧ lc t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | head h1 _ ih => exact ⟨(beta_regular h1).1, ih.2⟩

end LN
