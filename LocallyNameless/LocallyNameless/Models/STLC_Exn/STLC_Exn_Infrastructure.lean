/-
Safety for the simply-typed λ-calculus with exceptions: free variables, substitution, the
properties of opening and substitution, and the regularity lemmas. The counterpart in
Charguéraud's Rocq development is `ln/STLC_Exn_Infrastructure.v` (July 2007).

Definitions:

| # | Rocq                     | Lean                  |
| - | ------------------------ | --------------------- |
| 1 | `fv`                     | `fv : trm → Finset Atom` |
| 2 | `subst z u t`, `[z ~> u] t` | `subst z u t`      |
| 3 | `body`                   | `body`                |
| 4 | `gather_vars`, `pick_fresh`, `apply_fresh` | the `LibLN.lean` tactics, with `instance : HasFv trm` |
| 5 | `Hint`                   | not needed: Lean proofs name the lemmas explicitly |

Lemmas (14):

| #  | Rocq                   | Lean                   | Note |
| -- | ---------------------- | ---------------------- | ---- |
| 1  | `open_rec_term_core`   | `open_rec_term_core`   | |
| 2  | `open_rec_term`        | `open_rec_term`        | |
| 3  | `subst_fresh`          | `subst_fresh`          | |
| 4  | `subst_open`           | `subst_open`           | |
| 5  | `subst_open_var`       | `subst_open_var`       | |
| 6  | `subst_intro`          | `subst_intro`          | hypothesis `term u` dropped: not needed (proved at every level by `subst_intro_rec`) |
| 7  | `subst_term`           | `subst_term`           | |
| 8  | `term_abs_to_body`     | `term_abs_to_body`     | |
| 9  | `body_to_term_abs`     | `body_to_term_abs`     | |
| 10 | `open_term`            | `open_term`            | |
| 11 | `typing_regular`       | `typing_regular`       | |
| 12 | `value_regular`        | `value_regular`        | |
| 13 | `fails_regular`        | `fails_regular`        | |
| 14 | `red_regular`          | `red_regular`          | |

The Rocq proofs of rows 1–2 (by the technical lemma `open_rec_term_core`, §3.8 of the paper)
are followed, not the `lc_at` route of `Models/Lambda/Lambda_Infrastructure.lean`: this file
needs only `open_rec_term`, and the core lemma proves it with one structural induction.
-/
import LocallyNameless.Models.STLC_Exn.STLC_Exn_Definitions
import LocallyNameless.LibLN

namespace LN.STLC_Exn

open trm

/-! ## Additional definitions used in the proofs -/

/-- Free variables of a term. -/
@[simp] def fv : trm → Finset Atom
  | bvar _      => ∅
  | fvar x      => {x}
  | .abs t      => fv t
  | app t1 t2   => fv t1 ∪ fv t2
  | .raise t    => fv t
  | .catch t1 t2 => fv t1 ∪ fv t2

/-- Makes STLC_Exn terms visible to `pick_fresh` and `apply_fresh` (TLC `gather_vars`). -/
instance : HasFv trm := ⟨fv⟩

/-- `[z ~> u] t`. -/
@[simp] def subst (z : Atom) (u : trm) : trm → trm
  | bvar i      => bvar i
  | fvar y      => if y = z then u else fvar y
  | .abs t      => abs (subst z u t)
  | app t1 t2   => app (subst z u t1) (subst z u t2)
  | .raise t    => raise (subst z u t)
  | .catch t1 t2 => .catch (subst z u t1) (subst z u t2)

/-- The body of an abstraction. -/
def body (t : trm) : Prop := ∃ L : Finset Atom, ∀ x ∉ L, lc (t ^ fvar x)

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
  | abs t ih =>
    simp only [open_rec, abs.injEq] at h ⊢
    exact ih (by omega) h
  | app t1 t2 ih1 ih2 =>
    simp only [open_rec, app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | raise t ih =>
    simp only [open_rec, raise.injEq] at h ⊢
    exact ih hij h
  | «catch» t1 t2 ih1 ih2 =>
    simp only [open_rec, catch.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩

/-- Opening is the identity on a locally closed term. -/
theorem open_rec_term {t : trm} (u : trm) (h : lc t) : ∀ k, t = open_rec k u t := by
  induction h with
  | var x => intro k; rfl
  | @abs t L _ ih =>
    intro k
    pick_fresh x
    simp only [open_rec, abs.injEq]
    exact open_rec_term_core t (j := 0) (v := fvar x) (by omega) (ih x (by notin_solve) (k + 1))
  | app _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1 k, ← ih2 k]
  | raise _ ih => intro k; simp only [open_rec]; rw [← ih k]
  | «catch» _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1 k, ← ih2 k]

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh {x : Atom} {u : trm} {t : trm} (h : x ∉ fv t) : subst x u t = t := by
  induction t with
  | bvar i => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | abs t ih => simp [ih (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | raise t ih => simp [ih (by simpa using h)]
  | «catch» t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]

/-- Substitution distributes over opening, at every level. -/
theorem subst_open_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (open_rec k v t) = open_rec k (subst x u v) (subst x u t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_rec_term _ hu]
  | abs t ih => simp [ih (k + 1)]
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | raise t ih => simp [ih k]
  | «catch» t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]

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
  | abs t ih => simp [ih (k + 1) (by simpa using h)]
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | raise t ih => simp [ih k (by simpa using h)]
  | «catch» t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]

/-- `t ^^ u = [x ~> u](t ^ x)` when `x ∉ fv t`. -/
theorem subst_intro {x : Atom} {t : trm} (u : trm) (h : x ∉ fv t) :
    t ^ u = subst x u (t ^ fvar x) :=
  subst_intro_rec 0 u h

/-! ## Terms are stable through substitution -/

theorem subst_term {t : trm} {z : Atom} {u : trm} (hu : lc u) (ht : lc t) :
    lc (subst z u t) := by
  induction ht with
  | var y => by_cases hy : y = z <;> simp [hy, hu, lc.var]
  | @abs t L _ ih =>
    apply_fresh lc.abs as y
    have hyz : y ≠ z := by notin_solve
    rw [subst_open_var t hyz hu]
    exact ih y (by notin_solve)
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | raise _ ih => exact lc.raise ih
  | «catch» _ _ ih1 ih2 => exact lc.catch ih1 ih2

/-! ## Terms are stable through open -/

theorem term_abs_to_body {t1 : trm} (h : lc (abs t1)) : body t1 := by
  cases h with
  | abs L h => exact ⟨L, h⟩

theorem body_to_term_abs {t1 : trm} (h : body t1) : lc (abs t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.abs L h

/-- Opening a body with a term gives a term. -/
theorem open_term {t u : trm} (ht : body t) (hu : lc u) : lc (t ^ u) := by
  obtain ⟨L, h⟩ := ht
  pick_fresh y
  rw [subst_intro (x := y) u (by notin_solve)]
  exact subst_term hu (h y (by notin_solve))

/-! ## Regularity of relations -/

variable {atm : Type}

/-- A typing judgment holds only for a well-formed environment and a locally closed term. -/
theorem typing_regular {E : env (typ atm)} {t : trm} {T : typ atm} (h : typing E t T) :
    ok E ∧ lc t := by
  induction h with
  | var hok _ => exact ⟨hok, lc.var _⟩
  | abs L _ ih =>
    pick_fresh x
    exact ⟨(ok_push_inv (ih x (by notin_solve)).1).1, lc.abs L fun y hy => (ih y hy).2⟩
  | app _ _ ih1 ih2 => exact ⟨ih1.1, lc.app ih1.2 ih2.2⟩
  | raise _ ih => exact ⟨ih.1, lc.raise ih.2⟩
  | «catch» _ _ ih1 ih2 => exact ⟨ih1.1, lc.catch ih1.2 ih2.2⟩

theorem value_regular {t : trm} (h : value t) : lc t := by
  cases h with
  | abs h => exact h

theorem fails_regular {t e : trm} (h : fails t e) : lc t ∧ lc e := by
  induction h with
  | raise_val hv => exact ⟨lc.raise (value_regular hv), value_regular hv⟩
  | raise_1 _ ih => exact ⟨lc.raise ih.1, ih.2⟩
  | app_1 h2 _ ih => exact ⟨lc.app ih.1 h2, ih.2⟩
  | app_2 hv _ ih => exact ⟨lc.app (value_regular hv) ih.1, ih.2⟩

theorem red_regular {t t' : trm} (h : red t t') : lc t ∧ lc t' := by
  induction h with
  | beta h1 hv =>
    exact ⟨lc.app h1 (value_regular hv), open_term (term_abs_to_body h1) (value_regular hv)⟩
  | app_1 h2 _ ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 hv _ ih => exact ⟨lc.app (value_regular hv) ih.1, lc.app (value_regular hv) ih.2⟩
  | catch_2 h1 _ ih => exact ⟨lc.catch h1 ih.1, lc.catch h1 ih.2⟩
  | catch_val h1 hv => exact ⟨lc.catch h1 (value_regular hv), value_regular hv⟩
  | catch_exn h1 hf =>
    exact ⟨lc.catch h1 (fails_regular hf).1, lc.app h1 (fails_regular hf).2⟩
  | raise_1 _ ih => exact ⟨lc.raise ih.1, lc.raise ih.2⟩

end LN.STLC_Exn
