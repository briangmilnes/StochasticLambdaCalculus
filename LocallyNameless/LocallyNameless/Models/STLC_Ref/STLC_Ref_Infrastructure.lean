/-
Safety for the simply-typed λ-calculus with references: free variables, substitution, the
properties of opening and substitution, store well-formedness, and the regularity lemmas.
The counterpart in Charguéraud's Rocq development is `ln/STLC_Ref_Infrastructure.v` (July 2007).

Definitions:

| # | Rocq                     | Lean                  |
| - | ------------------------ | --------------------- |
| 1 | `fv`                     | `fv : trm → Finset Atom` |
| 2 | `subst z u t`, `[z ~> u] t` | `subst z u t`      |
| 3 | `body`                   | `body`                |
| 4 | `gather_vars`, `pick_fresh`, `apply_fresh` | the `LibLN.lean` tactics, with `instance : HasFv trm` |
| 5 | `Hint`, `Hint Extern`    | not needed: Lean proofs name the regularity projections explicitly |

Lemmas (14):

| #  | Rocq                   | Lean                   | Note |
| -- | ---------------------- | ---------------------- | ---- |
| 1  | `open_rec_term_core`   | `open_rec_term_core`   | |
| 2  | `open_rec_term`        | `open_rec_term`        | |
| 3  | `subst_fresh`          | `subst_fresh`          | |
| 4  | `subst_open`           | `subst_open`           | proved at every level by `subst_open_rec` |
| 5  | `subst_open_var`       | `subst_open_var`       | |
| 6  | `subst_intro`          | `subst_intro`          | hypothesis `term u` dropped: not needed (proved at every level by `subst_intro_rec`) |
| 7  | `subst_term`           | `subst_term`           | |
| 8  | `term_abs_to_body`     | `term_abs_to_body`     | |
| 9  | `body_to_term_abs`     | `body_to_term_abs`     | |
| 10 | `open_term`            | `open_term`            | |
| 11 | `sto_ok_binds`         | `sto_ok_binds`         | by induction on `sto_ok`, not on the store |
| 12 | `typing_regular`       | `typing_regular`       | |
| 13 | `value_regular`        | `value_regular`        | |
| 14 | `red_regular`          | `red_regular`          | |

Rows 1–2 follow the Rocq proof by the technical lemma `open_rec_term_core` (§3.8 of the
paper), as `Models/STLC_Exn/STLC_Exn_Infrastructure.lean` does.
-/
import LocallyNameless.Models.STLC_Ref.STLC_Ref_Definitions
import LocallyNameless.LibLN

namespace LN.STLC_Ref

open trm

/-! ## Additional definitions used in the proofs -/

/-- Free variables of a term. Locations are not variables. -/
@[simp] def fv : trm → Finset Atom
  | bvar _     => ∅
  | fvar x     => {x}
  | .abs t     => fv t
  | app t1 t2  => fv t1 ∪ fv t2
  | .unit      => ∅
  | .int _     => ∅
  | .loc _     => ∅
  | .ref t     => fv t
  | .get t     => fv t
  | .set t1 t2 => fv t1 ∪ fv t2
  | .rand t    => fv t

/-- Makes STLC_Ref terms visible to `pick_fresh` and `apply_fresh` (TLC `gather_vars`). -/
instance : HasFv trm := ⟨fv⟩

/-- `[z ~> u] t`. -/
@[simp] def subst (z : Atom) (u : trm) : trm → trm
  | bvar i     => bvar i
  | fvar y     => if y = z then u else fvar y
  | .abs t     => abs (subst z u t)
  | app t1 t2  => app (subst z u t1) (subst z u t2)
  | .unit      => .unit
  | .int n     => .int n
  | .loc l     => .loc l
  | .ref t     => .ref (subst z u t)
  | .get t     => .get (subst z u t)
  | .set t1 t2 => .set (subst z u t1) (subst z u t2)
  | .rand t    => .rand (subst z u t)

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
  | unit => rfl
  | int n => rfl
  | loc l => rfl
  | ref t ih =>
    simp only [open_rec, ref.injEq] at h ⊢
    exact ih hij h
  | get t ih =>
    simp only [open_rec, get.injEq] at h ⊢
    exact ih hij h
  | set t1 t2 ih1 ih2 =>
    simp only [open_rec, set.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | rand t ih =>
    simp only [open_rec, rand.injEq] at h ⊢
    exact ih hij h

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
  | unit => intro k; rfl
  | int n => intro k; rfl
  | loc l => intro k; rfl
  | ref _ ih => intro k; simp only [open_rec]; rw [← ih k]
  | get _ ih => intro k; simp only [open_rec]; rw [← ih k]
  | set _ _ ih1 ih2 => intro k; simp only [open_rec]; rw [← ih1 k, ← ih2 k]
  | rand _ ih => intro k; simp only [open_rec]; rw [← ih k]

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
  | unit => rfl
  | int n => rfl
  | loc l => rfl
  | ref t ih => simp [ih (by simpa using h)]
  | get t ih => simp [ih (by simpa using h)]
  | set t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | rand t ih => simp [ih (by simpa using h)]

/-- Substitution distributes over opening, at every level. -/
theorem subst_open_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (v t : trm) :
    subst x u (open_rec k v t) = open_rec k (subst x u v) (subst x u t) := by
  induction t generalizing k with
  | bvar i => by_cases hi : i = k <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_rec_term _ hu]
  | abs t ih => simp [ih (k + 1)]
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | unit => rfl
  | int n => rfl
  | loc l => rfl
  | ref t ih => simp [ih k]
  | get t ih => simp [ih k]
  | set t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | rand t ih => simp [ih k]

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
  | unit => rfl
  | int n => rfl
  | loc l => rfl
  | ref t ih => simp [ih k (by simpa using h)]
  | get t ih => simp [ih k (by simpa using h)]
  | set t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 k h.1, ih2 k h.2]
  | rand t ih => simp [ih k (by simpa using h)]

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
  | unit => exact lc.unit
  | int n => exact lc.int n
  | loc l => exact lc.loc l
  | ref _ ih => exact lc.ref ih
  | get _ ih => exact lc.get ih
  | set _ _ ih1 ih2 => exact lc.set ih1 ih2
  | rand _ ih => exact lc.rand ih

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

/-! ## Well-formedness of the store -/

/-- Every term bound in a well-formed store is locally closed. -/
theorem sto_ok_binds {mu : sto} {l : loc} {t : trm} (h : sto_ok mu) (hb : binds l t mu) :
    lc t := by
  induction h with
  | empty => exact absurd hb binds_empty_inv
  | push _ ht ih =>
    rcases binds_push_inv hb with ⟨_, rfl⟩ | ⟨_, hb⟩
    · exact ht
    · exact ih hb

/-! ## Regularity of relations -/

/-- A typing judgment holds only for a well-formed environment and a locally closed term. -/
theorem typing_regular {E : env typ} {Y : phi} {t : trm} {T : typ} (h : typing E Y t T) :
    ok E ∧ lc t := by
  induction h with
  | var hok _ => exact ⟨hok, lc.var _⟩
  | abs L _ ih =>
    pick_fresh x
    exact ⟨(ok_push_inv (ih x (by notin_solve)).1).1, lc.abs L fun y hy => (ih y hy).2⟩
  | app _ _ ih1 ih2 => exact ⟨ih1.1, lc.app ih1.2 ih2.2⟩
  | unit hok => exact ⟨hok, lc.unit⟩
  | int hok => exact ⟨hok, lc.int _⟩
  | loc hok _ => exact ⟨hok, lc.loc _⟩
  | ref _ ih => exact ⟨ih.1, lc.ref ih.2⟩
  | get _ ih => exact ⟨ih.1, lc.get ih.2⟩
  | set _ _ ih1 ih2 => exact ⟨ih1.1, lc.set ih1.2 ih2.2⟩
  | rand _ ih => exact ⟨ih.1, lc.rand ih.2⟩

/-- The value predicate holds only on locally closed terms. -/
theorem value_regular {t : trm} (h : value t) : lc t := by
  cases h with
  | abs h => exact h
  | unit => exact lc.unit
  | int n => exact lc.int n
  | loc l => exact lc.loc l

/-- A reduction step relates only locally closed terms and well-formed stores. -/
theorem red_regular {c c' : conf} (h : red c c') :
    (lc c.1 ∧ lc c'.1) ∧ (sto_ok c.2 ∧ sto_ok c'.2) := by
  induction h with
  | beta hmu h1 hv =>
    exact ⟨⟨lc.app h1 (value_regular hv), open_term (term_abs_to_body h1) (value_regular hv)⟩,
      hmu, hmu⟩
  | ref hmu hv _ =>
    exact ⟨⟨lc.ref (value_regular hv), lc.loc _⟩, hmu, sto_ok.push hmu (value_regular hv)⟩
  | get hmu hb => exact ⟨⟨lc.get (lc.loc _), sto_ok_binds hmu hb⟩, hmu, hmu⟩
  | set hmu hv =>
    exact ⟨⟨lc.set (lc.loc _) (value_regular hv), lc.unit⟩, hmu,
      sto_ok.push hmu (value_regular hv)⟩
  | app_1 h2 _ ih => exact ⟨⟨lc.app ih.1.1 h2, lc.app ih.1.2 h2⟩, ih.2⟩
  | app_2 hv _ ih =>
    exact ⟨⟨lc.app (value_regular hv) ih.1.1, lc.app (value_regular hv) ih.1.2⟩, ih.2⟩
  | ref_1 _ ih => exact ⟨⟨lc.ref ih.1.1, lc.ref ih.1.2⟩, ih.2⟩
  | get_1 _ ih => exact ⟨⟨lc.get ih.1.1, lc.get ih.1.2⟩, ih.2⟩
  | set_1 _ h2 ih => exact ⟨⟨lc.set ih.1.1 h2, lc.set ih.1.2 h2⟩, ih.2⟩
  | set_2 hv _ ih =>
    exact ⟨⟨lc.set (value_regular hv) ih.1.1, lc.set (value_regular hv) ih.1.2⟩, ih.2⟩
  | rand hmu _ => exact ⟨⟨lc.rand (lc.int _), lc.int _⟩, hmu, hmu⟩
  | rand_1 _ ih => exact ⟨⟨lc.rand ih.1.1, lc.rand ih.1.2⟩, ih.2⟩

end LN.STLC_Ref
