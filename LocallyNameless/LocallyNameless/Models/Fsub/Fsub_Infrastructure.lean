/-
Type soundness for System F with subtyping: free variables, substitution, the properties of
opening and substitution, well-formedness of types and environments, and the regularity
lemmas. The counterpart in Charguéraud's Rocq development is `ln/Fsub_Infrastructure.v`
(Aydemir and Charguéraud, March 2007).

Definitions:

| # | Rocq                   | Lean                       |
| - | ---------------------- | -------------------------- |
| 1 | `fv_tt`                | `fv_tt : typ → Finset Atom` |
| 2 | `fv_te`                | `fv_te : trm → Finset Atom` |
| 3 | `fv_ee`                | `fv_ee : trm → Finset Atom` |
| 4 | `subst_tt Z U T`       | `subst_tt Z U T`           |
| 5 | `subst_te Z U e`       | `subst_te Z U e`           |
| 6 | `subst_ee z u e`       | `subst_ee z u e`           |
| 7 | `subst_tb Z P b`       | `subst_tb Z P b`           |
| 8 | `gather_vars`, `pick_fresh`, `apply_fresh`, `get_env`, `apply_empty`, `unsimpl_map_bind`, `Hint`s | not needed: Lean proofs name the cofinite set explicitly and instantiate `F := []` by hand (no custom tactics, a design decision of this port) |

Lemmas (53):

| #  | Rocq                       | Lean                       | Note |
| -- | -------------------------- | -------------------------- | ---- |
| 1  | `open_tt_rec_type_core`    | `open_tt_rec_type_core`    | |
| 2  | `open_tt_rec_type`         | `open_tt_rec_type`         | |
| 3  | `subst_tt_fresh`           | `subst_tt_fresh`           | |
| 4  | `subst_tt_open_tt_rec`     | `subst_tt_open_tt_rec`     | |
| 5  | `subst_tt_open_tt`         | `subst_tt_open_tt`         | |
| 6  | `subst_tt_open_tt_var`     | `subst_tt_open_tt_var`     | |
| 7  | `subst_tt_intro`           | `subst_tt_intro`           | |
| 8  | `open_te_rec_term_core`    | `open_te_rec_term_core`    | |
| 9  | `open_te_rec_type_core`    | `open_te_rec_type_core`    | |
| 10 | `open_te_rec_term`         | `open_te_rec_term`         | |
| 11 | `subst_te_fresh`           | `subst_te_fresh`           | |
| 12 | `subst_te_open_te`         | `subst_te_open_te`         | via `subst_te_open_te_rec` (extra) |
| 13 | `subst_te_open_te_var`     | `subst_te_open_te_var`     | |
| 14 | `subst_te_intro`           | `subst_te_intro`           | |
| 15 | `open_ee_rec_term_core`    | `open_ee_rec_term_core`    | |
| 16 | `open_ee_rec_type_core`    | `open_ee_rec_type_core`    | |
| 17 | `open_ee_rec_term`         | `open_ee_rec_term`         | |
| 18 | `subst_ee_fresh`           | `subst_ee_fresh`           | |
| 19 | `subst_ee_open_ee`         | `subst_ee_open_ee`         | via `subst_ee_open_ee_rec` (extra) |
| 20 | `subst_ee_open_ee_var`     | `subst_ee_open_ee_var`     | |
| 21 | `subst_ee_intro`           | `subst_ee_intro`           | |
| 22 | `subst_te_open_ee_var`     | `subst_te_open_ee_var`     | via `subst_te_open_ee_var_rec` (extra) |
| 23 | `subst_ee_open_te_var`     | `subst_ee_open_te_var`     | via `subst_ee_open_te_var_rec` (extra) |
| 24 | `subst_tt_type`            | `subst_tt_type`            | |
| 25 | `subst_te_term`            | `subst_te_term`            | |
| 26 | `subst_ee_term`            | `subst_ee_term`            | |
| 27 | `wft_type`                 | `wft_type`                 | |
| 28 | `wft_weaken`               | `wft_weaken`               | |
| 29 | `wft_narrow`               | `wft_narrow`               | |
| 30 | `wft_strengthen`           | `wft_strengthen`           | |
| 31 | `wft_subst_tb`             | `wft_subst_tb`             | |
| 32 | `wft_open`                 | `wft_open`                 | |
| 33 | `ok_from_okt`              | `ok_from_okt`              | |
| 34 | `wft_from_env_has_sub`     | `wft_from_env_has_sub`     | |
| 35 | `wft_from_env_has_typ`     | `wft_from_env_has_typ`     | |
| 36 | `wft_from_okt_typ`         | `wft_from_okt_typ`         | |
| 37 | `wft_from_okt_sub`         | `wft_from_okt_sub`         | |
| 38 | `wft_weaken_right`         | `wft_weaken_right`         | stated before row 34, which uses it |
| 39 | `okt_push_inv`             | `okt_push_inv`             | |
| 40 | `okt_push_sub_inv`         | `okt_push_sub_inv`         | |
| 41 | `okt_push_sub_type`        | `okt_push_sub_type`        | |
| 42 | `okt_push_typ_inv`         | `okt_push_typ_inv`         | |
| 43 | `okt_push_typ_type`        | `okt_push_typ_type`        | |
| 44 | `okt_narrow`               | `okt_narrow`               | |
| 45 | `okt_strengthen`           | `okt_strengthen`           | |
| 46 | `okt_subst_tb`             | `okt_subst_tb`             | |
| 47 | `notin_fv_tt_open`         | `notin_fv_tt_open`         | |
| 48 | `notin_fv_wf`              | `notin_fv_wf`              | |
| 49 | `map_subst_tb_id`          | `map_subst_tb_id`          | |
| 50 | `sub_regular`              | `sub_regular`              | |
| 51 | `typing_regular`           | `typing_regular`           | |
| 52 | `value_regular`            | `value_regular`            | |
| 53 | `red_regular`              | `red_regular`              | |

All 53 are proved under the Rocq names, with the Rocq hypotheses; none is "not needed". The 4
extra theorems are the level-`k` forms (`*_rec`) that the Rocq proofs obtain inline with
`generalize 0`. TLC's `binds_middle_inv`, `binds_middle_eq`, `binds_fresh_inv`,
`eq_push_inv`, and the `binds_cases` tactic are replaced by `LibEnv.lean`'s `get_remove`,
`binds_mid`, `binds_dom`, `binds_push_inv`, and `binds_concat_inv`, so this file adds no
library lemmas.
-/
import LocallyNameless.Models.Fsub.Fsub_Definitions

namespace LN.Fsub

/-! ## Additional definitions used in the proofs -/

/-- Free type variables of a type. -/
@[simp] def fv_tt : typ → Finset Atom
  | .top         => ∅
  | .bvar _      => ∅
  | .fvar X      => {X}
  | .arrow T1 T2 => fv_tt T1 ∪ fv_tt T2
  | .all T1 T2   => fv_tt T1 ∪ fv_tt T2

/-- Free type variables of a term. -/
@[simp] def fv_te : trm → Finset Atom
  | .bvar _      => ∅
  | .fvar _      => ∅
  | .abs V e1    => fv_tt V ∪ fv_te e1
  | .app e1 e2   => fv_te e1 ∪ fv_te e2
  | .tabs V e1   => fv_tt V ∪ fv_te e1
  | .tapp e1 V   => fv_tt V ∪ fv_te e1

/-- Free term variables of a term. -/
@[simp] def fv_ee : trm → Finset Atom
  | .bvar _      => ∅
  | .fvar x      => {x}
  | .abs _ e1    => fv_ee e1
  | .app e1 e2   => fv_ee e1 ∪ fv_ee e2
  | .tabs _ e1   => fv_ee e1
  | .tapp e1 _   => fv_ee e1

/-- Substitution for free type variables in types. -/
@[simp] def subst_tt (Z : Atom) (U : typ) : typ → typ
  | .top         => .top
  | .bvar J      => .bvar J
  | .fvar X      => if X = Z then U else .fvar X
  | .arrow T1 T2 => .arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | .all T1 T2   => .all (subst_tt Z U T1) (subst_tt Z U T2)

/-- Substitution for free type variables in terms. -/
@[simp] def subst_te (Z : Atom) (U : typ) : trm → trm
  | .bvar i      => .bvar i
  | .fvar x      => .fvar x
  | .abs V e1    => .abs (subst_tt Z U V) (subst_te Z U e1)
  | .app e1 e2   => .app (subst_te Z U e1) (subst_te Z U e2)
  | .tabs V e1   => .tabs (subst_tt Z U V) (subst_te Z U e1)
  | .tapp e1 V   => .tapp (subst_te Z U e1) (subst_tt Z U V)

/-- Substitution for free term variables in terms. -/
@[simp] def subst_ee (z : Atom) (u : trm) : trm → trm
  | .bvar i      => .bvar i
  | .fvar x      => if x = z then u else .fvar x
  | .abs V e1    => .abs V (subst_ee z u e1)
  | .app e1 e2   => .app (subst_ee z u e1) (subst_ee z u e2)
  | .tabs V e1   => .tabs V (subst_ee z u e1)
  | .tapp e1 V   => .tapp (subst_ee z u e1) V

/-- Substitution for free type variables in a binding. -/
@[simp] def subst_tb (Z : Atom) (P : typ) : bind → bind
  | .sub T => .sub (subst_tt Z P T)
  | .typ T => .typ (subst_tt Z P T)

/-! ## Properties of type substitution in types -/

/-- Opening at `i` is the identity on a type that opening at `j ≠ i` made invariant. -/
theorem open_tt_rec_type_core (T : typ) {j : ℕ} {V : typ} {i : ℕ} {U : typ} (hij : i ≠ j)
    (h : open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T)) : T = open_tt_rec i U T := by
  induction T generalizing i j with
  | top => rfl
  | bvar n =>
    by_cases hn : j = n
    · subst hn; simp [hij]
    · simpa [hn] using h
  | fvar X => rfl
  | arrow T1 T2 ih1 ih2 =>
    simp only [open_tt_rec, typ.arrow.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | all T1 T2 ih1 ih2 =>
    simp only [open_tt_rec, typ.all.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 (by omega) h.2⟩

/-- Opening is the identity on a locally closed type. -/
theorem open_tt_rec_type {T : typ} (U : typ) (h : type T) : ∀ k, T = open_tt_rec k U T := by
  induction h with
  | top => intro k; rfl
  | var X => intro k; rfl
  | arrow _ _ ih1 ih2 => intro k; simp only [open_tt_rec]; rw [← ih1 k, ← ih2 k]
  | @all T1 T2 L _ _ ih1 ih2 =>
    intro k
    obtain ⟨X, hX⟩ := exists_fresh L
    simp only [open_tt_rec]
    rw [← ih1 k, ← open_tt_rec_type_core T2 (j := 0) (V := .fvar X) (by omega) (ih2 X hX (k + 1))]

/-- Substitution for a fresh name is the identity. -/
theorem subst_tt_fresh {Z : Atom} {U : typ} {T : typ} (h : Z ∉ fv_tt T) : subst_tt Z U T = T := by
  induction T with
  | top => rfl
  | bvar J => rfl
  | fvar X =>
    have : X ≠ Z := fun e => h (by simp [e])
    simp [this]
  | arrow T1 T2 ih1 ih2 =>
    simp only [fv_tt, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | all T1 T2 ih1 ih2 =>
    simp only [fv_tt, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]

/-- Substitution distributes over opening, at every level. -/
theorem subst_tt_open_tt_rec (T1 T2 : typ) (X : Atom) {P : typ} (n : ℕ) (hP : type P) :
    subst_tt X P (open_tt_rec n T2 T1) = open_tt_rec n (subst_tt X P T2) (subst_tt X P T1) := by
  induction T1 generalizing n with
  | top => rfl
  | bvar i => by_cases hi : n = i <;> simp [hi]
  | fvar Y => by_cases hY : Y = X <;> simp [hY, ← open_tt_rec_type _ hP]
  | arrow T T' ih1 ih2 => simp [ih1 n, ih2 n]
  | all T T' ih1 ih2 => simp [ih1 n, ih2 (n + 1)]

theorem subst_tt_open_tt (T1 T2 : typ) (X : Atom) {P : typ} (hP : type P) :
    subst_tt X P (open_tt T1 T2) = open_tt (subst_tt X P T1) (subst_tt X P T2) :=
  subst_tt_open_tt_rec T1 T2 X 0 hP

/-- Substitution and opening with a distinct name commute. -/
theorem subst_tt_open_tt_var {X Y : Atom} {U : typ} (T : typ) (hYX : Y ≠ X) (hU : type U) :
    open_tt (subst_tt X U T) (.fvar Y) = subst_tt X U (open_tt T (.fvar Y)) := by
  rw [subst_tt_open_tt _ _ _ hU]; simp [hYX]

/-- `open_tt T2 U = [X ~> U](T2 open_tt_var X)` when `X ∉ fv_tt T2`. -/
theorem subst_tt_intro {X : Atom} {T2 U : typ} (hX : X ∉ fv_tt T2) (hU : type U) :
    open_tt T2 U = subst_tt X U (open_tt T2 (.fvar X)) := by
  rw [subst_tt_open_tt _ _ _ hU, subst_tt_fresh hX]; simp

/-! ## Properties of type substitution in terms -/

theorem open_te_rec_term_core (e : trm) {j : ℕ} {u : trm} {i : ℕ} {P : typ}
    (h : open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e)) : e = open_te_rec i P e := by
  induction e generalizing i j with
  | bvar n => rfl
  | fvar x => rfl
  | abs V e1 ih =>
    simp only [open_ee_rec, open_te_rec, trm.abs.injEq] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | app e1 e2 ih1 ih2 =>
    simp only [open_ee_rec, open_te_rec, trm.app.injEq] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | tabs V e1 ih =>
    simp only [open_ee_rec, open_te_rec, trm.tabs.injEq] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | tapp e1 V ih =>
    simp only [open_ee_rec, open_te_rec, trm.tapp.injEq] at h ⊢
    exact ⟨ih h.1, h.2⟩

theorem open_te_rec_type_core (e : trm) {j : ℕ} {Q : typ} {i : ℕ} {P : typ} (hij : i ≠ j)
    (h : open_te_rec j Q e = open_te_rec i P (open_te_rec j Q e)) : e = open_te_rec i P e := by
  induction e generalizing i j with
  | bvar n => rfl
  | fvar x => rfl
  | abs V e1 ih =>
    simp only [open_te_rec, trm.abs.injEq] at h ⊢
    exact ⟨open_tt_rec_type_core V hij h.1, ih hij h.2⟩
  | app e1 e2 ih1 ih2 =>
    simp only [open_te_rec, trm.app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | tabs V e1 ih =>
    simp only [open_te_rec, trm.tabs.injEq] at h ⊢
    exact ⟨open_tt_rec_type_core V hij h.1, ih (by omega) h.2⟩
  | tapp e1 V ih =>
    simp only [open_te_rec, trm.tapp.injEq] at h ⊢
    exact ⟨ih hij h.1, open_tt_rec_type_core V hij h.2⟩

/-- Opening a type binder is the identity on a locally closed term. -/
theorem open_te_rec_term {e : trm} (U : typ) (h : term e) : ∀ k, e = open_te_rec k U e := by
  induction h with
  | var x => intro k; rfl
  | @abs V e1 L hV _ ih =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [open_te_rec]
    rw [← open_tt_rec_type U hV k, ← open_te_rec_term_core e1 (j := 0) (u := .fvar x) (ih x hx k)]
  | app _ _ ih1 ih2 => intro k; simp only [open_te_rec]; rw [← ih1 k, ← ih2 k]
  | @tabs V e1 L hV _ ih =>
    intro k
    obtain ⟨X, hX⟩ := exists_fresh L
    simp only [open_te_rec]
    rw [← open_tt_rec_type U hV k,
      ← open_te_rec_type_core e1 (j := 0) (Q := .fvar X) (by omega) (ih X hX (k + 1))]
  | tapp _ hV ih => intro k; simp only [open_te_rec]; rw [← ih k, ← open_tt_rec_type U hV k]

/-- Substitution for a fresh name is the identity. -/
theorem subst_te_fresh {X : Atom} {U : typ} {e : trm} (h : X ∉ fv_te e) : subst_te X U e = e := by
  induction e with
  | bvar i => rfl
  | fvar x => rfl
  | abs V e1 ih =>
    simp only [fv_te, Finset.mem_union, not_or] at h
    simp [subst_tt_fresh h.1, ih h.2]
  | app e1 e2 ih1 ih2 =>
    simp only [fv_te, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | tabs V e1 ih =>
    simp only [fv_te, Finset.mem_union, not_or] at h
    simp [subst_tt_fresh h.1, ih h.2]
  | tapp e1 V ih =>
    simp only [fv_te, Finset.mem_union, not_or] at h
    simp [subst_tt_fresh h.1, ih h.2]

/-- `subst_te_open_te` at every level. -/
theorem subst_te_open_te_rec (e : trm) (T : typ) (X : Atom) {U : typ} (k : ℕ) (hU : type U) :
    subst_te X U (open_te_rec k T e) = open_te_rec k (subst_tt X U T) (subst_te X U e) := by
  induction e generalizing k with
  | bvar i => rfl
  | fvar x => rfl
  | abs V e1 ih => simp [ih k, subst_tt_open_tt_rec _ _ _ _ hU]
  | app e1 e2 ih1 ih2 => simp [ih1 k, ih2 k]
  | tabs V e1 ih => simp [ih (k + 1), subst_tt_open_tt_rec _ _ _ _ hU]
  | tapp e1 V ih => simp [ih k, subst_tt_open_tt_rec _ _ _ _ hU]

/-- Substitution distributes over opening. -/
theorem subst_te_open_te (e : trm) (T : typ) (X : Atom) {U : typ} (hU : type U) :
    subst_te X U (open_te e T) = open_te (subst_te X U e) (subst_tt X U T) :=
  subst_te_open_te_rec e T X 0 hU

/-- Substitution and opening with a distinct name commute. -/
theorem subst_te_open_te_var {X Y : Atom} {U : typ} (e : trm) (hYX : Y ≠ X) (hU : type U) :
    open_te (subst_te X U e) (.fvar Y) = subst_te X U (open_te e (.fvar Y)) := by
  rw [subst_te_open_te _ _ _ hU]; simp [hYX]

/-- `open_te e U = [X ~> U](e open_te_var X)` when `X ∉ fv_te e`. -/
theorem subst_te_intro {X : Atom} {U : typ} {e : trm} (hX : X ∉ fv_te e) (hU : type U) :
    open_te e U = subst_te X U (open_te e (.fvar X)) := by
  rw [subst_te_open_te _ _ _ hU, subst_te_fresh hX]; simp

/-! ## Properties of term substitution in terms -/

theorem open_ee_rec_term_core (e : trm) {j : ℕ} {v : trm} {i : ℕ} {u : trm} (hij : i ≠ j)
    (h : open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e)) : e = open_ee_rec i u e := by
  induction e generalizing i j with
  | bvar n =>
    by_cases hn : j = n
    · subst hn; simp [hij]
    · simpa [hn] using h
  | fvar x => rfl
  | abs V e1 ih =>
    simp only [open_ee_rec, trm.abs.injEq, true_and] at h ⊢
    exact ih (by omega) h
  | app e1 e2 ih1 ih2 =>
    simp only [open_ee_rec, trm.app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | tabs V e1 ih =>
    simp only [open_ee_rec, trm.tabs.injEq, true_and] at h ⊢
    exact ih hij h
  | tapp e1 V ih =>
    simp only [open_ee_rec, trm.tapp.injEq, and_true] at h ⊢
    exact ih hij h

theorem open_ee_rec_type_core (e : trm) {j : ℕ} {V : typ} {i : ℕ} {u : trm}
    (h : open_te_rec j V e = open_ee_rec i u (open_te_rec j V e)) : e = open_ee_rec i u e := by
  induction e generalizing i j with
  | bvar n => exact h
  | fvar x => rfl
  | abs W e1 ih =>
    simp only [open_te_rec, open_ee_rec, trm.abs.injEq, true_and] at h ⊢
    exact ih h
  | app e1 e2 ih1 ih2 =>
    simp only [open_te_rec, open_ee_rec, trm.app.injEq] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | tabs W e1 ih =>
    simp only [open_te_rec, open_ee_rec, trm.tabs.injEq, true_and] at h ⊢
    exact ih h
  | tapp e1 W ih =>
    simp only [open_te_rec, open_ee_rec, trm.tapp.injEq, and_true] at h ⊢
    exact ih h

/-- Opening a term binder is the identity on a locally closed term. -/
theorem open_ee_rec_term (u : trm) {e : trm} (h : term e) : ∀ k, e = open_ee_rec k u e := by
  induction h with
  | var x => intro k; rfl
  | @abs V e1 L _ _ ih =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [open_ee_rec]
    rw [← open_ee_rec_term_core e1 (j := 0) (v := .fvar x) (by omega) (ih x hx (k + 1))]
  | app _ _ ih1 ih2 => intro k; simp only [open_ee_rec]; rw [← ih1 k, ← ih2 k]
  | @tabs V e1 L _ _ ih =>
    intro k
    obtain ⟨X, hX⟩ := exists_fresh L
    simp only [open_ee_rec]
    rw [← open_ee_rec_type_core e1 (j := 0) (V := .fvar X) (ih X hX k)]
  | tapp _ _ ih => intro k; simp only [open_ee_rec]; rw [← ih k]

/-- Substitution for a fresh name is the identity. -/
theorem subst_ee_fresh {x : Atom} {u : trm} {e : trm} (h : x ∉ fv_ee e) : subst_ee x u e = e := by
  induction e with
  | bvar i => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | abs V e1 ih => simp [ih (by simpa using h)]
  | app e1 e2 ih1 ih2 =>
    simp only [fv_ee, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | tabs V e1 ih => simp [ih (by simpa using h)]
  | tapp e1 V ih => simp [ih (by simpa using h)]

/-- `subst_ee_open_ee` at every level. -/
theorem subst_ee_open_ee_rec (t1 t2 : trm) {u : trm} (x : Atom) (k : ℕ) (hu : term u) :
    subst_ee x u (open_ee_rec k t2 t1) = open_ee_rec k (subst_ee x u t2) (subst_ee x u t1) := by
  induction t1 generalizing k with
  | bvar i => by_cases hi : k = i <;> simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_ee_rec_term _ hu]
  | abs V e1 ih => simp [ih (k + 1)]
  | app e1 e2 ih1 ih2 => simp [ih1 k, ih2 k]
  | tabs V e1 ih => simp [ih k]
  | tapp e1 V ih => simp [ih k]

/-- Substitution distributes over opening. -/
theorem subst_ee_open_ee (t1 t2 : trm) {u : trm} (x : Atom) (hu : term u) :
    subst_ee x u (open_ee t1 t2) = open_ee (subst_ee x u t1) (subst_ee x u t2) :=
  subst_ee_open_ee_rec t1 t2 x 0 hu

/-- Substitution and opening with a distinct name commute. -/
theorem subst_ee_open_ee_var {x y : Atom} {u : trm} (e : trm) (hyx : y ≠ x) (hu : term u) :
    open_ee (subst_ee x u e) (.fvar y) = subst_ee x u (open_ee e (.fvar y)) := by
  rw [subst_ee_open_ee _ _ _ hu]; simp [hyx]

/-- `open_ee e u = [x ~> u](e open_ee_var x)` when `x ∉ fv_ee e`. -/
theorem subst_ee_intro {x : Atom} {u : trm} {e : trm} (hx : x ∉ fv_ee e) (hu : term u) :
    open_ee e u = subst_ee x u (open_ee e (.fvar x)) := by
  rw [subst_ee_open_ee _ _ _ hu, subst_ee_fresh hx]; simp

/-- `subst_te_open_ee_var` at every level. -/
theorem subst_te_open_ee_var_rec (Z : Atom) (P : typ) (x : Atom) (e : trm) (k : ℕ) :
    open_ee_rec k (.fvar x) (subst_te Z P e) = subst_te Z P (open_ee_rec k (.fvar x) e) := by
  induction e generalizing k with
  | bvar i => by_cases hi : k = i <;> simp [hi]
  | fvar y => rfl
  | abs V e1 ih => simp [ih (k + 1)]
  | app e1 e2 ih1 ih2 => simp [ih1 k, ih2 k]
  | tabs V e1 ih => simp [ih k]
  | tapp e1 V ih => simp [ih k]

/-- Type substitution commutes with opening a term binder with a term variable. -/
theorem subst_te_open_ee_var (Z : Atom) (P : typ) (x : Atom) (e : trm) :
    open_ee (subst_te Z P e) (.fvar x) = subst_te Z P (open_ee e (.fvar x)) :=
  subst_te_open_ee_var_rec Z P x e 0

/-- `subst_ee_open_te_var` at every level. -/
theorem subst_ee_open_te_var_rec (z : Atom) {u : trm} (e : trm) (X : Atom) (k : ℕ)
    (hu : term u) :
    open_te_rec k (.fvar X) (subst_ee z u e) = subst_ee z u (open_te_rec k (.fvar X) e) := by
  induction e generalizing k with
  | bvar i => rfl
  | fvar y => by_cases hy : y = z <;> simp [hy, ← open_te_rec_term _ hu]
  | abs V e1 ih => simp [ih k]
  | app e1 e2 ih1 ih2 => simp [ih1 k, ih2 k]
  | tabs V e1 ih => simp [ih (k + 1)]
  | tapp e1 V ih => simp [ih k]

/-- Term substitution commutes with opening a type binder with a type variable. -/
theorem subst_ee_open_te_var (z : Atom) {u : trm} (e : trm) (X : Atom) (hu : term u) :
    open_te (subst_ee z u e) (.fvar X) = subst_ee z u (open_te e (.fvar X)) :=
  subst_ee_open_te_var_rec z e X 0 hu

/-! ## Substitutions preserve local closure -/

theorem subst_tt_type {T : typ} (Z : Atom) {P : typ} (hT : type T) (hP : type P) :
    type (subst_tt Z P T) := by
  induction hT with
  | top => exact type.top
  | var X => by_cases hX : X = Z <;> simp [hX, hP, type.var]
  | arrow _ _ ih1 ih2 => exact type.arrow ih1 ih2
  | @all T1 T2 L _ _ ih1 ih2 =>
    refine type.all (L ∪ {Z}) ih1 fun X hX => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hX
    rw [subst_tt_open_tt_var T2 hX.2 hP]
    exact ih2 X hX.1

theorem subst_te_term {e : trm} (Z : Atom) {P : typ} (he : term e) (hP : type P) :
    term (subst_te Z P e) := by
  induction he with
  | var x => exact term.var x
  | @abs V e1 L hV _ ih =>
    refine term.abs L (subst_tt_type Z hV hP) fun x hx => ?_
    rw [subst_te_open_ee_var]
    exact ih x hx
  | app _ _ ih1 ih2 => exact term.app ih1 ih2
  | @tabs V e1 L hV _ ih =>
    refine term.tabs (L ∪ {Z}) (subst_tt_type Z hV hP) fun X hX => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hX
    rw [subst_te_open_te_var e1 hX.2 hP]
    exact ih X hX.1
  | tapp _ hV ih => exact term.tapp ih (subst_tt_type Z hV hP)

theorem subst_ee_term {e1 : trm} (Z : Atom) {e2 : trm} (h1 : term e1) (h2 : term e2) :
    term (subst_ee Z e2 e1) := by
  induction h1 with
  | var y => by_cases hy : y = Z <;> simp [hy, h2, term.var]
  | @abs V e L hV _ ih =>
    refine term.abs (L ∪ {Z}) hV fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_ee_open_ee_var e hy.2 h2]
    exact ih y hy.1
  | app _ _ ih1 ih2 => exact term.app ih1 ih2
  | @tabs V e L hV _ ih =>
    refine term.tabs L hV fun X hX => ?_
    rw [subst_ee_open_te_var Z e X h2]
    exact ih X hX
  | tapp _ hV ih => exact term.tapp ih hV

/-! ## Properties of well-formedness of a type in an environment -/

/-- A type well formed in an environment is locally closed. -/
theorem wft_type {E : env bind} {T : typ} (h : wft E T) : type T := by
  induction h with
  | top => exact type.top
  | var _ => exact type.var _
  | arrow _ _ ih1 ih2 => exact type.arrow ih1 ih2
  | all L _ _ ih1 ih2 => exact type.all L ih1 ih2

/-- Well-formedness through weakening. -/
theorem wft_weaken {G : env bind} {T : typ} {E F : env bind} (h : wft (E & G) T)
    (hok : ok (E & F & G)) : wft (E & F & G) T := by
  generalize hK : E & G = K at h
  induction h generalizing G with
  | top => exact wft.top
  | var hb => subst hK; exact wft.var (binds_weaken hb hok)
  | arrow _ _ ih1 ih2 => subst hK; exact wft.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K T1 T2 L _ _ ih1 ih2 =>
    subst hK
    refine wft.all (L ∪ dom (E & F & G)) (ih1 hok rfl) fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    exact ih2 X hX.1 (G := G & X ~<: T1) (ok_push hok hX.2) rfl

/-- Well-formedness through narrowing. -/
theorem wft_narrow {V : typ} {F : env bind} {U T : typ} {E : env bind} {X : Atom}
    (h : wft (E & X ~<: V & F) T) (hok : ok (E & X ~<: U & F)) : wft (E & X ~<: U & F) T := by
  generalize hK : E & X ~<: V & F = K at h
  induction h generalizing F with
  | top => exact wft.top
  | @var U' K Y hb =>
    subst hK
    by_cases hY : Y = X
    · subst hY; exact wft.var (binds_mid hok)
    · refine wft.var (U := U') ?_
      unfold binds at hb ⊢
      rw [get_remove hY] at hb ⊢
      exact hb
  | arrow _ _ ih1 ih2 => subst hK; exact wft.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K T1 T2 L _ _ ih1 ih2 =>
    subst hK
    refine wft.all (L ∪ dom (E & X ~<: U & F)) (ih1 hok rfl) fun Y hY => ?_
    simp only [Finset.mem_union, not_or] at hY
    exact ih2 Y hY.1 (F := F & Y ~<: T1) (ok_push hok hY.2) rfl

/-- Well-formedness through strengthening: removing a term-variable binding. -/
theorem wft_strengthen {E F : env bind} {x : Atom} {U T : typ} (h : wft (E & x ~: U & F) T) :
    wft (E & F) T := by
  generalize hG : E & x ~: U & F = G at h
  induction h generalizing F with
  | top => exact wft.top
  | @var U0 G Y hb =>
    subst hG
    refine wft.var (U := U0) ?_
    rcases binds_concat_inv hb with hF | ⟨hnF, hE⟩
    · exact binds_concat_right E hF
    · rcases binds_push_inv hE with ⟨_, h⟩ | ⟨_, hE'⟩
      · cases h
      · exact binds_concat_left F hE' hnF
  | arrow _ _ ih1 ih2 => subst hG; exact wft.arrow (ih1 rfl) (ih2 rfl)
  | @all G T1 T2 L _ _ ih1 ih2 =>
    subst hG
    exact wft.all L (ih1 rfl) fun Y hY => ih2 Y hY (F := F & Y ~<: T1) rfl

/-- Well-formedness through type substitution. -/
theorem wft_subst_tb {F : env bind} {Q : typ} {E : env bind} {Z : Atom} {P T : typ}
    (h : wft (E & Z ~<: Q & F) T) (hP : wft E P) (hok : ok (E & map (subst_tb Z P) F)) :
    wft (E & map (subst_tb Z P) F) (subst_tt Z P T) := by
  generalize hG : E & Z ~<: Q & F = G at h
  induction h generalizing F with
  | top => exact wft.top
  | @var U G Y hb =>
    subst hG
    by_cases hY : Y = Z
    · subst hY
      simp only [subst_tt, ↓reduceIte]
      exact wft_weaken (G := []) hP hok
    · simp only [subst_tt, hY, ↓reduceIte]
      rcases binds_concat_inv hb with hF | ⟨hnF, hE⟩
      · exact wft.var (U := subst_tt Z P U) (binds_concat_right E (binds_map (subst_tb Z P) hF))
      · rcases binds_push_inv hE with ⟨h, _⟩ | ⟨_, hE'⟩
        · exact absurd h hY
        · exact wft.var (binds_concat_left _ hE' (by simpa using hnF))
  | arrow _ _ ih1 ih2 => subst hG; exact wft.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all G T1 T2 L _ _ ih1 ih2 =>
    subst hG
    have hPt := wft_type hP
    refine wft.all (L ∪ {Z} ∪ dom (E & map (subst_tb Z P) F)) (ih1 hok rfl) fun Y hY => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hY
    rw [subst_tt_open_tt_var T2 hY.1.2 hPt]
    have hok' : ok (E & map (subst_tb Z P) F & Y ~<: subst_tt Z P T1) := ok_push hok hY.2
    exact ih2 Y hY.1.1 (F := F & Y ~<: T1) hok' rfl

/-- Well-formedness through type reduction. -/
theorem wft_open {E : env bind} {U T1 T2 : typ} (hok : ok E) (hA : wft E (.all T1 T2))
    (hU : wft E U) : wft E (open_tt T2 U) := by
  cases hA with
  | all L _ h2 =>
    obtain ⟨X, hX⟩ := exists_fresh (L ∪ fv_tt T2)
    simp only [Finset.mem_union, not_or] at hX
    rw [subst_tt_intro hX.2 (wft_type hU)]
    exact wft_subst_tb (F := []) (h2 X hX.1) hU hok

/-! ## Well-formed environments and types well formed in them -/

/-- A well-formed environment has no duplicate keys. -/
theorem ok_from_okt {E : env bind} (h : okt E) : ok E := by
  induction h with
  | empty => exact ok.nil
  | sub _ _ hX ih => exact ok_push ih hX
  | typ _ _ hx ih => exact ok_push ih hx

/-- Weakening on the right, the `G := []` instance of `wft_weaken`. -/
theorem wft_weaken_right {T : typ} {E F : env bind} (h : wft E T) (hok : ok (E & F)) :
    wft (E & F) T :=
  wft_weaken (G := []) h hok

/-- The bound of a subtyping assumption in a well-formed environment is well formed. -/
theorem wft_from_env_has_sub {x : Atom} {U : typ} {E : env bind} (hE : okt E)
    (hb : binds x (bind.sub U) E) : wft E U := by
  induction hE with
  | empty => exact absurd hb binds_empty_inv
  | sub hE hw hX ih =>
    have hok := ok_from_okt (okt.sub hE hw hX)
    rcases binds_push_inv hb with ⟨_, h⟩ | ⟨_, hb'⟩
    · cases h; exact wft_weaken_right hw hok
    · exact wft_weaken_right (ih hb') hok
  | typ hE hw hX ih =>
    have hok := ok_from_okt (okt.typ hE hw hX)
    rcases binds_push_inv hb with ⟨_, h⟩ | ⟨_, hb'⟩
    · cases h
    · exact wft_weaken_right (ih hb') hok

/-- The type of a typing assumption in a well-formed environment is well formed. -/
theorem wft_from_env_has_typ {x : Atom} {U : typ} {E : env bind} (hE : okt E)
    (hb : binds x (bind.typ U) E) : wft E U := by
  induction hE with
  | empty => exact absurd hb binds_empty_inv
  | sub hE hw hX ih =>
    have hok := ok_from_okt (okt.sub hE hw hX)
    rcases binds_push_inv hb with ⟨_, h⟩ | ⟨_, hb'⟩
    · cases h
    · exact wft_weaken_right (ih hb') hok
  | typ hE hw hX ih =>
    have hok := ok_from_okt (okt.typ hE hw hX)
    rcases binds_push_inv hb with ⟨_, h⟩ | ⟨_, hb'⟩
    · cases h; exact wft_weaken_right hw hok
    · exact wft_weaken_right (ih hb') hok

theorem wft_from_okt_typ {x : Atom} {T : typ} {E : env bind} (h : okt (E & x ~: T)) :
    wft E T := by
  cases h with
  | typ _ hw _ => exact hw

theorem wft_from_okt_sub {x : Atom} {T : typ} {E : env bind} (h : okt (E & x ~<: T)) :
    wft E T := by
  cases h with
  | sub _ hw _ => exact hw

/-! ## Properties of well-formedness of an environment -/

theorem okt_push_inv {E : env bind} {X : Atom} {B : bind} (h : okt (E & X ~ B)) :
    ∃ T, B = bind.sub T ∨ B = bind.typ T := by
  cases h with
  | sub _ _ _ => exact ⟨_, Or.inl rfl⟩
  | typ _ _ _ => exact ⟨_, Or.inr rfl⟩

theorem okt_push_sub_inv {E : env bind} {X : Atom} {T : typ} (h : okt (E & X ~<: T)) :
    okt E ∧ wft E T ∧ X ∉ dom E := by
  cases h with
  | sub h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem okt_push_sub_type {E : env bind} {X : Atom} {T : typ} (h : okt (E & X ~<: T)) :
    type T :=
  wft_type (okt_push_sub_inv h).2.1

theorem okt_push_typ_inv {E : env bind} {x : Atom} {T : typ} (h : okt (E & x ~: T)) :
    okt E ∧ wft E T ∧ x ∉ dom E := by
  cases h with
  | typ h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem okt_push_typ_type {E : env bind} {X : Atom} {T : typ} (h : okt (E & X ~: T)) :
    type T :=
  wft_type (okt_push_typ_inv h).2.1

/-- Environment well-formedness through narrowing. -/
theorem okt_narrow {V : typ} {E F : env bind} {U : typ} {X : Atom}
    (h : okt (E & X ~<: V & F)) (hU : wft E U) : okt (E & X ~<: U & F) := by
  induction F with
  | nil =>
    obtain ⟨h1, _, h3⟩ := okt_push_sub_inv h
    exact okt.sub h1 hU h3
  | cons p F ih =>
    obtain ⟨Y, B⟩ := p
    have hd : Y ∉ dom (E & X ~<: V & F) → Y ∉ dom (E & X ~<: U & F) := by simp
    cases B with
    | sub T =>
      obtain ⟨h1, h2, h3⟩ := okt_push_sub_inv (E := E & X ~<: V & F) h
      have ih' := ih h1
      exact okt.sub (E := E & X ~<: U & F) ih' (wft_narrow h2 (ok_from_okt ih')) (hd h3)
    | typ T =>
      obtain ⟨h1, h2, h3⟩ := okt_push_typ_inv (E := E & X ~<: V & F) h
      have ih' := ih h1
      exact okt.typ (E := E & X ~<: U & F) ih' (wft_narrow h2 (ok_from_okt ih')) (hd h3)

/-- Environment well-formedness through strengthening. -/
theorem okt_strengthen {x : Atom} {T : typ} {E F : env bind} (h : okt (E & x ~: T & F)) :
    okt (E & F) := by
  induction F with
  | nil => exact (okt_push_typ_inv h).1
  | cons p F ih =>
    obtain ⟨Y, B⟩ := p
    have hd : Y ∉ dom (E & x ~: T & F) → Y ∉ dom (E & F) := by simp
    cases B with
    | sub U =>
      obtain ⟨h1, h2, h3⟩ := okt_push_sub_inv (E := E & x ~: T & F) h
      exact okt.sub (E := E & F) (ih h1) (wft_strengthen h2) (hd h3)
    | typ U =>
      obtain ⟨h1, h2, h3⟩ := okt_push_typ_inv (E := E & x ~: T & F) h
      exact okt.typ (E := E & F) (ih h1) (wft_strengthen h2) (hd h3)

/-- Environment well-formedness through type substitution. -/
theorem okt_subst_tb {Q : typ} {Z : Atom} {P : typ} {E F : env bind}
    (h : okt (E & Z ~<: Q & F)) (hP : wft E P) : okt (E & map (subst_tb Z P) F) := by
  induction F with
  | nil => exact (okt_push_sub_inv h).1
  | cons p F ih =>
    obtain ⟨Y, B⟩ := p
    have hd : Y ∉ dom (E & Z ~<: Q & F) → Y ∉ dom (E & map (subst_tb Z P) F) := by simp
    cases B with
    | sub U =>
      obtain ⟨h1, h2, h3⟩ := okt_push_sub_inv (E := E & Z ~<: Q & F) h
      have ih' := ih h1
      have : okt (E & map (subst_tb Z P) F & Y ~<: subst_tt Z P U) :=
        okt.sub ih' (wft_subst_tb h2 hP (ok_from_okt ih')) (hd h3)
      exact this
    | typ U =>
      obtain ⟨h1, h2, h3⟩ := okt_push_typ_inv (E := E & Z ~<: Q & F) h
      have ih' := ih h1
      have : okt (E & map (subst_tb Z P) F & Y ~: subst_tt Z P U) :=
        okt.typ ih' (wft_subst_tb h2 hP (ok_from_okt ih')) (hd h3)
      exact this

/-! ## Environment is unchanged by substitution for a fresh name -/

theorem notin_fv_tt_open {Y X : Atom} {T : typ} (h : X ∉ fv_tt (open_tt T (.fvar Y))) :
    X ∉ fv_tt T := by
  unfold open_tt at h
  generalize 0 = k at h
  induction T generalizing k with
  | top => simp
  | bvar J => simp
  | fvar Z => simpa using h
  | arrow T1 T2 ih1 ih2 =>
    simp only [open_tt_rec, fv_tt, Finset.mem_union, not_or] at h ⊢
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | all T1 T2 ih1 ih2 =>
    simp only [open_tt_rec, fv_tt, Finset.mem_union, not_or] at h ⊢
    exact ⟨ih1 k h.1, ih2 (k + 1) h.2⟩

theorem notin_fv_wf {E : env bind} {X : Atom} {T : typ} (h : wft E T) (hX : X ∉ dom E) :
    X ∉ fv_tt T := by
  induction h with
  | top => simp
  | var hb =>
    simp only [fv_tt, Finset.mem_singleton]
    rintro rfl
    exact hX (binds_dom hb)
  | arrow _ _ ih1 ih2 =>
    simp only [fv_tt, Finset.mem_union, not_or]
    exact ⟨ih1 hX, ih2 hX⟩
  | @all E T1 T2 L _ _ ih1 ih2 =>
    obtain ⟨Y, hY⟩ := exists_fresh (L ∪ {X})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hY
    simp only [fv_tt, Finset.mem_union, not_or]
    refine ⟨ih1 hX, notin_fv_tt_open (Y := Y) (ih2 Y hY.1 ?_)⟩
    simp only [concat_single, dom_cons, Finset.mem_insert, not_or]
    exact ⟨fun e => hY.2 e.symm, hX⟩

theorem map_subst_tb_id {G : env bind} {Z : Atom} (P : typ) (h : okt G) (hZ : Z ∉ dom G) :
    G = map (subst_tb Z P) G := by
  induction h with
  | empty => rfl
  | @sub E X T _ hw _ ih =>
    simp only [concat_single, dom_cons, Finset.mem_insert, not_or] at hZ
    have h1 := ih hZ.2
    have h2 := subst_tt_fresh (U := P) (notin_fv_wf hw hZ.2)
    simp only [map, concat_single, List.map_cons, subst_tb, h2] at h1 ⊢
    rw [← h1]
  | @typ E X T _ hw _ ih =>
    simp only [concat_single, dom_cons, Finset.mem_insert, not_or] at hZ
    have h1 := ih hZ.2
    have h2 := subst_tt_fresh (U := P) (notin_fv_wf hw hZ.2)
    simp only [map, concat_single, List.map_cons, subst_tb, h2] at h1 ⊢
    rw [← h1]

/-! ## Regularity of relations -/

/-- Subtyping holds only between types well formed in a well-formed environment. -/
theorem sub_regular {E : env bind} {S T : typ} (h : sub E S T) :
    okt E ∧ wft E S ∧ wft E T := by
  induction h with
  | top hok hw => exact ⟨hok, hw, wft.top⟩
  | refl_tvar hok hw => exact ⟨hok, hw, hw⟩
  | trans_tvar hb _ ih => exact ⟨ih.1, wft.var hb, ih.2.2⟩
  | arrow _ _ ih1 ih2 => exact ⟨ih1.1, wft.arrow ih1.2.2 ih2.2.1, wft.arrow ih1.2.1 ih2.2.2⟩
  | @all E S1 S2 T1 T2 L _ _ ih1 ih2 =>
    refine ⟨ih1.1, wft.all (L ∪ dom E) ih1.2.2 fun X hX => ?_,
      wft.all L ih1.2.1 fun X hX => (ih2 X hX).2.2⟩
    simp only [Finset.mem_union, not_or] at hX
    exact wft_narrow (V := T1) (F := []) (ih2 X hX.1).2.1 (ok_push (ok_from_okt ih1.1) hX.2)

/-- A typing judgment holds only for a well-formed environment, a locally closed term, and a
well-formed type. -/
theorem typing_regular {E : env bind} {e : trm} {T : typ} (h : typing E e T) :
    okt E ∧ term e ∧ wft E T := by
  induction h with
  | var hok hb => exact ⟨hok, term.var _, wft_from_env_has_typ hok hb⟩
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh L
    obtain ⟨hok, hw, _⟩ := okt_push_typ_inv (ih x hx).1
    exact ⟨hok, term.abs L (wft_type hw) fun y hy => (ih y hy).2.1,
      wft.arrow hw (wft_strengthen (F := []) (ih x hx).2.2)⟩
  | app _ _ ih1 ih2 =>
    refine ⟨ih1.1, term.app ih1.2.1 ih2.2.1, ?_⟩
    cases ih1.2.2 with
    | arrow _ h => exact h
  | tabs L _ ih =>
    obtain ⟨X, hX⟩ := exists_fresh L
    obtain ⟨hok, hw, _⟩ := okt_push_sub_inv (ih X hX).1
    exact ⟨hok, term.tabs L (wft_type hw) fun Y hY => (ih Y hY).2.1,
      wft.all L hw fun Y hY => (ih Y hY).2.2⟩
  | tapp _ hs ih =>
    obtain ⟨_, hT, _⟩ := sub_regular hs
    exact ⟨ih.1, term.tapp ih.2.1 (wft_type hT), wft_open (ok_from_okt ih.1) ih.2.2 hT⟩
  | sub _ hs ih => exact ⟨ih.1, ih.2.1, (sub_regular hs).2.2⟩

theorem value_regular {t : trm} (h : value t) : term t := by
  cases h with
  | abs h => exact h
  | tabs h => exact h

theorem red_regular {t t' : trm} (h : red t t') : term t ∧ term t' := by
  induction h with
  | app_1 h2 _ ih => exact ⟨term.app ih.1 h2, term.app ih.2 h2⟩
  | app_2 hv _ ih => exact ⟨term.app (value_regular hv) ih.1, term.app (value_regular hv) ih.2⟩
  | tapp hV _ ih => exact ⟨term.tapp ih.1 hV, term.tapp ih.2 hV⟩
  | @abs V e1 v2 h1 hv =>
    refine ⟨term.app h1 (value_regular hv), ?_⟩
    cases h1 with
    | abs L _ he =>
      obtain ⟨y, hy⟩ := exists_fresh (L ∪ fv_ee e1)
      simp only [Finset.mem_union, not_or] at hy
      rw [subst_ee_intro hy.2 (value_regular hv)]
      exact subst_ee_term y (he y hy.1) (value_regular hv)
  | @tabs V1 e1 V2 h1 hV =>
    refine ⟨term.tapp h1 hV, ?_⟩
    cases h1 with
    | tabs L _ he =>
      obtain ⟨Y, hY⟩ := exists_fresh (L ∪ fv_te e1)
      simp only [Finset.mem_union, not_or] at hY
      rw [subst_te_intro hY.2 hV]
      exact subst_te_term Y (he Y hY.1) hV

end LN.Fsub
