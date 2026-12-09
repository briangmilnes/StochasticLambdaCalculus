/-
Safety for the simply-typed λ-calculus with datatypes: free variables, substitution, iterated
substitution, the properties of opening and substitution, and the regularity lemmas. Arthur's
counterpart is `ln/STLC_Data_Infrastructure.v` (Charguéraud, July 2007).

Definitions:

| # | Arthur (Rocq)                  | Lean                                  |
| - | ------------------------------ | ------------------------------------- |
| 1 | `fv`                           | `fv : trm → Finset Atom`              |
| 2 | `fv_list`                      | `fv_list : List trm → Finset Atom`    |
| 3 | `subst z u t`, `[z ~> u] t`    | `subst z u t`                         |
| 4 | `substs zs us t`               | `substs zs us t`                      |
| 5 | `terms` (TLC `list_for_n term`) | `terms n ts`                         |
| 6 | `typings`                      | `typings E ts Us`                     |
| 7 | `gather_vars`, `pick_fresh`, `pick_freshes`, `apply_fresh`, `Hint`, `simpl_env` | not needed: Lean proofs name the cofinite set explicitly (no custom tactics, user decision) |

Lemmas (26):

| #  | Arthur (Rocq)            | Lean                     | Note |
| -- | ------------------------ | ------------------------ | ---- |
| 1  | `trm_def_fresh`          | `trm_def_fresh`          | |
| 2  | `fv_list_map`            | `fv_list_map`            | Arthur's name; the statement is about `++` |
| 3  | `typings_concat`         | `typings_concat`         | |
| 4  | `open_rec_term_core`     | `open_rec_term_core`     | |
| 5  | `open_rec_term`          | `open_rec_term`          | |
| 6  | `subst_fresh`            | `subst_fresh`            | |
| 7  | `subst_fresh_list`       | `subst_fresh_list`       | |
| 8  | `subst_fresh_trm_fvars`  | `subst_fresh_trm_fvars`  | `fresh {z} (length xs) xs` generalized to `fresh_names {z} n xs` |
| 9  | `substs_fresh`           | `substs_fresh`           | |
| 10 | `subst_open`             | `subst_open`             | proved at every level by `subst_opens_rec` |
| 11 | `subst_open_vars`        | `subst_open_vars`        | `fresh {x} (length ys) ys` generalized to `fresh_names {x} n ys` |
| 12 | `substs_intro_ind`       | `substs_intro_ind`       | hypotheses `terms (length xs) us`, `terms (length vs) vs` weakened to `us.length = xs.length`: the proof substitutes by `subst_opens_rec_mid`, which needs no local closure |
| 13 | `substs_intro`           | `substs_intro`           | `length xs` written `n` |
| 14 | `subst_term`             | `subst_term`             | |
| 15 | `substs_terms`           | `substs_terms`           | |
| 16 | `term_abs_to_body`       | `term_abs_to_body`       | |
| 17 | `body_to_term_abs`       | `body_to_term_abs`       | |
| 18 | `term_fix_to_body`       | `term_fix_to_body`       | |
| 19 | `body_to_term_fix`       | `body_to_term_fix`       | |
| 20 | `term_match_to_body`     | `term_match_to_body`     | |
| 21 | `body_to_term_match`     | `body_to_term_match`     | |
| 22 | `open_terms`             | `open_terms`             | |
| 23 | `pat_match_terms`        | `pat_match_terms`        | |
| 24 | `typing_regular`         | `typing_regular`         | |
| 25 | `value_regular`          | `value_regular`          | |
| 26 | `red_regular`            | `red_regular`            | |

Extra theorems, not in Arthur's file: the `HOIST` lemmas on `fresh_names` (`fresh_names_one`,
`fresh_names_two`, `fresh_names_cons`, `fresh_names_mono`, `fresh_names_union`,
`exists_fresh_names_two`), `fv_list_trm_fvars`, `not_mem_fv_getD`, the level-`k` helpers
`subst_opens_rec` and `subst_opens_rec_mid`.

Arthur's `open_rec_term_core` route (paper §3.8) is followed for `open_rec_term`.
-/
import LocallyNameless.Models.STLC_Data.STLC_Data_Definitions

namespace LN.STLC_Data

open trm

/-! ## HOIST: to LibVar.lean

Lemmas on TLC's `fresh L n xs` (`fresh_names`). -/

theorem fresh_names_one {L : Finset Atom} {x : Atom} : fresh_names L 1 [x] ↔ x ∉ L := by
  simp [fresh_names]

theorem fresh_names_two {L : Finset Atom} {x f : Atom} :
    fresh_names L 2 [x, f] ↔ x ∉ L ∧ f ∉ L ∧ x ≠ f := by
  simp [fresh_names]
  tauto

/-- TLC's `fresh L (S n) (x :: xs)` unfolds to `x ∉ L` and `fresh (L ∪ {x}) n xs`. -/
theorem fresh_names_cons {L : Finset Atom} {n : ℕ} {x : Atom} {xs : List Atom}
    (h : fresh_names L (n + 1) (x :: xs)) : x ∉ L ∧ x ∉ xs ∧ fresh_names L n xs := by
  obtain ⟨hl, hnd, hout⟩ := h
  rw [List.nodup_cons] at hnd
  exact ⟨hout x (List.mem_cons_self ..), hnd.1,
    ⟨by simpa using hl, hnd.2, fun y hy => hout y (List.mem_cons_of_mem _ hy)⟩⟩

theorem fresh_names_mono {L M : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names L n xs) (hML : M ⊆ L) : fresh_names M n xs :=
  ⟨h.1, h.2.1, fun x hx hM => h.2.2 x hx (hML hM)⟩

theorem fresh_names_union {L M : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names (L ∪ M) n xs) : fresh_names L n xs ∧ fresh_names M n xs :=
  ⟨fresh_names_mono h Finset.subset_union_left, fresh_names_mono h Finset.subset_union_right⟩

theorem exists_fresh_names_two (L : Finset Atom) : ∃ x f, fresh_names L 2 [x, f] := by
  obtain ⟨xs, h⟩ := exists_fresh_names L 2
  have hl := h.1
  rcases xs with _ | ⟨x, _ | ⟨f, _ | ⟨y, ys⟩⟩⟩
  · simp at hl
  · simp at hl
  · exact ⟨x, f, h⟩
  · simp at hl

/-! ## Additional definitions used in the proofs -/

/-- Free variables of a term. -/
@[simp] def fv : trm → Finset Atom
  | bvar _ _       => ∅
  | fvar x         => {x}
  | .abs t1        => fv t1
  | .fix t1        => fv t1
  | .match t1 _ e t2 => fv t1 ∪ fv e ∪ fv t2
  | app t1 t2      => fv t1 ∪ fv t2
  | .unit          => ∅
  | pair t1 t2     => fv t1 ∪ fv t2
  | inj1 t1        => fv t1
  | inj2 t1        => fv t1

/-- Free variables of a list of terms (`fold_right`). -/
@[simp] def fv_list : List trm → Finset Atom
  | []      => ∅
  | t :: ts => fv t ∪ fv_list ts

theorem trm_def_fresh : fv trm_def = ∅ := rfl

/-- `[z ~> u] t`. -/
@[simp] def subst (z : Atom) (u : trm) : trm → trm
  | bvar i j       => bvar i j
  | fvar x         => if x = z then u else fvar x
  | .abs t1        => abs (subst z u t1)
  | .fix t1        => fix (subst z u t1)
  | .match t1 p e t2 => .match (subst z u t1) p (subst z u e) (subst z u t2)
  | app t1 t2      => app (subst z u t1) (subst z u t2)
  | .unit          => unit
  | pair t1 t2     => pair (subst z u t1) (subst z u t2)
  | inj1 t1        => inj1 (subst z u t1)
  | inj2 t1        => inj2 (subst z u t1)

/-- Iterated substitution: `[z₁ ~> u₁]` first, then `[z₂ ~> u₂]`, …; stops at the shorter list. -/
def substs : List Atom → List trm → trm → trm
  | z :: zs, u :: us, t => substs zs us (subst z u t)
  | _, _, t => t

/-- TLC `list_for_n term n ts`: `ts` is a list of `n` locally closed terms. -/
def terms (n : ℕ) (ts : List trm) : Prop := ts.length = n ∧ ∀ t ∈ ts, lc t

/-- Iterated typing: `ts` and `Us` have the same length and `E ⊢ tᵢ : Uᵢ`. -/
inductive typings (E : env typ) : List trm → List typ → Prop
  | nil : typings E [] []
  | cons {ts : List trm} {Us : List typ} {t : trm} {U : typ} :
      typings E ts Us → typing E t U → typings E (t :: ts) (U :: Us)

/-! ## Properties of iterated operators -/

theorem fv_list_map (ts1 ts2 : List trm) : fv_list (ts1 ++ ts2) = fv_list ts1 ∪ fv_list ts2 := by
  induction ts1 with
  | nil => simp
  | cons t ts ih => simp [ih, Finset.union_assoc]

theorem typings_concat {E : env typ} {ts1 ts2 : List trm} {Us1 Us2 : List typ}
    (h1 : typings E ts1 Us1) (h2 : typings E ts2 Us2) : typings E (ts1 ++ ts2) (Us1 ++ Us2) := by
  induction h1 with
  | nil => exact h2
  | cons _ ht ih => exact typings.cons ih ht

theorem fv_list_trm_fvars (xs : List Atom) : fv_list (trm_fvars xs) = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trm_fvars, List.map_cons, fv_list, fv] at ih ⊢
    rw [ih, List.toFinset_cons, Finset.insert_eq]

theorem not_mem_fv_getD {a : Atom} :
    ∀ (l : List trm) (j : ℕ), a ∉ fv_list l → a ∉ fv (l.getD j trm_def)
  | [], _, _ => by simp [trm_def]
  | t :: _, 0, h => by simp only [fv_list, Finset.mem_union, not_or] at h; simpa using h.1
  | _ :: l, j + 1, h => by
    simp only [fv_list, Finset.mem_union, not_or] at h
    simpa using not_mem_fv_getD l j h.2

/-! ## Properties of substitution -/

/-- Opening at `i` is the identity on a term that opening at `j ≠ i` made invariant. -/
theorem open_rec_term_core (t : trm) {j : ℕ} {v : List trm} {i : ℕ} {u : List trm}
    (hij : i ≠ j) (h : opens_rec j v t = opens_rec i u (opens_rec j v t)) :
    t = opens_rec i u t := by
  induction t generalizing i j with
  | bvar n m =>
    by_cases hn : j = n
    · subst hn; simp [hij]
    · simpa [hn] using h
  | fvar y => rfl
  | abs t ih =>
    simp only [opens_rec, abs.injEq] at h ⊢
    exact ih (by omega) h
  | fix t ih =>
    simp only [opens_rec, fix.injEq] at h ⊢
    exact ih (by omega) h
  | «match» t1 p e t2 ih1 ihe ih2 =>
    simp only [opens_rec, trm.match.injEq, true_and] at h ⊢
    exact ⟨ih1 hij h.1, ihe (by omega) h.2.1, ih2 (by omega) h.2.2⟩
  | app t1 t2 ih1 ih2 =>
    simp only [opens_rec, app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | unit => rfl
  | pair t1 t2 ih1 ih2 =>
    simp only [opens_rec, pair.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | inj1 t ih =>
    simp only [opens_rec, inj1.injEq] at h ⊢
    exact ih hij h
  | inj2 t ih =>
    simp only [opens_rec, inj2.injEq] at h ⊢
    exact ih hij h

/-- Opening is the identity on a locally closed term. -/
theorem open_rec_term {t : trm} (u : List trm) (h : lc t) : ∀ k, t = opens_rec k u t := by
  induction h with
  | var x => intro k; rfl
  | @abs t L _ ih =>
    intro k
    have hx := fresh_names_one.2 (fresh_not_mem L)
    have K := ih _ hx (k + 1)
    simp only [hpow_eq_opens, opens] at K
    simp only [opens_rec, abs.injEq]
    exact open_rec_term_core t (by omega) K
  | @fix t L _ ih =>
    intro k
    obtain ⟨x, f, hxf⟩ := exists_fresh_names_two L
    have K := ih x f hxf (k + 1)
    simp only [hpow_eq_opens, opens] at K
    simp only [opens_rec, fix.injEq]
    exact open_rec_term_core t (by omega) K
  | app _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]
  | @«match» t1 p e t2 L _ _ _ ih1 ihe ih2 =>
    intro k
    obtain ⟨xs, hxs⟩ := exists_fresh_names L (pat_arity p)
    have K := ihe xs hxs (k + 1)
    simp only [hpow_eq_opens, opens] at K
    simp only [opens_rec]
    rw [← ih1 k, ← ih2 (k + 1), ← open_rec_term_core e (by omega) K]
  | unit => intro k; rfl
  | pair _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]
  | inj1 _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | inj2 _ ih => intro k; simp only [opens_rec]; rw [← ih k]

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh {x : Atom} {u : trm} {t : trm} (h : x ∉ fv t) : subst x u t = t := by
  induction t with
  | bvar i j => rfl
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | abs t ih => simp [ih (by simpa using h)]
  | fix t ih => simp [ih (by simpa using h)]
  | «match» t1 p e t2 ih1 ihe ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1.1, ihe h.1.2, ih2 h.2]
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | unit => rfl
  | pair t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [ih1 h.1, ih2 h.2]
  | inj1 t ih => simp [ih (by simpa using h)]
  | inj2 t ih => simp [ih (by simpa using h)]

theorem subst_fresh_list (z : Atom) (u : trm) {ts : List trm} (h : z ∉ fv_list ts) :
    ts = ts.map (subst z u) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [fv_list, Finset.mem_union, not_or] at h
    simp only [List.map_cons, subst_fresh h.1, ← ih h.2]

theorem subst_fresh_trm_fvars (z : Atom) (u : trm) {n : ℕ} {xs : List Atom}
    (h : fresh_names {z} n xs) : trm_fvars xs = (trm_fvars xs).map (subst z u) := by
  apply subst_fresh_list
  rw [fv_list_trm_fvars, List.mem_toFinset]
  exact fun hz => h.2.2 z hz (Finset.mem_singleton_self z)

theorem substs_fresh : ∀ (xs : List Atom) (us : List trm) (t : trm),
    fresh_names (fv t) xs.length xs → substs xs us t = t
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, u :: us, t, h => by
    obtain ⟨hx, _, hxs⟩ := fresh_names_cons h
    show substs xs us (subst x u t) = t
    rw [subst_fresh hx, substs_fresh xs us t hxs]

/-- Substitution distributes over opening, at every level. -/
theorem subst_opens_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (vs : List trm) (t : trm) :
    subst x u (opens_rec k vs t) = opens_rec k (vs.map (subst x u)) (subst x u t) := by
  induction t generalizing k with
  | bvar i j =>
    by_cases hi : k = i
    · simp only [opens_rec, hi, ↓reduceIte, subst, trm_nth]
      exact (List.getD_map vs trm_def (subst x u)).symm
    · simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_rec_term _ hu]
  | abs t ih => simp [ih (k + 1)]
  | fix t ih => simp [ih (k + 1)]
  | «match» t1 p e t2 ih1 ihe ih2 => simp [ih1 k, ihe (k + 1), ih2 (k + 1)]
  | app t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | unit => rfl
  | pair t1 t2 ih1 ih2 => simp [ih1 k, ih2 k]
  | inj1 t ih => simp [ih k]
  | inj2 t ih => simp [ih k]

/-- `[x ~> u](t1 ^^ t2) = ([x ~> u]t1) ^^ (map (subst x u) t2)`. -/
theorem subst_open {x : Atom} {u : trm} (hu : lc u) (t1 : trm) (t2 : List trm) :
    subst x u (t1 ^ t2) = subst x u t1 ^ t2.map (subst x u) :=
  subst_opens_rec 0 hu t2 t1

/-- Substitution and opening with names distinct from `x` commute. -/
theorem subst_open_vars {x : Atom} {n : ℕ} {ys : List Atom} {u : trm} (t : trm)
    (hfr : fresh_names {x} n ys) (hu : lc u) :
    subst x u t ^ trm_fvars ys = subst x u (t ^ trm_fvars ys) := by
  rw [subst_open hu, ← subst_fresh_trm_fvars x u hfr]

/-- Substituting `u` for a fresh `a` placed at one position of the opening list. -/
theorem subst_opens_rec_mid (k : ℕ) {a : Atom} (u : trm) (vs ws : List trm) (t : trm)
    (ht : a ∉ fv t) (hvs : a ∉ fv_list vs) (hws : a ∉ fv_list ws) :
    subst a u (opens_rec k (vs ++ fvar a :: ws) t) = opens_rec k (vs ++ u :: ws) t := by
  induction t generalizing k with
  | bvar i j =>
    by_cases hki : k = i
    · simp only [opens_rec, hki, ↓reduceIte, trm_nth]
      rcases Nat.lt_or_ge j vs.length with hj | hj
      · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj]
        exact subst_fresh (not_mem_fv_getD vs j hvs)
      · rw [List.getD_append_right _ _ _ _ hj, List.getD_append_right _ _ _ _ hj]
        rcases j - vs.length with _ | m
        · simp
        · simp only [List.getD_cons_succ]
          exact subst_fresh (not_mem_fv_getD ws m hws)
    · simp [hki]
  | fvar y =>
    have : y ≠ a := fun e => ht (by simp [e])
    simp [this]
  | abs t ih => simp [ih (k + 1) (by simpa using ht)]
  | fix t ih => simp [ih (k + 1) (by simpa using ht)]
  | «match» t1 p e t2 ih1 ihe ih2 =>
    simp only [fv, Finset.mem_union, not_or] at ht
    simp [ih1 k ht.1.1, ihe (k + 1) ht.1.2, ih2 (k + 1) ht.2]
  | app t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at ht
    simp [ih1 k ht.1, ih2 k ht.2]
  | unit => rfl
  | pair t1 t2 ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at ht
    simp [ih1 k ht.1, ih2 k ht.2]
  | inj1 t ih => simp [ih k (by simpa using ht)]
  | inj2 t ih => simp [ih k (by simpa using ht)]

/-- Opening with `vs ++ us` is opening with `vs ++ xs` followed by substituting `us` for the
fresh names `xs`. -/
theorem substs_intro_ind (t : trm) : ∀ (xs : List Atom) (us vs : List trm),
    fresh_names (fv t ∪ fv_list vs ∪ fv_list us) xs.length xs → us.length = xs.length →
    t ^ (vs ++ us) = substs xs us (t ^ (vs ++ trm_fvars xs))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | a :: xs, u :: us, vs, hfr, hl => by
    obtain ⟨ha, haxs, hxs⟩ := fresh_names_cons hfr
    simp only [fv_list, Finset.mem_union, not_or] at ha
    have haxs' : a ∉ fv_list (trm_fvars xs) := by
      rw [fv_list_trm_fvars, List.mem_toFinset]; exact haxs
    have key : subst a u (t ^ (vs ++ trm_fvars (a :: xs))) =
        t ^ ((vs ++ [u]) ++ trm_fvars xs) := by
      simp only [hpow_eq_opens, opens, trm_fvars, List.map_cons, List.append_assoc,
        List.singleton_append]
      exact subst_opens_rec_mid 0 u vs _ t ha.1.1 ha.1.2 haxs'
    have hfr' : fresh_names (fv t ∪ fv_list (vs ++ [u]) ∪ fv_list us) xs.length xs := by
      refine fresh_names_mono hxs fun y hy => ?_
      simp only [fv_list_map, fv_list, Finset.union_empty, Finset.mem_union] at hy ⊢
      tauto
    show _ = substs xs us (subst a u _)
    rw [key, ← substs_intro_ind t xs us (vs ++ [u]) hfr' (by simpa using hl),
      List.append_assoc, List.singleton_append]

/-- `t ^^ us = substs xs us (t ^ xs)` for fresh names `xs`. -/
theorem substs_intro (xs : List Atom) (t : trm) (us : List trm) {n : ℕ}
    (hfr : fresh_names (fv t ∪ fv_list us) n xs) (hus : terms n us) :
    t ^ us = substs xs us (t ^ trm_fvars xs) := by
  have hl : xs.length = n := hfr.1
  have K := substs_intro_ind t xs us [] (fresh_names_mono (hl ▸ hfr) (by simp))
    (hus.1.trans hl.symm)
  simpa using K

/-! ## Terms are stable through substitutions -/

theorem subst_term {t : trm} {z : Atom} {u : trm} (hu : lc u) (ht : lc t) :
    lc (subst z u t) := by
  induction ht with
  | var y => by_cases hy : y = z <;> simp [hy, hu, lc.var]
  | @abs t L _ ih =>
    refine lc.abs (L ∪ {z}) fun x hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    rw [subst_open_vars t h2 hu]
    exact ih x h1
  | @fix t L _ ih =>
    refine lc.fix (L ∪ {z}) fun x f hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    rw [subst_open_vars t h2 hu]
    exact ih x f h1
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | @«match» t1 p e t2 L _ _ _ ih1 ihe ih2 =>
    refine lc.match (L ∪ {z}) ih1 (fun xs hx => ?_) ih2
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    rw [subst_open_vars e h2 hu]
    exact ihe xs h1
  | unit => exact lc.unit
  | pair _ _ ih1 ih2 => exact lc.pair ih1 ih2
  | inj1 _ ih => exact lc.inj1 ih
  | inj2 _ ih => exact lc.inj2 ih

theorem substs_terms : ∀ (xs : List Atom) (us : List trm) (t : trm),
    terms xs.length us → lc t → lc (substs xs us t)
  | [], _, _, _, ht => ht
  | _ :: _, [], _, _, ht => ht
  | x :: xs, u :: us, t, hus, ht => by
    have hu : lc u := hus.2 u (List.mem_cons_self ..)
    exact substs_terms xs us (subst x u t)
      ⟨by simpa using hus.1, fun v hv => hus.2 v (List.mem_cons_of_mem _ hv)⟩ (subst_term hu ht)

/-! ## Terms are stable through open -/

theorem term_abs_to_body {t1 : trm} (h : lc (abs t1)) : bodys 1 t1 := by
  cases h with
  | abs L h =>
    refine ⟨L, fun xs hxs => ?_⟩
    have hl := hxs.1
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at hl
    · exact h x hxs
    · simp at hl

theorem body_to_term_abs {t1 : trm} (h : bodys 1 t1) : lc (abs t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.abs L fun x hx => h [x] hx

theorem term_fix_to_body {t1 : trm} (h : lc (fix t1)) : bodys 2 t1 := by
  cases h with
  | fix L h =>
    refine ⟨L, fun xs hxs => ?_⟩
    have hl := hxs.1
    rcases xs with _ | ⟨x, _ | ⟨f, _ | ⟨y, ys⟩⟩⟩
    · simp at hl
    · simp at hl
    · exact h x f hxs
    · simp at hl

theorem body_to_term_fix {t1 : trm} (h : bodys 2 t1) : lc (fix t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.fix L fun x f hxf => h [x, f] hxf

theorem term_match_to_body {t1 t2 e : trm} {p : pat} (h : lc (.match t1 p e t2)) :
    bodys (pat_arity p) e := by
  cases h with
  | «match» L _ he _ => exact ⟨L, he⟩

theorem body_to_term_match {t1 t2 e : trm} {p : pat} (h1 : lc t1) (h2 : lc t2)
    (hb : bodys (pat_arity p) e) : lc (.match t1 p e t2) := by
  obtain ⟨L, h⟩ := hb
  exact lc.match L h1 h h2

/-- Opening a body with a list of terms of the right length gives a term. -/
theorem open_terms (t : trm) (us : List trm) (hb : bodys us.length t) (hus : terms us.length us) :
    lc (t ^ us) := by
  obtain ⟨L, h⟩ := hb
  obtain ⟨xs, hxs⟩ := exists_fresh_names (L ∪ (fv t ∪ fv_list us)) us.length
  obtain ⟨h1, h2⟩ := fresh_names_union hxs
  have hl : xs.length = us.length := hxs.1
  rw [substs_intro xs t us h2 hus]
  exact substs_terms xs us _ (hl ▸ hus) (h xs h1)

/-- The matching function returns a list of `pat_arity p` locally closed terms. -/
theorem pat_match_terms (p : pat) {t : trm} {ts : List trm} (h : pat_match p t = some ts)
    (ht : lc t) : terms (pat_arity p) ts := by
  induction p generalizing t ts with
  | bvar =>
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simpa using ht⟩
  | wild =>
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | unit =>
    cases t <;> simp only [pat_match, Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | pair p1 p2 ih1 ih2 =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    rename_i t1 t2
    cases ht with
    | pair h1 h2 =>
      cases e1 : pat_match p1 t1 <;> cases e2 : pat_match p2 t2 <;>
        simp only [e1, e2, reduceCtorEq, Option.some.injEq] at h
      subst h
      obtain ⟨l1, a1⟩ := ih1 e1 h1
      obtain ⟨l2, a2⟩ := ih2 e2 h2
      refine ⟨by simp [l1, l2], fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact a1 v hv
      · exact a2 v hv
  | inj1 p1 ih =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj1 h1 => exact ih h h1
  | inj2 p1 ih =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj2 h1 => exact ih h h1

/-! ## Regularity of relations -/

/-- A typing judgment holds only for a well-formed environment and a locally closed term. -/
theorem typing_regular {E : env typ} {t : trm} {T : typ} (h : typing E t T) : ok E ∧ lc t := by
  induction h with
  | var hok _ => exact ⟨hok, lc.var _⟩
  | abs L _ ih =>
    have hx := fresh_names_one.2 (fresh_not_mem L)
    exact ⟨(ok_push_inv (ih _ hx).1).1, lc.abs L fun y hy => (ih y hy).2⟩
  | fix L _ ih =>
    obtain ⟨x, f, hxf⟩ := exists_fresh_names_two L
    exact ⟨(ok_push_inv (ok_push_inv (ih x f hxf).1).1).1, lc.fix L fun y g h => (ih y g h).2⟩
  | «match» L _ _ _ _ ih1 ihe ih2 =>
    exact ⟨ih1.1, lc.match L ih1.2 (fun xs hxs => (ihe xs hxs).2) ih2.2⟩
  | app _ _ ih1 ih2 => exact ⟨ih1.1, lc.app ih1.2 ih2.2⟩
  | unit hok => exact ⟨hok, lc.unit⟩
  | pair _ _ ih1 ih2 => exact ⟨ih1.1, lc.pair ih1.2 ih2.2⟩
  | inj1 _ ih => exact ⟨ih.1, lc.inj1 ih.2⟩
  | inj2 _ ih => exact ⟨ih.1, lc.inj2 ih.2⟩

theorem value_regular {t : trm} (h : value t) : lc t := by
  induction h with
  | abs hb => exact body_to_term_abs hb
  | fix hb => exact body_to_term_fix hb
  | unit => exact lc.unit
  | pair _ _ ih1 ih2 => exact lc.pair ih1 ih2
  | inj1 _ ih => exact lc.inj1 ih
  | inj2 _ ih => exact lc.inj2 ih

theorem red_regular {t t' : trm} (h : red t t') : lc t ∧ lc t' := by
  induction h with
  | beta h1 hv =>
    exact ⟨lc.app h1 (value_regular hv),
      open_terms _ [_] (term_abs_to_body h1) ⟨rfl, by simp [value_regular hv]⟩⟩
  | fix h1 hv =>
    exact ⟨lc.app h1 (value_regular hv),
      open_terms _ [_, _] (term_fix_to_body h1) ⟨rfl, by simp [value_regular hv, h1]⟩⟩
  | @match_some ts t1 p e t2 hv hb h2 hm =>
    have K := pat_match_terms p hm (value_regular hv)
    refine ⟨body_to_term_match (value_regular hv) h2 hb, open_terms e ts ?_ ?_⟩
    · rw [K.1]; exact hb
    · rw [K.1]; exact K
  | match_none hv hb h2 _ => exact ⟨body_to_term_match (value_regular hv) h2 hb, h2⟩
  | app_1 _ h2 ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 hv _ ih => exact ⟨lc.app (value_regular hv) ih.1, lc.app (value_regular hv) ih.2⟩
  | match_t1 _ hb h2 ih =>
    exact ⟨body_to_term_match ih.1 h2 hb, body_to_term_match ih.2 h2 hb⟩
  | pair_1 _ h2 ih => exact ⟨lc.pair ih.1 h2, lc.pair ih.2 h2⟩
  | pair_2 hv _ ih => exact ⟨lc.pair (value_regular hv) ih.1, lc.pair (value_regular hv) ih.2⟩
  | inj1_1 _ ih => exact ⟨lc.inj1 ih.1, lc.inj1 ih.2⟩
  | inj2_1 _ ih => exact ⟨lc.inj2 ih.1, lc.inj2 ih.2⟩

end LN.STLC_Data
