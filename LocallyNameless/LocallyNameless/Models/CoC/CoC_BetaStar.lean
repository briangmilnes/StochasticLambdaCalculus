/-
The Calculus of Constructions: properties of `beta` and `beta star`. The counterpart in
Charguéraud's Rocq development is `ln/CoC_BetaStar.v` (April 2007; 172 lines, 14 lemmas). The proofs follow
`Models/Lambda/Lambda_ChurchRosser.lean`, with the extra cases for sorts and the two
positions of each binder.

The Rocq `beta star` is `star_ lc beta` (`LibRelation.lean`).

| #  | Rocq                     | Lean                     | Note |
| -- | ------------------------ | ------------------------ | ---- |
| 1  | `red_all_to_out`         | `red_all_to_out`         | |
| 2  | `red_out_to_rename`      | `red_out_to_rename`      | |
| 3  | `red_all_to_through`     | `red_all_to_through`     | hypothesis `red_regular R` kept but unused (`_hreg`): `subst_intro` needs no `term u` |
| 4  | `beta_red_out`           | `beta_red_out`           | |
| 5  | `beta_red_rename`        | `beta_red_rename`        | |
| 6  | `beta_star_app1`         | `beta_star_app1`         | |
| 7  | `beta_star_app2`         | `beta_star_app2`         | |
| 8  | `beta_star_abs1`         | `beta_star_abs1`         | |
| 9  | `beta_star_prod1`        | `beta_star_prod1`        | |
| 10 | `beta_star_abs2`         | `beta_star_abs2`         | its inner induction (`gen_eq`) is `beta_star_abs2_core` |
| 11 | `beta_star_prod2`        | `beta_star_prod2`        | its inner induction is `beta_star_prod2_core` |
| 12 | `beta_star_red_in`       | `beta_star_red_in`       | |
| 13 | `beta_star_red_all`      | `beta_star_red_all`      | |
| 14 | `beta_star_red_through`  | `beta_star_red_through`  | |
-/
import LocallyNameless.Models.CoC.CoC_Infrastructure

namespace LN.CoC

open trm

/-! ## Generalities on relations -/

theorem red_all_to_out {R : Relation trm} (hall : red_all R) (hrefl : red_refl R) :
    red_out R :=
  fun x u _ _ hu h => hall x _ _ h u u (hrefl u hu)

theorem red_out_to_rename {R : Relation trm} (hout : red_out R) : red_rename R := by
  intro x t t' y ht ht' h
  rw [subst_intro (fvar y) ht, subst_intro (fvar y) ht']
  exact hout x (fvar y) _ _ (lc.var y) h

theorem red_all_to_through {R : Relation trm} (_hreg : red_regular R) (hall : red_all R) :
    red_through R := by
  intro x t1 t2 u1 u2 ht1 hu1 h1 h2
  rw [subst_intro t2 ht1, subst_intro u2 hu1]
  exact hall x _ _ h1 t2 u2 h2

/-! ## Properties of the beta relation -/

theorem beta_red_out : red_out beta := by
  intro x u t t' hu h
  induction h with
  | @red t1 t2 u0 h1 h2 =>
    rw [subst_open hu]
    exact beta.red (subst_term (t := .abs t1 t2) hu h1) (subst_term hu h2)
  | app1 h2 _ ih => exact beta.app1 (subst_term hu h2) ih
  | app2 h1 _ ih => exact beta.app2 (subst_term hu h1) ih
  | abs1 hb _ ih => exact beta.abs1 (body_subst hu hb) ih
  | @abs2 t1 t2 t2' L h1 _ ih =>
    refine beta.abs2 (L ∪ {x}) (subst_term hu h1) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hu, subst_open_var t2' hy.2 hu]
    exact ih y hy.1
  | prod1 hb _ ih => exact beta.prod1 (body_subst hu hb) ih
  | @prod2 t1 t2 t2' L h1 _ ih =>
    refine beta.prod2 (L ∪ {x}) (subst_term hu h1) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hu, subst_open_var t2' hy.2 hu]
    exact ih y hy.1

theorem beta_red_rename : red_rename beta := red_out_to_rename beta_red_out

/-! ## Properties of the beta star relation -/

theorem beta_star_app1 {t1 t1' t2 : trm} (h : star_ lc beta t1 t1') (ht2 : lc t2) :
    star_ lc beta (app t1 t2) (app t1' t2) := by
  induction h with
  | refl h => exact star_.refl (lc.app h ht2)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.app1 ht2 h)

theorem beta_star_app2 {t1 t2 t2' : trm} (h : star_ lc beta t2 t2') (ht1 : lc t1) :
    star_ lc beta (app t1 t2) (app t1 t2') := by
  induction h with
  | refl h => exact star_.refl (lc.app ht1 h)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.app2 ht1 h)

theorem beta_star_abs1 {t1 t1' t2 : trm} (h : star_ lc beta t1 t1') (ht2 : body t2) :
    star_ lc beta (.abs t1 t2) (.abs t1' t2) := by
  induction h with
  | refl h => exact star_.refl (term_abs_prove h ht2)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.abs1 ht2 h)

theorem beta_star_prod1 {t1 t1' t2 : trm} (h : star_ lc beta t1 t1') (ht2 : body t2) :
    star_ lc beta (.prod t1 t2) (.prod t1' t2) := by
  induction h with
  | refl h => exact star_.refl (term_prod_prove h ht2)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.prod1 ht2 h)

/-- The induction inside the Rocq proof of `beta_star_abs2`, on a `beta star` derivation between two
openings of bodies by one fresh `x`. -/
theorem beta_star_abs2_core {t1 : trm} (ht1 : lc t1) {x : Atom} {u u' : trm}
    (h : star_ lc beta u u') :
    ∀ t2 t2', x ∉ fv t2 → x ∉ fv t2' → body t2 → body t2' →
      u = t2 ^ fvar x → u' = t2' ^ fvar x → star_ lc beta (.abs t1 t2) (.abs t1 t2') := by
  induction h with
  | refl _ =>
    intro t2 t2' h2 h2' hb _ e e'
    obtain rfl := open_var_inj h2 h2' (e.symm.trans e')
    exact star_.refl (term_abs_prove ht1 hb)
  | trans hab _ ih1 ih2 =>
    intro t2 t2' h2 h2' hb hb' e e'
    obtain ⟨w, hw, hbw, hxw⟩ := close_var_spec x (red_regular_beta_star _ _ hab).2
    exact star_.trans (ih1 t2 w h2 hxw hb hbw e hw) (ih2 w t2' hxw h2' hbw hb' hw e')
  | step hb =>
    intro t2 t2' h2 h2' _ _ e e'
    subst e e'
    exact star_.step (beta.abs2 ∅ ht1 fun y _ => beta_red_rename x t2 t2' y h2 h2' hb)

theorem beta_star_abs2 {t1 t2 t2' : trm} (L : Finset Atom) (ht1 : lc t1)
    (h : ∀ x ∉ L, star_ lc beta (t2 ^ fvar x) (t2' ^ fvar x)) :
    star_ lc beta (.abs t1 t2) (.abs t1 t2') := by
  obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t2 ∪ fv t2')
  simp only [Finset.mem_union, not_or] at hx
  have hb : body t2 := ⟨L, fun y hy => (red_regular_beta_star _ _ (h y hy)).1⟩
  have hb' : body t2' := ⟨L, fun y hy => (red_regular_beta_star _ _ (h y hy)).2⟩
  exact beta_star_abs2_core ht1 (h x hx.1.1) t2 t2' hx.1.2 hx.2 hb hb' rfl rfl

/-- The induction inside the Rocq proof of `beta_star_prod2`. -/
theorem beta_star_prod2_core {t1 : trm} (ht1 : lc t1) {x : Atom} {u u' : trm}
    (h : star_ lc beta u u') :
    ∀ t2 t2', x ∉ fv t2 → x ∉ fv t2' → body t2 → body t2' →
      u = t2 ^ fvar x → u' = t2' ^ fvar x → star_ lc beta (.prod t1 t2) (.prod t1 t2') := by
  induction h with
  | refl _ =>
    intro t2 t2' h2 h2' hb _ e e'
    obtain rfl := open_var_inj h2 h2' (e.symm.trans e')
    exact star_.refl (term_prod_prove ht1 hb)
  | trans hab _ ih1 ih2 =>
    intro t2 t2' h2 h2' hb hb' e e'
    obtain ⟨w, hw, hbw, hxw⟩ := close_var_spec x (red_regular_beta_star _ _ hab).2
    exact star_.trans (ih1 t2 w h2 hxw hb hbw e hw) (ih2 w t2' hxw h2' hbw hb' hw e')
  | step hb =>
    intro t2 t2' h2 h2' _ _ e e'
    subst e e'
    exact star_.step (beta.prod2 ∅ ht1 fun y _ => beta_red_rename x t2 t2' y h2 h2' hb)

theorem beta_star_prod2 {t1 t2 t2' : trm} (L : Finset Atom) (ht1 : lc t1)
    (h : ∀ x ∉ L, star_ lc beta (t2 ^ fvar x) (t2' ^ fvar x)) :
    star_ lc beta (.prod t1 t2) (.prod t1 t2') := by
  obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t2 ∪ fv t2')
  simp only [Finset.mem_union, not_or] at hx
  have hb : body t2 := ⟨L, fun y hy => (red_regular_beta_star _ _ (h y hy)).1⟩
  have hb' : body t2' := ⟨L, fun y hy => (red_regular_beta_star _ _ (h y hy)).2⟩
  exact beta_star_prod2_core ht1 (h x hx.1.1) t2 t2' hx.1.2 hx.2 hb hb' rfl rfl

theorem beta_star_red_in : red_in (star_ lc beta) := by
  intro t x u u' ht hu
  obtain ⟨hlu, hlu'⟩ := red_regular_beta_star _ _ hu
  induction ht with
  | var y =>
    by_cases hy : y = x
    · simpa [hy] using hu
    · simp only [subst, hy, ↓reduceIte]
      exact star_.refl (lc.var y)
  | @app t1 t2 h1 h2 ih1 ih2 =>
    exact star_.trans (beta_star_app1 ih1 (subst_term hlu h2))
      (beta_star_app2 ih2 (subst_term hlu' h1))
  | type n => exact star_.refl (lc.type n)
  | @abs t1 t2 L h1 h2 ih1 ih2 =>
    refine star_.trans (beta_star_abs1 ih1 (body_subst hlu ⟨L, h2⟩)) ?_
    refine beta_star_abs2 (L ∪ {x}) (subst_term hlu' h1) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hlu, subst_open_var t2 hy.2 hlu']
    exact ih2 y hy.1
  | @prod t1 t2 L h1 h2 ih1 ih2 =>
    refine star_.trans (beta_star_prod1 ih1 (body_subst hlu ⟨L, h2⟩)) ?_
    refine beta_star_prod2 (L ∪ {x}) (subst_term hlu' h1) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hlu, subst_open_var t2 hy.2 hlu']
    exact ih2 y hy.1

theorem beta_star_red_all : red_all (star_ lc beta) := by
  intro x t t' h
  induction h with
  | refl ht => exact fun u u' hu => beta_star_red_in _ x u u' ht hu
  | trans _ _ ih1 ih2 =>
    intro u u' hu
    exact star_.trans (ih1 u u (star_.refl (red_regular_beta_star _ _ hu).1)) (ih2 u u' hu)
  | @step t t' hb =>
    intro u u' hu
    exact star_.trans (star_.step (beta_red_out x u t t' (red_regular_beta_star _ _ hu).1 hb))
      (beta_star_red_in t' x u u' (red_regular_beta _ _ hb).2 hu)

theorem beta_star_red_through : red_through (star_ lc beta) :=
  red_all_to_through red_regular_beta_star beta_star_red_all

end LN.CoC
