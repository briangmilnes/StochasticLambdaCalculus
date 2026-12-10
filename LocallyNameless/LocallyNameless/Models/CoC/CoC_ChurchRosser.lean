/-
The Calculus of Constructions: the Church–Rosser property of `beta`, by Tait–Martin-Löf
parallel reduction. The counterpart in Charguéraud's Rocq development is
`ln/CoC_ChurchRosser.v` (April 2007; 285 lines, 17 lemmas). The proof is that of `Models/Lambda/Lambda_ChurchRosser.lean`, with
cases for sorts, products, and the domain of abstractions.

The Rocq `para iter` is `iter_ para` (`LibRelation.lean`), not a CoC-local copy.

| #  | Rocq                       | Lean                       |
| -- | -------------------------- | -------------------------- |
| 1  | `red_regular_para`         | `red_regular_para`         |
| 2  | `red_regular_para_iter`    | `red_regular_para_iter`    |
| 3  | `para_red_all`             | `para_red_all`             |
| 4  | `para_red_refl`            | `para_red_refl`            |
| 5  | `para_red_out`             | `para_red_out`             |
| 6  | `para_red_rename`          | `para_red_rename`          |
| 7  | `para_red_through`         | `para_red_through`         |
| 8  | `para_iter_red_refl`       | `para_iter_red_refl`       |
| 9  | `beta_star_to_para_iter`   | `beta_star_to_para_iter`   |
| 10 | `para_iter_to_beta_star`   | `para_iter_to_beta_star`   |
| 11 | `para_abs_inv`             | `para_abs_inv`             |
| 12 | `para_prod_inv`            | `para_prod_inv`            |
| 13 | `para_confluence`          | `para_confluence`          |
| 14 | `para_iter_parallelogram`  | `para_iter_parallelogram`  |
| 15 | `para_iter_confluence`     | `para_iter_confluence`     |
| 16 | `confluence_beta_star`     | `confluence_beta_star`     |
| 17 | `church_rosser_beta`       | `church_rosser_beta`       |

Definitions: the Rocq `para` is `para` (constructors `.red`, `.var`, `.srt`, `.app`, `.abs`,
`.prod`); the Rocq `iter_` is the generic `iter_`; the Rocq `Hint Extern … apply_fresh` calls are
explicit `exists_fresh` calls on hand-written finite sets.
-/
import LocallyNameless.Models.CoC.CoC_BetaStar

namespace LN.CoC

open trm

/-! ## Parallel reduction -/

/-- Parallel reduction. The domain `t1` of a contracted redex is not reduced. -/
inductive para : Relation trm
  | red {t1 t2 t2' u u' : trm} (L : Finset Atom) : lc t1 →
      (∀ x ∉ L, para (t2 ^ fvar x) (t2' ^ fvar x)) → para u u' →
      para (app (.abs t1 t2) u) (t2' ^ u')
  | var (x : Atom) : para (fvar x) (fvar x)
  | srt (n : ℕ) : para (.type n) (.type n)
  | app {t1 t1' t2 t2' : trm} : para t1 t1' → para t2 t2' → para (app t1 t2) (app t1' t2')
  | abs {t1 t1' t2 t2' : trm} (L : Finset Atom) : para t1 t1' →
      (∀ x ∉ L, para (t2 ^ fvar x) (t2' ^ fvar x)) → para (.abs t1 t2) (.abs t1' t2')
  | prod {t1 t1' t2 t2' : trm} (L : Finset Atom) : para t1 t1' →
      (∀ x ∉ L, para (t2 ^ fvar x) (t2' ^ fvar x)) → para (.prod t1 t2) (.prod t1' t2')

/-! ## Regularity -/

theorem red_regular_para : red_regular para := by
  intro t t' h
  induction h with
  | red L h1 _ _ ih2 ihu =>
    exact ⟨lc.app (lc.abs L h1 fun x hx => (ih2 x hx).1) ihu.1,
      open_term ⟨L, fun x hx => (ih2 x hx).2⟩ ihu.2⟩
  | var x => exact ⟨lc.var x, lc.var x⟩
  | srt n => exact ⟨lc.type n, lc.type n⟩
  | app _ _ ih1 ih2 => exact ⟨lc.app ih1.1 ih2.1, lc.app ih1.2 ih2.2⟩
  | abs L _ _ ih1 ih2 =>
    exact ⟨lc.abs L ih1.1 fun x hx => (ih2 x hx).1, lc.abs L ih1.2 fun x hx => (ih2 x hx).2⟩
  | prod L _ _ ih1 ih2 =>
    exact ⟨lc.prod L ih1.1 fun x hx => (ih2 x hx).1, lc.prod L ih1.2 fun x hx => (ih2 x hx).2⟩

theorem red_regular_para_iter : red_regular (iter_ para) := by
  intro t t' h
  induction h with
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | step h => exact red_regular_para _ _ h

/-! ## Properties of parallel reduction and its iterated version -/

theorem para_red_all : red_all para := by
  intro x t t' h
  induction h with
  | @red t1 t2 t2' u0 u0' L h1 _ _ ih2 ihu =>
    intro u u' hu
    obtain ⟨hlu, hlu'⟩ := red_regular_para _ _ hu
    rw [subst_open hlu']
    refine para.red (L ∪ {x}) (subst_term hlu h1) (fun y hy => ?_) (ihu u u' hu)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hlu, subst_open_var t2' hy.2 hlu']
    exact ih2 y hy.1 u u' hu
  | var y =>
    intro u u' hu
    by_cases hy : y = x
    · simpa [hy] using hu
    · simp only [subst, hy, ↓reduceIte]
      exact para.var y
  | srt n => exact fun _ _ _ => para.srt n
  | app _ _ ih1 ih2 => exact fun u u' hu => para.app (ih1 u u' hu) (ih2 u u' hu)
  | @abs t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro u u' hu
    obtain ⟨hlu, hlu'⟩ := red_regular_para _ _ hu
    refine para.abs (L ∪ {x}) (ih1 u u' hu) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hlu, subst_open_var t2' hy.2 hlu']
    exact ih2 y hy.1 u u' hu
  | @prod t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro u u' hu
    obtain ⟨hlu, hlu'⟩ := red_regular_para _ _ hu
    refine para.prod (L ∪ {x}) (ih1 u u' hu) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t2 hy.2 hlu, subst_open_var t2' hy.2 hlu']
    exact ih2 y hy.1 u u' hu

theorem para_red_refl : red_refl para := by
  intro t h
  induction h with
  | var x => exact para.var x
  | app _ _ ih1 ih2 => exact para.app ih1 ih2
  | type n => exact para.srt n
  | abs L _ _ ih1 ih2 => exact para.abs L ih1 ih2
  | prod L _ _ ih1 ih2 => exact para.prod L ih1 ih2

theorem para_red_out : red_out para := red_all_to_out para_red_all para_red_refl

theorem para_red_rename : red_rename para := red_out_to_rename para_red_out

theorem para_red_through : red_through para := red_all_to_through red_regular_para para_red_all

theorem para_iter_red_refl : red_refl (iter_ para) :=
  fun t h => iter_.step (para_red_refl t h)

/-! ## Equality of beta star and iterated parallel reduction -/

theorem beta_star_to_para_iter : simulated (star_ lc beta) (iter_ para) := by
  intro t t' h
  induction h with
  | refl h => exact para_iter_red_refl _ h
  | trans _ _ ih1 ih2 => exact iter_.trans ih1 ih2
  | step h =>
    refine iter_.step ?_
    induction h with
    | red h1 hu =>
      cases h1 with
      | abs L ht1 ht2 =>
        exact para.red L ht1 (fun x hx => para_red_refl _ (ht2 x hx)) (para_red_refl _ hu)
    | app1 h2 _ ih => exact para.app ih (para_red_refl _ h2)
    | app2 h1 _ ih => exact para.app (para_red_refl _ h1) ih
    | abs1 hb _ ih =>
      obtain ⟨L, hL⟩ := hb
      exact para.abs L ih fun x hx => para_red_refl _ (hL x hx)
    | abs2 L h1 _ ih => exact para.abs L (para_red_refl _ h1) ih
    | prod1 hb _ ih =>
      obtain ⟨L, hL⟩ := hb
      exact para.prod L ih fun x hx => para_red_refl _ (hL x hx)
    | prod2 L h1 _ ih => exact para.prod L (para_red_refl _ h1) ih

theorem para_iter_to_beta_star : simulated (iter_ para) (star_ lc beta) := by
  intro t t' h
  induction h with
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h =>
    induction h with
    | @red t1 t2 t2' u u' L h1 h2 hu ih2 ihu =>
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t2 ∪ fv t2')
      simp only [Finset.mem_union, not_or] at hx
      have habs : lc (.abs t1 t2) := lc.abs L h1 fun y hy => (red_regular_para _ _ (h2 y hy)).1
      exact star_.trans (star_.step (beta.red habs (red_regular_para _ _ hu).1))
        (beta_star_red_through x _ _ _ _ hx.1.2 hx.2 (ih2 x hx.1.1) ihu)
    | var x => exact star_.refl (lc.var x)
    | srt n => exact star_.refl (lc.type n)
    | app h1 h2 ih1 ih2 =>
      exact star_.trans (beta_star_app1 ih1 (red_regular_para _ _ h2).1)
        (beta_star_app2 ih2 (red_regular_para _ _ h1).2)
    | abs L h1 h2 ih1 ih2 =>
      exact star_.trans
        (beta_star_abs1 ih1 ⟨L, fun x hx => (red_regular_para _ _ (h2 x hx)).1⟩)
        (beta_star_abs2 L (red_regular_para _ _ h1).2 ih2)
    | prod L h1 h2 ih1 ih2 =>
      exact star_.trans
        (beta_star_prod1 ih1 ⟨L, fun x hx => (red_regular_para _ _ (h2 x hx)).1⟩)
        (beta_star_prod2 L (red_regular_para _ _ h1).2 ih2)

/-! ## Confluence of parallel reduction -/

theorem para_abs_inv {t1 t2 u : trm} (h : para (.abs t1 t2) u) :
    ∃ (L : Finset Atom) (t1' t2' : trm), u = .abs t1' t2' ∧ para t1 t1' ∧
      ∀ x ∉ L, para (t2 ^ fvar x) (t2' ^ fvar x) := by
  cases h with
  | abs L h1 h2 => exact ⟨L, _, _, rfl, h1, h2⟩

theorem para_prod_inv {t1 t2 u : trm} (h : para (.prod t1 t2) u) :
    ∃ (L : Finset Atom) (t1' t2' : trm), u = .prod t1' t2' ∧ para t1 t1' ∧
      ∀ x ∉ L, para (t2 ^ fvar x) (t2' ^ fvar x) := by
  cases h with
  | prod L h1 h2 => exact ⟨L, _, _, rfl, h1, h2⟩

theorem para_confluence : confluence para := by
  intro M S T HS
  induction HS generalizing T with
  | @red t1 t2 t2' u u' L h1 _ _ ih2 ihu =>
    intro HT
    cases HT with
    | @red _ _ t2'' _ u'' L' _ h2' hu' =>
      -- case red / red
      obtain ⟨u2, hu2a, hu2b⟩ := ihu _ hu'
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L' ∪ fv t2' ∪ fv t2'')
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨u1x, hu1a, hu1b⟩ := ih2 x hx.1.1.1 _ (h2' x hx.1.1.2)
      obtain ⟨u1, rfl, _, hxu1⟩ := close_var_spec x (red_regular_para _ _ hu1a).2
      exact ⟨u1 ^ u2, para_red_through x _ _ _ _ hx.1.2 hxu1 hu1a hu2a,
        para_red_through x _ _ _ _ hx.2 hxu1 hu1b hu2b⟩
    | @app _ T1 _ u'' hT1 hu' =>
      -- case red / app
      obtain ⟨u2, hu2a, hu2b⟩ := ihu _ hu'
      obtain ⟨L2, t1x, t2x, rfl, ht1x, ht2x⟩ := para_abs_inv hT1
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L2 ∪ fv t2' ∪ fv t2x)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨u1x, hu1a, hu1b⟩ := ih2 x hx.1.1.1 _ (ht2x x hx.1.1.2)
      obtain ⟨u1, rfl, _, hxu1⟩ := close_var_spec x (red_regular_para _ _ hu1a).2
      refine ⟨u1 ^ u2, para_red_through x _ _ _ _ hx.1.2 hxu1 hu1a hu2a, ?_⟩
      exact para.red (fv t2x ∪ fv u1) (red_regular_para _ _ ht1x).2
        (fun y _ => para_red_rename x _ _ y hx.2 hxu1 hu1b) hu2b
  | var x =>
    intro HT
    cases HT
    exact ⟨fvar x, para.var x, para.var x⟩
  | srt n =>
    intro HT
    cases HT
    exact ⟨.type n, para.srt n, para.srt n⟩
  | @app t1 t1' t2 t2' HS1 _ ih1 ih2 =>
    intro HT
    cases HT with
    | @red t0 t2_ t2'0 _ u'0 L ht0 h1 h2 =>
      -- case app / red
      obtain ⟨u2, hu2a, hu2b⟩ := ih2 _ h2
      obtain ⟨L2, t1'x, t2'x, rfl, _, _⟩ := para_abs_inv HS1
      obtain ⟨u1x, hu1a, hu1b⟩ := ih1 _ (para.abs L (para_red_refl _ ht0) h1)
      obtain ⟨L1, v1, v2, rfl, _, hv2⟩ := para_abs_inv hu1b
      obtain ⟨x, hx⟩ := exists_fresh (L1 ∪ fv t2'0 ∪ fv v2)
      simp only [Finset.mem_union, not_or] at hx
      refine ⟨v2 ^ u2, ?_, para_red_through x _ _ _ _ hx.1.2 hx.2 (hv2 x hx.1.1) hu2b⟩
      cases hu1a with
      | abs L0 hv1 h => exact para.red L0 (red_regular_para _ _ hv1).1 h hu2a
    | app h1 h2 =>
      -- case app / app
      obtain ⟨P1, hP11, hP12⟩ := ih1 _ h1
      obtain ⟨P2, hP21, hP22⟩ := ih2 _ h2
      exact ⟨app P1 P2, para.app hP11 hP21, para.app hP12 hP22⟩
  | @abs t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro HT
    cases HT with
    | @abs _ t1'' _ t2'' L' h1' h2' =>
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L' ∪ fv t2' ∪ fv t2'')
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨px, hpa, hpb⟩ := ih2 x hx.1.1.1 _ (h2' x hx.1.1.2)
      obtain ⟨u1, hu1a, hu1b⟩ := ih1 _ h1'
      obtain ⟨p, rfl, _, hxp⟩ := close_var_spec x (red_regular_para _ _ hpa).2
      exact ⟨.abs u1 p, para.abs ∅ hu1a fun y _ => para_red_rename x _ _ y hx.1.2 hxp hpa,
        para.abs ∅ hu1b fun y _ => para_red_rename x _ _ y hx.2 hxp hpb⟩
  | @prod t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro HT
    cases HT with
    | @prod _ t1'' _ t2'' L' h1' h2' =>
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L' ∪ fv t2' ∪ fv t2'')
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨px, hpa, hpb⟩ := ih2 x hx.1.1.1 _ (h2' x hx.1.1.2)
      obtain ⟨u1, hu1a, hu1b⟩ := ih1 _ h1'
      obtain ⟨p, rfl, _, hxp⟩ := close_var_spec x (red_regular_para _ _ hpa).2
      exact ⟨.prod u1 p, para.prod ∅ hu1a fun y _ => para_red_rename x _ _ y hx.1.2 hxp hpa,
        para.prod ∅ hu1b fun y _ => para_red_rename x _ _ y hx.2 hxp hpb⟩

/-! ## Confluence of iterated parallel reduction -/

theorem para_iter_parallelogram {M S : trm} (h : iter_ para M S) :
    ∀ T, para M T → ∃ P, para S P ∧ iter_ para T P := by
  induction h with
  | trans _ _ ih1 ih2 =>
    intro T hT
    obtain ⟨P, hP1, hP2⟩ := ih1 T hT
    obtain ⟨Q, hQ1, hQ2⟩ := ih2 P hP1
    exact ⟨Q, hQ1, iter_.trans hP2 hQ2⟩
  | step h =>
    intro T hT
    obtain ⟨P, hP1, hP2⟩ := para_confluence _ _ _ h hT
    exact ⟨P, hP1, iter_.step hP2⟩

theorem para_iter_confluence : confluence (iter_ para) := by
  intro M S T hS
  induction hS generalizing T with
  | trans _ _ ih1 ih2 =>
    intro hT
    obtain ⟨P, hP1, hP2⟩ := ih1 T hT
    obtain ⟨Q, hQ1, hQ2⟩ := ih2 P hP1
    exact ⟨Q, hQ1, iter_.trans hP2 hQ2⟩
  | step h =>
    intro hT
    obtain ⟨P, hP1, hP2⟩ := para_iter_parallelogram hT _ h
    exact ⟨P, hP2, iter_.step hP1⟩

/-! ## Church–Rosser property of beta reduction -/

theorem confluence_beta_star : confluence (star_ lc beta) := by
  intro M S T hS hT
  obtain ⟨P, hP1, hP2⟩ := para_iter_confluence M S T
    (beta_star_to_para_iter _ _ hS) (beta_star_to_para_iter _ _ hT)
  exact ⟨P, para_iter_to_beta_star _ _ hP1, para_iter_to_beta_star _ _ hP2⟩

theorem church_rosser_beta : church_rosser lc beta := by
  intro t1 t2 h
  induction h with
  | @refl t ht => exact ⟨t, star_.refl ht, star_.refl ht⟩
  | sym _ ih =>
    obtain ⟨u, hu1, hu2⟩ := ih
    exact ⟨u, hu2, hu1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨u, hPu, hQu⟩ := ih1
    obtain ⟨v, hPv, hQv⟩ := ih2
    obtain ⟨w, hPw, hQw⟩ := confluence_beta_star _ _ _ hQu hPv
    exact ⟨w, star_.trans hPu hPw, star_.trans hQv hQw⟩
  | @step t t' h => exact ⟨t', star_.step h, star_.refl (red_regular_beta _ _ h).2⟩

end LN.CoC
