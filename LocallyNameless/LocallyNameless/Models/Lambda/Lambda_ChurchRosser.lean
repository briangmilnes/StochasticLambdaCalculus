/-
Church–Rosser property of full β-reduction in the pure λ-calculus, by Tait–Martin-Löf
parallel reduction. Arthur's counterpart is `ln/Lambda_ChurchRosser.v` (Arthur Charguéraud,
March 2007; 307 lines, 25 lemmas).

Arthur's `beta star` is `star_ lc beta` and his `para iter` is `iter_ para`
(`LibRelation.lean`). The `red_*` properties, `close_var_spec`, `open_var_inj`, and the
`red_regular_*` lemmas are in `Lambda_Infrastructure.lean`.

| #  | Rocq lemma (`Lambda_ChurchRosser.v`) | Lean                          |
| -- | ------------------------------------ | ----------------------------- |
| 1  | `red_all_to_out`                     | `red_all_to_out`              |
| 2  | `red_out_to_rename`                  | `red_out_to_rename`           |
| 3  | `red_all_to_through`                 | `red_all_to_through`          |
| 4  | `beta_red_out`                       | `beta_red_out`                |
| 5  | `beta_red_rename`                    | `beta_red_rename`             |
| 6  | `beta_star_app1`                     | `beta_star_app1`              |
| 7  | `beta_star_app2`                     | `beta_star_app2`              |
| 8  | `beta_star_abs`                      | `beta_star_abs` (its inner induction is `beta_star_abs_core`) |
| 9  | `beta_star_red_in`                   | `beta_star_red_in`            |
| 10 | `beta_star_red_all`                  | `beta_star_red_all`           |
| 11 | `beta_star_red_through`              | `beta_star_red_through`       |
| 12 | `para_red_all`                       | `para_red_all`                |
| 13 | `para_red_refl`                      | `para_red_refl`               |
| 14 | `para_red_out`                       | `para_red_out`                |
| 15 | `para_red_rename`                    | `para_red_rename`             |
| 16 | `para_red_through`                   | `para_red_through`            |
| 17 | `para_iter_red_refl`                 | `para_iter_red_refl`          |
| 18 | `para_abs_inv`                       | `para_abs_inv`                |
| 19 | `para_confluence`                    | `para_confluence`             |
| 20 | `para_iter_parallelogram`            | `para_iter_parallelogram`     |
| 21 | `para_iter_confluence`               | `para_iter_confluence`        |
| 22 | `beta_star_to_para_iter`             | `beta_star_to_para_iter`      |
| 23 | `para_iter_to_beta_star`             | `para_iter_to_beta_star`      |
| 24 | `beta_star_confluence`               | `beta_star_confluence`        |
| 25 | `beta_church_rosser`                 | `beta_church_rosser`          |

Differences from Arthur:

1. `red_all_to_through` keeps Arthur's hypothesis `red_regular R`, but the proof does not use
   it (hence the name `_hreg`): Lean's `subst_intro` needs no `lc u` (paper footnote 1),
   whereas Arthur's needs `term u` and takes it from regularity.
2. Arthur's `beta_star_abs` generalises the opened terms inside one proof (`gen_eq`); the
   Lean proof states that induction as the separate lemma `beta_star_abs_core`.
3. Arthur's `Hint Extern` calls of `apply_fresh` are explicit `exists_fresh` calls on a
   hand-written finite set; no tactics are defined.
-/
import LocallyNameless.Models.Lambda.Lambda_Infrastructure

namespace LN

open trm

/-! ## Relations between the properties of relations -/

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

/-! ## Properties of `beta` -/

theorem beta_red_out : red_out beta := by
  intro x u t t' hu h
  induction h with
  | reduce hb hl =>
    rw [subst_open hu]
    exact beta.reduce (subst_body hb hu) (subst_lc hl hu)
  | app_1 _ h2 ih => exact beta.app_1 ih (subst_lc h2 hu)
  | app_2 h1 _ ih => exact beta.app_2 (subst_lc h1 hu) ih
  | @abs t t' L _ ih =>
    refine beta.abs (L ∪ {x}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t (Ne.symm hy.2) hu, ← subst_open_var t' (Ne.symm hy.2) hu]
    exact ih y hy.1

theorem beta_red_rename : red_rename beta := red_out_to_rename beta_red_out

/-! ## Properties of `beta star` -/

theorem beta_star_app1 {t1 t1' t2 : trm} (h : star_ lc beta t1 t1') (ht2 : lc t2) :
    star_ lc beta (app t1 t2) (app t1' t2) := by
  induction h with
  | refl h => exact star_.refl (lc.app h ht2)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.app_1 h ht2)

theorem beta_star_app2 {t1 t2 t2' : trm} (h : star_ lc beta t2 t2') (ht1 : lc t1) :
    star_ lc beta (app t1 t2) (app t1 t2') := by
  induction h with
  | refl h => exact star_.refl (lc.app ht1 h)
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h => exact star_.step (beta.app_2 ht1 h)

/-- The induction inside Arthur's `beta_star_abs`, on a `beta star` derivation between two
openings by one fresh `x`. -/
theorem beta_star_abs_core {x : Atom} {u u' : trm} (h : star_ lc beta u u') :
    ∀ t1 t1', x ∉ fv t1 → x ∉ fv t1' → u = t1 ^ fvar x → u' = t1' ^ fvar x →
      star_ lc beta (abs t1) (abs t1') := by
  induction h with
  | refl hl =>
    intro t1 t1' h1 h1' e e'
    obtain rfl := open_var_inj h1 h1' (e.symm.trans e')
    exact star_.refl (lc_abs_of_lc_open (e ▸ hl))
  | trans hab _ ih1 ih2 =>
    intro t1 t1' h1 h1' e e'
    obtain ⟨w, hw, _, hxw⟩ := close_var_spec x (red_regular_beta_star _ _ hab).2
    exact star_.trans (ih1 t1 w h1 hxw e hw) (ih2 w t1' hxw h1' hw e')
  | step hb =>
    intro t1 t1' h1 h1' e e'
    subst e e'
    exact star_.step (beta.abs ∅ fun y _ => beta_red_rename x t1 t1' y h1 h1' hb)

theorem beta_star_abs {t1 t1' : trm} (L : Finset Atom)
    (h : ∀ x ∉ L, star_ lc beta (t1 ^ fvar x) (t1' ^ fvar x)) :
    star_ lc beta (abs t1) (abs t1') := by
  obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t1 ∪ fv t1')
  simp only [Finset.mem_union, not_or] at hx
  exact beta_star_abs_core (h x hx.1.1) t1 t1' hx.1.2 hx.2 rfl rfl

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
    exact star_.trans (beta_star_app1 ih1 (subst_lc h2 hlu)) (beta_star_app2 ih2 (subst_lc h1 hlu'))
  | @abs t L _ ih =>
    refine beta_star_abs (L ∪ {x}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t (Ne.symm hy.2) hlu, ← subst_open_var t (Ne.symm hy.2) hlu']
    exact ih y hy.1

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
      (beta_star_red_in t' x u u' (beta_regular hb).2 hu)

theorem beta_star_red_through : red_through (star_ lc beta) :=
  red_all_to_through red_regular_beta_star beta_star_red_all

/-! ## Properties of `para` and `para iter` -/

theorem para_red_all : red_all para := by
  intro x t t' h
  induction h with
  | var y =>
    intro u u' hu
    by_cases hy : y = x
    · simpa [hy] using hu
    · simp only [subst, hy, ↓reduceIte]
      exact para.var y
  | @reduce t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro u u' hu
    obtain ⟨hlu, hlu'⟩ := para_regular hu
    rw [subst_open hlu']
    refine para.reduce (L ∪ {x}) (fun y hy => ?_) (ih2 u u' hu)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t1 (Ne.symm hy.2) hlu, ← subst_open_var t1' (Ne.symm hy.2) hlu']
    exact ih1 y hy.1 u u' hu
  | @abs t t' L _ ih =>
    intro u u' hu
    obtain ⟨hlu, hlu'⟩ := para_regular hu
    refine para.abs (L ∪ {x}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t (Ne.symm hy.2) hlu, ← subst_open_var t' (Ne.symm hy.2) hlu']
    exact ih y hy.1 u u' hu
  | app _ _ ih1 ih2 => exact fun u u' hu => para.app (ih1 u u' hu) (ih2 u u' hu)

theorem para_red_refl : red_refl para := by
  intro t h
  induction h with
  | var x => exact para.var x
  | app _ _ ih1 ih2 => exact para.app ih1 ih2
  | abs L _ ih => exact para.abs L ih

theorem para_red_out : red_out para := red_all_to_out para_red_all para_red_refl

theorem para_red_rename : red_rename para := red_out_to_rename para_red_out

theorem para_red_through : red_through para := red_all_to_through red_regular_para para_red_all

theorem para_iter_red_refl : red_refl (iter_ para) :=
  fun t h => iter_.step (para_red_refl t h)

/-! ## Confluence of `para` -/

theorem para_abs_inv {t1 u : trm} (h : para (abs t1) u) :
    ∃ (L : Finset Atom) (t2 : trm), u = abs t2 ∧ ∀ x ∉ L, para (t1 ^ fvar x) (t2 ^ fvar x) := by
  cases h with
  | abs L h => exact ⟨L, _, rfl, h⟩

theorem para_confluence : confluence para := by
  intro M S T HS
  induction HS generalizing T with
  | var x =>
    intro HT
    cases HT
    exact ⟨fvar x, para.var x, para.var x⟩
  | @reduce t1 t1' t2 t2' L _ _ ih1 ih2 =>
    intro HT
    cases HT with
    | @reduce _ t1'' _ t2'' L' h1 h2 =>
      -- case red / red
      obtain ⟨u2, hu2a, hu2b⟩ := ih2 _ h2
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L' ∪ fv t1' ∪ fv t1'')
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨u1x, hu1a, hu1b⟩ := ih1 x hx.1.1.1 _ (h1 x hx.1.1.2)
      obtain ⟨u1, rfl, _, hxu1⟩ := close_var_spec x (para_regular hu1a).2
      exact ⟨u1 ^ u2, para_red_through x _ _ _ _ hx.1.2 hxu1 hu1a hu2a,
        para_red_through x _ _ _ _ hx.2 hxu1 hu1b hu2b⟩
    | @app _ T1 _ t2'' hT1 h2 =>
      -- case red / app
      obtain ⟨u2, hu2a, hu2b⟩ := ih2 _ h2
      obtain ⟨L2, t1x, rfl, ht1x⟩ := para_abs_inv hT1
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L2 ∪ fv t1' ∪ fv t1x)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨u1x, hu1a, hu1b⟩ := ih1 x hx.1.1.1 _ (ht1x x hx.1.1.2)
      obtain ⟨u1, rfl, _, hxu1⟩ := close_var_spec x (para_regular hu1a).2
      refine ⟨u1 ^ u2, para_red_through x _ _ _ _ hx.1.2 hxu1 hu1a hu2a, ?_⟩
      exact para.reduce (fv t1x ∪ fv u1)
        (fun y _ => para_red_rename x _ _ y hx.2 hxu1 hu1b) hu2b
  | @abs t t' L _ ih =>
    intro HT
    cases HT with
    | @abs _ t'' L' h =>
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ L' ∪ fv t' ∪ fv t'')
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨px, hpa, hpb⟩ := ih x hx.1.1.1 _ (h x hx.1.1.2)
      obtain ⟨p, rfl, _, hxp⟩ := close_var_spec x (para_regular hpa).2
      exact ⟨abs p, para.abs ∅ fun y _ => para_red_rename x _ _ y hx.1.2 hxp hpa,
        para.abs ∅ fun y _ => para_red_rename x _ _ y hx.2 hxp hpb⟩
  | @app t1 t1' t2 t2' HS1 _ ih1 ih2 =>
    intro HT
    cases HT with
    | @reduce t0 t1'0 _ t2'0 L h1 h2 =>
      -- case app / red
      obtain ⟨u2, hu2a, hu2b⟩ := ih2 _ h2
      obtain ⟨L2, t1'x, rfl, _⟩ := para_abs_inv HS1
      obtain ⟨u1x, hu1a, hu1b⟩ := ih1 _ (para.abs L h1)
      obtain ⟨L1, u1, rfl, hu1⟩ := para_abs_inv hu1b
      obtain ⟨L0, _, hL0⟩ := para_abs_inv hu1a
      obtain ⟨x, hx⟩ := exists_fresh (L1 ∪ fv t1'0 ∪ fv u1)
      simp only [Finset.mem_union, not_or] at hx
      refine ⟨u1 ^ u2, ?_, para_red_through x _ _ _ _ hx.1.2 hx.2 (hu1 x hx.1.1) hu2b⟩
      cases hu1a with
      | abs L0' h => exact para.reduce L0' h hu2a
    | app h1 h2 =>
      -- case app / app
      obtain ⟨P1, hP11, hP12⟩ := ih1 _ h1
      obtain ⟨P2, hP21, hP22⟩ := ih2 _ h2
      exact ⟨app P1 P2, para.app hP11 hP21, para.app hP12 hP22⟩

/-! ## Confluence of `para iter` -/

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

/-! ## Equality of `beta star` and `para iter` -/

theorem beta_star_to_para_iter : simulated (star_ lc beta) (iter_ para) := by
  intro t t' h
  induction h with
  | refl h => exact para_iter_red_refl _ h
  | trans _ _ ih1 ih2 => exact iter_.trans ih1 ih2
  | step h =>
    refine iter_.step ?_
    induction h with
    | reduce hb hu =>
      obtain ⟨L, hL⟩ := hb
      exact para.reduce L (fun x hx => para_red_refl _ (hL x hx)) (para_red_refl _ hu)
    | app_1 _ h2 ih => exact para.app ih (para_red_refl _ h2)
    | app_2 h1 _ ih => exact para.app (para_red_refl _ h1) ih
    | abs L _ ih => exact para.abs L ih

theorem para_iter_to_beta_star : simulated (iter_ para) (star_ lc beta) := by
  intro t t' h
  induction h with
  | trans _ _ ih1 ih2 => exact star_.trans ih1 ih2
  | step h =>
    induction h with
    | var x => exact star_.refl (lc.var x)
    | @reduce t1 t1' t2 t2' L h1 h2 ih1 ih2 =>
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t1 ∪ fv t1')
      simp only [Finset.mem_union, not_or] at hx
      have hb : body t1 := ⟨L, fun y hy => (para_regular (h1 y hy)).1⟩
      exact star_.trans (star_.step (beta.reduce hb (para_regular h2).1))
        (beta_star_red_through x _ _ _ _ hx.1.2 hx.2 (ih1 x hx.1.1) ih2)
    | abs L _ ih => exact beta_star_abs L ih
    | app h1 h2 ih1 ih2 =>
      exact star_.trans (beta_star_app1 ih1 (para_regular h2).1)
        (beta_star_app2 ih2 (para_regular h1).2)

/-! ## Church–Rosser property of `beta` -/

theorem beta_star_confluence : confluence (star_ lc beta) := by
  intro M S T hS hT
  obtain ⟨P, hP1, hP2⟩ := para_iter_confluence M S T
    (beta_star_to_para_iter _ _ hS) (beta_star_to_para_iter _ _ hT)
  exact ⟨P, para_iter_to_beta_star _ _ hP1, para_iter_to_beta_star _ _ hP2⟩

theorem beta_church_rosser : church_rosser lc beta := by
  intro t1 t2 h
  induction h with
  | @refl t ht => exact ⟨t, star_.refl ht, star_.refl ht⟩
  | sym _ ih =>
    obtain ⟨u, hu1, hu2⟩ := ih
    exact ⟨u, hu2, hu1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨u, hPu, hQu⟩ := ih1
    obtain ⟨v, hPv, hQv⟩ := ih2
    obtain ⟨w, hPw, hQw⟩ := beta_star_confluence _ _ _ hQu hPv
    exact ⟨w, star_.trans hPu hPw, star_.trans hQv hQw⟩
  | @step t t' h => exact ⟨t', star_.step h, star_.refl (beta_regular h).2⟩

end LN
