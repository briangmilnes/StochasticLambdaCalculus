/-
Imperative λ-calculus: separation logic on the small-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/SepLogicSmall.v` (Arthur Charguéraud).

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Require Export SepLogicCommon Small` | `import Omnisemantics.SepLogicCommon`, `import Omnisemantics.Small` | |
| 2 | `Hint Constructors step` | none | constructors are named in the proofs |
| 3 | `stepsinto_frame`: progress and step-inversion parts proved inline, by `induction R` | lemmas `reducible_frame` and `step_frame_inv`, then `stepsinto_frame` | added; the two inline sub-proofs as lemmas |
| 4 | `h1 \u h2` | `Fmap.union h1 h2` | |
| 5 | postcondition `Q \*+ (= h2)` | `Q \*+ (fun h => h = h2)` | |
| 6 | `val_div n1 n2`, `val_rand n`, `val_ref v`, `val_get p`, `val_set p v`, `val_free p` (application coercions) | `trm_app` applied explicitly | Lean has no coercion `trm >-> Funclass` |
| 7 | `Z.quot` | `Int.tdiv` | both truncate toward zero |
| 8 | top-level names (`triple`, `triple_frame`, …) | namespace `Omni.SepLogicSmall` | Rocq never loads two `SepLogic*` files together; Lean's root module imports all of them, and each defines `triple` |
-/
import Omnisemantics.SepLogicCommon
import Omnisemantics.Small

namespace Omni

open Fmap SepLogic

namespace SepLogicSmall

/-! ## The frame property for `stepsinto` -/

/-- A configuration that can step can still step in a larger, disjoint state. -/
theorem reducible_frame {s : state} {t : trm} (h2 : state) (M : reducible s t) :
    reducible (union s h2) t := by
  obtain ⟨s', t', R⟩ := M
  induction R with
  | step_let_ctx _ ih =>
    obtain ⟨s'', t'', R'⟩ := ih
    exact ⟨_, _, step_let_ctx R'⟩
  | step_fix => exact ⟨_, _, step_fix⟩
  | step_app_fix E => exact ⟨_, _, step_app_fix E⟩
  | step_if => exact ⟨_, _, step_if⟩
  | step_let => exact ⟨_, _, step_let⟩
  | step_div hn => exact ⟨_, _, step_div hn⟩
  | step_rand hn => exact ⟨_, _, step_rand hn⟩
  | @step_ref v _ _ =>
    obtain ⟨p', F, -⟩ := exists_fresh null (union s h2)
    exact ⟨_, _, step_ref (v := v) F⟩
  | step_get hp => exact ⟨_, _, step_get (indom_union_l _ hp)⟩
  | step_set hp => exact ⟨_, _, step_set (indom_union_l _ hp)⟩
  | step_free hp => exact ⟨_, _, step_free (indom_union_l _ hp)⟩

/-- A step in a larger, disjoint state is a step in the smaller state, framed. -/
theorem step_frame_inv {s h2 s' : state} {t t' : trm} (R : step (union s h2) t s' t')
    (M1 : reducible s t) (D : disjoint s h2) :
    ∃ s1', s' = union s1' h2 ∧ disjoint s1' h2 ∧ step s t s1' t' := by
  generalize hsu : union s h2 = su at R
  induction R generalizing s with
  | step_let_ctx R1 ih =>
    obtain ⟨_, _, R0⟩ := M1
    cases R0 with
    | step_let_ctx R0 =>
      obtain ⟨s1', E, D', R1'⟩ := ih ⟨_, _, R0⟩ D hsu
      exact ⟨s1', E, D', step_let_ctx R1'⟩
    | step_let => cases R1
  | step_fix => subst hsu; exact ⟨s, rfl, D, step_fix⟩
  | step_app_fix E => subst hsu; exact ⟨s, rfl, D, step_app_fix E⟩
  | step_if => subst hsu; exact ⟨s, rfl, D, step_if⟩
  | step_let => subst hsu; exact ⟨s, rfl, D, step_let⟩
  | step_div hn => subst hsu; exact ⟨s, rfl, D, step_div hn⟩
  | step_rand hn => subst hsu; exact ⟨s, rfl, D, step_rand hn⟩
  | step_ref hp =>
    subst hsu
    rw [indom_union_eq, not_or] at hp
    exact ⟨_, update_union_not_r _ _ hp.2, disjoint_update_not_r _ D hp.2, step_ref hp.1⟩
  | step_get _ =>
    subst hsu
    obtain ⟨_, _, R0⟩ := M1
    cases R0 with
    | step_app_fix E => cases E
    | step_get hp' =>
      refine ⟨s, rfl, D, ?_⟩
      rw [read_union_l _ hp']
      exact step_get hp'
  | step_set _ =>
    subst hsu
    obtain ⟨_, _, R0⟩ := M1
    cases R0 with
    | step_set hp' =>
      exact ⟨_, update_union_l _ _ hp', disjoint_update_l _ D hp', step_set hp'⟩
  | step_free _ =>
    subst hsu
    obtain ⟨_, _, R0⟩ := M1
    cases R0 with
    | step_app_fix E => cases E
    | step_free hp' =>
      exact ⟨_, remove_disjoint_union_l hp' D, disjoint_remove_l _ D, step_free hp'⟩

theorem stepsinto_frame {h1 h2 : state} {t : trm} {Q : val → hprop} (M : stepsinto h1 t Q)
    (HD : disjoint h1 h2) : stepsinto (union h1 h2) t (Q \*+ fun h => h = h2) := by
  induction M with
  | stepsinto_val h => exact stepsinto_val (hstar_intro h rfl HD)
  | stepsinto_step M1 _ IH2 =>
    refine stepsinto_step (reducible_frame h2 M1) fun s' t' R => ?_
    obtain ⟨s1', E', D', R'⟩ := step_frame_inv R M1 HD
    subst E'
    exact IH2 s1' t' R' D'

/-! ## Separation-logic triples -/

/-- The triple `{H} t {Q}`: from every state satisfying `H`, `t` reaches `Q`. -/
def triple (t : trm) (H : hprop) (Q : val → hprop) : Prop :=
  ∀ s, H s → stepsinto s t Q

/-! ## Structural rules -/

theorem triple_conseq {t : trm} {H' : hprop} {Q' : val → hprop} {H : hprop} {Q : val → hprop}
    (M : triple t H' Q') (MH : H ==> H') (MQ : Q' ===> Q) : triple t H Q :=
  fun _ HF => stepsinto_conseq (M _ (MH _ HF)) MQ

theorem triple_frame {t : trm} {H : hprop} {Q : val → hprop} (H' : hprop) (M : triple t H Q) :
    triple t (H \* H') (Q \*+ H') := by
  rintro h ⟨h1, h2, M1, M2, MD, rfl⟩
  refine stepsinto_conseq (stepsinto_frame (M h1 M1) MD) ?_
  intro v
  refine himpl_frame_r _ ?_
  rintro h' rfl
  exact M2

theorem triple_hexists {t : trm} {A : Type} {J : A → hprop} {Q : val → hprop}
    (M : ∀ x, triple t (J x) Q) : triple t (hexists J) Q := by
  rintro h ⟨x, Hh⟩
  exact M x h Hh

theorem triple_hpure {t : trm} {P : Prop} {H : hprop} {Q : val → hprop}
    (M : P → triple t H Q) : triple t (\[P] \* H) Q := by
  intro h Hh
  rw [hstar_hpure_l] at Hh
  exact M Hh.1 h Hh.2

/-! ## Reasoning rules for terms -/

theorem triple_val {v : val} {H : hprop} {Q : val → hprop} (M : H ==> Q v) :
    triple (trm_val v) H Q :=
  fun _ Hs => stepsinto_val (M _ Hs)

theorem triple_fix {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (M : H ==> Q (val_fix f x t1)) : triple (trm_fix f x t1) H Q :=
  fun _ Hs => stepsinto_fix (M _ Hs)

theorem triple_if {b : Bool} {t1 t2 : trm} {H : hprop} {Q : val → hprop}
    (M : triple (if b then t1 else t2) H Q) : triple (trm_if (val_bool b) t1 t2) H Q :=
  fun _ Hs => stepsinto_if (M _ Hs)

theorem triple_app_fix {v1 v2 : val} {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (E : v1 = val_fix f x t1) (M : triple (subst x v2 (subst f v1 t1)) H Q) :
    triple (trm_app v1 v2) H Q :=
  fun _ Hs => stepsinto_app_fix E (M _ Hs)

theorem triple_let {x : var} {t1 t2 : trm} {Q1 : val → hprop} {H : hprop} {Q : val → hprop}
    (M1 : triple t1 H Q1) (M2 : ∀ v1 : val, triple (subst x v1 t2) (Q1 v1) Q) :
    triple (trm_let x t1 t2) H Q :=
  fun _ Hs => stepsinto_let (M1 _ Hs) fun s1 v1 K => M2 v1 s1 K

/-! ## Specification of primitive operations -/

theorem triple_div {n1 n2 : ℤ} (Hn2 : n2 ≠ 0) :
    triple (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
      \[]
      (fun r => \[r = val_int (Int.tdiv n1 n2)]) := by
  intro s Hs
  refine stepsinto_step ⟨_, _, step_div Hn2⟩ fun s' t' R => ?_
  cases R with
  | step_div _ =>
    refine stepsinto_val ?_
    rw [← hstar_hempty_r (\[_]), hstar_hpure_l]
    exact ⟨rfl, Hs⟩

theorem triple_rand {n : ℤ} (Hn : n > 0) :
    triple (trm_app (val_prim val_rand) (val_int n))
      \[]
      (fun r => \[∃ n1, r = val_int n1 ∧ 0 ≤ n1 ∧ n1 < n]) := by
  intro s Hs
  refine stepsinto_step ⟨s, _, step_rand (n1 := 0) ⟨le_refl 0, Hn⟩⟩ fun s' t' R => ?_
  cases R with
  | step_app_fix E => cases E
  | @step_rand _ n1 hn =>
    refine stepsinto_val ?_
    rw [← hstar_hempty_r (\[_]), hstar_hpure_l]
    exact ⟨⟨n1, rfl, hn⟩, Hs⟩

theorem triple_ref (v : val) :
    triple (trm_app (val_prim val_ref) v)
      \[]
      (fun r => \exists p, \[r = val_loc p] \* p ~~> v) := by
  intro s1 K
  obtain ⟨p, D, -⟩ := exists_fresh null s1
  refine stepsinto_step ⟨_, _, step_ref (v := v) D⟩ fun s' t' R => ?_
  cases R with
  | step_app_fix E => cases E
  | @step_ref _ p _ =>
    refine stepsinto_val ⟨p, ?_⟩
    dsimp only
    rw [hstar_hpure_l, show s1 = Fmap.empty from K, update_empty]
    exact ⟨rfl, rfl⟩

theorem triple_get (v : val) (p : loc) :
    triple (trm_app (val_prim val_get) (val_loc p))
      (p ~~> v)
      (fun r => \[r = v] \* p ~~> v) := by
  intro s K
  rw [show s = Fmap.single p v from K]
  refine stepsinto_step ⟨_, _, step_get (indom_single p v)⟩ fun s' t' R => ?_
  cases R with
  | step_app_fix E => cases E
  | step_get _ =>
    refine stepsinto_val ?_
    rw [hstar_hpure_l, read_single]
    exact ⟨rfl, rfl⟩

theorem triple_set (w : val) (p : loc) (v : val) :
    triple (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
      (p ~~> w)
      (fun _ => p ~~> v) := by
  intro s1 K
  rw [show s1 = Fmap.single p w from K]
  refine stepsinto_step ⟨_, _, step_set (v := v) (indom_single p w)⟩ fun s' t' R => ?_
  cases R with
  | step_set _ =>
    refine stepsinto_val ?_
    show _ = _
    exact update_single p w v

theorem triple_free (p : loc) (v : val) :
    triple (trm_app (val_prim val_free) (val_loc p))
      (p ~~> v)
      (fun _ => \[]) := by
  intro s1 K
  rw [show s1 = Fmap.single p v from K]
  refine stepsinto_step ⟨_, _, step_free (indom_single p v)⟩ fun s' t' R => ?_
  cases R with
  | step_app_fix E => cases E
  | step_free _ =>
    refine stepsinto_val ?_
    show _ = _
    exact remove_single p v

end SepLogicSmall

end Omni
