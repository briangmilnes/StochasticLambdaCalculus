/-
Imperative λ-calculus: separation logic on omni-big-step.

Lean port of `RocqDevelopments/formalmetacoq/omni/SepLogicOmniBig.v` (Arthur Charguéraud).

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Require Export SepLogicCommon OmniBig` | `import Omnisemantics.SepLogicCommon`, `import Omnisemantics.OmniBig`; `open Fmap SepLogic` | `Omni.Bind` is not opened: its `hstar` and `omnibig` are a separate development in `OmniBig.lean` |
| 2 | `omnibig_frame` (top level) | `Omni.omnibig_frame` | `OmniBig.lean` has `Omni.Bind.omnibig_frame` for the bind-rule language; the two names are in different namespaces |
| 3 | postcondition `(= h2)` | `fun h => h = h2` | |
| 4 | notation `h1 \u h2` | `Fmap.union h1 h2` | |
| 5 | `Z.quot` | `Int.tdiv` | as in `OmniBig.lean` |
| 6 | TLC tactics (`introv`, `applys*`, `constructors*`, `hint`, `inverts`, `hnfs*`, `rew_logic`) | explicit terms and Lean tactics | |
| 7 | `Implicit Types` | explicit binders | |
| 8 | `val_div n1 n2`, `val_rand n`, `val_ref v`, `val_get p`, `val_set (val_loc p) v`, `val_free (val_loc p)` (coercion `trm_app >-> Funclass`) | `trm_app` applications of `val_prim` | Lean has no coercion to functions here |
| 9 | top-level names (`triple`, `omnibig_frame`, …) | namespace `Omni.SepLogicOmniBig` | Rocq never loads two `SepLogic*` files together; Lean's root module imports all of them, and each defines `triple` |
-/
import Omnisemantics.SepLogicCommon
import Omnisemantics.OmniBig

namespace Omni

open Fmap SepLogic

namespace SepLogicOmniBig

/-! ## Proof of the frame property for omni-big-step -/

theorem omnibig_frame {h1 h2 : heap} {t : trm} {Q : val → hprop} (M : omnibig h1 t Q)
    (HD : Fmap.disjoint h1 h2) : omnibig (Fmap.union h1 h2) t (Q \*+ fun h => h = h2) := by
  induction M generalizing h2 with
  | omnibig_val h => exact omnibig_val (hstar_intro h rfl HD)
  | omnibig_fix h => exact omnibig_fix (hstar_intro h rfl HD)
  | omnibig_app_fix E _ IH => exact omnibig_app_fix E (IH HD)
  | omnibig_let Q1 _ _ IH1 IH2 =>
    refine omnibig_let _ (IH1 HD) ?_
    rintro v1 s2 ⟨h1', h2', K1', rfl, KD, rfl⟩
    exact IH2 v1 h1' K1' KD
  | omnibig_if _ IH => exact omnibig_if (IH HD)
  | omnibig_div hn h => exact omnibig_div hn (hstar_intro h rfl HD)
  | omnibig_rand hn h => exact omnibig_rand hn fun n1 h1 => hstar_intro (h n1 h1) rfl HD
  | omnibig_ref M =>
    refine omnibig_ref fun p Hp => ?_
    rw [indom_union_eq, not_or] at Hp
    rw [update_union_not_r _ _ Hp.2]
    exact hstar_intro (M p Hp.1) rfl (disjoint_update_not_r _ HD Hp.2)
  | omnibig_get hp h =>
    refine omnibig_get (indom_union_l _ hp) ?_
    rw [read_union_l _ hp]
    exact hstar_intro h rfl HD
  | omnibig_set hp h =>
    refine omnibig_set (indom_union_l _ hp) ?_
    rw [update_union_l _ _ hp]
    exact hstar_intro h rfl (disjoint_update_l _ HD hp)
  | omnibig_free hp h =>
    refine omnibig_free (indom_union_l _ hp) ?_
    rw [remove_disjoint_union_l hp HD]
    exact hstar_intro h rfl (disjoint_remove_l _ HD)

/-! ## Separation logic triples -/

/-- `triple t H Q`: from every state satisfying `H`, `t` omni-big-step evaluates into `Q`. -/
def triple (t : trm) (H : hprop) (Q : val → hprop) : Prop :=
  ∀ s, H s → omnibig s t Q

/-! ## Structural rules -/

theorem triple_conseq {t : trm} {H' : hprop} {Q' : val → hprop} {H : hprop} {Q : val → hprop}
    (M : triple t H' Q') (MH : H ==> H') (MQ : Q' ===> Q) : triple t H Q :=
  fun s HF => omnibig_conseq (M s (MH s HF)) MQ

theorem triple_frame {t : trm} {H : hprop} {Q : val → hprop} (H' : hprop)
    (M : triple t H Q) : triple t (H \* H') (Q \*+ H') := by
  rintro h ⟨h1, h2, M1, M2, MD, rfl⟩
  refine omnibig_conseq (omnibig_frame (M h1 M1) MD) ?_
  intro v
  refine himpl_frame_r (Q v) ?_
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
  fun s Hs => omnibig_val (M s Hs)

theorem triple_fix {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (M : H ==> Q (val_fix f x t1)) : triple (trm_fix f x t1) H Q :=
  fun s Hs => omnibig_fix (M s Hs)

theorem triple_if {b : Bool} {t1 t2 : trm} {H : hprop} {Q : val → hprop}
    (M : triple (if b then t1 else t2) H Q) : triple (trm_if (val_bool b) t1 t2) H Q :=
  fun s Hs => omnibig_if (M s Hs)

theorem triple_app_fix {v1 v2 : val} {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (E : v1 = val_fix f x t1) (M : triple (subst x v2 (subst f v1 t1)) H Q) :
    triple (trm_app v1 v2) H Q :=
  fun s Hs => omnibig_app_fix E (M s Hs)

theorem triple_let {x : var} {t1 t2 : trm} {Q1 : val → hprop} {H : hprop} {Q : val → hprop}
    (M1 : triple t1 H Q1) (M2 : ∀ v1, triple (subst x v1 t2) (Q1 v1) Q) :
    triple (trm_let x t1 t2) H Q :=
  fun s Hs => omnibig_let Q1 (M1 s Hs) fun v1 s2 K => M2 v1 s2 K

/-! ## Specification of primitive operations -/

theorem triple_div {n1 n2 : ℤ} (Hn2 : n2 ≠ 0) :
    triple (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
      \[]
      (fun r => \[r = val_int (Int.tdiv n1 n2)]) := by
  intro s Hs
  refine omnibig_div Hn2 ?_
  exact ⟨rfl, Hs⟩

theorem triple_rand {n : ℤ} (Hn2 : n > 0) :
    triple (trm_app (val_prim val_rand) (val_int n))
      \[]
      (fun r => \[∃ n1, r = val_int n1 ∧ 0 ≤ n1 ∧ n1 < n]) := by
  intro s Hs
  refine omnibig_rand Hn2 fun n1 Hn1 => ?_
  exact ⟨⟨n1, rfl, Hn1⟩, Hs⟩

theorem triple_ref (v : val) :
    triple (trm_app (val_prim val_ref) v)
      \[]
      (fun r => \exists p, \[r = val_loc p] \* p ~~> v) := by
  intro s1 K
  refine omnibig_ref fun p _ => ?_
  rw [show s1 = Fmap.empty from K, update_empty]
  refine ⟨p, ?_⟩
  dsimp only
  rw [hstar_hpure_l]
  exact ⟨rfl, rfl⟩

theorem triple_get (v : val) (p : loc) :
    triple (trm_app (val_prim val_get) (val_loc p))
      (p ~~> v)
      (fun r => \[r = v] \* (p ~~> v)) := by
  intro s K
  rw [show s = Fmap.single p v from K]
  refine omnibig_get (indom_single p v) ?_
  rw [hstar_hpure_l, read_single]
  exact ⟨rfl, rfl⟩

theorem triple_set (w : val) (p : loc) (v : val) :
    triple (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
      (p ~~> w)
      (fun _ => p ~~> v) := by
  intro s1 K
  rw [show s1 = Fmap.single p w from K]
  refine omnibig_set (indom_single p w) ?_
  rw [update_single]
  rfl

theorem triple_free (p : loc) (v : val) :
    triple (trm_app (val_prim val_free) (val_loc p))
      (p ~~> v)
      (fun _ => \[]) := by
  intro s1 K
  rw [show s1 = Fmap.single p v from K]
  refine omnibig_free (indom_single p v) ?_
  rw [remove_single]
  rfl

end SepLogicOmniBig

end Omni
