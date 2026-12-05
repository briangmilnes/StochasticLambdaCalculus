/-
Imperative λ-calculus: separation logic on the omni-small-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/SepLogicOmniSmall.v` (Arthur Charguéraud).

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Require Export SepLogicCommon OmniSmall` | `import Omnisemantics.SepLogicCommon`, `import Omnisemantics.OmniSmall` | |
| 2 | notation `P \*+' H` (level 40) | notation `P \*+' H`, scoped in `Omni.SepLogicOmniSmall` | |
| 3 | `(= h2)` | `(· = h2)` | |
| 4 | `h1 \u h2` | `Fmap.union h1 h2` | |
| 5 | `Hint Resolve pstar_intro_same`, `Hint Constructors step`, `Hint Resolve eventually_val`, `Hint Constructors omnismall`, `Hint Resolve hpure_intro` | none | the lemmas and constructors are applied explicitly |
| 6 | `induction M using eventually_ind_chained` | `eventually_ind_chained` applied to the motive `fun s t P => ∀ h2, disjoint s h2 → …` | |
| 7 | `Ltac unf := unfolds triple, ostepsinto` | none | Lean unfolds `triple` and `ostepsinto` by definitional unfolding in `intro` and `exact` |
| 8 | `val_div n1 n2`, `val_rand n`, `val_ref v`, `val_get p`, `val_set (val_loc p) v`, `val_free (val_loc p)` (coercion `trm_app >-> Funclass`) | `trm_app (val_prim val_div) …` written out | `Syntax.lean` has no coercion to functions |
| 9 | `trm_if b t1 t2` with `b : bool` (coercion) | `trm_if (val_bool b) t1 t2` | |
| 10 | `Z.quot` | `Int.tdiv` | as in `OmniSmall.lean` |
| 11 | lemma arguments named by `forall` | the maps and terms determined by a hypothesis are implicit | |
| 12 | top-level names (`swap`, `pstar`, `triple`, …) | namespace `Omni.SepLogicOmniSmall` | Rocq never loads two `SepLogic*` files together; Lean's root module imports all of them, and each defines `triple` |
-/
import Omnisemantics.SepLogicCommon
import Omnisemantics.OmniSmall

namespace Omni

open Fmap SepLogic

namespace SepLogicOmniSmall

/-! ## Frame property for the omni-small-step relations -/

/-- `swap P y x = P x y`. -/
def swap {A B : Type} (P : A → B → Prop) : B → A → Prop := fun y x => P x y

/-- `pstar P H` extends the predicate `P` on configurations with the heap predicate `H`. -/
def pstar (P : state → trm → Prop) (H : hprop) : state → trm → Prop :=
  swap (swap P \*+ H)

@[inherit_doc] scoped infix:40 " \\*+' " => pstar

theorem pstar_intro {h1 h2 : state} {P : state → trm → Prop} {t : trm} {H : hprop}
    (D : disjoint h1 h2) (M1 : P h1 t) (M2 : H h2) : pstar P H (union h1 h2) t :=
  hstar_intro (H1 := fun h => P h t) M1 M2 D

theorem pstar_inv {h : state} {P : state → trm → Prop} {H : hprop} {t : trm}
    (M : pstar P H h t) : ∃ h1 h2, disjoint h1 h2 ∧ h = union h1 h2 ∧ P h1 t ∧ H h2 := by
  obtain ⟨h1, h2, M1, M2, D, U⟩ := M
  exact ⟨h1, h2, D, U, M1, M2⟩

theorem pstar_intro_same {h1 h2 : state} {P : state → trm → Prop} {t : trm}
    (D : disjoint h1 h2) (M1 : P h1 t) : pstar P (· = h2) (union h1 h2) t :=
  pstar_intro D M1 rfl

theorem pstar_inv_same {h2 h : state} {P : state → trm → Prop} {t : trm}
    (M : pstar P (· = h2) h t) : ∃ h1, disjoint h1 h2 ∧ h = union h1 h2 ∧ P h1 t := by
  obtain ⟨h1, h2', D, U, M1, rfl⟩ := pstar_inv M
  exact ⟨h1, D, U, M1⟩

/-- Frame rule for the `omnismall` judgment. -/
theorem omnismall_frame {h1 h2 : state} {t : trm} {P : state → trm → Prop}
    (M : omnismall h1 t P) (HD : disjoint h1 h2) :
    omnismall (union h1 h2) t (pstar P (· = h2)) := by
  induction M generalizing h2 with
  | omnismall_let_ctx P1 _ M2 IH =>
    refine omnismall_let_ctx _ (IH HD) fun s2 t1' N => ?_
    obtain ⟨h1, D1, rfl, K1⟩ := pstar_inv_same N
    exact pstar_intro_same D1 (M2 _ _ K1)
  | omnismall_fix h => exact omnismall_fix (pstar_intro_same HD h)
  | omnismall_app_fix E h => exact omnismall_app_fix E (pstar_intro_same HD h)
  | omnismall_if h => exact omnismall_if (pstar_intro_same HD h)
  | omnismall_let h => exact omnismall_let (pstar_intro_same HD h)
  | omnismall_div h hn => exact omnismall_div (pstar_intro_same HD h) hn
  | omnismall_rand hn h => exact omnismall_rand hn fun n1 h1 => pstar_intro_same HD (h n1 h1)
  | omnismall_ref h =>
    refine omnismall_ref fun p Hp => ?_
    rw [indom_union_eq, not_or] at Hp
    rw [update_union_not_r _ _ Hp.2]
    exact pstar_intro_same (disjoint_update_not_r _ HD Hp.2) (h p Hp.1)
  | omnismall_get hp h =>
    refine omnismall_get (indom_union_l _ hp) ?_
    rw [read_union_l _ hp]
    exact pstar_intro_same HD h
  | omnismall_set hp h =>
    refine omnismall_set (indom_union_l _ hp) ?_
    rw [update_union_l _ _ hp]
    exact pstar_intro_same (disjoint_update_l _ HD hp) h
  | omnismall_free hp h =>
    refine omnismall_free (indom_union_l _ hp) ?_
    rw [remove_disjoint_union_l hp HD]
    exact pstar_intro_same (disjoint_remove_l _ HD) h

/-- Frame rule for the `eventually` judgment. -/
theorem eventually_frame {h1 h2 : state} {t : trm} {P : state → trm → Prop}
    (M : eventually h1 t P) (HD : disjoint h1 h2) :
    eventually (union h1 h2) t (pstar P (· = h2)) := by
  refine eventually_ind_chained
    (fun s t P => ∀ h2, disjoint s h2 → eventually (union s h2) t (pstar P (· = h2)))
    ?_ ?_ h1 t P M h2 HD
  · intro s t P h h2 HD
    exact eventually_here (pstar_intro_same HD h)
  · intro s t P _ IH h2 HD
    refine eventually_step _ (omnismall_frame IH HD) fun s' t' N => ?_
    obtain ⟨h1, D1, rfl, K1⟩ := pstar_inv_same N
    exact K1 h2 D1

/-- Frame rule for the `ostepsinto` judgment. -/
theorem ostepsinto_frame {h1 h2 : state} {t : trm} {Q : val → hprop}
    (M : ostepsinto h1 t Q) (HD : disjoint h1 h2) :
    ostepsinto (union h1 h2) t (Q \*+ (· = h2)) := by
  refine eventually_conseq (eventually_frame M HD) fun s' t' N => ?_
  obtain ⟨h1', D1, rfl, v', rfl, K'⟩ := pstar_inv_same N
  exact ⟨v', rfl, hstar_intro K' rfl D1⟩

/-! ## Separation-logic triples -/

/-- Separation-logic triples, defined from `ostepsinto`. -/
def triple (t : trm) (H : hprop) (Q : val → hprop) : Prop :=
  ∀ s, H s → ostepsinto s t Q

/-! ### Structural rules -/

theorem triple_conseq {t : trm} {H' : hprop} {Q' : val → hprop} {H : hprop} {Q : val → hprop}
    (M : triple t H' Q') (MH : H ==> H') (MQ : Q' ===> Q) : triple t H Q :=
  fun s HF => ostepsinto_conseq (M s (MH s HF)) MQ

theorem triple_frame {t : trm} {H : hprop} {Q : val → hprop} (H' : hprop)
    (M : triple t H Q) : triple t (H \* H') (Q \*+ H') := by
  intro h HF
  obtain ⟨h1, h2, M1, M2, MD, rfl⟩ := HF
  refine ostepsinto_conseq (ostepsinto_frame (M h1 M1) MD) ?_
  intro v
  exact himpl_frame_r (Q v) fun h' (E : h' = h2) => E ▸ M2

theorem triple_hexists {t : trm} {A : Type} {J : A → hprop} {Q : val → hprop}
    (M : ∀ x : A, triple t (J x) Q) : triple t (hexists J) Q := by
  rintro h ⟨x, Hh⟩
  exact M x h Hh

theorem triple_hpure {t : trm} {P : Prop} {H : hprop} {Q : val → hprop}
    (M : P → triple t H Q) : triple t (\[P] \* H) Q := by
  rintro h ⟨h1, h2, ⟨HP, E⟩, M2, _, rfl⟩
  rw [show h1 = Fmap.empty from E, union_empty_l]
  exact M HP h2 M2

/-! ### Reasoning rules for terms -/

theorem triple_val {v : val} {H : hprop} {Q : val → hprop} (M : H ==> Q v) :
    triple (trm_val v) H Q :=
  fun s Hs => eventually_val (M s Hs)

theorem triple_fix {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (M : H ==> Q (val_fix f x t1)) : triple (trm_fix f x t1) H Q :=
  fun s Hs => eventually_step_chained (omnismall_fix (eventually_val (M s Hs)))

theorem triple_if {b : Bool} {t1 t2 : trm} {H : hprop} {Q : val → hprop}
    (M : triple (if b then t1 else t2) H Q) : triple (trm_if (val_bool b) t1 t2) H Q :=
  fun s Hs => eventually_step_chained (omnismall_if (M s Hs))

theorem triple_app_fix {v1 v2 : val} {f x : var} {t1 : trm} {H : hprop} {Q : val → hprop}
    (M1 : v1 = val_fix f x t1) (M2 : triple (subst x v2 (subst f v1 t1)) H Q) :
    triple (trm_app v1 v2) H Q :=
  fun s Hs => eventually_step_chained (omnismall_app_fix M1 (M2 s Hs))

/-- The rule for let-bindings depends on `eventually_let`, proved by induction in
`OmniSmall.lean`. -/
theorem triple_let {x : var} {t1 t2 : trm} {Q1 : val → hprop} {H : hprop} {Q : val → hprop}
    (M1 : triple t1 H Q1) (M2 : ∀ v1, triple (subst x v1 t2) (Q1 v1) Q) :
    triple (trm_let x t1 t2) H Q :=
  fun s Hs => eventually_let (M1 s Hs) fun v1 s' h => M2 v1 s' h

/-! ### Specification of primitive operations -/

theorem hpure_intro {P : Prop} (M : P) : \[P] Fmap.empty :=
  ⟨M, rfl⟩

theorem hempty_inv {h : heap} (M : \[] h) : h = Fmap.empty := M

theorem triple_div {n1 n2 : ℤ} (N : n2 ≠ 0) :
    triple (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
      \[]
      (fun r => \[r = val_int (Int.tdiv n1 n2)]) := by
  intro s Hs
  rw [hempty_inv Hs]
  exact eventually_step_chained (omnismall_div (eventually_val (hpure_intro rfl)) N)

theorem triple_rand {n : ℤ} (N : n > 0) :
    triple (trm_app (val_prim val_rand) (val_int n))
      \[]
      (fun r => \[∃ n1, r = val_int n1 ∧ 0 ≤ n1 ∧ n1 < n]) := by
  intro s Hs
  rw [hempty_inv Hs]
  exact eventually_step_chained
    (omnismall_rand N fun n1 h1 => eventually_val (hpure_intro ⟨n1, rfl, h1⟩))

theorem triple_ref (v : val) :
    triple (trm_app (val_prim val_ref) v)
      \[]
      (fun r => \exists p, \[r = val_loc p] \* p ~~> v) := by
  intro s Hs
  rw [hempty_inv Hs]
  refine eventually_step_chained (omnismall_ref fun p _ => eventually_val ⟨p, ?_⟩)
  beta_reduce
  rw [hstar_hpure_l, update_empty]
  exact ⟨rfl, rfl⟩

theorem triple_get (v : val) (p : loc) :
    triple (trm_app (val_prim val_get) (val_loc p))
      (p ~~> v)
      (fun r => \[r = v] \* (p ~~> v)) := by
  intro s Hs
  have E : s = single p v := Hs
  subst E
  refine eventually_step_chained (omnismall_get (indom_single p v) ?_)
  rw [read_single]
  refine eventually_val ?_
  rw [hstar_hpure_l]
  exact ⟨rfl, rfl⟩

theorem triple_set (w : val) (p : loc) (v : val) :
    triple (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
      (p ~~> w)
      (fun _ => p ~~> v) := by
  intro s Hs
  have E : s = single p w := Hs
  subst E
  refine eventually_step_chained (omnismall_set (indom_single p w) ?_)
  rw [update_single]
  exact eventually_val (rfl : hsingle p v (single p v))

theorem triple_free (p : loc) (v : val) :
    triple (trm_app (val_prim val_free) (val_loc p))
      (p ~~> v)
      (fun _ => \[]) := by
  intro s Hs
  have E : s = single p v := Hs
  subst E
  refine eventually_step_chained (omnismall_free (indom_single p v) ?_)
  rw [remove_single]
  exact eventually_val (rfl : hempty Fmap.empty)

end SepLogicOmniSmall

end Omni
