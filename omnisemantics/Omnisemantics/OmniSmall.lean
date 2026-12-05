/-
Imperative λ-calculus: omni-small-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/OmniSmall.v`.
-/
import Omnisemantics.Small

namespace Omni

open Fmap

/-! # Definitions -/

/-! ## Omni-small-step judgment -/

/-- `omnismall s t P`: `(s,t)` can take a step, and every step it can take reaches a
configuration satisfying `P`. -/
inductive omnismall : state → trm → (state → trm → Prop) → Prop
  /- under context -/
  | omnismall_let_ctx {s1 x t1 t2} (P1 : state → trm → Prop) {P} :
      omnismall s1 t1 P1 →
      (∀ s2 t1', P1 s2 t1' → P s2 (trm_let x t1' t2)) →
      omnismall s1 (trm_let x t1 t2) P
  /- term constructs -/
  | omnismall_fix {s f x t1 P} :
      P s (val_fix f x t1) →
      omnismall s (trm_fix f x t1) P
  | omnismall_app_fix {s} {v1 v2 : val} {f x t1 P} :
      v1 = val_fix f x t1 →
      P s (subst x v2 (subst f v1 t1)) →
      omnismall s (trm_app v1 v2) P
  | omnismall_if {s} {b : Bool} {t1 t2 P} :
      P s (if b then t1 else t2) →
      omnismall s (trm_if (val_bool b) t1 t2) P
  | omnismall_let {s x t2} {v1 : val} {P} :
      P s (subst x v1 t2) →
      omnismall s (trm_let x v1 t2) P
  /- primitive operations -/
  | omnismall_div {s} {n1 n2 : ℤ} {P} :
      P s (val_int (Int.tdiv n1 n2)) →
      n2 ≠ 0 →
      omnismall s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) P
  | omnismall_rand {s} {n : ℤ} {P} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → P s (val_int n1)) →
      omnismall s (trm_app (val_prim val_rand) (val_int n)) P
  | omnismall_ref {s} {v : val} {P} :
      (∀ p, ¬ indom s p → P (update s p v) (val_loc p)) →
      omnismall s (trm_app (val_prim val_ref) v) P
  | omnismall_get {s p P} :
      indom s p →
      P s (read s p : val) →
      omnismall s (trm_app (val_prim val_get) (val_loc p)) P
  | omnismall_set {s p} {v : val} {P} :
      indom s p →
      P (update s p v) val_unit →
      omnismall s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) P
  | omnismall_free {s p P} :
      indom s p →
      P (remove s p) val_unit →
      omnismall s (trm_app (val_prim val_free) (val_loc p)) P

export omnismall (omnismall_let_ctx omnismall_fix omnismall_app_fix omnismall_if omnismall_let
  omnismall_div omnismall_rand omnismall_ref omnismall_get omnismall_set omnismall_free)

/-! ## The eventually judgment, with omni-small-step -/

/-- `eventually s t P`: every execution from `(s,t)` eventually reaches a configuration
satisfying `P`. Defined from `omnismall`. -/
inductive eventually : state → trm → (state → trm → Prop) → Prop
  | eventually_here {s t P} :
      P s t →
      eventually s t P
  | eventually_step {s t} (P1 : state → trm → Prop) {P} :
      omnismall s t P1 →
      (∀ s' t', P1 s' t' → eventually s' t' P) →
      eventually s t P

export eventually (eventually_here eventually_step)

/-- `ostepsinto s t Q`: every execution from `(s,t)` reaches a final configuration
satisfying `Q`. Unlike `stepsinto`, it does not mention `reducible`: `omnismall` already
implies that a step exists. -/
def ostepsinto (s : state) (t : trm) (Q : val → hprop) : Prop :=
  eventually s t (pred_of_post Q)

/-! # Properties -/

/-! ## Covariance -/

theorem omnismall_conseq {s : state} {t : trm} {P1 P2 : state → trm → Prop}
    (M : omnismall s t P1) (W : ∀ s' t', P1 s' t' → P2 s' t') : omnismall s t P2 := by
  cases M with
  | omnismall_let_ctx P1' M1 M2 => exact omnismall_let_ctx P1' M1 fun s2 t1' h => W _ _ (M2 _ _ h)
  | omnismall_fix h => exact omnismall_fix (W _ _ h)
  | omnismall_app_fix E h => exact omnismall_app_fix E (W _ _ h)
  | omnismall_if h => exact omnismall_if (W _ _ h)
  | omnismall_let h => exact omnismall_let (W _ _ h)
  | omnismall_div h hn => exact omnismall_div (W _ _ h) hn
  | omnismall_rand hn h => exact omnismall_rand hn fun n1 h1 => W _ _ (h n1 h1)
  | omnismall_ref h => exact omnismall_ref fun p hp => W _ _ (h p hp)
  | omnismall_get hp h => exact omnismall_get hp (W _ _ h)
  | omnismall_set hp h => exact omnismall_set hp (W _ _ h)
  | omnismall_free hp h => exact omnismall_free hp (W _ _ h)

theorem eventually_conseq {s : state} {t : trm} {P1 P2 : state → trm → Prop}
    (M : eventually s t P1) (W : ∀ s' t', P1 s' t' → P2 s' t') : eventually s t P2 := by
  induction M with
  | eventually_here h => exact eventually_here (W _ _ h)
  | eventually_step P1' R _ IH => exact eventually_step P1' R fun s' t' h => IH s' t' h W

theorem ostepsinto_conseq {s : state} {t : trm} {Q1 Q2 : val → hprop}
    (M : ostepsinto s t Q1) (W : Q1 ===> Q2) : ostepsinto s t Q2 :=
  eventually_conseq M fun _ _ ⟨v, E, h⟩ => ⟨v, E, W v _ h⟩

/-! ## Chained rules and cut rules -/

/-- Cut rule for `eventually`. -/
theorem eventually_cut {s : state} {t : trm} {P1 P2 : state → trm → Prop}
    (M : eventually s t P1) (HK : ∀ s' t', P1 s' t' → eventually s' t' P2) :
    eventually s t P2 := by
  induction M with
  | eventually_here h => exact HK _ _ h
  | eventually_step P1' R _ IH => exact eventually_step P1' R fun s' t' h => IH s' t' h HK

/-- One-step chained rule for `eventually`. -/
theorem eventually_step_chained {s : state} {t : trm} {P : state → trm → Prop}
    (M : omnismall s t fun s' t' => eventually s' t' P) : eventually s t P :=
  eventually_step _ M fun _ _ h => h

/-- Chained cut rule for `eventually`. -/
theorem eventually_cut_chained {s : state} {t : trm} {P : state → trm → Prop}
    (M : eventually s t fun s' t' => eventually s' t' P) : eventually s t P :=
  eventually_cut M fun _ _ h => h

/-- Chained induction principle for `eventually`. -/
theorem eventually_ind_chained (K : state → trm → (state → trm → Prop) → Prop)
    (M1 : ∀ s t P, P s t → K s t P)
    (M2 : ∀ s t P, omnismall s t (fun s' t' => eventually s' t' P) →
      omnismall s t (fun s' t' => K s' t' P) → K s t P) :
    ∀ s t P, eventually s t P → K s t P := by
  intro s t P R
  induction R with
  | eventually_here h => exact M1 _ _ _ h
  | eventually_step P1 R R' IH =>
    exact M2 _ _ _ (omnismall_conseq R R') (omnismall_conseq R IH)

/-- Chained rule for let-bindings. -/
theorem omnismall_let_ctx_chained {s1 : state} {x : var} {t1 t2 : trm}
    {P : state → trm → Prop} (M : omnismall s1 t1 fun s2 t1' => P s2 (trm_let x t1' t2)) :
    omnismall s1 (trm_let x t1 t2) P :=
  omnismall_let_ctx _ M fun _ _ h => h

/-! ## Omni-small-step agrees with standard small-step -/

/-- Characterization lemma (omni-small-step-iff-progress-and-correct). -/
theorem omnismall_iff_step_st {s : state} {t : trm} {P : state → trm → Prop} :
    omnismall s t P ↔
      ((∃ s' t', step s t s' t') ∧ (∀ s' t', step s t s' t' → P s' t')) := by
  constructor
  · intro M
    induction M with
    | omnismall_let_ctx P1 _ M IH =>
      obtain ⟨⟨_, _, S⟩, M1⟩ := IH
      refine ⟨⟨_, _, step_let_ctx S⟩, fun s' t' S' => ?_⟩
      cases S' with
      | step_let_ctx S1 => exact M _ _ (M1 _ _ S1)
      | step_let => exact (step_val_inv S).elim
    | omnismall_fix h =>
      refine ⟨⟨_, _, step_fix⟩, fun s' t' S => ?_⟩
      cases S
      exact h
    | omnismall_app_fix E h =>
      subst E
      refine ⟨⟨_, _, step_app_fix rfl⟩, fun s' t' S => ?_⟩
      cases S with
      | step_app_fix E' =>
        cases E'
        exact h
    | omnismall_if h =>
      refine ⟨⟨_, _, step_if⟩, fun s' t' S => ?_⟩
      cases S
      exact h
    | omnismall_let h =>
      refine ⟨⟨_, _, step_let⟩, fun s' t' S => ?_⟩
      cases S with
      | step_let_ctx S1 => cases S1
      | step_let => exact h
    | omnismall_div h hn =>
      refine ⟨⟨_, _, step_div hn⟩, fun s' t' S => ?_⟩
      cases S with
      | step_div => exact h
    | omnismall_rand hn h =>
      refine ⟨⟨_, _, step_rand (n1 := 0) ⟨le_refl 0, hn⟩⟩, fun s' t' S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_rand h1 => exact h _ h1
    | omnismall_ref h =>
      obtain ⟨p, hp, -⟩ := exists_fresh null s
      refine ⟨⟨_, _, step_ref hp⟩, fun s' t' S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_ref hp' => exact h _ hp'
    | omnismall_get hp h =>
      refine ⟨⟨_, _, step_get hp⟩, fun s' t' S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_get => exact h
    | omnismall_set hp h =>
      refine ⟨⟨_, _, step_set hp⟩, fun s' t' S => ?_⟩
      cases S with
      | step_set => exact h
    | omnismall_free hp h =>
      refine ⟨⟨_, _, step_free hp⟩, fun s' t' S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_free => exact h
  · rintro ⟨⟨s', t', S⟩, M⟩
    induction S generalizing P with
    | step_let_ctx S IH =>
      exact omnismall_let_ctx _ (IH (P := step _ _) fun _ _ h => h)
        fun _ _ S1 => M _ _ (step_let_ctx S1)
    | step_fix => exact omnismall_fix (M _ _ step_fix)
    | step_app_fix E => exact omnismall_app_fix E (M _ _ (step_app_fix E))
    | step_if => exact omnismall_if (M _ _ step_if)
    | step_let => exact omnismall_let (M _ _ step_let)
    | step_div hn => exact omnismall_div (M _ _ (step_div hn)) hn
    | step_rand h => exact omnismall_rand (by omega) fun n1 h1 => M _ _ (step_rand h1)
    | step_ref _ => exact omnismall_ref fun p hp => M _ _ (step_ref hp)
    | step_get hp => exact omnismall_get hp (M _ _ (step_get hp))
    | step_set hp => exact omnismall_set hp (M _ _ (step_set hp))
    | step_free hp => exact omnismall_free hp (M _ _ (step_free hp))

/-! ## `eventually` agrees with `seventually` -/

theorem eventually_eq_seventually : eventually = seventually := by
  funext s t P
  apply propext
  constructor
  · intro M
    induction M with
    | eventually_here h => exact seventually_here h
    | eventually_step P1 M1 _ IH =>
      obtain ⟨R, M1⟩ := omnismall_iff_step_st.1 M1
      exact seventually_step R fun s' t' S => IH s' t' (M1 s' t' S)
  · intro M
    induction M with
    | seventually_here h => exact eventually_here h
    | seventually_step R _ IH =>
      exact eventually_step (step _ _) (omnismall_iff_step_st.2 ⟨R, fun _ _ h => h⟩) IH

/-! ## `ostepsinto` agrees with `stepsinto` -/

theorem ostepsinto_eq_stepsinto : ostepsinto = stepsinto := by
  funext s t Q
  apply propext
  unfold ostepsinto
  rw [eventually_eq_seventually, stepsinto_iff_eventually]

/-- A second, direct proof. -/
theorem ostepsinto_eq_stepsinto' : ostepsinto = stepsinto := by
  funext s t Q
  apply propext
  unfold ostepsinto
  rw [eventually_eq_seventually]
  constructor
  · intro M
    generalize E : pred_of_post Q = C at M
    induction M with
    | seventually_here h =>
      subst E
      obtain ⟨v', rfl, hv'⟩ := h
      exact stepsinto_val hv'
    | seventually_step R _ IH => exact stepsinto_step R fun s' t' S => IH s' t' S E
  · intro M
    induction M with
    | stepsinto_val h => exact seventually_here ⟨_, rfl, h⟩
    | stepsinto_step R _ IH => exact seventually_step R IH

/-! # Big-step evaluation rules derived for `eventually` -/

theorem eventually_val {s : state} {v : val} {Q : val → hprop} (M : Q v s) :
    eventually s v (pred_of_post Q) :=
  eventually_here ⟨v, rfl, M⟩

theorem ostepsinto_val {s : state} {v : val} {Q : val → hprop} (M : Q v s) :
    ostepsinto s v Q :=
  eventually_val M

/-- Rule for let-bindings. -/
theorem eventually_let {s : state} {x : var} {t1 t2 : trm} {Q1 : val → hprop}
    {P : state → trm → Prop} (M1 : eventually s t1 (pred_of_post Q1))
    (M2 : ∀ (v1 : val) s, Q1 v1 s → eventually s (subst x v1 t2) P) :
    eventually s (trm_let x t1 t2) P := by
  generalize E : pred_of_post Q1 = P1 at M1
  induction M1 with
  | eventually_here h =>
    subst E
    obtain ⟨v, rfl, K⟩ := h
    exact eventually_step_chained (omnismall_let (M2 _ _ K))
  | eventually_step P1' R _ IH =>
    exact eventually_step_chained (omnismall_let_ctx P1' R fun s2 t1' h => IH s2 t1' h E)

theorem eventually_let_chained {s : state} {x : var} {t1 t2 : trm} {P : state → trm → Prop}
    (M : eventually s t1 (pred_of_post fun v1 s => eventually s (subst x v1 t2) P)) :
    eventually s (trm_let x t1 t2) P :=
  eventually_let M fun _ _ h => h

end Omni
