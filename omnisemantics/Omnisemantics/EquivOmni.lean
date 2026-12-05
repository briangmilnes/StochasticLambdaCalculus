/-
Imperative λ-calculus: equivalence of the omni-small-step and omni-big-step semantics with
the standard small-step characterizations.

Lean port of `RocqDevelopments/formalmetacoq/omni/EquivOmni.v`.

* `EquivOmni.v` restates `stepsinto_let`, already proved in `Small.v`. Rocq allows the same
  short name in two modules; Lean has one namespace, so this file uses
  `Omni.stepsinto_let` from `Small.lean`, whose statement is identical.
* Rocq proves `coomnibig_inv_step` by `induction t`. Lean's `induction` tactic does not
  handle the mutual `trm`/`val` type, so the theorem is defined by structural recursion
  on `t`.
-/
import Omnisemantics.OmniBig
import Omnisemantics.OmniSmall

namespace Omni

open Fmap

/-! # Equivalence for total correctness -/

/-! ## From inductive small-steps `stepsinto` to omni-big-step -/

/-- Key lemma: if `(s1,t1)` can step, and every step leads to a configuration satisfying
`omnibig _ _ Q`, then `omnibig s1 t1 Q`. -/
theorem omnibig_of_step_and_omnibig {s1 : state} {t1 : trm} {Q : val → hprop}
    (R : ∃ s2 t2, step s1 t1 s2 t2) (RS : ∀ s2 t2, step s1 t1 s2 t2 → omnibig s2 t2 Q) :
    omnibig s1 t1 Q := by
  obtain ⟨s2, t2, R1⟩ := R
  induction R1 generalizing Q with
  | @step_let_ctx s2 x t1 t1' t2 _ IH =>
    refine omnibig_let (fun v1 s2 => omnibig s2 (subst x v1 t2) Q) (IH fun s1b t1b Kb => ?_)
      fun _ _ K => K
    have M := RS _ _ (step_let_ctx Kb)
    cases M with
    | omnibig_let Q1 M1 M2 => exact omnibig_conseq M1 M2
  | step_fix =>
    have M := RS _ _ step_fix
    cases M with
    | omnibig_val h => exact omnibig_fix h
  | step_app_fix E => exact omnibig_app_fix E (RS _ _ (step_app_fix E))
  | step_if => exact omnibig_if (RS _ _ step_if)
  | @step_let x t2 v1 =>
    refine omnibig_let (fun v' s' => v' = v1 ∧ s' = s1) (omnibig_val ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact RS _ _ step_let
  | step_div hn =>
    have M := RS _ _ (step_div hn)
    cases M with
    | omnibig_val h => exact omnibig_div hn h
  | step_rand h =>
    refine omnibig_rand (by omega) fun n2 N2 => ?_
    have M := RS _ _ (step_rand N2)
    cases M with
    | omnibig_val h => exact h
  | step_ref _ =>
    refine omnibig_ref fun p' D => ?_
    have M := RS _ _ (step_ref D)
    cases M with
    | omnibig_val h => exact h
  | step_get hp =>
    have M := RS _ _ (step_get hp)
    cases M with
    | omnibig_val h => exact omnibig_get hp h
  | step_set hp =>
    have M := RS _ _ (step_set hp)
    cases M with
    | omnibig_val h => exact omnibig_set hp h
  | step_free hp =>
    have M := RS _ _ (step_free hp)
    cases M with
    | omnibig_val h => exact omnibig_free hp h

/-- `stepsinto` implies `omnibig`, by the key lemma over all steps of an execution. -/
theorem omnibig_of_stepsinto {s : state} {t : trm} {Q : val → hprop} (M : stepsinto s t Q) :
    omnibig s t Q := by
  induction M with
  | stepsinto_val h => exact omnibig_val h
  | stepsinto_step R _ IH => exact omnibig_of_step_and_omnibig R IH

/-! ## From omni-big-step to inductive small-steps `stepsinto` -/

/-- By induction on the omni-big-step derivation; the let case uses `stepsinto_let`. -/
theorem stepsinto_of_omnibig {s : state} {t : trm} {Q : val → hprop} (M : omnibig s t Q) :
    stepsinto s t Q := by
  induction M with
  | omnibig_val h => exact stepsinto_val h
  | omnibig_fix h =>
    refine stepsinto_step ⟨_, _, step_fix⟩ fun _ _ K => ?_
    cases K
    exact stepsinto_val h
  | omnibig_app_fix E _ IH =>
    subst E
    refine stepsinto_step ⟨_, _, step_app_fix rfl⟩ fun _ _ K => ?_
    cases K with
    | step_app_fix E =>
      cases E
      exact IH
  | @omnibig_let Q1 s x t1 t2 Q M1 M2 IH1 IH2 =>
    by_cases C : ∃ v1 : val, t1 = trm_val v1
    · obtain ⟨v1, rfl⟩ := C
      refine stepsinto_step ⟨_, _, step_let⟩ fun _ _ K => ?_
      cases K with
      | step_let_ctx K1 => cases K1
      | step_let =>
        cases IH1 with
        | stepsinto_val h => exact IH2 _ _ h
        | stepsinto_step R _ => exact (reducible_val_inv R).elim
    · cases IH1 with
      | stepsinto_val _ => exact (C ⟨_, rfl⟩).elim
      | stepsinto_step R K6 =>
        obtain ⟨_, _, S⟩ := R
        refine stepsinto_step ⟨_, _, step_let_ctx S⟩ fun _ _ K => ?_
        cases K with
        | step_let_ctx K' => exact stepsinto_let (K6 _ _ K') fun s1 v1 h => IH2 v1 s1 h
        | step_let => exact (C ⟨_, rfl⟩).elim
  | omnibig_if _ IH =>
    refine stepsinto_step ⟨_, _, step_if⟩ fun _ _ K => ?_
    cases K
    exact IH
  | omnibig_div hn h =>
    refine stepsinto_step ⟨_, _, step_div hn⟩ fun _ _ K => ?_
    cases K
    exact stepsinto_val h
  | omnibig_rand hn h =>
    refine stepsinto_step ⟨_, _, step_rand (n1 := 0) ⟨le_refl 0, hn⟩⟩ fun _ _ K => ?_
    cases K with
    | step_app_fix E => cases E
    | step_rand h1 => exact stepsinto_val (h _ h1)
  | @omnibig_ref s _ _ h =>
    obtain ⟨p, hp, -⟩ := exists_fresh null s
    refine stepsinto_step ⟨_, _, step_ref hp⟩ fun _ _ K => ?_
    cases K with
    | step_app_fix E => cases E
    | step_ref hp' => exact stepsinto_val (h _ hp')
  | omnibig_get hp h =>
    refine stepsinto_step ⟨_, _, step_get hp⟩ fun _ _ K => ?_
    cases K with
    | step_app_fix E => cases E
    | step_get _ => exact stepsinto_val h
  | omnibig_set hp h =>
    refine stepsinto_step ⟨_, _, step_set hp⟩ fun _ _ K => ?_
    cases K
    exact stepsinto_val h
  | omnibig_free hp h =>
    refine stepsinto_step ⟨_, _, step_free hp⟩ fun _ _ K => ?_
    cases K with
    | step_app_fix E => cases E
    | step_free _ => exact stepsinto_val h

/-! ## Omni-big-step agrees with the small-step characterizations -/

theorem stepsinto_eq_omnibig : stepsinto = omnibig := by
  funext s t Q
  exact propext ⟨omnibig_of_stepsinto, stepsinto_of_omnibig⟩

theorem omnibig_iff_ostepsinto : omnibig = ostepsinto := by
  rw [← stepsinto_eq_omnibig, ostepsinto_eq_stepsinto]

/-! # Equivalence for partial correctness -/

/-! ## From co-omni-big-step to coinductive small-steps `costepsinto` -/

/-- Inversion lemma: its conclusion is the disjunction of the rules of `costepsinto`. -/
theorem coomnibig_inv_step : ∀ {t : trm} {s : state} {Q : val → hprop}, coomnibig s t Q →
    (∃ v : val, t = trm_val v ∧ Q v s) ∨
      ((∃ s' t', step s t s' t' ∧ coomnibig s' t' Q) ∧
        ∀ s' t', step s t s' t' → coomnibig s' t' Q)
  | trm_val _, _, _, M => by
    cases M with
    | coomnibig_val h => exact Or.inl ⟨_, rfl, h⟩
  | trm_var _, _, _, M => by cases M
  | trm_fix _ _ _, _, _, M => by
    cases M with
    | coomnibig_fix h =>
      refine Or.inr ⟨⟨_, _, step_fix, coomnibig_val h⟩, fun _ _ S => ?_⟩
      cases S
      exact coomnibig_val h
  | trm_app _ _, s, _, M => by
    cases M with
    | coomnibig_app_fix E M1 =>
      subst E
      refine Or.inr ⟨⟨_, _, step_app_fix rfl, M1⟩, fun _ _ S => ?_⟩
      cases S with
      | step_app_fix E =>
        cases E
        exact M1
    | coomnibig_div hn h =>
      refine Or.inr ⟨⟨_, _, step_div hn, coomnibig_val h⟩, fun _ _ S => ?_⟩
      cases S
      exact coomnibig_val h
    | coomnibig_rand hn h =>
      refine Or.inr ⟨⟨_, _, step_rand (n1 := 0) ⟨le_refl 0, hn⟩,
        coomnibig_val (h 0 ⟨le_refl 0, hn⟩)⟩, fun _ _ S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_rand h1 => exact coomnibig_val (h _ h1)
    | coomnibig_ref h =>
      obtain ⟨p, hp, -⟩ := exists_fresh null s
      refine Or.inr ⟨⟨_, _, step_ref hp, coomnibig_val (h p hp)⟩, fun _ _ S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_ref hp' => exact coomnibig_val (h _ hp')
    | coomnibig_get hp h =>
      refine Or.inr ⟨⟨_, _, step_get hp, coomnibig_val h⟩, fun _ _ S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_get _ => exact coomnibig_val h
    | coomnibig_set hp h =>
      refine Or.inr ⟨⟨_, _, step_set hp, coomnibig_val h⟩, fun _ _ S => ?_⟩
      cases S
      exact coomnibig_val h
    | coomnibig_free hp h =>
      refine Or.inr ⟨⟨_, _, step_free hp, coomnibig_val h⟩, fun _ _ S => ?_⟩
      cases S with
      | step_app_fix E => cases E
      | step_free _ => exact coomnibig_val h
  | trm_let _ t1 _, _, _, M => by
    cases M with
    | coomnibig_let Q1 M1 M2 =>
      refine Or.inr ⟨?_, fun _ _ S => ?_⟩
      · rcases coomnibig_inv_step M1 with ⟨v1, rfl, HQ1⟩ | ⟨⟨_, _, S', M'⟩, _⟩
        · exact ⟨_, _, step_let, M2 _ _ HQ1⟩
        · exact ⟨_, _, step_let_ctx S', coomnibig_let Q1 M' M2⟩
      · cases S with
        | step_let_ctx S1 =>
          rcases coomnibig_inv_step M1 with ⟨v1, rfl, _⟩ | ⟨_, M3⟩
          · cases S1
          · exact coomnibig_let Q1 (M3 _ _ S1) M2
        | step_let =>
          cases M1 with
          | coomnibig_val h => exact M2 _ _ h
  | trm_if _ _ _, _, _, M => by
    cases M with
    | coomnibig_if M1 =>
      refine Or.inr ⟨⟨_, _, step_if, M1⟩, fun _ _ S => ?_⟩
      cases S
      exact M1

/-- `coomnibig` implies `costepsinto`, by coinduction with the inversion lemma. -/
theorem costepsinto_of_coeval {s : state} {t : trm} {Q : val → hprop} (M : coomnibig s t Q) :
    costepsinto s t Q := by
  refine costepsinto.coind coomnibig ?_ s t Q M
  intro s t Q M
  rcases coomnibig_inv_step M with ⟨v, rfl, HQ⟩ | ⟨⟨_, _, S, _⟩, M2⟩
  · exact costepsinto.functor_val HQ
  · exact costepsinto.functor_step ⟨_, _, S⟩ M2

/-! ## From coinductive small-steps `costepsinto` to co-omni-big-step -/

/-- Inversion for let-bindings, first part: the bound term. -/
theorem costepsinto_let_inv_ctx {x : var} {s1 : state} {t1 t2 : trm} {Q Q1 : val → hprop}
    (M : costepsinto s1 (trm_let x t1 t2) Q)
    (WQ : (fun (v : val) s => steps s1 t1 s (trm_val v)) ===> Q1) : costepsinto s1 t1 Q1 := by
  refine costepsinto.coind
    (fun s1 t1 Q1 => ∃ x t2 Q, costepsinto s1 (trm_let x t1 t2) Q ∧
      (fun (v : val) s => steps s1 t1 s (trm_val v)) ===> Q1) ?_ s1 t1 Q1 ⟨x, t2, Q, M, WQ⟩
  rintro s1 t1 Q1 ⟨x, t2, Q, M, WQ⟩
  cases M with
  | costepsinto_step M0 M' =>
    by_cases C : ∃ v1 : val, t1 = trm_val v1
    · obtain ⟨v1, rfl⟩ := C
      exact costepsinto.functor_val (WQ _ _ steps_refl)
    · refine costepsinto.functor_step ?_ fun s2 t1' S =>
        ⟨x, t2, Q, M' _ _ (step_let_ctx S), fun v s R => WQ v s (steps_step S R)⟩
      obtain ⟨_, _, S⟩ := M0
      cases S with
      | step_let_ctx S => exact ⟨_, _, S⟩
      | step_let => exact (C ⟨_, rfl⟩).elim

/-- Inversion for let-bindings, second part: the continuation. -/
theorem costepsinto_let_inv_cont {s1 s2 : state} {v1 : val} {x : var} {t1 t2 : trm}
    {Q : val → hprop} (M : costepsinto s1 (trm_let x t1 t2) Q) (R : steps s1 t1 s2 v1) :
    costepsinto s2 (subst x v1 t2) Q := by
  generalize E : trm_val v1 = t1' at R
  induction R with
  | steps_refl =>
    subst E
    cases M with
    | costepsinto_step _ M' => exact M' _ _ step_let
  | steps_step S _ IH =>
    cases M with
    | costepsinto_step _ M' => exact IH (M' _ _ (step_let_ctx S)) E

theorem costepsinto_let_inv {s1 : state} {x : var} {t1 t2 : trm} {Q : val → hprop}
    (M : costepsinto s1 (trm_let x t1 t2) Q) :
    ∃ Q1, costepsinto s1 t1 Q1 ∧ ∀ v1 s2, Q1 v1 s2 → costepsinto s2 (subst x v1 t2) Q :=
  ⟨fun v s => steps s1 t1 s (trm_val v), costepsinto_let_inv_ctx M fun _ _ h => h,
    fun _ _ K => costepsinto_let_inv_cont M K⟩

/-- A configuration that is a value satisfies the postcondition. -/
theorem costepsinto_val_inv {s : state} {v : val} {Q : val → hprop}
    (M : costepsinto s v Q) : Q v s := by
  cases M with
  | costepsinto_val h => exact h
  | costepsinto_step R _ => exact (reducible_val_inv R).elim

/-- `costepsinto` implies `coomnibig`, by coinduction. -/
theorem coomnibig_of_costepsinto {s : state} {t : trm} {Q : val → hprop}
    (M : costepsinto s t Q) : coomnibig s t Q := by
  refine coomnibig.coind costepsinto ?_ s t Q M
  intro s t Q M
  cases t with
  | trm_val v => exact coomnibig.functor_val (costepsinto_val_inv M)
  | trm_var _ =>
    cases M with
    | costepsinto_step R _ =>
      obtain ⟨_, _, S⟩ := R
      cases S
  | trm_fix _ _ _ =>
    cases M with
    | costepsinto_step _ M1 => exact coomnibig.functor_fix (costepsinto_val_inv (M1 _ _ step_fix))
  | trm_app _ _ =>
    cases M with
    | costepsinto_step R M1 =>
      obtain ⟨_, _, S⟩ := R
      cases S with
      | step_app_fix E => exact coomnibig.functor_app_fix E (M1 _ _ (step_app_fix E))
      | step_div hn => exact coomnibig.functor_div hn (costepsinto_val_inv (M1 _ _ (step_div hn)))
      | step_rand h =>
        exact coomnibig.functor_rand (by omega) fun _ h1 =>
          costepsinto_val_inv (M1 _ _ (step_rand h1))
      | step_ref _ =>
        exact coomnibig.functor_ref fun _ D' => costepsinto_val_inv (M1 _ _ (step_ref D'))
      | step_get hp => exact coomnibig.functor_get hp (costepsinto_val_inv (M1 _ _ (step_get hp)))
      | step_set hp => exact coomnibig.functor_set hp (costepsinto_val_inv (M1 _ _ (step_set hp)))
      | step_free hp =>
        exact coomnibig.functor_free hp (costepsinto_val_inv (M1 _ _ (step_free hp)))
  | trm_let _ _ _ =>
    obtain ⟨Q1, M1, M2⟩ := costepsinto_let_inv M
    exact coomnibig.functor_let Q1 M1 M2
  | trm_if _ _ _ =>
    cases M with
    | costepsinto_step R M1 =>
      obtain ⟨_, _, S⟩ := R
      cases S
      exact coomnibig.functor_if (M1 _ _ step_if)

/-! ## Co-omni-big-step agrees with the small-step characterizations -/

theorem costepsinto_eq_omnibigp : costepsinto = coomnibig := by
  funext s t Q
  exact propext ⟨coomnibig_of_costepsinto, costepsinto_of_coeval⟩

/-- Coinductive omni-big-step is the standard small-step partial correctness. -/
theorem coomnibig_eq_partial : coomnibig = partial' := by
  rw [← costepsinto_eq_partial, costepsinto_eq_omnibigp]

/-! # Equivalence for divergence -/

/-- Small-step divergence is coinductive omni-big-step divergence. -/
theorem stepsinf_eq_coomnidiv : stepsinf = coomnidiv := by
  funext s t
  apply propext
  unfold coomnidiv
  rw [stepsinf_iff_omnibigps_Empty, ← costepsinto_eq_omnibigp, costepsinto_eq_partial]

end Omni
