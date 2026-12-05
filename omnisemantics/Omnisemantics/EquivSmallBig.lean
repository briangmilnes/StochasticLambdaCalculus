/-
Imperative λ-calculus: equivalence of the small-step and big-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/EquivSmallBig.v`.
-/
import Omnisemantics.Small
import Omnisemantics.Big

namespace Omni

/-! ## From small-step to big-step -/

/-- Key lemma: a step followed by a big-step evaluation is a big-step evaluation. -/
theorem big_of_step_and_eval {s1 s2 s3 : state} {t1 t2 : trm} {v : val}
    (M1 : step s1 t1 s2 t2) (M2 : big s2 t2 s3 v) : big s1 t1 s3 v := by
  induction M1 generalizing s3 v with
  | step_let_ctx _ IH =>
    cases M2 with
    | big_let M3 M4 => exact big_let (IH M3) M4
  | step_fix =>
    cases M2
    exact big_fix
  | step_app_fix E => exact big_app_fix E M2
  | step_if => exact big_if M2
  | step_let => exact big_let big_val M2
  | step_div h =>
    cases M2
    exact big_div h
  | step_rand h =>
    cases M2
    exact big_rand h
  | step_ref h =>
    cases M2
    exact big_ref h
  | step_get h =>
    cases M2
    exact big_get h
  | step_set h =>
    cases M2
    exact big_set h
  | step_free h =>
    cases M2
    exact big_free h

/-- Induction over the steps of an execution. -/
theorem big_of_steps {s1 s2 : state} {t : trm} {v : val} (M : steps s1 t s2 (trm_val v)) :
    big s1 t s2 v := by
  generalize E : trm_val v = t' at M
  induction M with
  | steps_refl =>
    subst E
    exact big_val
  | steps_step S _ IH => exact big_of_step_and_eval S (IH E)

/-! ## From big-step to small-step -/

/-- Context rule: a sequence of steps under a let-context. -/
theorem steps_let {s1 s2 s3 : state} {v1 v3 : val} {x : var} {t1 t2 : trm}
    (M1 : steps s1 t1 s2 (trm_val v1)) (M2 : steps s2 (subst x v1 t2) s3 v3) :
    steps s1 (trm_let x t1 t2) s3 v3 := by
  generalize E : trm_val v1 = t1' at M1
  induction M1 with
  | steps_refl =>
    subst E
    exact steps_step step_let M2
  | steps_step R1 _ IH => exact steps_step (step_let_ctx R1) (IH M2 E)

/-- Induction over the big-step derivation; the let case uses `steps_let`. -/
theorem steps_of_eval {s1 s2 : state} {t : trm} {v : val} (M : big s1 t s2 v) :
    steps s1 t s2 (trm_val v) := by
  induction M with
  | big_val => exact steps_refl
  | big_fix => exact steps_step step_fix steps_refl
  | big_app_fix E _ IH => exact steps_step (step_app_fix E) IH
  | big_let _ _ IH1 IH2 => exact steps_let IH1 IH2
  | big_if _ IH => exact steps_step step_if IH
  | big_div h => exact steps_step (step_div h) steps_refl
  | big_rand h => exact steps_step (step_rand h) steps_refl
  | big_ref h => exact steps_step (step_ref h) steps_refl
  | big_get h => exact steps_step (step_get h) steps_refl
  | big_set h => exact steps_step (step_set h) steps_refl
  | big_free h => exact steps_step (step_free h) steps_refl

/-! ## Equivalence of small-step and big-step -/

theorem big_iff_steps {s s' : state} {t : trm} {v : val} :
    big s t s' v ↔ steps s t s' (trm_val v) :=
  ⟨steps_of_eval, big_of_steps⟩

end Omni
