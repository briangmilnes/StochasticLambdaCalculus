/-
Equivalence of big-step evaluation and call-by-value small-step reduction.
The counterpart in Charguéraud's Rocq development is `ln/BigStep_Equivalence.v` (Arthur Charguéraud, March 2009).

Main results: `reds_to_beta_star` (big-step implies small-step), `beta_star_to_reds`
(small-step implies big-step), `equivalence_result` (the Rocq name `equivalence`), and
`beta_star_to_red`, the Rocq file's second proof of small-step implies big-step, by strong
induction on the number of steps.

Names are the Rocq names (`BigStep_Definitions.lean`): `beta` is call-by-value reduction (Lambda's
`cbv`), `beta_star` its closure, `beta_starn` its `n`-step closure, and `reds` big-step
evaluation (the paper's `bigstep`, `t ⇓ v`).

| #  | Rocq                       | Lean                        | Statement                                     |
| -- | -------------------------- | --------------------------- | --------------------------------------------- |
| 1  | `reds_red_val`             | `reds_red_val`              | body t ∧ value v ∧ t^v ⇓ r ⇒ (abs t) v ⇓ r    |
| 2  | `beta_star_trans`          | `beta_star_trans`           | transitivity of `beta_star`                   |
| 3  | `reds_to_value`            | `reds_to_value`             | t ⇓ v ⇒ value v                               |
| 4  | `beta_star_app1`           | `beta_star_app1`            | congruence in the function position           |
| 5  | `beta_star_app2`           | `beta_star_app2`            | congruence in the argument position           |
| 6  | `reds_to_beta_star`        | `reds_to_beta_star`         | t ⇓ v ⇒ t −→cbv∗ v ∧ value v                  |
| 7  | `beta_reds_to_reds`        | `beta_reds_to_reds`         | t −→cbv t' ∧ t' ⇓ v ⇒ t ⇓ v                   |
| 8  | `beta_star_to_reds`        | `beta_star_to_reds`         | t −→cbv∗ v ∧ value v ⇒ t ⇓ v                  |
| 9  | `equivalence_result`       | `equivalence_result`        | `equivalence`                                 |
| 10 | `beta_starn_regular`       | `beta_starn_regular`        | regularity of `beta_starn`                    |
| 11 | `beta_starn_to_beta_star`  | `beta_starn_to_beta_star`   | n-step ⇒ multi-step                           |
| 12 | `beta_star_to_beta_starn`  | `beta_star_to_beta_starn`   | multi-step ⇒ ∃ n, n-step                      |
| 13 | `beta_starn_inv`           | `beta_starn_inv`            | first step of a non-value                     |
| 14 | `beta_starn_inv_val`       | `beta_starn_inv_val`        | a value reduces only to itself                |
| 15 | `beta_starn_inv_app`       | `beta_starn_inv_app`        | splitting the reduction of an application     |
| 16 | `beta_starn_to_red`        | `beta_starn_to_red`         | n-step to a value ⇒ big-step                  |
| 17 | `beta_star_to_red`         | `beta_star_to_red`          | second proof of row 8                         |
| -  | (inline `false_invert`)    | `value_no_cbv`              | a value takes no `cbv` step (`Lambda_Infrastructure`) |

The Rocq `peano_induction` is `Nat.strong_induction_on`, and the Rocq `math_rewrite` and
`with maths` are `omega` and `simp`. In row 7 the hypothesis `value v` is unused; it is kept to
match the Rocq statement.
-/
import LocallyNameless.Models.BigStep.BigStep_Infrastructure

namespace LN.BigStep

open trm

/-! ## Basic lemmas used in the proofs -/

/-- The Rocq lemma `reds_red_val`. -/
theorem reds_red_val {t1 v2 r : trm} (hb : body t1) (hv : value v2)
    (h : reds (t1 ^ v2) r) : reds (app (abs t1) v2) r :=
  reds.red (reds.val (value.abs hb)) (reds.val hv) h

/-- The Rocq lemma `beta_star_trans`. -/
theorem beta_star_trans {t1 t2 t3 : trm} (h1 : beta_star t1 t2) (h2 : beta_star t2 t3) :
    beta_star t1 t3 := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact beta_star.step s (ih h2)

/-- The Rocq lemma `reds_to_value`. -/
theorem reds_to_value {t v : trm} (h : reds t v) : value v :=
  (bigstep_regular h).2

/-! ## From big-step to small-step -/

/-- The Rocq lemma `beta_star_app1`. -/
theorem beta_star_app1 {t1 t1' t2 : trm} (ht2 : term t2) (h : beta_star t1 t1') :
    beta_star (app t1 t2) (app t1' t2) := by
  induction h with
  | refl h => exact beta_star.refl (term.app h ht2)
  | step s _ ih => exact beta_star.step (beta.app1 s ht2) ih

/-- The Rocq lemma `beta_star_app2`. -/
theorem beta_star_app2 {t1 t2 t2' : trm} (hv : value t1) (h : beta_star t2 t2') :
    beta_star (app t1 t2) (app t1 t2') := by
  induction h with
  | refl h => exact beta_star.refl (term.app (value_regular hv) h)
  | step s _ ih => exact beta_star.step (beta.app2 hv s) ih

/-- The Rocq lemma `reds_to_beta_star`: `t ⇓ v ⇒ t −→cbv∗ v ∧ value v`. -/
theorem reds_to_beta_star {t v : trm} (h : reds t v) : beta_star t v ∧ value v := by
  induction h with
  | val hv => exact ⟨beta_star.refl (value_regular hv), hv⟩
  | @red t1 t2 t3 v2 v3 _ h2 _ ih1 ih2 ih3 =>
    have hb : body t3 := by
      cases ih1.2 with
      | abs hb => exact hb
    refine ⟨?_, ih3.2⟩
    exact beta_star_trans (beta_star_app1 (bigstep_regular h2).1 ih1.1)
      (beta_star_trans (beta_star_app2 ih1.2 ih2.1) (beta_star.step (beta.red hb ih2.2) ih3.1))

/-! ## From small-step to big-step (the simpler proof) -/

/-- The Rocq lemma `beta_reds_to_reds`. -/
theorem beta_reds_to_reds {t t' v : trm} (hs : beta t t') (h : reds t' v)
    (_hv : value v) : reds t v := by
  induction hs generalizing v with
  | reduce hb hu => exact reds_red_val hb hu h
  | app_1 _ _ ih =>
    cases h with
    | val hv => cases hv
    | red h1 h2 h3 => exact reds.red (ih h1 (reds_to_value h1)) h2 h3
  | app_2 _ _ ih =>
    cases h with
    | val hv => cases hv
    | red h1 h2 h3 => exact reds.red h1 (ih h2 (reds_to_value h2)) h3

/-- The Rocq lemma `beta_star_to_reds`: `t −→cbv∗ v ∧ value v ⇒ t ⇓ v`. -/
theorem beta_star_to_reds {t v : trm} (h : beta_star t v) (hv : value v) : reds t v := by
  induction h with
  | refl _ => exact reds.val hv
  | step s _ ih => exact beta_reds_to_reds s (ih hv) hv

/-! ## Proof of equivalence -/

/-- The Rocq lemma `equivalence_result`. -/
theorem equivalence_result : equivalence := fun _ _ =>
  ⟨reds_to_beta_star, fun ⟨h, hv⟩ => beta_star_to_reds h hv⟩

/-! ## Another proof of small-step implies big-step -/

/-- The Rocq inductive `beta_starn`: `beta_starn n t1 t2` when `t1` reduces to `t2` in exactly `n`
call-by-value steps. -/
inductive beta_starn : ℕ → trm → trm → Prop
  | refl {t : trm} : term t → beta_starn 0 t t
  | step {n : ℕ} {t1 t2 t3 : trm} : beta t1 t2 → beta_starn n t2 t3 → beta_starn (n + 1) t1 t3

/-- The Rocq lemma `beta_starn_regular`. -/
theorem beta_starn_regular {n : ℕ} {t t' : trm} (h : beta_starn n t t') : term t ∧ term t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | step s _ ih => exact ⟨(beta_regular s).1, ih.2⟩

/-- The Rocq lemma `beta_starn_to_beta_star`. -/
theorem beta_starn_to_beta_star {n : ℕ} {t1 t2 : trm} (h : beta_starn n t1 t2) :
    beta_star t1 t2 := by
  induction h with
  | refl h => exact beta_star.refl h
  | step s _ ih => exact beta_star.step s ih

/-- The Rocq lemma `beta_star_to_beta_starn`. -/
theorem beta_star_to_beta_starn {t1 t2 : trm} (h : beta_star t1 t2) :
    ∃ n, beta_starn n t1 t2 := by
  induction h with
  | refl h => exact ⟨0, beta_starn.refl h⟩
  | step s _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, beta_starn.step s hn⟩

/-- The Rocq lemma `beta_starn_inv`. -/
theorem beta_starn_inv {n : ℕ} {t v : trm} (h : beta_starn n t v) (_hv : value v)
    (ht : ¬ value t) : ∃ t', beta t t' ∧ beta_starn (n - 1) t' v := by
  cases h with
  | refl _ => exact absurd _hv ht
  | step s h' => exact ⟨_, s, by simpa using h'⟩

/-- The Rocq lemma `beta_starn_inv_val`. -/
theorem beta_starn_inv_val {n : ℕ} {t v : trm} (h : beta_starn n t v) (ht : value t) :
    t = v := by
  cases h with
  | refl _ => rfl
  | step s _ => exact (value_no_cbv ht s).elim

/-- The Rocq lemma `beta_starn_inv_app`: an `n`-step reduction of `t1 t2` to a value first reduces
`t1` and then `t2` to values, each in fewer than `n` steps, and then reduces the application
of the two values in at most `n` steps. -/
theorem beta_starn_inv_app {n : ℕ} {t1 t2 v : trm} (h : beta_starn n (app t1 t2) v)
    (hv : value v) :
    ∃ n1 v1 n2 v2 n3,
      beta_starn n1 t1 v1 ∧ value v1 ∧ beta_starn n2 t2 v2 ∧ value v2 ∧
      beta_starn n3 (app v1 v2) v ∧ n1 < n ∧ n2 < n ∧ n3 ≤ n := by
  generalize hT : app t1 t2 = T at h
  induction h generalizing t1 t2 with
  | refl _ => subst hT; cases hv
  | @step n _ _ _ s h' ih =>
    subst hT
    cases s with
    | reduce hb hu =>
      exact ⟨0, _, 0, _, n + 1, beta_starn.refl (value_regular (value.abs hb)), value.abs hb,
        beta_starn.refl (value_regular hu), hu, beta_starn.step (beta.red hb hu) h',
        by omega, by omega, le_refl _⟩
    | app_1 s1 _ =>
      obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := ih hv rfl
      exact ⟨n1 + 1, v1, n2, v2, n3, beta_starn.step s1 S1, V1, S2, V2, S3,
        by omega, by omega, by omega⟩
    | app_2 _ s2 =>
      obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := ih hv rfl
      exact ⟨n1, v1, n2 + 1, v2, n3, S1, V1, beta_starn.step s2 S2, V2, S3,
        by omega, by omega, by omega⟩

/-- The Rocq lemma `beta_starn_to_red`, by strong induction on the number of steps. -/
theorem beta_starn_to_red (n : ℕ) :
    ∀ {t v : trm}, beta_starn n t v → value v → reds t v := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro t v Rn hv
  cases t with
  | bvar i =>
    obtain ⟨_, s, _⟩ := beta_starn_inv Rn hv (fun h => by cases h)
    cases s
  | fvar x =>
    obtain ⟨_, s, _⟩ := beta_starn_inv Rn hv (fun h => by cases h)
    cases s
  | abs t =>
    have ht : value (abs t) := value_of_lc_abs (beta_starn_regular Rn).1
    rw [beta_starn_inv_val Rn ht]
    exact reds.val hv
  | app t1 t2 =>
    obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := beta_starn_inv_app Rn hv
    cases V1 with
    | @abs t3 hb =>
    cases S3 with
    | refl _ => cases hv
    | @step m _ _ _ s S3' =>
      cases s with
      | reduce _ _ =>
        exact reds.red (IH n1 L1 S1 (value.abs hb)) (IH n2 L2 S2 V2) (IH m (by omega) S3' hv)
      | app_1 s' _ => cases s'
      | app_2 _ s' => exact (value_no_cbv V2 s').elim

/-- The Rocq lemma `beta_star_to_red`: the second proof of `beta_star_to_reds`. -/
theorem beta_star_to_red {t v : trm} (h : beta_star t v) (hv : value v) : reds t v := by
  obtain ⟨n, hn⟩ := beta_star_to_beta_starn h
  exact beta_starn_to_red n hn hv

end LN.BigStep
