/-
Equivalence of big-step evaluation and call-by-value small-step reduction.
Arthur's counterpart is `ln/BigStep_Equivalence.v` (Arthur Charguéraud, March 2009).

Main results: `bigstep_to_cbv_star` (big-step implies small-step), `cbv_star_to_bigstep`
(small-step implies big-step), `equivalence_result` (Arthur's `equivalence`), and
`cbv_star_to_bigstep'`, Arthur's second proof of small-step implies big-step, by strong
induction on the number of steps.

Names follow `BigStep_Definitions.lean`: Arthur's `beta` is `cbv`, his `beta_star` is
`cbv_star`, his `beta_starn` is `cbv_starn`, and his `reds` is `bigstep`.

| #  | Arthur (Rocq)              | Lean                        | Statement                                     |
| -- | -------------------------- | --------------------------- | --------------------------------------------- |
| 1  | `reds_red_val`             | `bigstep_red_val`           | body t ∧ value v ∧ t^v ⇓ r ⇒ (abs t) v ⇓ r    |
| 2  | `beta_star_trans`          | `cbv_star_trans`            | transitivity of `cbv_star`                    |
| 3  | `reds_to_value`            | `bigstep_to_value`          | t ⇓ v ⇒ value v                               |
| 4  | `beta_star_app1`           | `cbv_star_app_1`            | congruence in the function position           |
| 5  | `beta_star_app2`           | `cbv_star_app_2`            | congruence in the argument position           |
| 6  | `reds_to_beta_star`        | `bigstep_to_cbv_star`       | t ⇓ v ⇒ t −→cbv∗ v ∧ value v                  |
| 7  | `beta_reds_to_reds`        | `cbv_bigstep_to_bigstep`    | t −→cbv t' ∧ t' ⇓ v ⇒ t ⇓ v                   |
| 8  | `beta_star_to_reds`        | `cbv_star_to_bigstep`       | t −→cbv∗ v ∧ value v ⇒ t ⇓ v                  |
| 9  | `equivalence_result`       | `equivalence_result`        | `equivalence`                                 |
| 10 | `beta_starn_regular`       | `cbv_starn_regular`         | regularity of `cbv_starn`                     |
| 11 | `beta_starn_to_beta_star`  | `cbv_starn_to_cbv_star`     | n-step ⇒ multi-step                           |
| 12 | `beta_star_to_beta_starn`  | `cbv_star_to_cbv_starn`     | multi-step ⇒ ∃ n, n-step                      |
| 13 | `beta_starn_inv`           | `cbv_starn_inv`             | first step of a non-value                     |
| 14 | `beta_starn_inv_val`       | `cbv_starn_inv_val`         | a value reduces only to itself                |
| 15 | `beta_starn_inv_app`       | `cbv_starn_inv_app`         | splitting the reduction of an application     |
| 16 | `beta_starn_to_red`        | `cbv_starn_to_bigstep`      | n-step to a value ⇒ big-step                  |
| 17 | `beta_star_to_red`         | `cbv_star_to_bigstep'`      | second proof of row 8                         |
| -  | (inline `false_invert`)    | `value_no_cbv`              | a value takes no `cbv` step (HOIST to Lambda) |

Arthur's inductive `beta_starn` is `cbv_starn` here. Arthur's `peano_induction` is
`Nat.strong_induction_on`, and his `math_rewrite` and `with maths` are `omega` and `simp`.
In row 7 the hypothesis `value v` is unused; it is kept to match Arthur's statement.
-/
import LocallyNameless.Models.BigStep.BigStep_Infrastructure

namespace LN

open trm

-- HOIST: to Models/Lambda/Lambda_Infrastructure.lean

/-- A value takes no call-by-value step (Arthur's inline `false_invert`). -/
theorem value_no_cbv {t t' : trm} (hv : value t) (h : cbv t t') : False := by
  cases hv
  cases h

-- end HOIST

/-! ## Basic lemmas used in the proofs -/

/-- Arthur's `reds_red_val`. -/
theorem bigstep_red_val {t1 v2 r : trm} (hb : body t1) (hv : value v2)
    (h : bigstep (t1 ^ v2) r) : bigstep (app (abs t1) v2) r :=
  bigstep.app (bigstep.val (value.abs hb)) (bigstep.val hv) h

/-- Arthur's `beta_star_trans`. -/
theorem cbv_star_trans {t1 t2 t3 : trm} (h1 : cbv_star t1 t2) (h2 : cbv_star t2 t3) :
    cbv_star t1 t3 := by
  induction h1 with
  | refl _ => exact h2
  | head s _ ih => exact cbv_star.head s (ih h2)

/-- Arthur's `reds_to_value`. -/
theorem bigstep_to_value {t v : trm} (h : bigstep t v) : value v :=
  (bigstep_regular h).2

/-! ## From big-step to small-step -/

/-- Arthur's `beta_star_app1`. -/
theorem cbv_star_app_1 {t1 t1' t2 : trm} (ht2 : lc t2) (h : cbv_star t1 t1') :
    cbv_star (app t1 t2) (app t1' t2) := by
  induction h with
  | refl h => exact cbv_star.refl (lc.app h ht2)
  | head s _ ih => exact cbv_star.head (cbv.app_1 s ht2) ih

/-- Arthur's `beta_star_app2`. -/
theorem cbv_star_app_2 {t1 t2 t2' : trm} (hv : value t1) (h : cbv_star t2 t2') :
    cbv_star (app t1 t2) (app t1 t2') := by
  induction h with
  | refl h => exact cbv_star.refl (lc.app (value_regular hv) h)
  | head s _ ih => exact cbv_star.head (cbv.app_2 hv s) ih

/-- Arthur's `reds_to_beta_star`: `t ⇓ v ⇒ t −→cbv∗ v ∧ value v`. -/
theorem bigstep_to_cbv_star {t v : trm} (h : bigstep t v) : cbv_star t v ∧ value v := by
  induction h with
  | val hv => exact ⟨cbv_star.refl (value_regular hv), hv⟩
  | @app t1 t2 t3 v2 v3 _ h2 _ ih1 ih2 ih3 =>
    have hb : body t3 := by
      cases ih1.2 with
      | abs hb => exact hb
    refine ⟨?_, ih3.2⟩
    exact cbv_star_trans (cbv_star_app_1 (bigstep_regular h2).1 ih1.1)
      (cbv_star_trans (cbv_star_app_2 ih1.2 ih2.1) (cbv_star.head (cbv.reduce hb ih2.2) ih3.1))

/-! ## From small-step to big-step (the simpler proof) -/

/-- Arthur's `beta_reds_to_reds`. -/
theorem cbv_bigstep_to_bigstep {t t' v : trm} (hs : cbv t t') (h : bigstep t' v)
    (_hv : value v) : bigstep t v := by
  induction hs generalizing v with
  | reduce hb hu => exact bigstep_red_val hb hu h
  | app_1 _ _ ih =>
    cases h with
    | val hv => cases hv
    | app h1 h2 h3 => exact bigstep.app (ih h1 (bigstep_to_value h1)) h2 h3
  | app_2 _ _ ih =>
    cases h with
    | val hv => cases hv
    | app h1 h2 h3 => exact bigstep.app h1 (ih h2 (bigstep_to_value h2)) h3

/-- Arthur's `beta_star_to_reds`: `t −→cbv∗ v ∧ value v ⇒ t ⇓ v`. -/
theorem cbv_star_to_bigstep {t v : trm} (h : cbv_star t v) (hv : value v) : bigstep t v := by
  induction h with
  | refl _ => exact bigstep.val hv
  | head s _ ih => exact cbv_bigstep_to_bigstep s (ih hv) hv

/-! ## Proof of equivalence -/

/-- Arthur's `equivalence_result`. -/
theorem equivalence_result : equivalence := fun _ _ =>
  ⟨bigstep_to_cbv_star, fun ⟨h, hv⟩ => cbv_star_to_bigstep h hv⟩

/-! ## Another proof of small-step implies big-step -/

/-- Arthur's `beta_starn`: `cbv_starn n t1 t2` when `t1` reduces to `t2` in exactly `n`
call-by-value steps. -/
inductive cbv_starn : ℕ → trm → trm → Prop
  | refl {t : trm} : lc t → cbv_starn 0 t t
  | head {n : ℕ} {t1 t2 t3 : trm} : cbv t1 t2 → cbv_starn n t2 t3 → cbv_starn (n + 1) t1 t3

/-- Arthur's `beta_starn_regular`. -/
theorem cbv_starn_regular {n : ℕ} {t t' : trm} (h : cbv_starn n t t') : lc t ∧ lc t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | head s _ ih => exact ⟨(cbv_regular s).1, ih.2⟩

/-- Arthur's `beta_starn_to_beta_star`. -/
theorem cbv_starn_to_cbv_star {n : ℕ} {t1 t2 : trm} (h : cbv_starn n t1 t2) :
    cbv_star t1 t2 := by
  induction h with
  | refl h => exact cbv_star.refl h
  | head s _ ih => exact cbv_star.head s ih

/-- Arthur's `beta_star_to_beta_starn`. -/
theorem cbv_star_to_cbv_starn {t1 t2 : trm} (h : cbv_star t1 t2) : ∃ n, cbv_starn n t1 t2 := by
  induction h with
  | refl h => exact ⟨0, cbv_starn.refl h⟩
  | head s _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, cbv_starn.head s hn⟩

/-- Arthur's `beta_starn_inv`. -/
theorem cbv_starn_inv {n : ℕ} {t v : trm} (h : cbv_starn n t v) (_hv : value v)
    (ht : ¬ value t) : ∃ t', cbv t t' ∧ cbv_starn (n - 1) t' v := by
  cases h with
  | refl _ => exact absurd _hv ht
  | head s h' => exact ⟨_, s, by simpa using h'⟩

/-- Arthur's `beta_starn_inv_val`. -/
theorem cbv_starn_inv_val {n : ℕ} {t v : trm} (h : cbv_starn n t v) (ht : value t) : t = v := by
  cases h with
  | refl _ => rfl
  | head s _ => exact (value_no_cbv ht s).elim

/-- Arthur's `beta_starn_inv_app`: an `n`-step reduction of `t1 t2` to a value first reduces
`t1` and then `t2` to values, each in fewer than `n` steps, and then reduces the application
of the two values in at most `n` steps. -/
theorem cbv_starn_inv_app {n : ℕ} {t1 t2 v : trm} (h : cbv_starn n (app t1 t2) v)
    (hv : value v) :
    ∃ n1 v1 n2 v2 n3,
      cbv_starn n1 t1 v1 ∧ value v1 ∧ cbv_starn n2 t2 v2 ∧ value v2 ∧
      cbv_starn n3 (app v1 v2) v ∧ n1 < n ∧ n2 < n ∧ n3 ≤ n := by
  generalize hT : app t1 t2 = T at h
  induction h generalizing t1 t2 with
  | refl _ => subst hT; cases hv
  | @head n _ _ _ s h' ih =>
    subst hT
    cases s with
    | reduce hb hu =>
      exact ⟨0, _, 0, _, n + 1, cbv_starn.refl (value_regular (value.abs hb)), value.abs hb,
        cbv_starn.refl (value_regular hu), hu, cbv_starn.head (cbv.reduce hb hu) h',
        by omega, by omega, le_refl _⟩
    | app_1 s1 _ =>
      obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := ih hv rfl
      exact ⟨n1 + 1, v1, n2, v2, n3, cbv_starn.head s1 S1, V1, S2, V2, S3,
        by omega, by omega, by omega⟩
    | app_2 _ s2 =>
      obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := ih hv rfl
      exact ⟨n1, v1, n2 + 1, v2, n3, S1, V1, cbv_starn.head s2 S2, V2, S3,
        by omega, by omega, by omega⟩

/-- Arthur's `beta_starn_to_red`, by strong induction on the number of steps. -/
theorem cbv_starn_to_bigstep (n : ℕ) :
    ∀ {t v : trm}, cbv_starn n t v → value v → bigstep t v := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro t v Rn hv
  cases t with
  | bvar i =>
    obtain ⟨_, s, _⟩ := cbv_starn_inv Rn hv (fun h => by cases h)
    cases s
  | fvar x =>
    obtain ⟨_, s, _⟩ := cbv_starn_inv Rn hv (fun h => by cases h)
    cases s
  | abs t =>
    have ht : value (abs t) := value_of_lc_abs (cbv_starn_regular Rn).1
    rw [cbv_starn_inv_val Rn ht]
    exact bigstep.val hv
  | app t1 t2 =>
    obtain ⟨n1, v1, n2, v2, n3, S1, V1, S2, V2, S3, L1, L2, L3⟩ := cbv_starn_inv_app Rn hv
    cases V1 with
    | @abs t3 hb =>
    cases S3 with
    | refl _ => cases hv
    | @head m _ _ _ s S3' =>
      cases s with
      | reduce _ _ =>
        exact bigstep.app (IH n1 L1 S1 (value.abs hb)) (IH n2 L2 S2 V2) (IH m (by omega) S3' hv)
      | app_1 s' _ => cases s'
      | app_2 _ s' => exact (value_no_cbv V2 s').elim

/-- Arthur's `beta_star_to_red`: the second proof of `cbv_star_to_bigstep`. -/
theorem cbv_star_to_bigstep' {t v : trm} (h : cbv_star t v) (hv : value v) : bigstep t v := by
  obtain ⟨n, hn⟩ := cbv_star_to_cbv_starn h
  exact cbv_starn_to_bigstep n hn hv

end LN
