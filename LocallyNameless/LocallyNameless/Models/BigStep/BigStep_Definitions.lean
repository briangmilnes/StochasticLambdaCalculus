/-
Charguéraud 2012, §5.2: big-step reduction on λ-terms in locally nameless style, the
call-by-value multi-step relation it is compared with, and the statement of their
equivalence. Arthur's counterpart is `ln/BigStep_Definitions.v` (Arthur Charguéraud, March
2009).

| #  | Arthur (Rocq, `BigStep_Definitions.v`) | Lean                         | Note                    |
| -- | -------------------------------------- | ---------------------------- | ----------------------- |
| 1  | `trm`                                  | `trm`                        | `Lambda_Definitions`    |
| 2  | `open_rec`, `open` (`t ^^ u`)          | `open_rec`, `t ^ u`          | `Lambda_Definitions`    |
| 3  | `term`                                 | `lc`                         | `Lambda_Definitions`    |
| 4  | `body`                                 | `body`                       | `Lambda_Definitions`    |
| 5  | `value` (`value_abs`)                  | `value` (`value.abs`)        | premise differs, see 1  |
| 6  | `beta` (`beta_red`, `beta_app1`, `beta_app2`) | `cbv` (`reduce`, `app_1`, `app_2`) | `Lambda_Definitions` |
| 7  | `beta_star` (`beta_star_refl`, `beta_star_step`) | `cbv_star` (`refl`, `head`) | this file      |
| 8  | `reds` (`reds_val`, `reds_red`)        | `bigstep` (`val`, `app`)     | this file               |
| 9  | `equivalence`                          | `equivalence`                | this file               |
| 10 | (not in Arthur's file)                 | `bigstep_regular`            | `lc t ∧ value v`        |

Differences from Arthur's file:

1. Arthur's `value_abs` has the premise `term (trm_abs t1)`; `value.abs` in
   `Lambda_Definitions.lean` has `body t`. The two are equivalent by `lc_abs_iff_body`;
   `value_of_lc_abs` in `BigStep_Infrastructure.lean` states Arthur's constructor.
2. Arthur's `BigStep_*` files name call-by-value reduction `beta` and its reflexive-transitive
   closure `beta_star`. In `Lambda_Definitions.lean`, `beta` and `beta_star` are full
   β-reduction (paper §4.5, §5.2), and call-by-value reduction is `cbv` (paper §5.1), whose
   three rules have exactly Arthur's premises. So Arthur's `beta` is `cbv` here, and Arthur's
   `beta_star` is the new `cbv_star`, with Arthur's two rules (a reflexive rule with premise
   `lc t`, and a head step), not the generic `star_ lc cbv` of `LibRelation.lean`.
3. Arthur's `reds` is `bigstep`, which this file already defined with Arthur's two rules.
4. `bigstep_regular` is stronger than Arthur's `reds_regular` (`term e ∧ term e'`);
   Arthur's statement is `bigstep_lc_regular` in `BigStep_Infrastructure.lean`.
-/
import LocallyNameless.Models.Lambda.Lambda_Infrastructure

namespace LN

open trm

/-- Arthur's `beta_star` of `BigStep_Definitions.v`: reflexive-transitive closure of
call-by-value reduction, on locally closed terms. -/
inductive cbv_star : trm → trm → Prop
  | refl {t : trm} : lc t → cbv_star t t
  | head {t t' t'' : trm} : cbv t t' → cbv_star t' t'' → cbv_star t t''

/-- Big-step call-by-value evaluation, `t ⇓ v` (Arthur's `reds`). -/
inductive bigstep : trm → trm → Prop
  | val {v : trm} : value v → bigstep v v
  | app {t1 t2 t3 v2 v3 : trm} :
      bigstep t1 (abs t3) → bigstep t2 v2 → bigstep (t3 ^ v2) v3 → bigstep (app t1 t2) v3

/-- Arthur's `equivalence`: big-step evaluation to `v` is exactly call-by-value multi-step
reduction to the value `v`. -/
def equivalence : Prop := ∀ t v, bigstep t v ↔ cbv_star t v ∧ value v

theorem bigstep_regular {t v : trm} (h : bigstep t v) : lc t ∧ value v := by
  induction h with
  | val hv => exact ⟨value_regular hv, hv⟩
  | app _ _ _ ih1 ih2 ih3 => exact ⟨lc.app ih1.1 ih2.1, ih3.2⟩

end LN
