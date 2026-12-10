/-
Charguéraud 2012, §5.2: big-step reduction on λ-terms in locally nameless style, the
call-by-value multi-step relation it is compared with, and the statement of their
equivalence. Arthur's counterpart is `ln/BigStep_Definitions.v` (Arthur Charguéraud, March
2009).

The family is in `namespace LN.BigStep`, so that Arthur's names `beta` and `beta_star`, which
in his `BigStep_*` files mean call-by-value reduction, do not collide with Lambda's full
β-reduction `LN.beta` and `LN.beta_star`.

| #  | Arthur (Rocq, `BigStep_Definitions.v`) | Lean                         | Note                    |
| -- | -------------------------------------- | ---------------------------- | ----------------------- |
| 1  | `trm`                                  | `trm`                        | `Lambda_Definitions`    |
| 2  | `open_rec`, `open` (`t ^^ u`)          | `open_rec`, `t ^ u`          | `Lambda_Definitions`; `open` is a Lean keyword |
| 3  | `term`                                 | `term`                       | `Lambda_Definitions` (paper: `lc`) |
| 4  | `body`                                 | `body`                       | `Lambda_Definitions`    |
| 5  | `value` (`value_abs`)                  | `value` (`value.abs`)        | premise differs, see 1  |
| 6  | `beta` (`beta_red`, `beta_app1`, `beta_app2`) | `beta` (`beta.red`, `beta.app1`, `beta.app2`) | an `abbrev` of Lambda's `cbv` (paper §5.1) |
| 7  | `beta_star` (`beta_star_refl`, `beta_star_step`) | `beta_star` (`beta_star.refl`, `beta_star.step`) | this file; alias `cbv_star` |
| 8  | `reds` (`reds_val`, `reds_red`)        | `reds` (`reds.val`, `reds.red`) | this file; alias `bigstep` (paper §5.2, `t ⇓ v`) |
| 9  | `equivalence`                          | `equivalence`                | this file               |
| 10 | (not in Arthur's file)                 | `bigstep_regular`            | `term t ∧ value v`      |

Differences from Arthur's file:

1. Arthur's `value_abs` has the premise `term (trm_abs t1)`; `value.abs` in
   `Lambda_Definitions.lean` has `body t`. The two are equivalent by `term_abs_to_body` and
   `body_to_term_abs`; `value_of_lc_abs` in `Lambda_Infrastructure.lean` states Arthur's
   constructor.
2. Arthur's `beta` has exactly the premises of the paper's call-by-value reduction `cbv`
   (§5.1) in `Lambda_Definitions.lean`, so `beta` here is an `abbrev` of `cbv` with aliases for
   Arthur's constructor names.
3. `bigstep_regular` is stronger than Arthur's `reds_regular` (`term e ∧ term e'`), which is in
   `BigStep_Infrastructure.lean`.
-/
import LocallyNameless.Models.Lambda.Lambda_Infrastructure

namespace LN.BigStep

open trm

/-- Arthur's `beta` of `BigStep_Definitions.v`: call-by-value reduction, Lambda's `cbv`. -/
abbrev beta := LN.cbv
alias beta.red := LN.cbv.reduce
alias beta.app1 := LN.cbv.app_1
alias beta.app2 := LN.cbv.app_2

/-- Arthur's `beta_star`: reflexive-transitive closure of call-by-value reduction, on locally
closed terms. -/
inductive beta_star : trm → trm → Prop
  | refl {t : trm} : term t → beta_star t t
  | step {t t' t'' : trm} : beta t t' → beta_star t' t'' → beta_star t t''

/-- The former Lean name of `beta_star`. -/
abbrev cbv_star := beta_star
alias cbv_star.refl := beta_star.refl
alias cbv_star.head := beta_star.step

/-- Arthur's `reds`: big-step call-by-value evaluation, the paper's `t ⇓ v` (§5.2). -/
inductive reds : trm → trm → Prop
  | val {v : trm} : value v → reds v v
  | red {t1 t2 t3 v2 v3 : trm} :
      reds t1 (abs t3) → reds t2 v2 → reds (t3 ^ v2) v3 → reds (app t1 t2) v3

/-- The paper's name for `reds`: big-step reduction (§5.2). -/
abbrev bigstep := reds
alias bigstep.val := reds.val
alias bigstep.app := reds.red

/-- Arthur's `equivalence`: big-step evaluation to `v` is exactly call-by-value multi-step
reduction to the value `v`. -/
def equivalence : Prop := ∀ t v, reds t v ↔ beta_star t v ∧ value v

theorem bigstep_regular {t v : trm} (h : reds t v) : term t ∧ value v := by
  induction h with
  | val hv => exact ⟨value_regular hv, hv⟩
  | red _ _ _ ih1 ih2 ih3 => exact ⟨term.app ih1.1 ih2.1, ih3.2⟩

end LN.BigStep
