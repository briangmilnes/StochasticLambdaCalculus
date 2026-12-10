/-
Infrastructure for the equivalence of big-step and call-by-value small-step reduction.
The counterpart in Charguéraud's Rocq development is `ln/BigStep_Infrastructure.v` (Arthur Charguéraud, March 2009).

The Rocq `BigStep_*` files redefine terms, opening, free variables, and substitution, and
reprove their properties. The Lean model shares one copy, in `Models/Lambda/`, so most of
the 15 Rocq lemmas are `Lambda_Infrastructure.lean` theorems under their Rocq names. The Rocq `fv`
and `subst` are `fv` and `subst` there; the Rocq tactics `gather_vars`, `pick_fresh`, and
`apply_fresh` are the `LibLN.lean` tactics `LN.gatherVars`, `pick_fresh`, and `apply_fresh`.

| #  | Rocq                   | Lean                                   | Where (paper name)                |
| -- | ---------------------- | -------------------------------------- | --------------------------------- |
| 1  | `open_rec_term_core`   | not needed                             | `open_rec_lc` is proved via `lc_at` |
| 2  | `open_rec_term`        | `open_rec_term`                        | `Lambda_Infrastructure` (`open_rec_lc`) |
| 3  | `subst_fresh`          | `subst_fresh`                          | `Lambda_Infrastructure`           |
| 4  | `subst_open`           | `subst_open`                           | `Lambda_Infrastructure`           |
| 5  | `subst_open_var`       | `subst_open_var`                       | `Lambda_Infrastructure`, sides swapped |
| 6  | `subst_intro`          | `subst_intro`                          | `Lambda_Infrastructure`, no `term u` |
| 7  | `subst_intro'`         | `subst_intro'`                         | this file, an alias of `subst_intro` |
| 8  | `subst_term`           | `subst_term`                           | `Lambda_Infrastructure` (`subst_lc`) |
| 9  | `term_abs_to_body`     | `term_abs_to_body`                     | `Lambda_Infrastructure` (`lc_abs_iff_body`) |
| 10 | `body_to_term_abs`     | `body_to_term_abs`                     | `Lambda_Infrastructure` (`lc_abs_iff_body`) |
| 11 | `open_term`            | `open_term`                            | `Lambda_Infrastructure` (`open_lc`) |
| 12 | `value_regular`        | `value_regular`                        | `Lambda_Infrastructure`           |
| 13 | `beta_regular`         | `beta_regular`                         | this file, from `cbv_regular`     |
| 14 | `beta_star_regular`    | `beta_star_regular`                    | this file                         |
| 15 | `reds_regular`         | `reds_regular`                         | this file                         |
| -  | constructor `value_abs` | `value_of_lc_abs`                     | `Lambda_Infrastructure`           |

The Rocq `Hint Extern` for `term ?t` (regularity automation) has no counterpart: the proofs
apply the regularity lemmas by name.
-/
import LocallyNameless.Models.BigStep.BigStep_Definitions

namespace LN.BigStep

open trm

/-- The Rocq lemma `subst_intro'`: `x ∉ fv t → t ^^ u = [x ~> u](t ^ x)`, the same statement as
`subst_intro` once its `term u` premise is dropped. -/
alias subst_intro' := subst_intro

/-! ## Regularity of relations -/

/-- The Rocq lemma `beta_regular` (of `BigStep_Infrastructure.v`), for call-by-value reduction. -/
theorem beta_regular {t t' : trm} (h : beta t t') : term t ∧ term t' :=
  cbv_regular h

/-- The Rocq lemma `beta_star_regular`. -/
theorem beta_star_regular {t t' : trm} (h : beta_star t t') : term t ∧ term t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | step h1 _ ih => exact ⟨(beta_regular h1).1, ih.2⟩

/-- The Rocq lemma `reds_regular`. -/
theorem reds_regular {t v : trm} (h : reds t v) : term t ∧ term v :=
  ⟨(bigstep_regular h).1, value_regular (bigstep_regular h).2⟩

end LN.BigStep
