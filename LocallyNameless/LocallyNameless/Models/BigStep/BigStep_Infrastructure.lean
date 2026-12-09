/-
Infrastructure for the equivalence of big-step and call-by-value small-step reduction.
Arthur's counterpart is `ln/BigStep_Infrastructure.v` (Arthur Charguéraud, March 2009).

Arthur's `BigStep_*` files redefine terms, opening, free variables, and substitution, and
reprove their properties. The Lean model shares one copy, in `Models/Lambda/`, so most of
Arthur's 15 lemmas map to an existing `Lambda_Infrastructure.lean` theorem. Arthur's `fv`
and `subst` are `fv` and `subst` there; his tactics `gather_vars`, `pick_fresh`, and
`apply_fresh` are replaced by `exists_fresh` (`LibVar.lean`) with an explicit finite set.

| #  | Arthur (Rocq)          | Lean                                   | Note                              |
| -- | ---------------------- | -------------------------------------- | --------------------------------- |
| 1  | `open_rec_term_core`   | not needed                             | `open_rec_lc` is proved via `lc_at` |
| 2  | `open_rec_term`        | `open_rec_lc`                          | `Lambda_Infrastructure`           |
| 3  | `subst_fresh`          | `subst_fresh`                          | `Lambda_Infrastructure`           |
| 4  | `subst_open`           | `subst_open`                           | `Lambda_Infrastructure`           |
| 5  | `subst_open_var`       | `subst_open_var`                       | `Lambda_Infrastructure`, sides swapped |
| 6  | `subst_intro`          | `subst_intro`                          | `Lambda_Infrastructure`, no `lc u` |
| 7  | `subst_intro'`         | `subst_intro`                          | Arthur's version without `term u` |
| 8  | `subst_term`           | `subst_lc`                             | `Lambda_Infrastructure`           |
| 9  | `term_abs_to_body`     | `(lc_abs_iff_body t).1`                | `Lambda_Infrastructure`           |
| 10 | `body_to_term_abs`     | `(lc_abs_iff_body t).2`                | `Lambda_Infrastructure`           |
| 11 | `open_term`            | `open_lc`                              | `Lambda_Infrastructure`           |
| 12 | `value_regular`        | `value_regular`                        | `Lambda_Infrastructure`           |
| 13 | `beta_regular`         | `cbv_regular`                          | `Lambda_Infrastructure`           |
| 14 | `beta_star_regular`    | `cbv_star_regular`                     | this file                         |
| 15 | `reds_regular`         | `bigstep_lc_regular`                   | this file                         |
| -  | constructor `value_abs` | `value_of_lc_abs`                     | this file (HOIST to Lambda)       |

Arthur's `Hint Extern` for `term ?t` (regularity automation) has no counterpart: the proofs
apply the regularity lemmas by name.
-/
import LocallyNameless.Models.BigStep.BigStep_Definitions

namespace LN

open trm

-- HOIST: to Models/Lambda/Lambda_Infrastructure.lean

/-- Arthur's constructor `value_abs`: `term (trm_abs t) → value (trm_abs t)`. -/
theorem value_of_lc_abs {t : trm} (h : lc (abs t)) : value (abs t) :=
  value.abs ((lc_abs_iff_body t).1 h)

-- end HOIST

/-! ## Regularity of relations -/

/-- Arthur's `beta_star_regular`. -/
theorem cbv_star_regular {t t' : trm} (h : cbv_star t t') : lc t ∧ lc t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | head h1 _ ih => exact ⟨(cbv_regular h1).1, ih.2⟩

/-- Arthur's `reds_regular`. -/
theorem bigstep_lc_regular {t v : trm} (h : bigstep t v) : lc t ∧ lc v :=
  ⟨(bigstep_regular h).1, value_regular (bigstep_regular h).2⟩

end LN
