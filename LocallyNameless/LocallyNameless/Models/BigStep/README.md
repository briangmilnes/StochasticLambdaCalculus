# BigStep: equivalence of big-step and call-by-value small-step reduction

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `BigStep_Definitions.v` in Charguéraud's Rocq development: "Equivalence of big-step
and small-step in call-by-value", on pure λ-terms. Terms, opening, local closure, `value`,
and `cbv` are shared with `Models/Lambda/`. The family is in `namespace LN.BigStep`
and uses the Rocq names: `beta` (call-by-value reduction, an `abbrev` of Lambda's `cbv`),
`beta_star`, `beta_starn` and `reds` (big-step evaluation; the paper's name `bigstep` is an
`abbrev`). Every lemma has its Rocq name.

The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) | Main results |
| - | --------- | ----- | -------- | -------------------------- | ------------ |
| 1 | `BigStep_Definitions.lean` | 79 | 1 | `BigStep_Definitions.v` (113 / 0) | `beta`, `beta_star`, `reds`, `equivalence`, `bigstep_regular` |
| 2 | `BigStep_Infrastructure.lean` | 59 | 3 | `BigStep_Infrastructure.v` (240 / 15) | `beta_regular`, `beta_star_regular`, `reds_regular`, `subst_intro'`; 11 of 15 are `Lambda_Infrastructure` theorems under their Rocq names, 1 not needed |
| 3 | `BigStep_Equivalence.lean` | 225 | 17 | `BigStep_Equivalence.v` (238 / 17) | `equivalence_result`, `reds_to_beta_star`, `beta_star_to_reds`, `beta_star_to_red` |

`value_of_lc_abs` and `value_no_cbv` were first written in this family and moved to
`Lambda_Infrastructure.lean` on 2026-12-08.
