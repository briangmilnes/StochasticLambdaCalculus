# BigStep: equivalence of big-step and call-by-value small-step reduction

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of Arthur's `BigStep_Definitions.v`: "Equivalence of big-step
and small-step in call-by-value", on pure λ-terms. Terms, opening, local closure, `value`,
and `cbv` are shared with `Models/Lambda/`. Arthur's `beta` / `beta_star` / `beta_starn` /
`reds` are `cbv` / `cbv_star` / `cbv_starn` / `bigstep` here.

Arthur's files are in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

| # | Lean file | Lines | Theorems | Arthur's file (lines / lemmas) | Main results |
| - | --------- | ----- | -------- | ------------------------------ | ------------ |
| 1 | `BigStep_Definitions.lean` | 62 | 1 | `BigStep_Definitions.v` (113 / 0) | `cbv_star`, `bigstep`, `equivalence`, `bigstep_regular` |
| 2 | `BigStep_Infrastructure.lean` | 59 | 3 | `BigStep_Infrastructure.v` (240 / 15) | `cbv_star_regular`, `bigstep_lc_regular`; 12 of 15 map to `Lambda_Infrastructure`, 1 not needed |
| 3 | `BigStep_Equivalence.lean` | 231 | 18 | `BigStep_Equivalence.v` (238 / 17) | `equivalence_result`, `bigstep_to_cbv_star`, `cbv_star_to_bigstep`, `cbv_star_to_bigstep'` |

Lemmas marked `-- HOIST: to Models/Lambda/Lambda_Infrastructure.lean` (`value_of_lc_abs`,
`value_no_cbv`) state facts about the shared Lambda definitions and belong there once the
parallel wave merges.
