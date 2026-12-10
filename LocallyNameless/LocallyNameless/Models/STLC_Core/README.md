# STLC_Core: the simply-typed λ-calculus, call-by-value

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `STLC_Core_Definitions.v` in Charguéraud's Rocq development: "Safety for Simply Typed
Lambda Calculus (CBV)". Terms, `value`, `cbv`, and `beta` are those of `Models/Lambda/`.
The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`.

| # | Lean file | Lines | Theorems | Rocq file (lines) | Main results |
| - | --------- | ----- | -------- | ----------------- | ------------ |
| 1 | `STLC_Core_Definitions.lean` | 61 | 0 | `STLC_Core_Definitions.v` | `typ`, `typing` |
| 2 | `STLC_Core_Infrastructure.lean` | 94 | 6 | `STLC_Core_Infrastructure.v` | `typing_regular`, `typing_weaken`, `typing_subst` |
| 3 | `STLC_Core_Soundness.lean` | 56 | 2 | `STLC_Core_Soundness.v` | `preservation_result : preservation`, `progress_result : progress` (Rocq names) |
| 4 | `STLC_Core_FullBeta.lean` | 44 | 1 | `STLC_Core_FullBeta.v` (70) | `preservation_for_full_reduction` |
| 5 | `STLC_Core_Adequacy.lean` | 163 | 12 | `STLC_Core_Adequacy.v` (217) | `typing_to_etyping`, `etyping_to_typing`, `term_to_eterm`, `eterm_to_term`, `red_to_ered`, `ered_to_red` |
| 6 | `STLC_Core_Safety.lean` | 225 | 10 | `STLC_Core_Safety.v` (199) | `combined_deterministic_soundness_result`, `cpssmall_characterization`, `soundness_of_cpssmall_soundness`, `soundness_result` |

Gap 2 of `/home/milnes/projects/StochasticLambdaCalculus/plans/LocallyNameless-Rocq-Proofs.md` (`Parameter cpssmall`, `Parameter cpssmall_characterization` in
`STLC_Core_Safety.v`) is closed: `cpssmall` is an inductive cps-small-step judgment and
`cpssmall_characterization` is a theorem. Every main result depends only on `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms`).

Names (2026-12-09): the family is in `namespace LN.STLC_Core` and uses the Rocq names: `red`
(an `abbrev` of Lambda's `cbv`), `red_regular`, the statements `preservation` and `progress`,
and the theorems `preservation_result` and `progress_result`. The paper's names for the theorems
("preservation", "progress", §6.3–§6.4) are taken by the Rocq statements, so they have no alias.
