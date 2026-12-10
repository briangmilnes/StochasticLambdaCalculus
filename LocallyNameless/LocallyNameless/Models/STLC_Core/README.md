# STLC_Core: the simply-typed λ-calculus, call-by-value

Language, from the header of Arthur's `STLC_Core_Definitions.v`: "Safety for Simply Typed
Lambda Calculus (CBV)". Terms, `value`, `cbv`, and `beta` are those of `Models/Lambda/`.
Arthur's files are in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`.

| # | Lean file | Lines | Theorems | Arthur's file (lines) | Main results |
| - | --------- | ----- | -------- | --------------------- | ------------ |
| 1 | `STLC_Core_Definitions.lean` | 60 | 0 | `STLC_Core_Definitions.v` | `typ`, `typing` |
| 2 | `STLC_Core_Infrastructure.lean` | 92 | 6 | `STLC_Core_Infrastructure.v` | `typing_regular`, `typing_weaken`, `typing_subst` |
| 3 | `STLC_Core_Soundness.lean` | 57 | 2 | `STLC_Core_Soundness.v` | `preservation_result : preservation`, `progress_result : progress` (Arthur's names) |
| 4 | `STLC_Core_FullBeta.lean` | 46 | 1 | `STLC_Core_FullBeta.v` (70) | `preservation_for_full_reduction` |
| 5 | `STLC_Core_Adequacy.lean` | 165 | 12 | `STLC_Core_Adequacy.v` (217) | `typing_to_etyping`, `etyping_to_typing`, `term_to_eterm`, `eterm_to_term`, `red_to_ered`, `ered_to_red` |
| 6 | `STLC_Core_Safety.lean` | 226 | 10 | `STLC_Core_Safety.v` (199) | `combined_deterministic_soundness_result`, `cpssmall_characterization`, `soundness_of_cpssmall_soundness`, `soundness_result` |

Gap 2 of the plan (`Parameter cpssmall`, `Parameter cpssmall_characterization` in
`STLC_Core_Safety.v`) is closed: `cpssmall` is an inductive cps-small-step judgment and
`cpssmall_characterization` is a theorem. Every main result depends only on `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms`).

Names (2026-12-09): the family is in `namespace LN.STLC_Core` and uses Arthur's names: `red`
(an `abbrev` of Lambda's `cbv`), `red_regular`, the statements `preservation` and `progress`,
and the theorems `preservation_result` and `progress_result`. The paper's names for the theorems
("preservation", "progress", §6.3–§6.4) are taken by Arthur's statements, so they have no alias.
