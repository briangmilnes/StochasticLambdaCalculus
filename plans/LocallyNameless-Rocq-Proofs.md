# Plan: port the proved results of Charguéraud's Rocq development into the 11 LocallyNameless models

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: wave 1 done and merged (2026-12-08): phases 1 (Lambda), 2 (STLC_Core), 3 (BigStep),
5 (ISK) and the STLC_Exn part of phase 4, run as 5 parallel agents on branches `ln/<family>`.
Waves 2 and 3 done and merged (2026-12-09): STLC_Data, STLC_Ref, CPS, Fsub, CoC, ML, run as 6
parallel agents; then one agent moved the 32 HOIST declarations into LibVar, LibEnv and the new
LibList, dropping 5 duplicates. STATUS: DONE. All 461 in-scope lemmas proved; Lean total 43 files,
12,356 lines, 639 theorems; lake build 18,379 jobs, 0 errors, 0 warnings, 0 sorry. Gaps 1–4 all
closed (gap 1: `typing_stability` proved; gap 3: `typ_exn` a parameter). DATE: 2026-12-09.

Wave 1 measurements: 5 agents; Lean grew from 1,269 lines / 102 theorems to 3,187 / 215
(10 new files, 2 extended); the 2 gaps in wave 1's scope closed (gap 2: `cpssmall` defined and
characterized; gap 4: `atm` a type parameter); 0 Rocq lemmas false; 2 HOIST lemmas moved to `Lambda_Infrastructure` at the merge.
Setup lesson: `packagesDir = "../.lake/packages"` resolves to `<worktree>/.lake/packages`; the
shared-checkout symlink must be there, not in `<worktree>/LocallyNameless/.lake/`.
Namespace rule for later waves: a family with its own `trm` uses `namespace LN.<Family>`.
Base: `LocallyNameless/` after the Models layout plan and the `@[simp]` cleanup (76 theorems, 0 `sorry`).

## Goal

For each of the 11 families of Charguéraud's Rocq development in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`, prove in
`/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/<Family>/`
every result the Rocq development proves, one Lean file per Rocq file, with the Rocq file names. A
phase is done when its files build with 0 errors, 0 warnings, 0 `sorry`, every Rocq lemma has a row in the
file's header table (Rocq name → Lean name, or "not needed: reason"), and `#print axioms` on
the family's main theorems shows only `propext`, `Classical.choice`, `Quot.sound`.

## Scope

In scope: 34 Rocq files, 10,345 lines, 461 lemmas (counts by `wc -l` and
`grep -cE '^(Lemma|Theorem|Corollary)'` at formalmetacoq `1308fc3`).

Out of scope, and why:

| # | Rocq file | Reason |
| - | --------- | ------ |
| 1 | `STLC_Ref_Soundness_OmniBig.v`, `STLC_Ref_Soundness_OmniSmall.v`, `Fsub_Soundness_OmniSmall.v` | omnisemantics; already ported in `omnisemantics/Omnisemantics/Models/` |
| 2 | `Lambda_JAR_paper.v` | the paper's appendix; `Lambda_Definitions` + `Lambda_Infrastructure` already cover it. Its extra lemmas (`open_var_inj`, `close_var_inj`, `lc_induct_size`, the primed `lc'` duplicates) are listed in phase 1 as optional |
| 3 | `STLC_Core_Tutorial.v` | teaching file; 2 `Axiom`s, 2 `Parameter`s, 1 `Admitted`; its results duplicate `STLC_Core_Soundness.v` |
| 4 | `STLC_Core_Light.v` | "contains axioms" (its header): `Axiom subst_open_var`, `Axiom subst_intro`; results duplicate `STLC_Core_Soundness.v` |

## Gaps in the Rocq development that a port must close

| # | Rocq location | What | Port decision |
| - | ------------- | ---- | ------------- |
| 1 | `ML_Soundness.v` line 286 | `typing_stability` ends in `Admitted` | prove it; if it cannot be proved, record the failure as a finding, as with `omnismall_equiv_red` |
| 2 | `STLC_Core_Safety.v` lines 167–169 | `Parameter cpssmall` with `Parameter cpssmall_characterization` | define `cpssmall` and prove the characterization, so the result has no assumption |
| 3 | `ML_Definitions.v` lines 52–53 | `Parameter typ_exn`, `typ_exn_fresh` | a concrete closed type, or a section variable with the freshness hypothesis |
| 4 | `STLC_Exn_Definitions.v` line 11 | `Parameter atm : Set` (exception atoms) | a type parameter of the family |

## What is missing, per family

| # | Family | Have | Rocq files to port (lines / lemmas) | Main results to prove |
| - | ------ | ---- | ----------------------------------- | --------------------- |
| 1 | `Lambda` | Definitions, Infrastructure (§3 lemmas, regularity) | `Lambda_ChurchRosser` (307 / 25); Infrastructure additions: `iter_`, `equiv_`, `confluence`, `church_rosser`, the `red_*` properties, `open_var_inj`, `close_var_*`, `red_regular_para_iter` | `para_confluence`, `beta_star_confluence`, `beta_church_rosser` |
| 2 | `STLC_Core` | Definitions, Infrastructure, Soundness | `STLC_Core_FullBeta` (70 / 2), `STLC_Core_Adequacy` (217 / 10), `STLC_Core_Safety` (199 / 7) | `preservation_for_full_reduction`; adequacy of the cofinite typing w.r.t. the existential one (`typing_to_etyping`, `etyping_to_typing`); `combined_deterministic_soundness_result`, `soundness_of_cpssmall_soundness` |
| 3 | `BigStep` | `bigstep`, `bigstep_regular` | `BigStep_Infrastructure` (240 / 15), `BigStep_Equivalence` (238 / 17) | equivalence of big-step and call-by-value small-step (`beta_star_to_red` and its converse) |
| 4 | `STLC_Exn` | README | all 3 (489 / 19) | `preservation_result`, `progress_result` with exceptions |
| 5 | `STLC_Data` | README | all 3 (902 / 32) | `typing_pattern_match`, `preservation_result`, `progress_result` with datatypes |
| 6 | `STLC_Ref` | README | `_Definitions`, `_Infrastructure`, `_Soundness_Common`, `_Soundness_Small` (748 / 21) | `preservation_result`, `progress_result`, `soundness_result` with a store |
| 7 | `CPS` | README | all 3 (913 / 45) | `cps_correctness` |
| 8 | `Fsub` | README | `_Definitions`, `_Infrastructure`, `_Part1A`, `_Soundness` (1,930 / 83) | POPLmark 1A: `sub_transitivity`, `sub_narrowing`; `preservation_result`, `progress_result` |
| 9 | `ISK` | README | `ISK_Confluence` (147 / 11) | `para_diamond` |
| 10 | `CoC` | README | all 6 (1,772 / 92) | `church_rosser_beta`, conversion inversions, `subject_reduction_result`, `subject_reduction_star_result` |
| 11 | `ML` | README | all 3 (2,173 / 82) | `preservation_result`, `progress_result` with patterns, `let`, recursion, exceptions |
| | Total | | 34 files, 10,345 lines, 461 lemmas | |

## Phases

Ordered so each phase reuses the previous ones and the cheapest checks of the method come first.

| # | Phase | Families | Rocq lemmas | Depends on | Why this order |
| - | ----- | -------- | ----------- | ---------- | -------------- |
| 1 | Church–Rosser | `Lambda` | 25 + Infrastructure additions | — | the standard λ result; exercises cofinite renaming (§6.7) |
| 2 | STLC_Core completion | `STLC_Core` | 19 | 1 for `FullBeta` (β∗ under binders) | finishes the one family already started |
| 3 | Big-step | `BigStep` | 32 | `Lambda` (`value`, `cbv`) | small; first equivalence of two semantics |
| 4 | STLC extensions | `STLC_Exn`, `STLC_Data`, `STLC_Ref` | 72 | 2 | first new syntaxes; measure the per-language copying cost (see "Repetition") |
| 5 | ISK | `ISK` | 11 | 1 | small confluence proof |
| 6 | CPS | `CPS` | 45 | 1, 3 | first recursive function on terms with fresh names (§5.5, §6.9) |
| 7 | System F<: | `Fsub` | 83 | `LibEnv` additions | two syntactic sorts; three openings; POPLmark 1A |
| 8 | CoC | `CoC` | 92 | 1 (Church–Rosser pattern) | dependent types: terms and types in one syntax |
| 9 | mini-ML | `ML` | 82 | 4, 7 | patterns and recursive bindings (paper §7); the admitted `typing_stability` |

Phase 1 alternative: Kozen, "Church–Rosser Made Easy", Fundamenta Informaticae 105 (2010),
`/home/milnes/projects/StochasticLambdaCalculus/papers/Kozen2010-ChurchRosserMadeEasy.pdf`, proves
confluence by acceptable orderings instead of Tait–Martin-Löf parallel reduction, and extends
to βη. The Rocq file `Lambda_ChurchRosser.v` uses parallel reduction. Port the Rocq proof first; a
second file `Lambda_ChurchRosser_Kozen.lean` with Kozen's proof is optional and needs a separate
request.

## Shared work the phases will need

1. `LibEnv.lean`: `binds` inversion lemmas, `map`, environment `fresh`, `ok` lemmas used by
   `Fsub_Infrastructure.v` and `CoC_Infrastructure.v` (the Rocq development takes them from TLC's 108-lemma
   `LibEnv.v`). Add each lemma when a phase first needs it, with its TLC name.
2. Relation combinators: `star_`, `iter_`, `equiv_` and the `red_*` properties
   (`Lambda_Definitions.v` lines 80–120, `Lambda_Infrastructure.v` lines 79–120) are generic in
   the relation; put them in one file (`LibRelation.lean` or in `Lambda_Definitions`) so `CoC`
   and `ISK` reuse them instead of redefining them.

## Repetition (record, do not solve, in these phases)

Each new family repeats `Definitions` and `Infrastructure` for its own `trm`: about 20
inductions with one case per constructor, plus about 18 lemmas whose proof text is the same in
every language (design discussion of 2026-12-08). No tactics are added in these phases (project
decision, 2026-12-08). Phase 4 records, per family, the number of lines and lemmas that are
copies of `Lambda_Infrastructure` modulo names; that measurement decides later whether to build
the `apply_fresh` tactics, a class of laws, or the `ln_inductive` generator.

## Rules for whoever runs a phase

- One phase per run; each run starts on request.
- Edit Lean files only with the Edit/Write tools; no scripted edits of Lean source.
- One Lean file per Rocq file, same base name; header table mapping every Rocq lemma.
- 0 errors, 0 warnings, 0 `sorry`; no `axiom`; no `Parameter`-style assumptions except a
  documented section variable (gaps 3–4).
- A Rocq lemma that turns out false or unprovable as stated is a finding: prove the
  counterexample or record the failure, as `subst_as_close_open_false` does.
- Update `LocallyNameless/README.md`, `ReadingOrder.md`, and the family's `README.md`.
- Do not commit or push.
