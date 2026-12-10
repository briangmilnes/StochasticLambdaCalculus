# Plan: the Rocq names in LocallyNameless, the paper's names as aliases

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: DONE (2026-12-09), not committed. Audit after: 67 missing names → 18, all in the
exclusion list (`open` ×10, `relation` ×3, `fullred`, `fullred_regular`, `open_rec_term_core` ×2
families plus STLC_Core, `close_var_rec_open`). `lake build`: 18,381 jobs, 0 errors, 0 warnings,
0 `sorry`. Theorems 639 → 646 (+7 Rocq restatements: `open_rec_term`, `subst_term`,
`term_abs_to_body`, `body_to_term_abs`, `close_var_open`, `BigStep.beta_regular`,
`STLC_Core.red_regular`), plus `alias`es. `#print axioms` on 15 main theorems unchanged. Request (2026-12-09): use the Rocq
name wherever the Lean name differs from it, and keep the paper's name as an alias.

## Goal

Every name declared in an in-scope `ln/` file of Charguéraud's Rocq development (`Lemma`,
`Definition`, `Inductive`, `Fixpoint`) exists in the Lean family under that name, with the Rocq meaning. Where the Lean
development used the paper's name or a name of its own, the paper's name stays available as a
Lean `alias`. Done when the per-family audit below reports no missing name except the exclusions,
`lake build` gives 0 errors and 0 warnings, theorem counts do not drop, and `#print axioms` on the
main theorems is unchanged.

## Audit (2026-12-09, before the change)

Script: for each family, the names declared in the Rocq files (comments stripped) against the Lean
declarations of the family, the `Lib*.lean` files, and Lambda for the families that import it.
67 names missing, 3 of a different kind.

| # | Family | Missing or different |
| - | ------ | -------------------- |
| 1 | Lambda | `term` (Lean before: `lc`), `close_var_rec` (Lean before: `close_rec`), `open_rec_term`, `subst_term`, `term_abs_to_body`, `body_to_term_abs`, `open_term`, `close_var_body`, `close_var_open`; `open_rec_term_core`, `close_var_rec_open` (not ported: other proof route); `open`, `relation` |
| 2 | BigStep | `term`, `reds`, `beta_starn`, 16 lemma names of `BigStep_Equivalence.v`, `reds_regular`, `subst_intro'`, and the 7 Lambda names of row 1 |
| 3 | STLC_Core | `term`, `red` (Lean before: Lambda's `cbv`), `red_regular` (a lemma in the Rocq development, Lambda's definition here), `preservation`, `progress` (definitions in the Rocq development, theorems here), `preservation_result`, `progress_result`, the Lambda names of row 1; `fullred`, `fullred_regular` |
| 4 | STLC_Exn, STLC_Data, STLC_Ref, CPS | `term` (Lean before: `lc`) |
| 5 | CoC | `term`; `relation` |
| 6 | ML | `term`; `conf` |
| 7 | ISK | `relation` |
| 8 | Fsub | none |

## Rules

1. Same statement: rename the Lean declaration to the Rocq name and add `alias <paper name> :=
   <Rocq name>`. Existing uses of the paper name keep compiling through the alias.
2. Different statement (orientation `t = …` vs `… = t`, or an extra hypothesis): keep the paper
   theorem and add a theorem under the Rocq name with the Rocq statement exactly, proved from it.
3. An inductive renamed to the Rocq name (`lc` → `term`, `cbv_star` → `beta_star`, …) gets
   `abbrev <paper name> := <Rocq name>` plus one `alias` per constructor, so `lc.abs`,
   `lc.app` and `star_ lc beta` keep working.
4. A family whose Rocq names collide with Lambda's names in namespace `LN` moves into
   `namespace LN.<Family>`: BigStep (`beta` = call-by-value, `beta_star`, `reds`) and STLC_Core
   (`red`, `red_regular`, `preservation`, `progress`).
5. Where a Rocq definition takes a name the paper uses for a theorem (`preservation`,
   `progress` in STLC_Core), the Rocq definition keeps the name and the paper's theorem is
   `preservation_result` / `progress_result`, the Rocq name for it; no alias is possible. Documented in the header.
6. Header tables: the Lean column shows the Rocq name; a third column or a note gives the paper
   alias.

## Exclusions (documented, not changed)

| # | Name | Reason |
| - | ---- | ------ |
| 1 | `open` | Lean keyword; the Lean name is `open_trm` with notation `t ^ u` |
| 2 | `relation` | project decision (item 3): Mathlib-style `Relation` stays |
| 3 | `fullred`, `fullred_regular` | project decision: identical to `beta`, `beta_regular` |
| 4 | `open_rec_term_core`, `close_var_rec_open` (Lambda, BigStep) | not ported: the `lc_at` route (paper §3.8) replaces them; not a rename |
| 5 | `red_match_1` (STLC_Data, ML) | Lean reserves the suffix `match_1`; Lean names `red.match_t1`, `red.mat_1` |
| 6 | Constructor and rule names (`trm_abs` → `trm.abs`, `typing_abs` → `typing.abs`) | Lean's `Type.constructor` namespacing, applied uniformly; not a rename |

## Phases

| # | Phase | Files | Check |
| - | ----- | ----- | ----- |
| 1 | Lambda: `term`, `close_var_rec`, the 7 lemma names; paper aliases | `Lambda_Definitions`, `Lambda_Infrastructure` | full `lake build`, all families compile through the aliases |
| 2 | BigStep: `namespace LN.BigStep`; `beta`, `beta_star`, `beta_starn`, `reds`; 18 lemma names; aliases `cbv_star`, `cbv_starn`, `bigstep`, … | `BigStep_*` | build; audit row 2 empty |
| 3 | STLC_Core: `namespace LN.STLC_Core`; `red`, `red_regular`, `preservation`, `progress` definitions, `preservation_result`, `progress_result` | `STLC_Core_*` | build; audit row 3 empty except exclusions |
| 4 | Own-syntax families: `lc` → `term` with `abbrev lc` and constructor aliases; ML `conf` | STLC_Exn, STLC_Data, STLC_Ref, CPS, CoC, ML `_Definitions` | build; audit rows 4–6 empty except exclusions |
| 5 | Docs: header tables, family READMEs, `LocallyNameless/README.md`, `ReadingOrder.md` (regenerated) | | audit script reports only the exclusions |

Edit Lean only with the Edit/Write tools. No commit until requested.
