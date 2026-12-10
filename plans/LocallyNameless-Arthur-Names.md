# Plan: Arthur's names in LocallyNameless, the paper's names as aliases

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: DONE (2026-12-09), not committed. Audit after: 67 missing names → 18, all in the
exclusion list (`open` ×10, `relation` ×3, `fullred`, `fullred_regular`, `open_rec_term_core` ×2
families plus STLC_Core, `close_var_rec_open`). `lake build`: 18,381 jobs, 0 errors, 0 warnings,
0 `sorry`. Theorems 639 → 646 (+7 Arthur restatements: `open_rec_term`, `subst_term`,
`term_abs_to_body`, `body_to_term_abs`, `close_var_open`, `BigStep.beta_regular`,
`STLC_Core.red_regular`), plus `alias`es. `#print axioms` on 15 main theorems unchanged. Requested by the user: "map to Arthur's names on all cases
you've changed them and alias the paper's names in."

## Goal

Every name Arthur declares in an in-scope `ln/` file (`Lemma`, `Definition`, `Inductive`,
`Fixpoint`) exists in the Lean family under that name, with Arthur's meaning. Where the Lean
development used the paper's name or a name of its own, the paper's name stays available as a
Lean `alias`. Done when the per-family audit below reports no missing name except the exclusions,
`lake build` gives 0 errors and 0 warnings, theorem counts do not drop, and `#print axioms` on the
main theorems is unchanged.

## Audit (2026-12-09, before the change)

Script: for each family, Arthur's declared names (comments stripped) against the Lean
declarations of the family, the `Lib*.lean` files, and Lambda for the families that import it.
67 names missing, 3 of a different kind.

| # | Family | Missing or different |
| - | ------ | -------------------- |
| 1 | Lambda | `term` (we: `lc`), `close_var_rec` (we: `close_rec`), `open_rec_term`, `subst_term`, `term_abs_to_body`, `body_to_term_abs`, `open_term`, `close_var_body`, `close_var_open`; `open_rec_term_core`, `close_var_rec_open` (not ported: other proof route); `open`, `relation` |
| 2 | BigStep | `term`, `reds`, `beta_starn`, 16 lemma names of `BigStep_Equivalence.v`, `reds_regular`, `subst_intro'`, and the 7 Lambda names of row 1 |
| 3 | STLC_Core | `term`, `red` (we: Lambda's `cbv`), `red_regular` (a lemma in Arthur, Lambda's definition here), `preservation`, `progress` (definitions in Arthur, theorems here), `preservation_result`, `progress_result`, the Lambda names of row 1; `fullred`, `fullred_regular` |
| 4 | STLC_Exn, STLC_Data, STLC_Ref, CPS | `term` (we: `lc`) |
| 5 | CoC | `term`; `relation` |
| 6 | ML | `term`; `conf` |
| 7 | ISK | `relation` |
| 8 | Fsub | none |

## Rules

1. Same statement: rename the Lean declaration to Arthur's name and add `alias <paper name> :=
   <Arthur name>`. Existing uses of the paper name keep compiling through the alias.
2. Different statement (orientation `t = …` vs `… = t`, or an extra hypothesis): keep the paper
   theorem and add a theorem under Arthur's name with Arthur's exact statement, proved from it.
3. An inductive renamed to Arthur's name (`lc` → `term`, `cbv_star` → `beta_star`, …) gets
   `abbrev <paper name> := <Arthur name>` plus one `alias` per constructor, so `lc.abs`,
   `lc.app` and `star_ lc beta` keep working.
4. A family whose Arthur names collide with Lambda's names in namespace `LN` moves into
   `namespace LN.<Family>`: BigStep (`beta` = call-by-value, `beta_star`, `reds`) and STLC_Core
   (`red`, `red_regular`, `preservation`, `progress`).
5. Where Arthur's definition takes a name the paper uses for a theorem (`preservation`,
   `progress` in STLC_Core), Arthur's wins and the paper's theorem is `preservation_result` /
   `progress_result`, Arthur's name for it; no alias is possible. Documented in the header.
6. Header tables: the Lean column shows Arthur's name; a third column or a note gives the paper
   alias.

## Exclusions (documented, not changed)

| # | Name | Reason |
| - | ---- | ------ |
| 1 | `open` | Lean keyword; the Lean name is `open_trm` with notation `t ^ u` |
| 2 | `relation` | the user's decision (item 3): Mathlib-style `Relation` stays |
| 3 | `fullred`, `fullred_regular` | the user's decision: identical to `beta`, `beta_regular` |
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

Edit Lean only with the Edit/Write tools. No commit until the user asks.
