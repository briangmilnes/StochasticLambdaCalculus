# Plan: attribute to Charguéraud's Rocq development, not "Arthur"

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: DONE (2026-12-10), not committed. Phases 0–8 complete. `Arthur` occurrences rewritten:
LocallyNameless/README.md 23, `ro_template.md` 37 (regenerated into `ReadingOrder.md`), LibRelation 4,
LibEnv 1, phase 3 (Lambda, BigStep, STLC_Core) 134, phase 4 (STLC_Exn, STLC_Data, STLC_Ref,
CPS) 120, phase 5 (CoC, ML, Fsub, ISK) 143, plans 41. Remaining: 5 full-name citations
("Arthur Charguéraud" in README.md line 8 and 4 Rocq-file date citations). `lake build`: 18,381 jobs,
0 errors, 0 warnings; 0 `sorry`/`admit`; theorems 646 (unchanged); `#print axioms` on the 15
main theorems unchanged (`propext`, `Classical.choice`, `Quot.sound`; `ISK.para_diamond` none).
Comment-aware diff check over 41 changed `.lean` files: 0 non-comment changed lines, code-only
token streams identical. `ReadingOrder.md`: 54 numbered entries and 110 table/list rows, same
order. Requested 2026-12-09: "You can't name everything Arthur's X in comments. This is going
to be published so Charguéraud's Rocq development's X."

## Goal

No comment, docstring, header table, README, or reading-order entry in `LocallyNameless/` refers
to Charguéraud by his first name. Every reference names its actual source: the Rocq development
or the 2012 paper. No Lean declaration changes, so the theorem count (646), the build (18,381
jobs, 0 errors, 0 warnings), and `#print axioms` must come out identical.

## Measurements (2026-12-09)

| # | Location | Files | Occurrences of `Arthur` |
| - | -------- | ----- | ----------------------- |
| 1 | `LocallyNameless/**/*.lean` | 47 | 349 |
| 2 | `LocallyNameless/**/*.md` (READMEs, `ReadingOrder.md`) | 14 | 150 |
| 3 | `plans/LocallyNameless-*.md` | 3 | 41 |
| 4 | Lean identifiers containing `Arthur` | 0 | 0 |
| 5 | Out of scope: `omnisemantics/` | 16 | 29 |
| 6 | Out of scope: root `README.md`, `.gitmodules` (Arthur **Ramos**) | 2 | 5 |

The phrases that occur most often: "Arthur's counterpart is" ×33, "Arthur's file" ×19,
"Arthur's `term`" ×13, "Arthur's names" ×10, "Arthur's files are" ×10, and the header-table column
title "Arthur (Rocq)" ×40.

## Terms (one term per concept)

| # | Concept | First mention in a file | Later mentions in that file |
| - | ------- | ----------------------- | --------------------------- |
| 1 | The Rocq sources in `RocqDevelopments/formalmetacoq/ln/` | "Charguéraud's Rocq development" | "the Rocq development" |
| 2 | One `.v` file of it | "`STLC_Core_Soundness.v` in Charguéraud's Rocq development" | "the Rocq file" or the file name |
| 3 | The 2012 JAR article | "Charguéraud 2012" (with the full citation once per README) | "the paper" (unchanged) |
| 4 | The person, as author of a choice | "Charguéraud" | "Charguéraud" |
| 5 | A name declared in the Rocq development | "the Rocq name `X`" / "`X` in the Rocq development" | same |
| 6 | Header-table column title | "Rocq" | "Rocq" |

Rule 5 avoids the double possessive "Charguéraud's Rocq development's `X`", which reads badly
when repeated 30 times in one file.

Rewrite patterns:

| # | Before | After |
| - | ------ | ----- |
| 1 | "Arthur's counterpart is `F.v`" | "The counterpart in Charguéraud's Rocq development is `F.v`" |
| 2 | "Arthur's `term`" | "the Rocq development's `term`" |
| 3 | "Arthur writes the equation as …" | "The Rocq development writes the equation as …" |
| 4 | "Arthur's names" | "the Rocq names" |
| 5 | "not in Arthur's file" | "not in the Rocq file" |
| 6 | `\| Arthur (Rocq) \|` | `\| Rocq \|` |
| 7 | "Arthur Charguéraud" (full name) | unchanged |
| 8 | Section heading "Arthur's statements" (Lambda_Infrastructure) | "Statements as in the Rocq development" |

## Method

Rewrites are done one occurrence at a time by reading each sentence, not by a global substitution:
some occurrences refer to the paper rather than the Rocq development (47 lines mention `§` or
"paper" alongside "Arthur"), and some sentences need restructuring after the change.

- Lean files: the Edit tool only (no string hacking on Lean). Only comments and docstrings
  change.
- Markdown: Edit, or a reviewed Python script for repeated table headers.
- `ReadingOrder.md` is generated: change `ro_template.md` and regenerate with `ro.py`, not
  the output. Both currently live only in the session scratchpad, which a reboot clears; phase 0
  moves them into the repo.

## Phases

| # | Phase | Scope | Check |
| - | ----- | ----- | ----- |
| 0 | Move `ro.py` and `ro_template.md` to `LocallyNameless/scripts/` | 2 files | regenerated `ReadingOrder.md` byte-identical to the committed one |
| 1 | Root docs: `LocallyNameless/README.md`, `ro_template.md` → `ReadingOrder.md` | 2 files + regenerate | `grep -c Arthur` = 0 except full name |
| 2 | Shared libraries: `LibRelation`, `LibEnv` | 2 files | build |
| 3 | Lambda, BigStep, STLC_Core (Lean + READMEs) | 20 files | build |
| 4 | STLC_Exn, STLC_Data, STLC_Ref, CPS | 21 files | build |
| 5 | CoC, ML, Fsub, ISK | 20 files | build |
| 6 | Plans: rename `LocallyNameless-Arthur-Names.md` → `LocallyNameless-Rocq-Names.md`, `LocallyNameless-Arthur-Proofs.md` → `LocallyNameless-Rocq-Proofs.md`; rewrite all 3 | 3 files | links to them updated |
| 7 | Final audit | all | see below |
| 8 | Register review: remove informal wording from comments and docs in the same files: jokes and asides ("LOL"), first-person and second-person remarks ("I", "we tried", "you"), chat-style phrasing, vague value words ("the hard part", "nice", "trivially"), and any reference to the conversation or to the user. Rewrite as neutral technical prose; keep every factual claim and number | all of phases 1–6 | `grep -rniE "\bLOL\b\|\bI\b\|\bwe\b\|\byou\b\|trivial\|nice\|hard part"` reviewed hit by hit; list of edits in this plan |

Phases 3–5 run as parallel agents (one per phase, disjoint files), per the standing
instruction to run approved waves without re-asking.

## Acceptance criteria

1. `grep -rn Arthur LocallyNameless plans/LocallyNameless-*.md` returns only the full name
   "Arthur Charguéraud" in citations.
2. `lake build`: 18,381 jobs, 0 errors, 0 warnings, 0 `sorry`.
3. Theorem count 646, unchanged; `git diff` touches no line outside a comment or docstring in
   any `.lean` file (checked by a Lean-comment-aware diff filter, not by eye).
4. `#print axioms` on the 15 main theorems unchanged.
5. `ReadingOrder.md` regenerated: same 56 rows, same order.

## Out of scope unless the user asks

1. `omnisemantics/` (29 occurrences in 16 files). It is also headed for publication by the same
   argument; a follow-up plan.
2. Arthur **Ramos** in the root `README.md` and `.gitmodules`: a different person, full name,
   correct as is.
3. Git history: commit messages that say "Arthur" stay.

## Decisions (user, 2026-12-09)

1. Wording: "Charguéraud's Rocq development" on first mention, as in Terms row 1.
2. Phase 6 renames both plan files: yes.
3. `omnisemantics/`: not in this plan.
4. 2026-12-10: execute phases 0–8 now (phase 8 added at the user's request), in a background
   agent. Do not commit.

## Phase 8 edits (2026-12-10)

| # | Location | Before | After |
| - | -------- | ------ | ----- |
| 1 | Header tables of `STLC_Exn_Infrastructure`, `STLC_Data_Infrastructure`, `STLC_Ref_Infrastructure`, `STLC_Ref_Soundness_Small`, `CPS_Infrastructure`, `CoC_Infrastructure`, `Fsub_Infrastructure`, `Fsub_Part1A`, `ML_Infrastructure`, `ML_Soundness`; `STLC_Ref/README.md`, `Fsub/README.md` (12 places) | "(no custom tactics, user decision)" | "(no custom tactics, a design decision of this port)" |
| 2 | `STLC_Exn/README.md`, `STLC_Data/README.md`, `STLC_Ref/README.md` (3) | "Genuinely language-specific: …" | "Language-specific: …" |
| 3 | `BigStep/README.md` | "written here during the parallel wave, were moved … at the merge (2026-12-08)" | "were first written in this family and moved … on 2026-12-08" |
| 4 | `Lambda/README.md` | "(moved from BigStep at the merge)" | "(moved from BigStep on 2026-12-08)" |
| 5 | `CoC/README.md` | "written in `CoC_Infrastructure.lean` during the parallel wave, was moved … at the wave-2 merge (2026-12-09)" | "first written in `CoC_Infrastructure.lean`, was moved … on 2026-12-09" |
| 6 | `ML/README.md` | "(moved there from this family at the wave-2 merge, 2026-12-09)" | "(moved there from this family on 2026-12-09)" |
| 7 | `ISK/README.md` | "uses no locally nameless machinery" | "uses no locally nameless definitions (atoms, opening, local closure)" |
| 8 | `LocallyNameless-Rocq-Names.md` | "we: `lc`" (×4 forms); "the user's decision"; "Requested by the user: …" quote; "No commit until the user asks." | "Lean before: `lc`"; "project decision"; "Request (2026-12-09): …" paraphrase; "No commit until requested." |
| 9 | `LocallyNameless-Rocq-Proofs.md` | "the user's go-ahead"; "see the conversation of 2026-12-08"; "(user decision, …)"; "the user starts each" | "a separate request"; "design discussion of 2026-12-08"; "(project decision, …)"; "each run starts on request" |
| 10 | `LocallyNameless-Models-Layout.md` | Source column "user, 2026-12-08" (×5); "user to review" (×2); "our files carry the names of his files" | "decided 2026-12-08"; "pending review"; "the Lean files carry the names of the Rocq files" |

Not changed: `LibVar.lean` line 20 "we usually implement atoms" is a quotation from the paper;
the `trivial` tactic and "nontrivial `motive_2`" (`CoC/README.md`) are technical terms.
