# STLC_Exn: STLC with exceptions

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `STLC_Exn_Definitions.v` in Charguéraud's Rocq development: "Safety
for STLC with Exceptions". The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All three files are modeled, in `namespace LN.STLC_Exn`. They build with 0 errors, 0 warnings,
0 `sorry`, and no `axiom`. `#print axioms` of `preservation_result` and `progress_result` lists
only `propext`, `Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) |
| - | --------- | ----- | -------- | -------------------------- |
| 1 | `STLC_Exn_Definitions.lean` | 151 | 1 (`hpow_eq_open_trm`) | `STLC_Exn_Definitions.v` (162 / 0) |
| 2 | `STLC_Exn_Infrastructure.lean` | 239 | 16 | `STLC_Exn_Infrastructure.v` (226 / 14) |
| 3 | `STLC_Exn_Soundness.lean` | 154 | 5 | `STLC_Exn_Soundness.v` (101 / 5) |
| | Total | 544 | 22 | 489 / 19 |

All 19 lemmas of the Rocq files are proved under the Rocq names; none is "not needed". The 3 extra
theorems are `hpow_eq_open_trm` (the `t ^ u` notation) and the level-`k` helpers
`subst_open_rec` and `subst_intro_rec`. The Rocq `subst_intro` takes `term u`; the Lean
`subst_intro` drops it, as the paper's footnote 1 says it can.

Gap 4 (the Rocq declaration `Parameter atm : Set`): `atm` is an explicit type parameter of `typ`, so
`typing`, `preservation atm`, and `progress atm` are stated, and `preservation_result` and
`progress_result` are proved, for every `atm : Type`. Terms, `lc`, `value`, `fails`, and `red`
do not mention atoms and take no parameter.

## Repetition measurement (plan, "Repetition")

Counted over the 19 declarations of `STLC_Exn_Infrastructure.lean` (160 of its then 235 lines, before the LibLN conversion; the
other 75 are the header table, section headers, blank lines, and the namespace). "Copy" means
the statement and proof text are those of a declaration in `Models/Lambda/Lambda_Definitions`,
`Models/Lambda/Lambda_Infrastructure`, or `Models/STLC_Core/STLC_Core_Infrastructure`,
modulo names, argument order, and one extra case per new constructor (`raise`, `catch`).

| # | Class | Declarations | Count | Lines |
| - | ----- | ------------ | ----- | ----- |
| 1 | copy, definition | `fv`, `subst` (Lambda + 2 cases each), `body` (Lambda, verbatim) | 3 | 18 |
| 2 | copy, lemma | `subst_fresh`, `subst_open_rec`, `subst_open`, `subst_open_var`, `subst_intro_rec`, `subst_intro`, `subst_term` (= `subst_lc`), `value_regular`, `red_regular` (= `cbv_regular` + 4 rules) from Lambda; `typing_regular` from STLC_Core | 10 | 90 |
| 3 | new proof text, statement has a Lambda counterpart | `open_rec_term_core`, `open_rec_term` (Lambda proves `open_rec_lc` by the `lc_at` route), `term_abs_to_body`, `body_to_term_abs` (Lambda: `lc_abs_iff_body` via `lc_at`), `open_term` (Lambda's `open_lc` uses `open_var_lc`) | 5 | 46 |
| 4 | new, no counterpart | `fails_regular` (the relation `fails` is new) | 1 | 6 |
| | Total | | 19 | 160 |

Copies: 13 of 19 declarations (68%), 108 of 160 declaration lines (68%). Of the 108 copied
lines, 23 are the extra `raise`/`catch` cases (4 in the definitions, 19 in the lemmas,
including 5 for the 4 new reduction rules in `red_regular`). Row 3 would also be copies had
this file taken Lambda's `lc_at` route; that route costs `lc_at`, a `size` function, and about 10
lemmas (`size_open_rec_fvar` through `open_rec_lc`, including the well-founded
`lc_of_lc_at_zero`), against the Rocq development's 33-line `open_rec_term_core`
route used here. Language-specific: 1 lemma, 6 lines.

In `STLC_Exn_Soundness.lean`, `typing_weaken` and `typing_subst` are STLC_Core's
`typing_weaken_mid` and `typing_subst_mid` plus a `raise` and a `catch` case (6 lines each);
`fails_to_exception` and the `raise`/`catch` cases of `preservation_result` and
`progress_result` are new.

No `HOIST` section: every library lemma used (`binds_weaken`, `binds_mid`, `binds_functional`,
`binds_empty_inv`, `ok_push`, `ok_push_inv`, `ok_remove`, `get_remove`) is already in
`LibEnv.lean`.
