# STLC_Data: STLC with datatypes

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `STLC_Data_Definitions.v` in Charguéraud's Rocq development: "Safety
for STLC with Datatypes".
The language adds `fix`, unit, pairs, sums, and `match t1 p e t2` with nested patterns to the
simply-typed λ-calculus; `fix` binds 2 names and a pattern binds `pat_arity p` names, so this
is the first family with multiple binders (paper §7.1): bound variables are pairs `bvar i j`,
opening takes a list of terms, and freshness is TLC's `fresh L n xs` (`fresh_names` in
`LibVar.lean`). The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All three files are modeled, in `namespace LN.STLC_Data`. They build with 0 errors, 0 warnings,
0 `sorry`, and no `axiom`. `#print axioms` of `preservation_result`, `progress_result`, and
`typing_pattern_match` lists only `propext`, `Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) |
| - | --------- | ----- | -------- | -------------------------- |
| 1 | `STLC_Data_Definitions.lean` | 257 | 1 (`hpow_eq_opens`) | `STLC_Data_Definitions.v` (307 / 0) |
| 2 | `STLC_Data_Infrastructure.lean` | 531 | 30 | `STLC_Data_Infrastructure.v` (434 / 26) |
| 3 | `STLC_Data_Soundness.lean` | 279 | 6 | `STLC_Data_Soundness.v` (161 / 6) |
| | Total | 1067 | 37 | 902 / 32 |

All 32 lemmas of the Rocq files are proved under the Rocq names; none is "not needed". The Rocq
tactics `gather_vars`, `pick_fresh`, `pick_freshes`, and `apply_fresh` are the `LibLN.lean`
tactics of the same names, through `HasFv` instances for `trm` and `List trm`; elsewhere the
Lean proofs name the cofinite set explicitly. `simpl_env` and the `Hint` commands are not
needed. The 5 extra
theorems are `hpow_eq_opens` (the `t ^ us` notation), `fv_list_trm_fvars`, `not_mem_fv_getD`,
and the level-`k` helpers `subst_opens_rec` and `subst_opens_rec_mid`.

## Library lemmas

The generic lemmas written here during the parallel wave were moved to the shared libraries
at the wave-2 merge (2026-12-09), in namespace `LN`:

| # | Library | Declarations |
| - | ------- | ------------ |
| 1 | `LibEnv.lean` | `iter_push` (Metatheory `xs ~* vs`, last name newest), `iter_push_cons`, `ok_iter_push` |
| 2 | `LibVar.lean` | `fresh_names_one`, `fresh_names_two`, `fresh_names_cons`, `fresh_names_mono`, `exists_fresh_names_two` |

`fresh_names_union` was dropped: it is the pair of TLC's `fresh_union_r1` and
`fresh_union_r2` (moved from ML), and its 14 call sites now use those two. `iter_push` is
kept beside ML's `singles` (TLC `xs ~* vs`, head newest): as lists one is the reverse of the
other, so they are different terms.

## Findings

1. The Rocq `opens_rec` opens the default branch `t2` of `trm_match` at level `S k`, although
   `term` and `typing` treat `t2` as outside the pattern's binder. The port keeps the
   definition. The convention is consistent: inside `t2` the binder at depth `k` is
   `bvar (k + 1) j`, no `bvar 0 j` in `t2` is ever locally closed, and every lemma holds.
2. `substs_intro_ind` needs only `us.length = xs.length`, not `terms (length xs) us` and
   `terms (length vs) vs`: the Lean proof substitutes one position of the opening list at a
   time (`subst_opens_rec_mid`), which needs no local closure. The Rocq proof's route through
   `subst_open` needs `term u`.
3. The Rocq `fv_list_map` states `fv_list (ts1 ++ ts2) = fv_list ts1 ∪ fv_list ts2`; the name is
   kept although the statement is about `++`, not `map`.
4. The Rocq rule `red_match_1` is the constructor `red.match_t1`: Lean reserves the name
   `match_1` for auxiliary declarations generated from `match` expressions (linter `auxLemma`
   warns on it).

No lemma is false as stated.

## Repetition measurement (plan, "Repetition")

Counted, before the wave-2 merge moved row 5 to `LibVar.lean`, over the 42 declarations of
`STLC_Data_Infrastructure.lean` (445 of its then 565 lines; the
other 120 are the header tables, section headers, blank lines, and the namespace). "Copy"
means the statement and proof text are those of a declaration in `Models/Lambda/`,
`Models/STLC_Core/`, or `Models/STLC_Exn/` infrastructure, modulo names, argument order, one
extra case per new constructor, and opening by a list of terms instead of one term. The
`fix` and `match` binder lemmas count as copies of STLC_Exn's `abs` lemmas.

| # | Class | Declarations | Count | Lines |
| - | ----- | ------------ | ----- | ----- |
| 1 | copy, definition | `fv`, `subst` (STLC_Exn + 6 cases each) | 2 | 24 |
| 2 | copy, lemma | `open_rec_term_core`, `open_rec_term`, `subst_fresh`, `subst_opens_rec` (= `subst_open_rec`), `subst_open`, `subst_open_vars` (= `subst_open_var`), `subst_term`, `term_abs_to_body`, `body_to_term_abs`, `term_fix_to_body`, `body_to_term_fix`, `term_match_to_body`, `body_to_term_match`, `typing_regular`, `value_regular`, `red_regular` | 16 | 214 |
| 3 | new, multiple binders (paper §7.1); no counterpart in the single-binder families | definitions `fv_list`, `substs`, `terms`, `typings`; lemmas `trm_def_fresh`, `fv_list_map`, `typings_concat`, `fv_list_trm_fvars`, `not_mem_fv_getD`, `subst_fresh_list`, `subst_fresh_trm_fvars`, `substs_fresh`, `subst_opens_rec_mid`, `substs_intro_ind`, `substs_intro`, `substs_terms`, `open_terms` | 17 | 142 |
| 4 | new, language-specific | `pat_match_terms` (patterns) | 1 | 38 |
| 5 | new, generic library (since moved to `LibVar.lean`) | the six `fresh_names` lemmas | 6 | 27 |
| | Total | | 42 | 445 |

Copies: 18 of 42 declarations (43%), 238 of 445 declaration lines (53%); without row 5
(the lemmas now in `LibVar.lean`), 18 of 36 (50%) and 238 of 418 lines (57%). Of the 238 copied lines, 105 are the cases for
the constructors Lambda lacks (`fix`, `match`, `unit`, `pair`, `inj1`, `inj2`, and their 8
reduction rules in `red_regular`), counted by case arm. Row 3, 142 lines, is the cost of
multiple binders; it is language independent and would be shared by any later family with
list-valued opening (mini-ML's patterns, paper §7). Language-specific: 1 lemma,
38 lines.

In `STLC_Data_Soundness.lean`, `typing_weaken` (47 lines) and `typing_subst` (49 lines) are
STLC_Exn's lemmas with 9 typing-rule cases instead of 5; the `fix` and `match` cases need an
environment of 2 or `pat_arity p` pushed names (`ok_iter_push`, `concat_assoc`).
`typing_substs`, `typing_pattern_match`, and the `fix`, `match`, pair, and injection cases of
`preservation_result` and `progress_result` are new.
