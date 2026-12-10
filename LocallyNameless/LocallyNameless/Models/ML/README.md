# ML: mini-ML

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `ML_Definitions.v` in Charguéraud's Rocq development:
"Preservation and Progress for mini-ML (CBV)". Types with ML type schemes (let-polymorphism);
terms with patterns, `let`, recursive functions, natural numbers and addition, pairs, sums,
references with a store, and exceptions. The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All three files are modeled, in `namespace LN.ML`. They build with 0 errors, 0 warnings,
0 `sorry`, and no `axiom`. `#print axioms` of `preservation_result`, `progress_result`, and
`typing_stability` lists only `propext`, `Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) |
| - | --------- | ----- | -------- | -------------------------- |
| 1 | `ML_Definitions.lean` | 512 | 2 (`hpow_sch_eq`, `hpow_trm_eq`) | `ML_Definitions.v` (705 / 0) |
| 2 | `ML_Infrastructure.lean` | 975 | 66 | `ML_Infrastructure.v` (968 / 65) |
| 3 | `ML_Soundness.lean` | 808 | 19 | `ML_Soundness.v` (500 / 17) |
| | Total | 2,295 | 87 | 2,173 / 82 |

All 82 lemmas of the Rocq development are proved under the Rocq names; none is "not needed". The 5 extra
theorems are: the 2 notation lemmas above; the level-`k` helper `subst_opens_rec`; and in
`ML_Soundness.lean`, `value_nat_inv` and `value_ref_inv`.

The TLC library facts the Rocq proofs use live in the shared libraries (moved there from this
family on 2026-12-09). `LibVar.lean`: `fresh_length`, `fresh_union_r1`,
`fresh_union_r2`, `fresh_single_notin`, `fresh_cons_inv`, `fresh_names_one` (an iff; it
replaces this family's one-direction `fresh_one`), `fresh_one_inv`, `fresh_two_inv`, and
`exists_fresh_names_two` (formerly `exists_fresh_two`, the same statement as STLC_Data's).
`LibList.lean`: `list_for_n`, `list_for_n_concat`; TLC's `list_map_nth` is Mathlib's
`List.getD_map`. `LibEnv.lean`: `singles`, `singles_nil`, `singles_cons`, `mem_dom_singles`,
`ok_singles`, `ok_concat_map`, `fv_in_values`, `fv_in_values_binds`, and TLC's `extends` and
`extends_push`, which replace this family's duplicate `extends` and its store-typing-specific
`extends_push`.

Gap 1 (the Rocq `typing_stability` ends in `Admitted`): proved, by induction on the typing
derivation (19 cases). The statement is true; the Rocq script stops at an automation
failure marked "COQBUG". `preservation_result` depends on it.

Gap 3 (the Rocq `Parameter typ_exn` and `typ_exn_fresh`): `typ_exn : typ` is a section
variable, so `typing`, `sto_typing`, `preservation`, and `progress` take it as an argument and
every result holds for every exception type. The freshness axiom is the hypothesis
`typ_exn_fresh : typ_fv typ_exn = ∅` of `typing_typ_subst`, `typing_typ_substs`,
`has_scheme_from_vars`, and `preservation_result`; `progress_result` holds without it.

Representation choices: the Rocq configuration reduction `(t, mu) --> (t', mu')` is
`red t mu t' mu'` (four arguments, so induction needs no pair indices); `red_match_1` is
`red.mat_1` because Lean reserves `match_1`; single-name binders (`abs`, `let`) use the
cofinite `∀ x ∉ L`, the others TLC's `fresh L n xs` as `fresh_names L n xs`.

Finding (harmless): the Rocq `opens_rec` opens the `else` branch `t2` of
`trm_match t1 p b t2` at level `k + 1`, as if it were under the pattern's binder. The port
copies it; `term_match` requires `term t2`, so opening `t2` is the identity on every
locally closed term and no result is affected.
