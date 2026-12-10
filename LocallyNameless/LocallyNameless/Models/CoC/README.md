# CoC: Calculus of Constructions

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `CoC_Definitions.v` in Charguéraud's Rocq development: "Calculus
of Constructions". The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All six files are modeled, in `namespace LN.CoC`. They build with 0 errors, 0 warnings,
0 `sorry`, and no `axiom`. `#print axioms` of `church_rosser_beta`, `conv_prod_prod_inv`,
`conv_type_type_inv`, `conv_type_prod_inv`, `subject_reduction_result`, and
`subject_reduction_star_result` lists only `propext`, `Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) | Main results |
| - | --------- | ----- | -------- | -------------------------- | ------------ |
| 1 | `CoC_Definitions.lean` | 151 | 1 (`hpow_eq_open_trm`) | `CoC_Definitions.v` (234 / 0) | `trm`, `lc`, `beta`, `conv`, `less`, mutual `typing`/`wf`, `subject_reduction` |
| 2 | `CoC_Infrastructure.lean` | 605 | 41 | `CoC_Infrastructure.v` (583 / 35) | `close_var_spec`, `regular_typing`, `typing_fresh` |
| 3 | `CoC_BetaStar.lean` | 202 | 16 | `CoC_BetaStar.v` (172 / 14) | `beta_star_red_through` |
| 4 | `CoC_ChurchRosser.lean` | 321 | 17 | `CoC_ChurchRosser.v` (285 / 17) | `confluence_beta_star`, `church_rosser_beta` |
| 5 | `CoC_Conversion.lean` | 128 | 10 | `CoC_Conversion.v` (124 / 9) | `conv_prod_prod_inv`, `conv_type_type_inv`, `conv_type_prod_inv` |
| 6 | `CoC_Preservation.lean` | 468 | 21 | `CoC_Preservation.v` (374 / 17) | `subject_reduction_result`, `subject_reduction_star_result` |
| | Total | 1,875 | 106 | 1,772 / 92 | |

All 92 lemmas of the Rocq development are proved under the Rocq names; none is "not needed",
and none is false as stated. The 14 extra theorems are `hpow_eq_open_trm`; the level-`k` helpers
`subst_open_rec`, `subst_intro_rec`, `close_open_var_rec`, `close_open_var`, `fv_open_rec_sub`;
`wf_cons_inv` (the inversion of `wf (E & x ~ U)` that the Rocq proofs repeat inline); and seven
`_core` lemmas that state as separate theorems the inner inductions the Rocq proofs perform with `gen_eq` or `typing_induct` (`beta_star_abs2_core`,
`beta_star_prod2_core`, `beta_star_prod_any_inv_core`, `typing_prod_inv_core`,
`typing_abs_inv_core`, `typing_weaken_core`, `typing_substitution_core`).

Statements that differ from the Rocq development (all are generalizations or argument reorderings):

1. `subst_intro` drops the hypothesis `term u`, as in `Models/STLC_Exn`.
2. `fv_open_var` drops the hypothesis `x <> y`: opening never removes a free variable.
3. `typing_fresh` is stated for `typing E t T`, not only `typing E T (trm_type i)`; this is the
   statement the Rocq `induction Typ` proves.
4. `red_rename` takes its freshness hypotheses before the reduction, as in
   `Models/Lambda/Lambda_Infrastructure.lean`.
5. `red_all_to_through` keeps the hypothesis `red_regular R` but does not use it.

Reuse: `star_`, `equiv_`, `iter_`, `simulated`, `confluence`, `church_rosser` are the generic
definitions of `LibRelation.lean` with `wf := lc`; the CoC-local copies in the Rocq
development are not redefined. The `red_*` properties are restated for CoC's `trm` in `CoC_Infrastructure.lean`.
`CoC_BetaStar.lean` and `CoC_ChurchRosser.lean` follow `Models/Lambda/Lambda_ChurchRosser.lean`.
`open_rec_term` and `close_var_*` follow the Rocq route (`open_rec_term_core`,
`close_var_rec_open`), not Lambda's `lc_at` route.

Mutual induction: `typing` and `wf` are one Lean `mutual` block. Every induction over `typing`
is `induction … using typing.rec (motive_2 := …)`; the Rocq `typing_induct` scheme corresponds
to a nontrivial `motive_2` (in `regular_typing` and `typing_substitution_core`), and the Rocq
non-mutual `induction Typ` to `motive_2 := fun _ _ => True`.

TLC's `binds_not_middle_inv`, first written in `CoC_Infrastructure.lean`, was moved to
`LibEnv.lean` on 2026-12-09. Every other environment lemma used (`binds_weaken`, `binds_mid`,
`binds_functional`, `binds_concat_inv`, `binds_concat_left`, `binds_concat_right`,
`binds_push_inv`, `binds_push_eq`, `binds_push_neq`, `binds_map`, `dom_map`, `env_ind`,
`concat_assoc`, `ok_push`) is already in `LibEnv.lean`.
