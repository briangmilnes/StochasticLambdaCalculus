# Lambda: the pure λ-calculus

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language: untyped λ-terms in the locally nameless representation, with full β-reduction,
call-by-value reduction, and parallel reduction. Charguéraud's Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line and lemma counts are from `wc -l` and `grep -cE '^(Lemma|Theorem|Corollary)'` at
formalmetacoq commit `1308fc39`. Lean counts are `wc -l` and `grep -c '^theorem'`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) | Main results |
| - | --------- | ----- | -------- | -------------------------- | ------------ |
| 1 | `Lambda_Definitions.lean` | 111 | 1 | `Lambda_Definitions.v` | `trm`, `open_rec`, `term` (paper's `lc` is an `abbrev`), `body`, `beta`, `value`, `cbv`, `beta_star` |
| 2 | `Lambda_Infrastructure.lean` | 652 | 59 | `Lambda_Infrastructure.v` (21 lemmas) | paper §3 lemmas; `red_*` properties; `open_var_inj`, `close_var_spec`; `value_of_lc_abs`, `value_no_cbv` (moved from BigStep on 2026-12-08); `para`; `red_regular_beta`, `red_regular_beta_star`, `red_regular_para`, `red_regular_para_iter` |
| 3 | `Lambda_ChurchRosser.lean` | 359 | 26 | `Lambda_ChurchRosser.v` (307 / 25) | `para_confluence`, `para_iter_confluence`, `beta_star_confluence`, `beta_church_rosser` |

Not modeled here: `Lambda_JAR_paper.v` (the paper's appendix; covered by files 1–2, except
`close_var_inj`, `lc_induct_size`, and the primed `lc'` duplicates).

`#print axioms` of `para_confluence`, `beta_star_confluence`, and `beta_church_rosser`:
`propext`, `Classical.choice`, `Quot.sound`. All three files: 0 `sorry`, 0 `axiom`.

Names (2026-12-09): where the Rocq file `Lambda_Infrastructure.v` and the paper name the same lemma
differently, the Lean theorem has the Rocq name and the paper's name is an `alias` (`open_term` /
`open_lc`, `close_var_body` / `close_var_lc`); where the statements differ (`open_rec_term`,
`subst_term`, `term_abs_to_body`, `body_to_term_abs`, `close_var_open`), the Rocq theorem is
proved from the paper's and both exist. The Rocq name `close_var_rec` replaces the former `close_rec`.
Plan: `/home/milnes/projects/StochasticLambdaCalculus/plans/LocallyNameless-Rocq-Names.md`.
