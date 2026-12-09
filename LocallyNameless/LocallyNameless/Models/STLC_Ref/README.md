# STLC_Ref: STLC with references

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of Arthur's `STLC_Ref_Definitions.v`: "Safety for STLC with References".

Nothing is modeled here yet. Arthur's files are in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

| # | Directory | Status | Arthur's files to model (lines) | Not modeled here |
| - | --------- | ------ | ------------------------------- | ---------------- |
| 6 | `Models/STLC_Ref/` | `README.md` only | `STLC_Ref_Definitions` (274), `_Infrastructure` (251), `_Soundness_Common` (85), `_Soundness_Small` (138) | `_Soundness_OmniBig` (311), `_Soundness_OmniSmall` (196): in `omnisemantics/Omnisemantics/Models/STLC/` |

The two omnisemantics proofs are ported in
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/STLC/`,
together with that project's own `STLC_Ref_Definitions.lean`, `STLC_Ref_Infrastructure.lean`, and
`STLC_Ref_Soundness_Common.lean`. `STLC_Ref_Soundness_Common` belongs to this directory too,
because Arthur's small-step proof `STLC_Ref_Soundness_Small.v` uses it.
