# Fsub: System F with subtyping

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the headers of Arthur's `Fsub_Part1A.v` and `Fsub_Definitions.v`: "Preservation
and Progress for System-F with Subtyping" and "Type Soundness for System-F with Subtyping".

Nothing is modeled here yet. Arthur's files are in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

| # | Directory | Status | Arthur's files to model (lines) | Not modeled here |
| - | --------- | ------ | ------------------------------- | ---------------- |
| 7 | `Models/Fsub/` | `README.md` only | `Fsub_Definitions` (264), `_Infrastructure` (842), `_Part1A` (451), `_Soundness` (373) | `_Soundness_OmniSmall` (109): in `omnisemantics/Omnisemantics/Models/Fsub/` |

The omni-small-step proof is ported in
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/Fsub/Fsub_Soundness_OmniSmall.lean`.

Two of Arthur's header comments are copied from other files and do not describe their contents:
`Fsub_Definitions.v` says "Type Soundness for System-F with Subtyping - Omni-Small-Step Proof",
but holds the definitions; `Fsub_Soundness_OmniSmall.v` says "Safety for STLC with References -
Proof in Omni-Small-Step", but proves soundness of System F with subtyping.
