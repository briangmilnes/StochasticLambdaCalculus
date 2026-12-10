# ISK: the ISK system

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `ISK_Confluence.v` in Charguéraud's Rocq development:
"Confluence property for parallel reductions in the ISK system". The header marks the file
"NOT COMPLETE: contains only the diamond property for parallel reductions".

The Rocq file is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
its line count is from `wc -l` at formalmetacoq commit `1308fc39`.
ISK terms have no binders, so this family uses no locally nameless definitions (atoms,
opening, local closure); it imports
only `LibRelation.lean` (for `Relation` and `confluence`).

| # | Lean file | Lines | Theorems | Main results | Rocq file (lines) |
| - | --------- | ----- | -------- | ------------ | ----------------- |
| 1 | `ISK_Confluence.lean` | 161 | 12 | `para_diamond`, `para_confluence` | `ISK_Confluence` (147) |

`para_diamond` and `para_confluence` depend on no axioms (`#print axioms`).
All 17 Rocq items (6 definitions, 11 lemmas) are mapped one-to-one; `para_confluence` is the one
addition, restating `para_diamond` as `confluence para`. The Rocq file states no confluence
theorem for one-step reduction `red`, which it defines but does not use.
