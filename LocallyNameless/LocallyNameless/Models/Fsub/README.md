# Fsub: System F with subtyping

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the headers of `Fsub_Part1A.v` and `Fsub_Definitions.v` in Charguéraud's Rocq
development: "Preservation and Progress for System-F with Subtyping" and "Type Soundness for
System-F with Subtyping". The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

Four files are modeled. `Fsub_Definitions`, `Fsub_Infrastructure`, and `Fsub_Soundness` are in
`namespace LN.Fsub`; `Fsub_Part1A` is self-contained (the Rocq file requires none of the other
Fsub files and declares its own syntax, with a `bind` type that has only `bind_sub`) and is in
`namespace LN.Fsub.Part1A`. All four build with 0 errors, 0 warnings, 0 `sorry`, and no
`axiom`. `#print axioms` of `sub_transitivity`, `sub_narrowing`, `preservation_result`, and
`progress_result` (in both namespaces, where present) lists only `propext`,
`Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) |
| - | --------- | ----- | -------- | -------------------------- |
| 1 | `Fsub_Definitions.lean` | 218 | 0 | `Fsub_Definitions.v` (264 / 0) |
| 2 | `Fsub_Infrastructure.lean` | 862 | 57 | `Fsub_Infrastructure.v` (842 / 53) |
| 3 | `Fsub_Soundness.lean` | 494 | 17 | `Fsub_Soundness.v` (373 / 17) |
| 4 | `Fsub_Part1A.lean` | 382 | 14 | `Fsub_Part1A.v` (451 / 13) |
| | Total | 1,956 | 88 | 1,930 / 83 |

All 83 lemmas of the Rocq development are proved under the Rocq names, with the Rocq
hypotheses; none is "not needed". The 5 extra theorems are the level-`k` helpers
`subst_te_open_te_rec`, `subst_ee_open_ee_rec`, `subst_te_open_ee_var_rec`,
`subst_ee_open_te_var_rec` (the Rocq proofs inline them with `generalize 0`) and, in
`Fsub_Part1A`, `wft_weaken_right` (the Rocq `apply_empty wft_weaken`). The Rocq tactics
`gather_vars`, `pick_fresh`, and `apply_fresh` are `LibLN.lean`'s `gatherVars`, `pick_fresh`,
and `apply_fresh`, through `HasFv` instances for `typ` and `trm`; where a rule's cofinite set
is the induction hypothesis's own `L`, the Lean proof passes that `L` directly. The Rocq
`apply_empty`, `unsimpl_map_bind`, and `Hint`s are not ported; the Lean proofs instantiate
`F := []` explicitly.

| # | Main result | Lean | File |
| - | ----------- | ---- | ---- |
| 1 | transitivity of subtyping (POPLmark 1A, paper §6.5) | `sub_transitivity` | `Fsub_Soundness`, `Fsub_Part1A` |
| 2 | narrowing (POPLmark 1A) | `sub_narrowing` | `Fsub_Soundness`, `Fsub_Part1A` |
| 3 | preservation | `preservation_result : preservation` | `Fsub_Soundness` |
| 4 | progress | `progress_result : progress` | `Fsub_Soundness` |

Design choices:

- The three openings (type in type, type in term, term in term) are the named Rocq functions
  `open_tt`, `open_te`, `open_ee`, not `^` (`HPow`) instances: `open_te` and `open_ee` both
  open a term, and the Rocq notations `open_tt_var`, `open_te_var`, `open_ee_var` are named.
- Environments are `env bind` of `LibEnv.lean`, with the Rocq `X ~<: T` and `x ~: T` as
  scoped notations for `X ~ bind.sub T` and `x ~ bind.typ T`. TLC's `binds_middle_inv`,
  `binds_middle_eq`, `eq_push_inv`, and the `binds_cases` tactic are replaced by
  `LibEnv.lean`'s `get_remove`, `binds_mid`, `binds_push_inv`, and `binds_concat_inv`.
- `sub_reflexivity` inducts on the `wft E T` derivation instead of the Rocq proof's `type T`;
  `sub_transitivity` follows the Rocq proof (induction on `type Q`, then on `E ⊢ S <: Q`, then case
  analysis of `E ⊢ Q <: T`).

No `HOIST` section: every library lemma used (`binds_weaken`, `binds_mid`,
`binds_functional`, `binds_push_inv`, `binds_concat_inv`, `binds_concat_left`,
`binds_concat_right`, `binds_map`, `binds_dom`, `binds_empty_inv`, `ok_push`, `ok_push_inv`,
`ok_concat_inv`, `get_remove`, `concat_assoc`) is already in `LibEnv.lean`.

Findings: none of the 83 Rocq lemmas is false or unprovable as stated.

`Fsub_Part1A.lean` repeats the subtyping fragment of the other three files: its 13 lemmas are
the same-named lemmas of `Fsub_Infrastructure` and `Fsub_Soundness` (`type_from_wft` is
`wft_type`) minus the `bind_typ` cases, as the Rocq file repeats them.

Not modeled here: `Fsub_Soundness_OmniSmall.v` (109 lines); its port is
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/Fsub/Fsub_Soundness_OmniSmall.lean`.

Two header comments of the Rocq development are copied from other files and do not describe their contents:
`Fsub_Definitions.v` says "Type Soundness for System-F with Subtyping - Omni-Small-Step Proof",
but holds the definitions; `Fsub_Soundness_OmniSmall.v` says "Safety for STLC with References -
Proof in Omni-Small-Step", but proves soundness of System F with subtyping.
