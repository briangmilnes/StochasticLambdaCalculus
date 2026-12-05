# Omnisemantics in Lean

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

This is a Lean 4 port of Arthur Charguéraud's omni-semantics development for an imperative,
nondeterministic λ-calculus, `formalmetacoq/omni/`. It covers the standard small-step and
big-step semantics, the omni-small-step and omni-big-step semantics, and the proofs that
relate them. These semantics are from Charguéraud, Chlipala, Erbsen and Gruetter,
*Omnisemantics: Smooth Handling of Nondeterminism* (TOPLAS 2023),
`papers/Chargueraud2023-Omnisemantics.pdf`.

## Status

| # | Measure | Value |
| - | ------- | ----- |
| 1 | `lake build` | compiles: 0 errors, 0 warnings |
| 2 | `sorry` | 0 |
| 3 | Axioms of the 16 main results | `propext`, `Classical.choice`, `Quot.sound` only |
| 4 | Rocq lemmas ported | 97 of 97: 96 Lean theorems, plus `stepsinto_let` shared with `Small` |
| 5 | Lean theorems | 123 (96 ported, 27 added; see below) |
| 6 | Lean lines | 2,625, against 2,810 lines of Rocq in the same 8 files |

## Build

The project uses the parent project's dependency checkout (`packagesDir = "../.lake/packages"`),
with the same Mathlib and CSLib revisions, so nothing is downloaded or rebuilt twice.

```
cd omnisemantics
lake build
```

## Files

Each Lean file corresponds to one Rocq file, and the theorem names are the Rocq lemma names.

| # | Lean file | Rocq file | Rocq lines | Rocq lemmas | Lean lines | Lean theorems | Contents |
| - | --------- | --------- | ---------- | ----------- | ---------- | ------------- | -------- |
| 1 | `Omnisemantics/Syntax.lean` | `Syntax.v` (+ parts of `LibSepVar.v`, `LibSepFmap.v`) | 151 | 0 | 163 | 7 | values, terms, primitives, state, substitution |
| 2 | `Omnisemantics/Hprop.lean` | `Hprop.v` | 108 | 5 | 57 | 5 | heap predicates, `==>`, `===>`, `Any`, `Empty` |
| 3 | `Omnisemantics/Small.lean` | `Small.v` | 601 | 27 | 499 | 31 | `step`, `steps`, `stepsinto`, `costepsinto`, `partial'`, safety, correctness |
| 4 | `Omnisemantics/Big.lean` | `Big.v` | 94 | 0 | 83 | 1 | `big`, `codiv` |
| 5 | `Omnisemantics/EquivSmallBig.lean` | `EquivSmallBig.v` | 124 | 5 | 90 | 5 | `big_iff_steps` |
| 6 | `Omnisemantics/OmniSmall.lean` | `OmniSmall.v` | 345 | 16 | 309 | 16 | `omnismall`, `eventually`, `ostepsinto` |
| 7 | `Omnisemantics/OmniBig.lean` | `OmniBig.v` | 982 | 29 | 1,065 | 43 | `omnibig`, `coomnibig`, `bigterminates`, `bigsafe`, bind rule and frame, `pomnibig`, compiler correctness |
| 8 | `Omnisemantics/EquivOmni.lean` | `EquivOmni.v` | 405 | 15 | 359 | 15 | `stepsinto_eq_omnibig`, `coomnibig_eq_partial`, `stepsinf_eq_coomnidiv` |

Not ported: the separation-logic files (`SepLogicCommon.v`, `SepLogicSmall.v`,
`SepLogicOmniBig.v`, `SepLogicOmniSmall.v`, `SepLogicWithGhostOmniBig.v`), and the parts of
`LibSepFmap.v` and `LibSepVar.v` that the semantics files do not use.

## Main results

| # | Theorem | File | Statement |
| - | ------- | ---- | --------- |
| 1 | `big_iff_steps` | `EquivSmallBig` | `big s t s' v ↔ steps s t s' (trm_val v)` |
| 2 | `costepsinto_eq_partial` | `Small` | `costepsinto = partial'` |
| 3 | `costeps_eq_stepsinf` | `Small` | `costeps = stepsinf` |
| 4 | `omnismall_iff_step_st` | `OmniSmall` | `omnismall s t P ↔` progress `∧` every step satisfies `P` |
| 5 | `eventually_eq_seventually` | `OmniSmall` | `eventually = seventually` |
| 6 | `ostepsinto_eq_stepsinto` | `OmniSmall` | `ostepsinto = stepsinto` |
| 7 | `omnibig_iff_bigterminates_and_post` | `OmniBig` | `omnibig s t Q ↔ bigterminates s t ∧` every `big` output satisfies `Q` |
| 8 | `coomnibig_iff_bigsafe_and_post` | `OmniBig` | `coomnibig s t Q ↔ bigsafe s t ∧` every `big` output satisfies `Q` |
| 9 | `Bind.omnibig_frame` | `OmniBig` | the frame property, with the separating conjunction |
| 10 | `pomnibig_characterizes_strongestpost` | `OmniBig` | `pomnibig s t Q → Q = strongestpost s t` |
| 11 | `pomnibig_of_omnibig` | `OmniBig` | `omnibig s t Q → pomnibig s t (strongestpost s t)` |
| 12 | `compile_correct` | `OmniBig` | omni-forward-preservation implies correctness for terminating programs |
| 13 | `stepsinto_eq_omnibig` | `EquivOmni` | `stepsinto = omnibig` |
| 14 | `omnibig_iff_ostepsinto` | `EquivOmni` | `omnibig = ostepsinto` |
| 15 | `coomnibig_eq_partial` | `EquivOmni` | `coomnibig = partial'` |
| 16 | `stepsinf_eq_coomnidiv` | `EquivOmni` | `stepsinf = coomnidiv` |

## Differences from the Rocq development

| # | Rocq | Lean | Reason |
| - | ---- | ---- | ------ |
| 1 | TLC `fmap loc val` (`LibSepFmap.v`, 1,263 lines) | Mathlib `Finmap`, with `Fmap.indom`, `update`, `read`, `remove`, `union`, `disjoint` as abbreviations | Mathlib already has finite maps |
| 2 | `exists_fresh` | `Fmap.exists_fresh`, from CSLib's `Cslib.HasFresh ℕ` | CSLib provides fresh-name generation |
| 3 | `Z.quot` | `Int.tdiv` | both truncate toward zero |
| 4 | `CoInductive` with `cofix` | Lean `coinductive`; `X.coind` is the coinduction principle in functor form | Lean has no `cofix` |
| 5 | none | `costepsinto.functor_*`, `coomnibig.functor_*` intro lemmas (13) | Lean allows the internal functor constructors only in the defining module |
| 6 | `partial` | `partial'` | `partial` is a Lean keyword |
| 7 | `Empty` | `Omni.Empty` where the bare name would be ambiguous | collides with Lean's empty type |
| 8 | coercion `trm_app >-> Funclass` | explicit `trm_app` | Lean's coercion to functions does not chain through `prim → val → trm` |
| 9 | `stepsinto_let` in both `Small.v` and `EquivOmni.v` | one copy, in `Small.lean` | identical statements; Lean has one namespace |
| 10 | `coomnibig_inv_step` by `induction t` | structural recursion on `t` | Lean's `induction` tactic does not handle the mutual `trm`/`val` type |
| 11 | `Parameter compile`, `Parameter omni_forward_preservation_for_compile` | section `variable`s | avoids adding axioms |
| 12 | `strongestpost_one` | also `strongestpost_eq_exactly`, for any output state | `pomnibig_of_omnibig` needs it for `set` and `free` |

The 27 added theorems are: 7 `Fmap` lemmas in `Syntax`, 5 `coind` principles, 13 functor
intro lemmas, `strongestpost_eq_exactly`, and `costepsinto_val_inv`.
