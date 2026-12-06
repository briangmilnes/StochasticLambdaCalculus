# Omnisemantics in Lean

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

This is a Lean 4 port of Arthur Charguéraud's omni-semantics development for an imperative,
nondeterministic λ-calculus, `RocqDevelopments/formalmetacoq/omni/`. It ports all 15 Rocq files,
one Lean file per Rocq file:

- the support libraries for variables and finite maps;
- the standard small-step and big-step semantics;
- the omni-small-step and omni-big-step semantics, and the proofs that relate them;
- separation logic built on each semantics, including separation logic with ghost state and time credits.

The semantics are from Charguéraud, Chlipala, Erbsen and Gruetter, *Omnisemantics: Smooth
Handling of Nondeterminism* (TOPLAS 2023), `papers/Chargueraud2023-Omnisemantics.pdf`.

Every Lean file starts with a header comment that names its Rocq source. Where the Lean
differs from the Rocq, the header has a correspondence table: library replacements, notations,
tactics, modules, and renamings. Read the files in the order of `ReadingOrder.md`.

## Status

| # | Measure | Value |
| - | ------- | ----- |
| 1 | `lake build` (after `rm -rf .lake/build`) | compiles: 0 errors, 0 warnings |
| 2 | `sorry` | 0 |
| 3 | `axiom` declarations | 0 |
| 4 | Axioms of the main results (`#print axioms`) | `propext`, `Classical.choice`, `Quot.sound` only |
| 5 | Rocq files ported | 15 of 15 |
| 6 | Rocq lemmas ported | 420 of 420, under their Rocq names (`stepsinto_let` is shared by `Small` and `EquivOmni`) |
| 7 | Lean theorems | 458 |
| 8 | Lean lines | 5,837, against 7,135 lines of Rocq |

## Build

The project shares the repository's dependency checkout with `UnivSemSLC/` and `quasi-Borel/`
(`packagesDir = "../.lake/packages"`), so nothing is downloaded or rebuilt twice. It requires
CSLib `5d861be6`, cslib-frontier's pin, and takes Mathlib `31ce06ea` through CSLib.

```
cd omnisemantics
lake build
```

## Files

Each Lean file corresponds to one Rocq file, and the theorem names are the Rocq lemma names.
The rows are in import order.

| # | Lean file | Rocq lines | Rocq lemmas | Lean lines | Lean theorems | Contents |
| - | --------- | ---------- | ----------- | ---------- | ------------- | -------- |
| 1 | `Omnisemantics/LibSepVar.lean` | 168 | 7 | 115 | 8 | variables as strings, `var_eq`, `var_seq`, tactic `case_var` |
| 2 | `Omnisemantics/LibSepFmap.lean` | 1,263 | 92 | 917 | 106 | finite maps on Mathlib `Finmap`, the partial-function layer, fresh locations, tactics `rew_disjoint`, `fmap_disjoint`, `rew_fmap`, `fmap_eq` |
| 3 | `Omnisemantics/Syntax.lean` | 151 | 0 | 103 | 0 | values, terms, primitives, state, substitution |
| 4 | `Omnisemantics/Hprop.lean` | 108 | 5 | 57 | 5 | heap predicates, `==>`, `===>`, `Any`, `Empty` |
| 5 | `Omnisemantics/Small.lean` | 601 | 27 | 499 | 31 | `step`, `steps`, `stepsinto`, `costepsinto`, `partial'`, safety, correctness |
| 6 | `Omnisemantics/Big.lean` | 94 | 0 | 83 | 1 | `big`, `codiv` |
| 7 | `Omnisemantics/EquivSmallBig.lean` | 124 | 5 | 90 | 5 | `big_iff_steps` |
| 8 | `Omnisemantics/OmniSmall.lean` | 345 | 16 | 309 | 16 | `omnismall`, `eventually`, `ostepsinto` |
| 9 | `Omnisemantics/OmniBig.lean` | 982 | 29 | 1,065 | 43 | `omnibig`, `coomnibig`, `bigterminates`, `bigsafe`, bind rule and frame, `pomnibig`, compiler correctness |
| 10 | `Omnisemantics/EquivOmni.lean` | 405 | 15 | 359 | 15 | `stepsinto_eq_omnibig`, `coomnibig_eq_partial`, `stepsinf_eq_coomnidiv` |
| 11 | `Omnisemantics/SepLogicCommon.lean` | 357 | 24 | 310 | 26 | `hempty`, `hsingle`, `hstar`, `hexists`, `hforall`, `hpure`, `hwand`, `qwand`; tactics `xsimpl`, `xchange` |
| 12 | `Omnisemantics/SepLogicSmall.lean` | 221 | 16 | 248 | 18 | triples on `stepsinto`, `stepsinto_frame` |
| 13 | `Omnisemantics/SepLogicOmniBig.lean` | 192 | 16 | 180 | 16 | triples on `omnibig`, `omnibig_frame` |
| 14 | `Omnisemantics/SepLogicOmniSmall.lean` | 271 | 24 | 245 | 24 | triples on `ostepsinto`, `omnismall_frame`, `eventually_frame` |
| 15 | `Omnisemantics/SepLogicWithGhostOmniBig.lean` | 1,853 | 144 | 1,257 | 144 | separation logic with ghost state (`class GhostState`), time credits, `triple_sound`, `TickImpl` |
| | Total | 7,135 | 420 | 5,837 | 458 | |

## Models: type soundness by omnisemantics

`Omnisemantics/Models/` ports the type-soundness applications of §4 of the paper. They come
from `RocqDevelopments/formalmetacoq/ln/`, not from `omni/`: each Rocq file defines its own omni
judgment for a locally nameless language and uses TLC's `LibLN`. The Lean files use CSLib's
locally nameless infrastructure instead (`HasFresh`, `Finset` cofinite quantification,
`Context`). They do not import the files of the table above.

| # | Lean file | Rocq file | Rocq lines / lemmas | Lean lines / theorems | Namespace |
| - | --------- | --------- | ------------------- | --------------------- | --------- |
| 1 | `Models/STLC/STLC_Ref_Definitions.lean` | `STLC_Ref_Definitions.v` | 274 / 0 | 245 / 0 | `Omni.Models.STLC_Ref` |
| 2 | `Models/STLC/STLC_Ref_Infrastructure.lean` | `STLC_Ref_Infrastructure.v` | 251 / 14 | 289 / 16 | `Omni.Models.STLC_Ref` |
| 3 | `Models/STLC/STLC_Ref_Soundness_Common.lean` | `STLC_Ref_Soundness_Common.v` | 85 / 4 | 226 / 20 | `Omni.Models.STLC_Ref` |
| 4 | `Models/STLC/STLC_Ref_Soundness_OmniBig.lean` | `STLC_Ref_Soundness_OmniBig.v` | 311 / 8 | 273 / 11 | `Omni.Models.STLC_Ref.Soundness_OmniBig` |
| 5 | `Models/STLC/STLC_Ref_Soundness_OmniSmall.lean` | `STLC_Ref_Soundness_OmniSmall.v` | 196 / 3 | 364 / 10 | `Omni.Models.STLC_Ref.Soundness_OmniSmall` |
| 6 | `Models/Fsub/Fsub_Soundness_OmniSmall.lean` | `Fsub_Soundness_OmniSmall.v` | 109 / 2 | 290 / 8 | `Omni.Models.Fsub` |

- `Models/Fsub/` is built on CSLib's System F<: (`Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/`),
  not on a port of the Rocq `Fsub_Definitions.v`, `Fsub_Infrastructure.v` and `Fsub_Soundness.v`.
  CSLib's language adds `let'`, `inl`, `inr`, `case`, so `omnismall` has Arthur's 5 rules plus 7.
  `omnismall_soundness_result` follows Arthur's proof; `omnismall_soundness_result'` derives the
  same statement from CSLib's `Typing.progress` and `Typing.preservation`.
- `STLC_Ref_Soundness_OmniSmall.v` assumes `omnismall_equiv_red` as a `Parameter`, and that
  `Parameter` is false: `omnismall_app_1` and `omnismall_set_1` lack the `term t2` premise and
  `omnismall_rand` lacks the `sto_ok` premise of the matching reduction rules. The Rocq kernel
  accepts a proof of `False` from it: `RocqChecks/STLC_Ref_OmniSmall_Inconsistent.v`, with its log
  `RocqChecks/STLC_Ref_OmniSmall_Inconsistent.log`. The Lean port proves `omnismall_equiv_red` with
  the extra hypotheses `term c.1` and `sto_ok c.2`, which every well-typed configuration
  satisfies, so the end-to-end soundness theorem is unaffected.
- `coomnibig_soundness_result_without_guard_condition` ends in `Abort` in Rocq (the guard
  condition rejects it); Lean states it and proves it from `coomnibig_soundness_result`.
- `#print axioms` on the soundness theorems of rows 4–6 gives only `propext`, `Classical.choice`,
  `Quot.sound`.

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
| 17 | `SepLogicSmall.triple_frame` | `SepLogicSmall` | the frame rule for small-step triples |
| 18 | `SepLogicOmniBig.triple_frame` | `SepLogicOmniBig` | the frame rule for omni-big-step triples |
| 19 | `SepLogicOmniSmall.triple_frame` | `SepLogicOmniSmall` | the frame rule for omni-small-step triples |
| 20 | `SLGhost.triple_sound` | `SepLogicWithGhostOmniBig` | triples with ghost state are sound for `omnibig` |

## Differences from the Rocq development

Each file's header table lists its differences in full. The ones that affect several files:

| # | Rocq | Lean | Reason |
| - | ---- | ---- | ------ |
| 1 | TLC finite maps: record `fmap` of a partial function and a finiteness proof (`LibSepFmap.v`) | `fmap A B := Finmap (fun _ : A => B)`; every Rocq operation defined from the Mathlib operation, with `fmap_data_*` lemmas showing it computes the Rocq partial function; table in `LibSepFmap.lean` | Mathlib already has finite maps |
| 2 | TLC classical logic (`If`, `Inhab`, `arbitrary`) | `[DecidableEq A]` on map keys, `Classical` for `Prop`-valued filters, `Inhabited` and `default` | Mathlib's `Finmap` operations need decidable key equality |
| 3 | `Z.quot` | `Int.tdiv` | both truncate toward zero |
| 4 | `CoInductive` with `cofix` | Lean `coinductive`; `X.coind` is the coinduction principle in functor form | Lean has no `cofix` |
| 5 | none | `costepsinto.functor_*`, `coomnibig.functor_*` intro lemmas (13) | Lean allows the internal functor constructors only in the defining module |
| 6 | `partial` | `partial'` | `partial` is a Lean keyword |
| 7 | `Empty` | `Omni.Empty` where the bare name would be ambiguous | collides with Lean's empty type |
| 8 | coercion `trm_app >-> Funclass`; coercion `loc >-> val` | explicit `trm_app`; explicit `val_loc` | Lean's coercion to functions does not chain through `prim → val → trm`; a `Coe ℕ val` would apply to every numeral |
| 9 | `stepsinto_let` in both `Small.v` and `EquivOmni.v` | one copy, in `Small.lean` | identical statements; Lean has one namespace |
| 10 | `coomnibig_inv_step` by `induction t` | structural recursion on `t` | Lean's `induction` tactic does not handle the mutual `trm`/`val` type |
| 11 | `Parameter compile`, `Parameter omni_forward_preservation_for_compile` | section `variable`s | avoids adding axioms |
| 12 | `SepLogic*.v` each define `triple` at top level, and are never loaded together | namespaces `Omni.SepLogicSmall`, `Omni.SepLogicOmniBig`, `Omni.SepLogicOmniSmall`, `Omni.SLGhost`, `Omni.SLCredits` | the root module imports all of them |
| 13 | module types and functors (`GhostState`, `SLGhost`, `GhostStateCredits`, `Tick`) in `SepLogicWithGhostOmniBig.v` | `class GhostState`, namespaces with `variable [GhostState heap]`, an `instance`, `structure Tick` | Lean has no module system; each `Parameter` becomes a class or structure field, so no axiom is added |
| 14 | notations `\[]`, `\[P]`, `~~>`, `\*`, `\*+`, `\-*`, `\--*`, `\exists`, `\forall` | the same tokens, scoped in `Omni.SepLogic` | precedences rescaled to Lean's |
| 15 | Ltac tactics (`xsimpl`, `xchange`, `fmap_eq`, `fmap_disjoint`, `case_var`, …) and `Hint` databases | Lean macros and `elab`s with the same names; no hint databases | the generic-heap `xsimpl` in `SepLogicWithGhostOmniBig.lean` handles fewer cases than the one in `SepLogicCommon.lean` (see that file's table) |

Added theorems that have no Rocq counterpart include the `fmap_data_*` lemmas and helper lemmas in `LibSepFmap`, the 5 `coind` principles, the 13 functor intro lemmas, `strongestpost_eq_exactly`, `costepsinto_val_inv`, `reducible_frame` and `step_frame_inv` in `SepLogicSmall`, and the `xsimpl` helper lemmas in `SepLogicCommon`.
