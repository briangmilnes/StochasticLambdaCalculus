# Omnisemantics reading order

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Three reading lists and one table:

1. the paper, section by section, with the Lean file that formalizes each section;
2. the Lean files of `/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/`, each after every file it imports, with its Rocq source;
3. the Mathlib files the port uses;
4. a table of the 16 main results with their line numbers.

Each list entry is a numbered title line, then the absolute path alone on its own line, then a summary.

## 1. Paper

Charguéraud, Chlipala, Erbsen, Gruetter, "Omnisemantics: Smooth Handling of Nondeterminism", TOPLAS 2023, 43 pages.

/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2023-Omnisemantics.pdf

| # | Section | Page | Read | Lean file |
| - | ------- | ---- | ---- | --------- |
| 1 | §1 Introduction, §1.1–1.5 | 1 | yes | none |
| 2 | §2.1 Definition of the omni-big-step judgment | 6 | yes | `OmniBig.lean`, `omnibig` |
| 3 | §2.2 Properties of the omni-big-step judgment | 8 | yes | `OmniBig.lean`, `omnibig_iff_bigterminates_and_post` |
| 4 | §2.3 Overapproximation of the set of results | 10 | yes | `OmniBig.lean`, `pomnibig`, `strongestpost` |
| 5 | §2.4 Coinductive omni-big-step | 10 | yes | `OmniBig.lean`, `coomnibig`; `EquivOmni.lean`, `coomnibig_eq_partial` |
| 6 | §2.5 The bind rule | 11 | yes | `OmniBig.lean`, namespace `Bind` |
| 7 | §3.1 The omni-small-step judgment | 11 | yes | `OmniSmall.lean`, `omnismall` |
| 8 | §3.2 The "eventually" judgment | 12 | yes | `OmniSmall.lean`, `eventually` |
| 9 | §3.3 Chained rule and cut rule for "eventually" | 13 | yes | `OmniSmall.lean`, `eventually_ind_chained`, cut rules |
| 10 | §3.4 Coinductive omni-small-step | 13 | yes | `Small.lean`, `costepsinto` |
| 11 | §5.4 Deriving the frame rule | 21 | yes | `OmniBig.lean`, `Bind.omnibig_frame` |
| 12 | §6.1 Motivation for forward simulations | 23 | yes | none |
| 13 | §6.2 Correctness via forward simulations | 25 | yes | `OmniBig.lean`, `compile_correct` |
| 14 | §5.1–5.3, §5.5 Separation-logic triples | 19 | yes | `SepLogicCommon.lean`, `SepLogicSmall.lean`, `SepLogicOmniBig.lean`, `SepLogicOmniSmall.lean`, `SepLogicWithGhostOmniBig.lean` |
| 15 | §4 Type-safety proofs | 14 | optional | not in `omni/`; the Rocq proofs are in `RocqDevelopments/formalmetacoq/ln/` (`STLC_Ref_Soundness_*`, `Fsub_Soundness_OmniSmall`) |
| 16 | §6.3–6.6 Compiler case studies | 25 | optional | not ported |
| 17 | §7 Related work, §8 Conclusion | 32 | optional | none |

## 2. Lean files

The Rocq files are in `/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/omni/`.

1. `LibSepVar.lean`, 115 lines; Rocq `LibSepVar.v`, 168 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/LibSepVar.lean
Variables as strings: `var`, `var_eq`, `vars`, `var_fresh`, `nat_to_var`, `var_seq`, tactic `case_var`. 8 theorems.

2. `LibSepFmap.lean`, 917 lines; Rocq `LibSepFmap.v`, 1,263 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/LibSepFmap.lean
Finite maps. Read the header table first: it maps each Rocq operation to its Lean definition and the Mathlib `Finmap` operation behind it. Then the partial-function layer (`map_union`, `map_disjoint`, …), `fmap_data` and the `fmap_data_*` lemmas, the 92 Rocq lemmas, the tactics `rew_disjoint`, `fmap_disjoint`, `rew_fmap`, `fmap_eq`, and `exists_fresh`. 106 theorems.

3. `Syntax.lean`, 103 lines; Rocq `Syntax.v`, 151 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Syntax.lean
The language: `prim`, the mutual `val`/`trm` types, `state := Fmap.fmap loc val`, `state_empty`, the coercions, and `subst`.

4. `Hprop.lean`, 57 lines; Rocq `Hprop.v`, 108 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Hprop.lean
Heap predicates `hprop := heap → Prop`, entailment `==>` (`himpl`) and `===>` (`qimpl`), `Any`, `Empty`. Postconditions in every later file have type `val → hprop`. 5 theorems.

5. `Small.lean`, 499 lines; Rocq `Small.v`, 601 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Small.lean
The standard small-step relation `step`, its closure `steps`, `seventually`, the inductive `stepsinto` and the coinductive `costepsinto` and `costeps`, `partial'`, `stepsinf`, `safe`, `correct`, `terminates`. Read `step` (line 24) first; every equivalence later in the port is stated against it. Main results: `costepsinto_eq_partial` (line 325), `costeps_eq_stepsinf` (line 348). 31 theorems.

6. `Big.lean`, 83 lines; Rocq `Big.v`, 94 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Big.lean
The standard big-step relation `big` (line 17) and coinductive divergence `codiv` (line 60). 1 theorem, `codiv.coind`.

7. `EquivSmallBig.lean`, 90 lines; Rocq `EquivSmallBig.v`, 124 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/EquivSmallBig.lean
`big_iff_steps` (line 86): big-step evaluation to `v` is equivalent to small-step reduction to `trm_val v`. The standard result, before any omnisemantics. 5 theorems.

8. `OmniSmall.lean`, 309 lines; Rocq `OmniSmall.v`, 345 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/OmniSmall.lean
Paper §3. `omnismall` (line 18), `eventually` (line 70), `ostepsinto` (line 84); the cut and chained rules. Main results: `omnismall_iff_step_st` (line 157), `eventually_eq_seventually` (line 236), `ostepsinto_eq_stepsinto` (line 254). 16 theorems.

9. `OmniBig.lean`, 1,065 lines; Rocq `OmniBig.v`, 982 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/OmniBig.lean
Paper §2, §5.4 and §6.2. Read it in this order:
   - the inductive `omnibig` (line 22) and coinductive `coomnibig` (line 71);
   - `bigterminates` (line 182), `bigsafe` (line 224), and `omnibig_iff_bigterminates_and_post` (line 405);
   - namespace `Bind` (line 606 on): evaluation contexts `ctx`, the bind rule, `hstar`, `omnibig_frame` (line 709);
   - `pomnibig` (line 747), `strongestpost`, `pomnibig_of_omnibig` (line 936);
   - `compile_correct` (line 1057).

   43 theorems.

10. `EquivOmni.lean`, 359 lines; Rocq `EquivOmni.v`, 405 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/EquivOmni.lean
The four equalities that tie the omnisemantics to the standard semantics: `stepsinto_eq_omnibig` (line 154), `omnibig_iff_ostepsinto` (line 158), `coomnibig_eq_partial` (line 347), `stepsinf_eq_coomnidiv` (line 353). 15 theorems.

11. `SepLogicCommon.lean`, 310 lines; Rocq `SepLogicCommon.v`, 357 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/SepLogicCommon.lean
Paper §5. The separation-logic heap predicates `hempty`, `hsingle`, `hstar`, `hexists`, `hforall`, `hpure`, `hwand`, `qwand`, their notations (scoped in `Omni.SepLogic`), their laws, and the tactics `xsimpl` and `xchange`. 26 theorems.

12. `SepLogicSmall.lean`, 248 lines; Rocq `SepLogicSmall.v`, 221 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/SepLogicSmall.lean
Triples on the small-step `stepsinto`: `stepsinto_frame`, the structural rules, the term rules, and the specifications of the primitive operations. 18 theorems.

13. `SepLogicOmniBig.lean`, 180 lines; Rocq `SepLogicOmniBig.v`, 192 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/SepLogicOmniBig.lean
Paper §5.2–5.4. The same rules for triples on `omnibig`; compare with entry 12 to see the frame proof shrink. 16 theorems.

14. `SepLogicOmniSmall.lean`, 245 lines; Rocq `SepLogicOmniSmall.v`, 271 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/SepLogicOmniSmall.lean
The same rules for triples on `ostepsinto`, with `pstar` and the frame lemmas `omnismall_frame`, `eventually_frame`, `ostepsinto_frame`. 24 theorems.

15. `SepLogicWithGhostOmniBig.lean`, 1,257 lines; Rocq `SepLogicWithGhostOmniBig.v`, 1,853 lines
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/SepLogicWithGhostOmniBig.lean
Separation logic over a heap with ghost state, generic in `class GhostState` (Rocq module type), then instantiated with time credits (`GhostStateCredits`, `SLCredits`) and a tick counter (`TickImpl`). `triple_sound` (line 347) proves the triples sound for `omnibig`. 144 theorems.

16. `README.md`
/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/README.md
Build status, the file mapping, and the differences from the Rocq development that affect several files. Read it after entry 5 if a Lean construct does not match the Rocq source.

## 3. Mathlib files

1. Mathlib `Data/Finmap.lean`, 620 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Finmap.lean
The finite maps behind `LibSepFmap.lean`: `Finmap` (line 69), `lookup` (line 241), `erase` (line 375), `insert` (line 424), `union` (line 495), `Disjoint` (line 574), and `List.toFinmap` (line 96), which `Fmap.make` uses.

## 4. Main results

| # | Theorem | File | Line | Paper |
| - | ------- | ---- | ---- | ----- |
| 1 | `big_iff_steps` | `EquivSmallBig.lean` | 86 | none |
| 2 | `costepsinto_eq_partial` | `Small.lean` | 325 | §3.4 |
| 3 | `costeps_eq_stepsinf` | `Small.lean` | 348 | §3.4 |
| 4 | `omnismall_iff_step_st` | `OmniSmall.lean` | 157 | §3.1 |
| 5 | `eventually_eq_seventually` | `OmniSmall.lean` | 236 | §3.2 |
| 6 | `ostepsinto_eq_stepsinto` | `OmniSmall.lean` | 254 | §3.2 |
| 7 | `omnibig_iff_bigterminates_and_post` | `OmniBig.lean` | 405 | §2.2 |
| 8 | `coomnibig_iff_bigsafe_and_post` | `OmniBig.lean` | 558 | §2.4 |
| 9 | `Bind.omnibig_frame` | `OmniBig.lean` | 709 | §5.4 |
| 10 | `pomnibig_characterizes_strongestpost` | `OmniBig.lean` | 807 | §2.3 |
| 11 | `pomnibig_of_omnibig` | `OmniBig.lean` | 936 | §2.3 |
| 12 | `compile_correct` | `OmniBig.lean` | 1057 | §6.2 |
| 13 | `stepsinto_eq_omnibig` | `EquivOmni.lean` | 154 | §3.4 |
| 14 | `omnibig_iff_ostepsinto` | `EquivOmni.lean` | 158 | §3.4 |
| 15 | `coomnibig_eq_partial` | `EquivOmni.lean` | 347 | §2.4 |
| 16 | `stepsinf_eq_coomnidiv` | `EquivOmni.lean` | 353 | §2.4 |
