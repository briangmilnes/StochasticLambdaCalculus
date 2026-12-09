# LocallyNameless reading order

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Four reading lists and a table of results:

1. the paper, section by section, with the Lean file that formalizes each section;
2. the Lean files of `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/`, each after every file it imports;
3. TLC's locally nameless library, for comparison with the Rocq side;
4. the Mathlib file the model uses;
5. a table of the main results with their line numbers.

Each list entry is a numbered title line, then the absolute path alone on its own line, then a summary.

## 1. Paper

Charguéraud, "The Locally Nameless Representation", Journal of Automated Reasoning 49(3), 2012, 45 pages.

/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| # | Section | Page | Read | Lean file |
| - | ------- | ---- | ---- | --------- |
| 1 | §1 Introduction | 1 | yes | none |
| 2 | §2.1–2.3 Named, locally named, de Bruijn representations | 2 | yes | none; motivation |
| 3 | §2.4 The locally nameless representation | 4 | yes | `LibVar.lean`: `Atom`, `fresh`; `Lambda_Definitions.lean`: `trm` |
| 4 | §3.1–3.2 Variable opening and closing | 5 | yes | `Lambda_Definitions.lean`: `open_rec`; `Lambda_Infrastructure.lean`: `close_rec`, `close_var` |
| 5 | §3.3–3.4 Locally closed terms, restriction to them | 7 | yes | `Lambda_Definitions.lean`: `lc`, `body`; `Lambda_Infrastructure.lean`: `lc_at`, `lc_iff_lc_at`, `lc_abs_iff_body` |
| 6 | §3.5 Free variables and substitution | 9 | yes | `Lambda_Infrastructure.lean`: `fv`, `subst`, and the §3.5 lemmas |
| 7 | §3.6 β-reduction and opening | 10 | yes | `Lambda_Definitions.lean`: `t ^ u`; `Lambda_Infrastructure.lean`: `open_lc` |
| 8 | §3.7 Connections between substitution and opening | 11 | yes | `Lambda_Infrastructure.lean`: `subst_intro`, `subst_open`, `close_var_rename`, `subst_as_close_open` |
| 9 | §3.8 Proofs, §3.9 Summary | 12 | yes | `Lambda_Infrastructure.lean`; the proof route differs, see entry 4 of §2 below |
| 10 | §4.1–4.4 Opening in rules, cofinite quantification, introduction lemma, induction principle | 13 | yes | `Lambda_Definitions.lean`: rule `lc.abs`; the introduction lemma (§4.3) is not modeled |
| 11 | §4.5 Restriction to locally closed terms | 16 | yes | `Lambda_Definitions.lean`: `beta`; `Lambda_Infrastructure.lean`: `beta_regular` |
| 12 | §5.1–5.2 Small-step, multiple-step and big-step reductions | 17 | yes | `Lambda_Definitions.lean`: `value`, `cbv`, `beta_star`; `Lambda_Infrastructure.lean`: `para` and the regularity lemmas; `BigStep_Definitions.lean`: `bigstep` |
| 13 | §5.3 Simply-typed λ-calculus | 19 | yes | `LibEnv.lean`; `STLC_Core_Definitions.lean`: `typ`, `typing`; `STLC_Core_Infrastructure.lean`: `typing_regular` |
| 14 | §6.1–6.4 Weakening, substitution, preservation, progress | 24 | yes | `STLC_Core_Infrastructure.lean`: §6.1–6.2; `STLC_Core_Soundness.lean`: §6.3–6.4 |
| 15 | §5.4 System F<:, §6.5 transitivity of subtyping | 19, 27 | optional | not modeled |
| 16 | §5.5 CPS transformation, §6.9 its properties | 22 | optional | not modeled |
| 17 | §6.6–6.8 Introduction lemma proof, β∗ under binders, confluence | 28 | optional | §6.6 not modeled; `Lambda_ChurchRosser.lean`: `beta_star_abs` (§6.7), `beta_star_confluence`, `beta_church_rosser` (§6.8) |
| 18 | §7 Advanced binding structures | 32 | optional | not modeled |
| 19 | §8 Related work, §9 Conclusion | 40 | optional | none |

## 2. Lean files

Line numbers below were recomputed from the files on 2026-12-08, after the wave-1 merge.

1. `LibVar.lean`, 64 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibVar.lean
Atoms, TLC's `LibVar.v` counterpart: `Atom` (line 22), `fresh` (line 25), `fresh_not_mem` (line 27), `exists_fresh` (line 32). Then lists of fresh atoms (§7.1): `fresh_names` (line 40), `fresh_list` (line 44), `fresh_list_spec` (line 48), `exists_fresh_names` (line 61). 4 theorems.

2. `LibEnv.lean`, 330 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibEnv.lean
The language-independent part: environments as association lists, generic in the bound type `A` (`env` (line 37)), TLC's `LibEnv.v` counterpart. Read the TLC notation next: `x ~ v` is `single` (line 42) and `E & F` is `concat` (line 45), defined as `F ++ E`, so `E & F & G` reads in the paper's order while the list head stays the newest binding. Then `dom` (line 51), `get` (line 56), `ok`, the rewriting lemmas `concat_single` (line 65), `concat_assoc` (line 70), `dom_concat` (line 77), and the lemmas §6.1–§6.2 need: `get_weaken` (line 143), `ok_remove` (line 156), `get_mid` (line 169), `get_remove` (line 176). The second half is TLC's vocabulary, used by STLC_Exn and the later families: `binds` (line 192), `map` (line 195), `env_ind` (line 198), the inversions `binds_push_inv` (line 218), `binds_concat_inv` (line 247), `binds_functional` (line 232), and `binds_weaken` (line 266), `binds_mid` (line 271), `ok_push_inv` (line 279), `ok_concat_inv` (line 283), `binds_map` (line 306), `ok_map` (line 322). 45 theorems.

3. `LibRelation.lean`, 63 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibRelation.lean
Relation combinators generic in the term type, from Arthur's `Lambda_Definitions.v`: `Relation` (line 30), `star_` (line 35), `equiv_` (line 41), `iter_` (line 48), `simulated` (line 53), `confluence` (line 56), `church_rosser` (line 60). The reflexive rules of `star_` and `equiv_` take a well-formedness predicate (each family passes its `lc`). 0 theorems.

4. `Models/Lambda/Lambda_Definitions.lean`, 102 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Definitions.lean
The trusted part, as in Arthur's `Lambda_Definitions.v`: only what the main results' statements mention. Read the header table first. Then the term type `trm` (line 40), `open_rec` (line 52) (tagged `@[simp]`) and opening `t ^ u` (`open_trm` (line 59)), the cofinite `lc` (line 69), `body` (line 75). Then the relations with cofinite rules and local-closure premises: full β `beta` (line 79), `value` (line 88), call-by-value `cbv` (line 91), `beta_star` (line 98). Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. 1 theorem.

5. `Models/Lambda/Lambda_Infrastructure.lean`, 618 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean
The definitions used only in proofs: `close_rec` (line 114) and `close_var` (line 121), `lc_at` (line 127), `size` (line 134), `fv` (line 143), `closed` (line 150), `subst` (line 153); `close_rec`, `lc_at`, `fv` and `subst` are tagged `@[simp]`. Then the 19 lemmas of §3. Read the header tables, then:
   - the structural lemmas (§3.8, first category): `close_open_var` (line 175), `open_var_fv` (line 191), `close_var_fv` (line 210), `subst_fresh` (line 214), `subst_intro` (line 239), `subst_close_var` (line 269), `close_var_rename` (line 289);
   - local closure through `lc_at`: `lc_iff_lc_at` (line 347), `lc_abs_iff_body` (line 360), `open_rec_lc` (line 383), `open_close_var` (line 398), `close_var_lc` (line 410). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: `subst_open` (line 429), `subst_open_var` (line 434), `subst_lc` (line 439), `open_lc` (line 455);
   - the paper error: `subst_as_close_open_false` (line 482) and the corrected `subst_as_close_open` (line 477);
   - regularity of the reductions: `beta_regular` (line 491), `value_regular` (line 500), `cbv_regular` (line 504), `value_of_lc_abs` (line 512), `value_no_cbv` (line 516), parallel reduction `para` (line 522) with `para_regular` (line 531), `beta_star_regular` (line 542);
   - Arthur's additions for Church–Rosser: `open_var_inj` (line 551), `close_var_fresh` (line 556), `close_var_spec` (line 560), `lc_abs_of_lc_open` (line 566), the `red_*` properties (`red_regular` (line 573) onward) and `red_regular_para_iter` (line 612).

   54 theorems.

6. `Models/Lambda/Lambda_ChurchRosser.lean`, 360 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_ChurchRosser.lean
Confluence of β (§6.7–§6.8) by Tait–Martin-Löf parallel reduction, after Arthur's `Lambda_ChurchRosser.v`. β∗ under binders: `beta_star_abs` (line 124) (via `beta_star_abs_core` (line 107)). The diamond of parallel reduction `para_confluence` (line 214), then `para_iter_confluence` (line 290), the two inclusions `beta_star_to_para_iter` (line 305) and `para_iter_to_beta_star` (line 320), and the results `beta_star_confluence` (line 340) and `beta_church_rosser` (line 346). Each `apply_fresh` of Arthur's is an explicit `exists_fresh` on a written-out finite set. 26 theorems.

7. `Models/BigStep/BigStep_Definitions.lean`, 62 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Definitions.lean
`cbv_star` (line 43) (Arthur's `beta_star` in this family: the closure of call-by-value reduction), big-step reduction `bigstep` (line 48), the statement `equivalence` (line 55), and `bigstep_regular` (line 57). 1 theorem.

8. `Models/BigStep/BigStep_Infrastructure.lean`, 51 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Infrastructure.lean
The header table maps 12 of Arthur's 15 lemmas to `Lambda_Infrastructure`. New here: `cbv_star_regular` (line 42), `bigstep_lc_regular` (line 48). 2 theorems.

9. `Models/BigStep/BigStep_Equivalence.lean`, 222 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Equivalence.lean
Big-step ⇒ small-step `bigstep_to_cbv_star` (line 79); small-step ⇒ big-step `cbv_star_to_bigstep` (line 107); together `equivalence_result` (line 115). Arthur's second proof, by strong induction on the step count: `cbv_starn` (line 122), `cbv_starn_inv_app` (line 163), `cbv_star_to_bigstep'` (line 218). 17 theorems.

10. `Models/STLC_Core/STLC_Core_Definitions.lean`, 37 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean
λ→ (§5.3): `typ` (line 24), `typing` (line 30), over `Lambda`'s `trm` and `LibEnv`'s environments. 0 theorems.

11. `Models/STLC_Core/STLC_Core_Infrastructure.lean`, 87 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean
`typing_regular` (line 25) (§5.3); `typing_weaken_mid` (line 34) then `typing_weaken` (line 51) (§6.1); `typing_subst_mid` (line 56) then `typing_subst` (line 83) (§6.2). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. 5 theorems.

12. `Models/STLC_Core/STLC_Core_Soundness.lean`, 54 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean
`preservation` (line 19) (§6.3); `progress` (line 37) (§6.4). 2 theorems.

13. `Models/STLC_Core/STLC_Core_FullBeta.lean`, 46 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_FullBeta.lean
`preservation_for_full_reduction` (line 24): typing is preserved by full β, including under binders. 1 theorem.

14. `Models/STLC_Core/STLC_Core_Adequacy.lean`, 165 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Adequacy.lean
The existential-quantification versions `eterm` (line 40), `etyping` (line 46), `evalue` (line 54), `ered` (line 58); the renaming lemmas `term_rename` (line 74), `typing_rename` (line 80); the adequacy results `typing_to_etyping` (line 138) and `etyping_to_typing` (line 148). 12 theorems.

15. `Models/STLC_Core/STLC_Core_Safety.lean`, 232 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Safety.lean
Safety statements: `safe` (line 62), `soundness` (line 80), `soundness_result` (line 105); for deterministic semantics `combined_deterministic_soundness_result` (line 136). Then `cpssmall` (line 166), defined here where Arthur has a `Parameter`, its `cpssmall_characterization` (line 175), and `soundness_of_cpssmall_soundness` (line 210). 10 theorems.

16. `Models/STLC_Exn/STLC_Exn_Definitions.lean`, 143 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Definitions.lean
The first family with its own syntax, in namespace `LN.STLC_Exn`. `typ` (line 43) takes the exception atoms `atm` as a type parameter (Arthur's `Parameter atm`); `trm` (line 51) adds `raise` and `catch`; then `open_rec` (line 65), `lc` (line 84), `typing` (line 96), `value` (line 110), `fails` (line 114), `red` (line 121), and the statements `preservation` (line 134), `progress` (line 139). Compare it with entries 4 and 10: the same definitions with two more constructors. 1 theorem.

17. `Models/STLC_Exn/STLC_Exn_Infrastructure.lean`, 235 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Infrastructure.lean
`fv` (line 47), `subst` (line 56), `body` (line 65); Arthur's `open_rec_term_core` route `open_rec_term_core` (line 70); the `subst_*` lemmas `subst_fresh` (line 105) to `subst_term` (line 165); regularity `typing_regular` (line 201) to `red_regular` (line 223). The family README measures that 13 of these 19 declarations (68%) copy Lambda's and STLC_Core's modulo names. 16 theorems.

18. `Models/STLC_Exn/STLC_Exn_Soundness.lean`, 155 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Soundness.lean
`typing_weaken` (line 25), `typing_subst` (line 48), `fails_to_exception` (line 80), `preservation_result` (line 96), `progress_result` (line 122). 5 theorems.

19. `Models/ISK/ISK_Confluence.lean`, 161 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ISK/ISK_Confluence.lean
Combinators I, S, K with no binders, in namespace `LN.ISK`: `term` (line 46), `base` (line 54), parallel reduction `para` (line 60), the diamond `para_diamond` (line 134) and `para_confluence` (line 151). Arthur's file is marked "NOT COMPLETE" and stops at the diamond. 12 theorems.

20. `README.md`
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/README.md
Build status, the file and `Models/` tables, the findings, the differences from the paper, and the sections not yet modeled. Each `Models/<Family>/README.md` has the family's own table.

## 3. TLC's locally nameless library (Rocq)

Read in import order; each file uses only the ones before it. The directory is `~/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/`.

1. `LibFset.v`
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibFset.v
Finite sets, the type of `vars` and `dom`. The Lean counterpart is Mathlib's `Finset`.

2. `LibVar.v`, 504 lines, 23 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibVar.v
Variables, `var_fresh`, and the freshness tactics. The Lean counterpart is `Atom`, `fresh` and `exists_fresh` in `LibVar.lean`.

3. `LibEnv.v`, 1,277 lines, 108 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibEnv.v
Environments: `concat` (`E & F := F ++ E`, line 105), `single` (`x ~ a`), `binds`, `dom`, `ok`, `map`. The Lean counterpart is `LibEnv.lean`, with 16 lemmas.

4. `LibLN.v`, 252 lines, 2 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibLN.v
Re-exports the two files above and adds the cofinite tactics `apply_fresh` and `pick_fresh`. The Lean model has no tactics; it picks fresh names with `exists_fresh` explicitly.

## 4. Mathlib

1. Mathlib `Finset` and `Finset.sup`
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Finset/Lattice/Fold.lean
`Finset.sup` and `Finset.le_sup`, which `fresh` and `fresh_not_mem` in `LibVar.lean` use.

## 5. Main results

| # | Theorem | File | Line | Paper |
| - | ------- | ---- | ---- | ----- |
| 1 | `close_open_var` | `Lambda_Infrastructure.lean` | 175 | §3.2 |
| 2 | `open_close_var` | `Lambda_Infrastructure.lean` | 398 | §3.2 |
| 3 | `lc_iff_lc_at` | `Lambda_Infrastructure.lean` | 347 | §3.3 |
| 4 | `lc_abs_iff_body` | `Lambda_Infrastructure.lean` | 360 | §3.4 |
| 5 | `subst_open_var` | `Lambda_Infrastructure.lean` | 434 | §3.5 |
| 6 | `subst_lc` | `Lambda_Infrastructure.lean` | 439 | §3.5 |
| 7 | `open_lc` | `Lambda_Infrastructure.lean` | 455 | §3.6 |
| 8 | `subst_intro` | `Lambda_Infrastructure.lean` | 239 | §3.7 |
| 9 | `subst_open` | `Lambda_Infrastructure.lean` | 429 | §3.7 |
| 10 | `close_var_rename` | `Lambda_Infrastructure.lean` | 289 | §3.7 |
| 11 | `subst_as_close_open_false` | `Lambda_Infrastructure.lean` | 482 | §3.7, paper error |
| 12 | `beta_regular` | `Lambda_Infrastructure.lean` | 491 | §4.5 |
| 13 | `typing_regular` | `STLC_Core_Infrastructure.lean` | 25 | §5.3 |
| 14 | `typing_weaken` | `STLC_Core_Infrastructure.lean` | 51 | §6.1 |
| 15 | `typing_subst` | `STLC_Core_Infrastructure.lean` | 83 | §6.2 |
| 16 | `preservation` | `STLC_Core_Soundness.lean` | 19 | §6.3 |
| 17 | `progress` | `STLC_Core_Soundness.lean` | 37 | §6.4 |
| 18 | `beta_star_abs` | `Lambda_ChurchRosser.lean` | 124 | §6.7 |
| 19 | `beta_star_confluence` | `Lambda_ChurchRosser.lean` | 340 | §6.8 |
| 20 | `beta_church_rosser` | `Lambda_ChurchRosser.lean` | 346 | §6.8 |
| 21 | `equivalence_result` | `BigStep_Equivalence.lean` | 115 | Arthur `BigStep_Equivalence.v` |
| 22 | `preservation_for_full_reduction` | `STLC_Core_FullBeta.lean` | 24 | Arthur `STLC_Core_FullBeta.v` |
| 23 | `typing_to_etyping`, `etyping_to_typing` | `STLC_Core_Adequacy.lean` | 138, 148 | Arthur `STLC_Core_Adequacy.v` |
| 24 | `cpssmall_characterization` | `STLC_Core_Safety.lean` | 175 | Arthur `STLC_Core_Safety.v` (a `Parameter` there) |
| 25 | `STLC_Exn.preservation_result` | `STLC_Exn_Soundness.lean` | 96 | Arthur `STLC_Exn_Soundness.v` |
| 26 | `STLC_Exn.progress_result` | `STLC_Exn_Soundness.lean` | 122 | Arthur `STLC_Exn_Soundness.v` |
| 27 | `ISK.para_diamond` | `ISK_Confluence.lean` | 134 | Arthur `ISK_Confluence.v` |
