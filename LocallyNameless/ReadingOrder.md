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
| 9 | §3.8 Proofs, §3.9 Summary | 12 | yes | `Lambda_Infrastructure.lean`; the proof route differs, see `Lambda_Infrastructure.lean` (entry 6) in §2 below |
| 10 | §4.1–4.4 Opening in rules, cofinite quantification, introduction lemma, induction principle | 13 | yes | `Lambda_Definitions.lean`: rule `lc.abs`; the introduction lemma (§4.3) is not modeled |
| 11 | §4.5 Restriction to locally closed terms | 16 | yes | `Lambda_Definitions.lean`: `beta`; `Lambda_Infrastructure.lean`: `beta_regular` |
| 12 | §5.1–5.2 Small-step, multiple-step and big-step reductions | 17 | yes | `Lambda_Definitions.lean`: `value`, `cbv`, `beta_star`; `Lambda_Infrastructure.lean`: `para` and the regularity lemmas; `BigStep_Definitions.lean`: `bigstep` |
| 13 | §5.3 Simply-typed λ-calculus | 19 | yes | `LibEnv.lean`; `STLC_Core_Definitions.lean`: `typ`, `typing`; `STLC_Core_Infrastructure.lean`: `typing_regular` |
| 14 | §6.1–6.4 Weakening, substitution, preservation, progress | 24 | yes | `STLC_Core_Infrastructure.lean`: §6.1–6.2; `STLC_Core_Soundness.lean`: §6.3–6.4 |
| 15 | §5.4 System F<:, §6.5 transitivity of subtyping | 19, 27 | optional | `Models/Fsub/`: `Fsub_Definitions.lean`; `Fsub_Soundness.lean`: `sub_transitivity`, `sub_narrowing` |
| 16 | §5.5 CPS transformation, §6.9 its properties | 22 | optional | `Models/CPS/`: `cps`, `cps_correctness` |
| 17 | §6.6–6.8 Introduction lemma proof, β∗ under binders, confluence | 28 | optional | §6.6 not modeled; `Lambda_ChurchRosser.lean`: `beta_star_abs` (§6.7), `beta_star_confluence`, `beta_church_rosser` (§6.8) |
| 18 | §7 Advanced binding structures | 32 | optional | `LibVar.lean`: `fresh_names`; `Models/STLC_Data/` (patterns, multiple binders); `Models/ML/` (patterns, `let`, recursive bindings) |
| 19 | §8 Related work, §9 Conclusion | 40 | optional | none |

## 2. Lean files

Line numbers below were recomputed from the files on 2026-12-09, after all 11 families were merged.

The order is a learning path. Entries 1–4 are the language-independent libraries. Entries 5–11
are the untyped λ-calculus: definitions, the §3 infrastructure, Church–Rosser, the same diamond
proof for combinators (ISK), and big-step evaluation. Entries 12–17 are λ→ (STLC_Core), the
paper's running example. Entries 18–27 add one feature at a time to λ→: exceptions (STLC_Exn),
references (STLC_Ref), datatypes and patterns with multiple binders (STLC_Data). Entries 28–30
are the CPS transformation, the first function on terms that chooses fresh names. Entries 31–34
are System F<: with two syntactic sorts; 35–37 are mini-ML, which combines patterns, let,
references and exceptions; 38–43 are the Calculus of Constructions, where terms and types share
one syntax and Church–Rosser is reused for conversion. Each family's `_Definitions` file is the
trusted part: read it before its `_Infrastructure`, and read each `_Infrastructure` by its header
table, since most of it repeats the Lambda lemmas with more constructor cases (measured in the
STLC_Exn, STLC_Ref and STLC_Data READMEs: 68%, 89%, 43% of declarations).


1. `LibVar.lean`, 137 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibVar.lean
Atoms, TLC's `LibVar.v` counterpart: `Atom` (line 23), `fresh` (line 26), `fresh_not_mem` (line 28), `exists_fresh` (line 33). Then lists of fresh atoms (§7.1): `fresh_names` (line 41), `fresh_list` (line 45), `fresh_list_spec` (line 49), `exists_fresh_names` (line 62), and the TLC lemmas moved from STLC_Data and ML: `fresh_names_one` (line 111), `fresh_names_two` (line 120), `exists_fresh_names_two` (line 132), `fresh_union_r1` (line 80), `fresh_cons_inv` (line 96). 16 theorems.

2. `LibEnv.lean`, 451 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibEnv.lean
The language-independent part: environments as association lists, generic in the bound type `A` (`env` (line 40)), TLC's `LibEnv.v` counterpart. Read the TLC notation next: `x ~ v` is `single` (line 45) and `E & F` is `concat` (line 48), defined as `F ++ E`, so `E & F & G` reads in the paper's order while the list head stays the newest binding. Then `dom` (line 54), `get` (line 59), `ok`, the rewriting lemmas `concat_single` (line 68), `concat_assoc` (line 73), `dom_concat` (line 80), and the lemmas §6.1–§6.2 need: `get_weaken` (line 146), `ok_remove` (line 159), `get_mid` (line 172), `get_remove` (line 179). The second half is TLC's vocabulary, used by STLC_Exn and the later families: `binds` (line 195), `map` (line 198), `env_ind` (line 201), the inversions `binds_push_inv` (line 221), `binds_concat_inv` (line 250), `binds_functional` (line 235), and `binds_weaken` (line 269), `binds_mid` (line 274), `ok_push_inv` (line 282), `ok_concat_inv` (line 286), `binds_map` (line 309), `ok_map` (line 325). Last, the groups moved from the families at the merges: TLC's `«extends»` (line 336), `binds_not_middle_inv` (line 349), `singles` (line 398) (ML) and `iter_push` (line 432) (STLC_Data; the same bindings in the reverse order), `fv_in_values` (line 371). 56 theorems.

3. `LibList.lean`, 33 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibList.lean
TLC's `list_for_n` (line 19) (a predicate on every element and a fixed length) and `list_for_n_concat` (line 23), used by ML. Mathlib has no counterpart that carries the length. 1 theorem.

4. `LibRelation.lean`, 63 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibRelation.lean
Relation combinators generic in the term type, from Arthur's `Lambda_Definitions.v`: `Relation` (line 30), `star_` (line 35), `equiv_` (line 41), `iter_` (line 48), `simulated` (line 53), `confluence` (line 56), `church_rosser` (line 60). The reflexive rules of `star_` and `equiv_` take a well-formedness predicate (each family passes its `lc`). 0 theorems.

5. `Models/Lambda/Lambda_Definitions.lean`, 102 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Definitions.lean
The trusted part, as in Arthur's `Lambda_Definitions.v`: only what the main results' statements mention. Read the header table first. Then the term type `trm` (line 40), `open_rec` (line 52) (tagged `@[simp]`) and opening `t ^ u` (`open_trm` (line 59)), the cofinite `lc` (line 69), `body` (line 75). Then the relations with cofinite rules and local-closure premises: full β `beta` (line 79), `value` (line 88), call-by-value `cbv` (line 91), `beta_star` (line 98). Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. 1 theorem.

6. `Models/Lambda/Lambda_Infrastructure.lean`, 618 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean
The definitions used only in proofs: `close_rec` (line 114) and `close_var` (line 121), `lc_at` (line 127), `size` (line 134), `fv` (line 143), `closed` (line 150), `subst` (line 153); `close_rec`, `lc_at`, `fv` and `subst` are tagged `@[simp]`. Then the 19 lemmas of §3. Read the header tables, then:
   - the structural lemmas (§3.8, first category): `close_open_var` (line 175), `open_var_fv` (line 191), `close_var_fv` (line 210), `subst_fresh` (line 214), `subst_intro` (line 239), `subst_close_var` (line 269), `close_var_rename` (line 289);
   - local closure through `lc_at`: `lc_iff_lc_at` (line 347), `lc_abs_iff_body` (line 360), `open_rec_lc` (line 383), `open_close_var` (line 398), `close_var_lc` (line 410). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: `subst_open` (line 429), `subst_open_var` (line 434), `subst_lc` (line 439), `open_lc` (line 455);
   - the paper error: `subst_as_close_open_false` (line 482) and the corrected `subst_as_close_open` (line 477);
   - regularity of the reductions: `beta_regular` (line 491), `value_regular` (line 500), `cbv_regular` (line 504), `value_of_lc_abs` (line 512), `value_no_cbv` (line 516), parallel reduction `para` (line 522) with `para_regular` (line 531), `beta_star_regular` (line 542);
   - Arthur's additions for Church–Rosser: `open_var_inj` (line 551), `close_var_fresh` (line 556), `close_var_spec` (line 560), `lc_abs_of_lc_open` (line 566), the `red_*` properties (`red_regular` (line 573) onward) and `red_regular_para_iter` (line 612).

   54 theorems.

7. `Models/Lambda/Lambda_ChurchRosser.lean`, 360 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_ChurchRosser.lean
Confluence of β (§6.7–§6.8) by Tait–Martin-Löf parallel reduction, after Arthur's `Lambda_ChurchRosser.v`. β∗ under binders: `beta_star_abs` (line 124) (via `beta_star_abs_core` (line 107)). The diamond of parallel reduction `para_confluence` (line 214), then `para_iter_confluence` (line 290), the two inclusions `beta_star_to_para_iter` (line 305) and `para_iter_to_beta_star` (line 320), and the results `beta_star_confluence` (line 340) and `beta_church_rosser` (line 346). Each `apply_fresh` of Arthur's is an explicit `exists_fresh` on a written-out finite set. 26 theorems.

8. `Models/ISK/ISK_Confluence.lean`, 161 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ISK/ISK_Confluence.lean
Combinators I, S, K with no binders, in namespace `LN.ISK`: `term` (line 46), `base` (line 54), parallel reduction `para` (line 60), the diamond `para_diamond` (line 134) and `para_confluence` (line 151). Arthur's file is marked "NOT COMPLETE" and stops at the diamond. 12 theorems.

9. `Models/BigStep/BigStep_Definitions.lean`, 62 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Definitions.lean
`cbv_star` (line 43) (Arthur's `beta_star` in this family: the closure of call-by-value reduction), big-step reduction `bigstep` (line 48), the statement `equivalence` (line 55), and `bigstep_regular` (line 57). 1 theorem.

10. `Models/BigStep/BigStep_Infrastructure.lean`, 51 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Infrastructure.lean
The header table maps 12 of Arthur's 15 lemmas to `Lambda_Infrastructure`. New here: `cbv_star_regular` (line 42), `bigstep_lc_regular` (line 48). 2 theorems.

11. `Models/BigStep/BigStep_Equivalence.lean`, 222 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Equivalence.lean
Big-step ⇒ small-step `bigstep_to_cbv_star` (line 79); small-step ⇒ big-step `cbv_star_to_bigstep` (line 107); together `equivalence_result` (line 115). Arthur's second proof, by strong induction on the step count: `cbv_starn` (line 122), `cbv_starn_inv_app` (line 163), `cbv_star_to_bigstep'` (line 218). 17 theorems.

12. `Models/STLC_Core/STLC_Core_Definitions.lean`, 37 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean
λ→ (§5.3): `typ` (line 24), `typing` (line 30), over `Lambda`'s `trm` and `LibEnv`'s environments. 0 theorems.

13. `Models/STLC_Core/STLC_Core_Infrastructure.lean`, 87 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean
`typing_regular` (line 25) (§5.3); `typing_weaken_mid` (line 34) then `typing_weaken` (line 51) (§6.1); `typing_subst_mid` (line 56) then `typing_subst` (line 83) (§6.2). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. 5 theorems.

14. `Models/STLC_Core/STLC_Core_Soundness.lean`, 54 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean
`preservation` (line 19) (§6.3); `progress` (line 37) (§6.4). 2 theorems.

15. `Models/STLC_Core/STLC_Core_FullBeta.lean`, 46 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_FullBeta.lean
`preservation_for_full_reduction` (line 24): typing is preserved by full β, including under binders. 1 theorem.

16. `Models/STLC_Core/STLC_Core_Adequacy.lean`, 165 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Adequacy.lean
The existential-quantification versions `eterm` (line 40), `etyping` (line 46), `evalue` (line 54), `ered` (line 58); the renaming lemmas `term_rename` (line 74), `typing_rename` (line 80); the adequacy results `typing_to_etyping` (line 138) and `etyping_to_typing` (line 148). 12 theorems.

17. `Models/STLC_Core/STLC_Core_Safety.lean`, 232 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Safety.lean
Safety statements: `safe` (line 62), `soundness` (line 80), `soundness_result` (line 105); for deterministic semantics `combined_deterministic_soundness_result` (line 136). Then `cpssmall` (line 166), defined here where Arthur has a `Parameter`, its `cpssmall_characterization` (line 175), and `soundness_of_cpssmall_soundness` (line 210). 10 theorems.

18. `Models/STLC_Exn/STLC_Exn_Definitions.lean`, 143 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Definitions.lean
The first family with its own syntax, in namespace `LN.STLC_Exn`. `typ` (line 43) takes the exception atoms `atm` as a type parameter (Arthur's `Parameter atm`); `trm` (line 51) adds `raise` and `catch`; then `open_rec` (line 65), `lc` (line 84), `typing` (line 96), `value` (line 110), `fails` (line 114), `red` (line 121), and the statements `preservation` (line 134), `progress` (line 139). Compare it with `Lambda_Definitions.lean` and `STLC_Core_Definitions.lean`: the same definitions with two more constructors. 1 theorem.

19. `Models/STLC_Exn/STLC_Exn_Infrastructure.lean`, 235 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Infrastructure.lean
`fv` (line 47), `subst` (line 56), `body` (line 65); Arthur's `open_rec_term_core` route `open_rec_term_core` (line 70); the `subst_*` lemmas `subst_fresh` (line 105) to `subst_term` (line 165); regularity `typing_regular` (line 201) to `red_regular` (line 223). The family README measures that 13 of these 19 declarations (68%) copy Lambda's and STLC_Core's modulo names. 16 theorems.

20. `Models/STLC_Exn/STLC_Exn_Soundness.lean`, 155 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Soundness.lean
`typing_weaken` (line 25), `typing_subst` (line 48), `fails_to_exception` (line 80), `preservation_result` (line 96), `progress_result` (line 122). 5 theorems.

21. `Models/STLC_Ref/STLC_Ref_Definitions.lean`, 230 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Definitions.lean
References, in `LN.STLC_Ref`: `trm` (line 64) with locations, stores `sto` (line 122) and store typings `phi` (line 125) as `env`, `typing` (line 135), `sto_typing` (line 168), configurations `conf` (line 176) and `red` (line 179) (nondeterministic through `rand`), `soundness` (line 228). 1 theorem.

22. `Models/STLC_Ref/STLC_Ref_Infrastructure.lean`, 302 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Infrastructure.lean
The STLC_Exn infrastructure with 7 more constructors, and `sto_ok_binds` (line 242). 16 theorems.

23. `Models/STLC_Ref/STLC_Ref_Soundness_Common.lean`, 136 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Common.lean
`typing_weaken` (line 23), `typing_subst` (line 61), `typing_stability` (line 108), `sto_typing_push` (line 123). 4 theorems.

24. `Models/STLC_Ref/STLC_Ref_Soundness_Small.lean`, 200 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Small.lean
`preservation_result` (line 37), `progress_result` (line 117), `soundness_result` (line 189). 3 theorems.

25. `Models/STLC_Data/STLC_Data_Definitions.lean`, 245 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Definitions.lean
Multiple binders (paper §7.1), in `LN.STLC_Data`: patterns `pat` (line 57), terms `trm` (line 67) with two-index bound variables, `pat_match` (line 92), opening by a list `opens_rec` (line 118)/`opens` (line 132) (`t ^ us`), `lc` (line 145), `typing` (line 180), `red` (line 216). 1 theorem.

26. `Models/STLC_Data/STLC_Data_Infrastructure.lean`, 528 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Infrastructure.lean
`fv` (line 65), `subst` (line 85), `substs` (line 98); `subst_opens_rec_mid` (line 281) and `substs_intro` (line 342); the body lemmas for `fix` and `match` (`term_fix_to_body` (line 402), `term_match_to_body` (line 417)); `pat_match_terms` (line 438); regularity `typing_regular` (line 479), `red_regular` (line 505). 30 theorems.

27. `Models/STLC_Data/STLC_Data_Soundness.lean`, 283 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Soundness.lean
`typing_weaken` (line 26), `typing_subst` (line 74), `typing_substs` (line 124), `typing_pattern_match` (line 138), `preservation_result` (line 173), `progress_result` (line 230). 6 theorems.

28. `Models/CPS/CPS_Definitions.lean`, 218 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Definitions.lean
In `LN.CPS`, terms with constants `trm` (line 60), `eval` (line 140), the size measure `trm_size` (line 147), Arthur's functional `Cps` (line 167) and the transformation `cps` (line 182) by well-founded recursion on size, choosing fresh names with `fresh`; `cpsval` (line 205), `cps_correctness_statement` (line 215) (paper §5.5). 2 theorems.

29. `Models/CPS/CPS_Infrastructure.lean`, 460 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Infrastructure.lean
Opening, closing and substitution lemmas for CPS terms, including `close_var_fresh_ind` (line 243), which Arthur left as a "todo", and `cps_fix` (line 408). 38 theorems.

30. `Models/CPS/CPS_Correctness.lean`, 253 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Correctness.lean
`cps_rename_body` (line 162) (the chosen fresh name does not matter), `cps_subst` (line 171), `cps_open` (line 196), `cps_correct_ind` (line 207), `cps_correctness` (line 242) (paper §6.9). 19 theorems.

31. `Models/Fsub/Fsub_Definitions.lean`, 218 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Definitions.lean
System F<: (paper §5.4), in `LN.Fsub`: two sorts `typ` (line 50), `trm` (line 59); three openings `open_tt` (line 79), `open_te` (line 91), `open_ee` (line 103); `bind` (line 129), `wft` (line 141), `okt` (line 151), `sub` (line 161), `typing` (line 175), `red` (line 199). 0 theorems.

32. `Models/Fsub/Fsub_Infrastructure.lean`, 859 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Infrastructure.lean
The largest infrastructure: substitution lemmas for the three openings, well-formedness and environment lemmas. Read its header table. 57 theorems.

33. `Models/Fsub/Fsub_Soundness.lean`, 498 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Soundness.lean
`sub_reflexivity` (line 45), `transitivity_on` (line 75), `sub_narrowing_aux` (line 79), `sub_transitivity` (line 115), `sub_narrowing` (line 160) (paper §6.5), `typing_through_subst_te` (line 314), `preservation_result` (line 402), `progress_result` (line 472). 17 theorems.

34. `Models/Fsub/Fsub_Part1A.lean`, 377 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Part1A.lean
POPLmark 1A standalone, in `LN.Fsub.Part1A`, with its own types and subtyping: `sub_transitivity` (line 328), `sub_narrowing` (line 373). 14 theorems.

35. `Models/ML/ML_Definitions.lean`, 486 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Definitions.lean
mini-ML (paper §7), in `LN.ML`: type schemes `scheme` (line 158), patterns `pat` (line 166), `trm` (line 176), `opens` (line 252), `lc` (line 263), stores `sto` (line 294), `red` (line 333), `typing` (line 414) parameterised by the exception type, `preservation` (line 472), `progress` (line 479). 2 theorems.

36. `Models/ML/ML_Infrastructure.lean`, 958 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Infrastructure.lean
Term and type substitution, multiple opening, regularity. Read its header table. 66 theorems.

37. `Models/ML/ML_Soundness.lean`, 816 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Soundness.lean
`typing_typ_subst` (line 79), `typing_weaken` (line 181), `typing_stability` (line 250) (`Admitted` in Arthur's file), `typing_trm_substs` (line 331), `typing_pattern_match` (line 356), `sto_typing_push` (line 435), `preservation_result` (line 528), `progress_result` (line 706). 19 theorems.

38. `Models/CoC/CoC_Definitions.lean`, 151 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Definitions.lean
In `LN.CoC`, one syntax for terms and types `trm` (line 42), `beta` (line 90), conversion `conv` (line 104) (`equiv_ lc beta` from LibRelation), `less` (line 107), the mutual `typing` (line 120)/`wf` (line 138), `subject_reduction` (line 148). 1 theorem.

39. `Models/CoC/CoC_Infrastructure.lean`, 605 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Infrastructure.lean
Opening and substitution lemmas, Arthur's `red_*` properties restated for CoC. 41 theorems.

40. `Models/CoC/CoC_BetaStar.lean`, 202 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_BetaStar.lean
β∗ under binders, as in `Lambda_ChurchRosser.lean`. 16 theorems.

41. `Models/CoC/CoC_ChurchRosser.lean`, 321 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_ChurchRosser.lean
The proof of `Lambda_ChurchRosser.lean` for CoC: `para` (line 42), `para_confluence` (line 195), `confluence_beta_star` (line 301), `church_rosser_beta` (line 307). 17 theorems.

42. `Models/CoC/CoC_Conversion.lean`, 128 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Conversion.lean
`conv_prod_prod_inv` (line 103), `conv_type_type_inv` (line 114), `conv_type_prod_inv` (line 121). 10 theorems.

43. `Models/CoC/CoC_Preservation.lean`, 468 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Preservation.lean
Inversions (`typing_prod_inv` (line 123), `typing_abs_inv` (line 149)), `typing_weaken` (line 192), `typing_substitution` (line 286), `subject_reduction_result` (line 458), `subject_reduction_star_result` (line 461). 21 theorems.

44. `README.md`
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
| 28 | `STLC_Data.typing_pattern_match` | `STLC_Data_Soundness.lean` | 138 | §7; Arthur `STLC_Data_Soundness.v` |
| 29 | `STLC_Data.preservation_result`, `progress_result` | `STLC_Data_Soundness.lean` | 173, 230 | Arthur `STLC_Data_Soundness.v` |
| 30 | `STLC_Ref.soundness_result` | `STLC_Ref_Soundness_Small.lean` | 189 | Arthur `STLC_Ref_Soundness_Small.v` |
| 31 | `CPS.cps_correctness` | `CPS_Correctness.lean` | 242 | §6.9; Arthur `CPS_Correctness.v` |
| 32 | `Fsub.sub_transitivity`, `sub_narrowing` | `Fsub_Soundness.lean` | 115, 160 | §6.5; POPLmark 1A |
| 33 | `Fsub.preservation_result`, `progress_result` | `Fsub_Soundness.lean` | 402, 472 | Arthur `Fsub_Soundness.v` |
| 34 | `CoC.church_rosser_beta` | `CoC_ChurchRosser.lean` | 307 | Arthur `CoC_ChurchRosser.v` |
| 35 | `CoC.subject_reduction_result`, `subject_reduction_star_result` | `CoC_Preservation.lean` | 458, 461 | Arthur `CoC_Preservation.v` |
| 36 | `ML.typing_stability` | `ML_Soundness.lean` | 250 | `Admitted` in Arthur's `ML_Soundness.v` |
| 37 | `ML.preservation_result`, `progress_result` | `ML_Soundness.lean` | 528, 706 | §7; Arthur `ML_Soundness.v` |
