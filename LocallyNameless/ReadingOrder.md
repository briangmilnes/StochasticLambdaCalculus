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
| 4 | §3.1–3.2 Variable opening and closing | 5 | yes | `Lambda_Definitions.lean`: `open_rec`; `Lambda_Infrastructure.lean`: `close_var_rec`, `close_var` |
| 5 | §3.3–3.4 Locally closed terms, restriction to them | 7 | yes | `Lambda_Definitions.lean`: `lc`, `body`; `Lambda_Infrastructure.lean`: `lc_at`, `lc_iff_lc_at`, `lc_abs_iff_body` |
| 6 | §3.5 Free variables and substitution | 9 | yes | `Lambda_Infrastructure.lean`: `fv`, `subst`, and the §3.5 lemmas |
| 7 | §3.6 β-reduction and opening | 10 | yes | `Lambda_Definitions.lean`: `t ^ u`; `Lambda_Infrastructure.lean`: `open_lc` |
| 8 | §3.7 Connections between substitution and opening | 11 | yes | `Lambda_Infrastructure.lean`: `subst_intro`, `subst_open`, `close_var_rename`, `subst_as_close_open` |
| 9 | §3.8 Proofs, §3.9 Summary | 12 | yes | `Lambda_Infrastructure.lean`; the proof route differs, see `Lambda_Infrastructure.lean` (entry 7) in §2 below |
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

Line numbers below were recomputed from the files on 2026-12-10, after the LibLN tactics were used in every family.

The order is a learning path. Entries 1–5 are the language-independent libraries and the cofinite tactics. Entries 6–12
are the untyped λ-calculus: definitions, the §3 infrastructure, Church–Rosser, the same diamond
proof for combinators (ISK), and big-step evaluation. Entries 13–18 are λ→ (STLC_Core), the
paper's running example. Entries 19–28 add one feature at a time to λ→: exceptions (STLC_Exn),
references (STLC_Ref), datatypes and patterns with multiple binders (STLC_Data). Entries 29–31
are the CPS transformation, the first function on terms that chooses fresh names. Entries 32–35
are System F<: with two syntactic sorts; 36–38 are mini-ML, which combines patterns, let,
references and exceptions; 39–44 are the Calculus of Constructions, where terms and types share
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

4. `LibRelation.lean`, 64 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibRelation.lean
Relation combinators generic in the term type, from `Lambda_Definitions.v` in Charguéraud's Rocq development: `Relation` (line 31), `star_` (line 36), `equiv_` (line 42), `iter_` (line 49), `simulated` (line 54), `confluence` (line 57), `church_rosser` (line 61). The reflexive rules of `star_` and `equiv_` take a well-formedness predicate (each family passes its `lc`). 0 theorems.

5. `LibLN.lean`, 163 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibLN.lean
The tactics for cofinite quantification, Lean counterparts of TLC's `LibLN.v`: the class `HasFv` (each family declares how to read the free variables of its syntax), `gatherVars` (line 42), TLC's `gather_vars`, which collects every finite set, atom and `HasFv.fv` in the local context; and the tactics `pick_fresh x`, `pick_fresh x from e₁, …, eₙ`, `pick_freshes n xs`, `apply_fresh R as y`, `apply_fresh R as y f` (two names), `exists_fresh`, `notin_solve` and `fresh_solve`. Read its header table, then one converted proof, `para_red_all` (line 165) in `Lambda_ChurchRosser.lean`. Every family uses it except BigStep and ISK.

6. `Models/Lambda/Lambda_Definitions.lean`, 111 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Definitions.lean
The trusted part, as in the Rocq file `Lambda_Definitions.v`: only what the main results' statements mention. Read the header table first. Then the term type `trm` (line 40), `open_rec` (line 52) (tagged `@[simp]`) and opening `t ^ u` (`open_trm` (line 59)), the cofinite `term` (line 70) (the Rocq name; the paper's `lc` is an `abbrev`), `body` (line 82). Then the relations with cofinite rules and local-closure premises: full β `beta` (line 86), `value` (line 95), call-by-value `cbv` (line 98), `beta_star` (line 105). Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. 1 theorem.

7. `Models/Lambda/Lambda_Infrastructure.lean`, 656 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean
The definitions used only in proofs: the Rocq development's `close_var_rec` (line 119) and `close_var` (line 126), `lc_at` (line 132), `size` (line 139), `fv` (line 148), `closed` (line 158), `subst` (line 161); `close_var_rec`, `lc_at`, `fv` and `subst` are tagged `@[simp]`. Then the 19 lemmas of §3. Read the header tables, then:
   - the structural lemmas (§3.8, first category): `close_open_var` (line 183), `open_var_fv` (line 199), `close_var_fv` (line 218), `subst_fresh` (line 222), `subst_intro` (line 247), `subst_close_var` (line 277), `close_var_rename` (line 297);
   - local closure through `lc_at`: `lc_iff_lc_at` (line 355), `lc_abs_iff_body` (line 368), `open_rec_lc` (line 391), `open_close_var` (line 406), `close_var_body` (line 418) (alias `close_var_lc`). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: `subst_open` (line 439), `subst_open_var` (line 444), `subst_lc` (line 449), `open_term` (line 465) (alias `open_lc`); the Rocq restatements `open_rec_term` (line 506), `subst_term` (line 510), `term_abs_to_body` (line 515), `body_to_term_abs` (line 519), `close_var_open` (line 523);
   - the paper error: `subst_as_close_open_false` (line 494) and the corrected `subst_as_close_open` (line 489);
   - regularity of the reductions: `beta_regular` (line 529), `value_regular` (line 538), `cbv_regular` (line 542), `value_of_lc_abs` (line 550), `value_no_cbv` (line 554), parallel reduction `para` (line 560) with `para_regular` (line 569), `beta_star_regular` (line 580);
   - the Rocq development's additions for Church–Rosser: `open_var_inj` (line 589), `close_var_fresh` (line 594), `close_var_spec` (line 598), `lc_abs_of_lc_open` (line 604), the `red_*` properties (`red_regular` (line 611) onward) and `red_regular_para_iter` (line 650).

   59 theorems.

8. `Models/Lambda/Lambda_ChurchRosser.lean`, 356 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_ChurchRosser.lean
Confluence of β (§6.7–§6.8) by Tait–Martin-Löf parallel reduction, after the Rocq file `Lambda_ChurchRosser.v`. β∗ under binders: `beta_star_abs` (line 125) (via `beta_star_abs_core` (line 108)). The diamond of parallel reduction `para_confluence` (line 215), then `para_iter_confluence` (line 287), the two inclusions `beta_star_to_para_iter` (line 302) and `para_iter_to_beta_star` (line 317), and the results `beta_star_confluence` (line 336) and `beta_church_rosser` (line 342). Each `apply_fresh` of the Rocq file is an explicit `exists_fresh` on a written-out finite set. 26 theorems.

9. `Models/ISK/ISK_Confluence.lean`, 161 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ISK/ISK_Confluence.lean
Combinators I, S, K with no binders, in namespace `LN.ISK`: `term` (line 46), `base` (line 54), parallel reduction `para` (line 60), the diamond `para_diamond` (line 134) and `para_confluence` (line 151). The Rocq file `ISK_Confluence.v` is marked "NOT COMPLETE" and stops at the diamond. 12 theorems.

10. `Models/BigStep/BigStep_Definitions.lean`, 79 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Definitions.lean
In `namespace LN.BigStep`, with the Rocq names: `beta` (line 43) (call-by-value reduction, an `abbrev` of Lambda's `cbv`), its closure `beta_star` (line 50), big-step evaluation `reds` (line 60) (the paper's `bigstep` is an `abbrev`), the statement `equivalence` (line 72), and `bigstep_regular` (line 74). 1 theorem.

11. `Models/BigStep/BigStep_Infrastructure.lean`, 59 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Infrastructure.lean
11 of the 15 lemmas of the Rocq file `BigStep_Infrastructure.v` are `Lambda_Infrastructure` theorems under the Rocq names. Here: `subst_intro'` (line 41), `beta_regular` (line 46), `beta_star_regular` (line 50), `reds_regular` (line 56). 3 theorems.

12. `Models/BigStep/BigStep_Equivalence.lean`, 225 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Equivalence.lean
Big-step ⇒ small-step `reds_to_beta_star` (line 80); small-step ⇒ big-step `beta_star_to_reds` (line 108); together `equivalence_result` (line 116). The second proof of the Rocq file, by strong induction on the step count: `beta_starn` (line 123), `beta_starn_inv_app` (line 166), `beta_star_to_red` (line 221). 17 theorems.

13. `Models/STLC_Core/STLC_Core_Definitions.lean`, 61 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean
λ→ (§5.3), in `namespace LN.STLC_Core`: `typ` (line 42), `typing` (line 48), the Rocq development's `red` (line 36) (an `abbrev` of `cbv`) and the statements `preservation` (line 56), `progress` (line 59), over `Lambda`'s `trm` and `LibEnv`'s environments. 0 theorems.

14. `Models/STLC_Core/STLC_Core_Infrastructure.lean`, 94 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean
`typing_regular` (line 27) (§5.3); `typing_weaken_mid` (line 36) then `typing_weaken` (line 53) (§6.1); `typing_subst_mid` (line 58) then `typing_subst` (line 85) (§6.2). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. 6 theorems.

15. `Models/STLC_Core/STLC_Core_Soundness.lean`, 56 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean
`preservation_result` (line 20) (§6.3); `progress_result` (line 38) (§6.4), the Rocq names. 2 theorems.

16. `Models/STLC_Core/STLC_Core_FullBeta.lean`, 44 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_FullBeta.lean
`preservation_for_full_reduction` (line 24): typing is preserved by full β, including under binders. 1 theorem.

17. `Models/STLC_Core/STLC_Core_Adequacy.lean`, 163 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Adequacy.lean
The existential-quantification versions `eterm` (line 40), `etyping` (line 46), `evalue` (line 54), `ered` (line 58); the renaming lemmas `term_rename` (line 74), `typing_rename` (line 80); the adequacy results `typing_to_etyping` (line 137) and `etyping_to_typing` (line 146). 12 theorems.

18. `Models/STLC_Core/STLC_Core_Safety.lean`, 225 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Safety.lean
Safety statements: `safe` (line 62), `soundness` (line 80), `soundness_result` (line 100); for deterministic semantics `combined_deterministic_soundness_result` (line 130). Then `cpssmall` (line 159), defined here where the Rocq development has a `Parameter`, its `cpssmall_characterization` (line 168), and `soundness_of_cpssmall_soundness` (line 203). 10 theorems.

19. `Models/STLC_Exn/STLC_Exn_Definitions.lean`, 151 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Definitions.lean
The first family with its own syntax, in namespace `LN.STLC_Exn`. `typ` (line 43) takes the exception atoms `atm` as a type parameter (the Rocq `Parameter atm`); `trm` (line 51) adds `raise` and `catch`; then `open_rec` (line 65), `lc` (line 92), `typing` (line 104), `value` (line 118), `fails` (line 122), `red` (line 129), and the statements `preservation` (line 142), `progress` (line 147). Compare it with `Lambda_Definitions.lean` and `STLC_Core_Definitions.lean`: the same definitions with two more constructors. 1 theorem.

20. `Models/STLC_Exn/STLC_Exn_Infrastructure.lean`, 239 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Infrastructure.lean
`fv` (line 49), `subst` (line 61), `body` (line 70); the Rocq `open_rec_term_core` route `open_rec_term_core` (line 75); the `subst_*` lemmas `subst_fresh` (line 110) to `subst_term` (line 170); regularity `typing_regular` (line 205) to `red_regular` (line 227). The family README measures that 13 of these 19 declarations (68%) copy Lambda's and STLC_Core's modulo names. 16 theorems.

21. `Models/STLC_Exn/STLC_Exn_Soundness.lean`, 154 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Soundness.lean
`typing_weaken` (line 25), `typing_subst` (line 48), `fails_to_exception` (line 80), `preservation_result` (line 96), `progress_result` (line 121). 5 theorems.

22. `Models/STLC_Ref/STLC_Ref_Definitions.lean`, 243 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Definitions.lean
References, in `LN.STLC_Ref`: `trm` (line 64) with locations, stores `sto` (line 135) and store typings `phi` (line 138) as `env`, `typing` (line 148), `sto_typing` (line 181), configurations `conf` (line 189) and `red` (line 192) (nondeterministic through `rand`), `soundness` (line 241). 1 theorem.

23. `Models/STLC_Ref/STLC_Ref_Infrastructure.lean`, 306 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Infrastructure.lean
The STLC_Exn infrastructure with 7 more constructors, and `sto_ok_binds` (line 246). 16 theorems.

24. `Models/STLC_Ref/STLC_Ref_Soundness_Common.lean`, 136 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Common.lean
`typing_weaken` (line 23), `typing_subst` (line 61), `typing_stability` (line 108), `sto_typing_push` (line 123). 4 theorems.

25. `Models/STLC_Ref/STLC_Ref_Soundness_Small.lean`, 199 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Small.lean
`preservation_result` (line 37), `progress_result` (line 116), `soundness_result` (line 188). 3 theorems.

26. `Models/STLC_Data/STLC_Data_Definitions.lean`, 257 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Definitions.lean
Multiple binders (paper §7.1), in `LN.STLC_Data`: patterns `pat` (line 57), terms `trm` (line 67) with two-index bound variables, `pat_match` (line 92), opening by a list `opens_rec` (line 118)/`opens` (line 132) (`t ^ us`), `lc` (line 161), `typing` (line 192), `red` (line 228). 1 theorem.

27. `Models/STLC_Data/STLC_Data_Infrastructure.lean`, 531 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Infrastructure.lean
`fv` (line 67), `subst` (line 92), `substs` (line 105); `subst_opens_rec_mid` (line 288) and `substs_intro` (line 349); the body lemmas for `fix` and `match` (`term_fix_to_body` (line 406), `term_match_to_body` (line 421)); `pat_match_terms` (line 441); regularity `typing_regular` (line 482), `red_regular` (line 508). 30 theorems.

28. `Models/STLC_Data/STLC_Data_Soundness.lean`, 279 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Soundness.lean
`typing_weaken` (line 26), `typing_subst` (line 75), `typing_substs` (line 122), `typing_pattern_match` (line 136), `preservation_result` (line 171), `progress_result` (line 226). 6 theorems.

29. `Models/CPS/CPS_Definitions.lean`, 225 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Definitions.lean
In `LN.CPS`, terms with constants `trm` (line 60), `eval` (line 147), the size measure `trm_size` (line 154), the Rocq development's functional `Cps` (line 174) and the transformation `cps` (line 189) by well-founded recursion on size, choosing fresh names with `fresh`; `cpsval` (line 212), `cps_correctness_statement` (line 222) (paper §5.5). 2 theorems.

30. `Models/CPS/CPS_Infrastructure.lean`, 458 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Infrastructure.lean
Opening, closing and substitution lemmas for CPS terms, including `close_var_fresh_ind` (line 246), which the Rocq file `CPS_Infrastructure.v` leaves as a "todo", and `cps_fix` (line 406). 38 theorems.

31. `Models/CPS/CPS_Correctness.lean`, 252 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Correctness.lean
`cps_rename_body` (line 162) (the chosen fresh name does not matter), `cps_subst` (line 171), `cps_open` (line 195), `cps_correct_ind` (line 206), `cps_correctness` (line 241) (paper §6.9). 19 theorems.

32. `Models/Fsub/Fsub_Definitions.lean`, 218 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Definitions.lean
System F<: (paper §5.4), in `LN.Fsub`: two sorts `typ` (line 50), `trm` (line 59); three openings `open_tt` (line 79), `open_te` (line 91), `open_ee` (line 103); `bind` (line 129), `wft` (line 141), `okt` (line 151), `sub` (line 161), `typing` (line 175), `red` (line 199). 0 theorems.

33. `Models/Fsub/Fsub_Infrastructure.lean`, 862 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Infrastructure.lean
The largest infrastructure: substitution lemmas for the three openings, well-formedness and environment lemmas. Read its header table. 57 theorems.

34. `Models/Fsub/Fsub_Soundness.lean`, 494 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Soundness.lean
`sub_reflexivity` (line 46), `transitivity_on` (line 75), `sub_narrowing_aux` (line 79), `sub_transitivity` (line 115), `sub_narrowing` (line 159) (paper §6.5), `typing_through_subst_te` (line 312), `preservation_result` (line 400), `progress_result` (line 468). 17 theorems.

35. `Models/Fsub/Fsub_Part1A.lean`, 382 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Part1A.lean
POPLmark 1A standalone, in `LN.Fsub.Part1A`, with its own types and subtyping: `sub_transitivity` (line 334), `sub_narrowing` (line 378). 14 theorems.

36. `Models/ML/ML_Definitions.lean`, 512 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Definitions.lean
mini-ML (paper §7), in `LN.ML`: type schemes `scheme` (line 159), patterns `pat` (line 167), `trm` (line 177), `opens` (line 253), `lc` (line 289), stores `sto` (line 316), `red` (line 359), `typing` (line 440) parameterised by the exception type, `preservation` (line 498), `progress` (line 505). 2 theorems.

37. `Models/ML/ML_Infrastructure.lean`, 975 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Infrastructure.lean
Term and type substitution, multiple opening, regularity. Read its header table. 66 theorems.

38. `Models/ML/ML_Soundness.lean`, 808 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Soundness.lean
`typing_typ_subst` (line 80), `typing_weaken` (line 178), `typing_stability` (line 246) (`Admitted` in the Rocq file), `typing_trm_substs` (line 324), `typing_pattern_match` (line 349), `sto_typing_push` (line 428), `preservation_result` (line 521), `progress_result` (line 698). 19 theorems.

39. `Models/CoC/CoC_Definitions.lean`, 160 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Definitions.lean
In `LN.CoC`, one syntax for terms and types `trm` (line 43), `beta` (line 99), conversion `conv` (line 113) (`equiv_ lc beta` from LibRelation), `less` (line 116), the mutual `typing` (line 129)/`wf` (line 147), `subject_reduction` (line 157). 1 theorem.

40. `Models/CoC/CoC_Infrastructure.lean`, 599 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Infrastructure.lean
Opening and substitution lemmas, the Rocq development's `red_*` properties restated for CoC. 41 theorems.

41. `Models/CoC/CoC_BetaStar.lean`, 202 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_BetaStar.lean
β∗ under binders, as in `Lambda_ChurchRosser.lean`. 16 theorems.

42. `Models/CoC/CoC_ChurchRosser.lean`, 319 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_ChurchRosser.lean
The proof of `Lambda_ChurchRosser.lean` for CoC: `para` (line 42), `para_confluence` (line 195), `confluence_beta_star` (line 299), `church_rosser_beta` (line 305). 17 theorems.

43. `Models/CoC/CoC_Conversion.lean`, 127 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Conversion.lean
`conv_prod_prod_inv` (line 103), `conv_type_type_inv` (line 113), `conv_type_prod_inv` (line 120). 10 theorems.

44. `Models/CoC/CoC_Preservation.lean`, 458 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Preservation.lean
Inversions (`typing_prod_inv` (line 121), `typing_abs_inv` (line 147)), `typing_weaken` (line 190), `typing_substitution` (line 283), `subject_reduction_result` (line 448), `subject_reduction_star_result` (line 451). 21 theorems.

45. `README.md`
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
Re-exports the two files above and adds the cofinite tactics `gather_vars`, `pick_fresh`, `pick_freshes`, `apply_fresh`, `notin_solve` and `fresh_solve`. The Rocq families define two more notations on these: `pick_fresh x from E` (CPS, JAR paper) and `exists_fresh` (CPS, CoC, JAR paper; from `exists_fresh_gen`). The Lean counterpart is `LibLN.lean` (entry 5 in §2), which implements those six, `pick_fresh x from e₁, …, eₙ`, `exists_fresh`, and a two-name `apply_fresh R as y f` for rules such as `typing_fix` (Rocq: `apply_fresh R` then `intros y f Fr`); 22 fresh-name sites in the families still choose names explicitly, with the lemma `exists_fresh` or a rule applied to `L ∪ …`, listed with reasons in `/home/milnes/projects/StochasticLambdaCalculus/plans/LocallyNameless-LibLN-Everywhere.md`.

## 4. Mathlib

1. Mathlib `Finset` and `Finset.sup`
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Finset/Lattice/Fold.lean
`Finset.sup` and `Finset.le_sup`, which `fresh` and `fresh_not_mem` in `LibVar.lean` use.

## 5. Main results

| # | Theorem | File | Line | Source |
| - | ------- | ---- | ---- | ------ |
| 1 | `close_open_var` | `Lambda_Infrastructure.lean` | 183 | §3.2 |
| 2 | `open_close_var` | `Lambda_Infrastructure.lean` | 406 | §3.2 |
| 3 | `lc_iff_lc_at` | `Lambda_Infrastructure.lean` | 355 | §3.3 |
| 4 | `lc_abs_iff_body` | `Lambda_Infrastructure.lean` | 368 | §3.4 |
| 5 | `subst_open_var` | `Lambda_Infrastructure.lean` | 444 | §3.5 |
| 6 | `subst_lc` | `Lambda_Infrastructure.lean` | 449 | §3.5 |
| 7 | `open_term` (alias `open_lc`) | `Lambda_Infrastructure.lean` | 465 | §3.6 |
| 8 | `subst_intro` | `Lambda_Infrastructure.lean` | 247 | §3.7 |
| 9 | `subst_open` | `Lambda_Infrastructure.lean` | 439 | §3.7 |
| 10 | `close_var_rename` | `Lambda_Infrastructure.lean` | 297 | §3.7 |
| 11 | `subst_as_close_open_false` | `Lambda_Infrastructure.lean` | 494 | §3.7, paper error |
| 12 | `beta_regular` | `Lambda_Infrastructure.lean` | 529 | §4.5 |
| 13 | `typing_regular` | `STLC_Core_Infrastructure.lean` | 27 | §5.3 |
| 14 | `typing_weaken` | `STLC_Core_Infrastructure.lean` | 53 | §6.1 |
| 15 | `typing_subst` | `STLC_Core_Infrastructure.lean` | 85 | §6.2 |
| 16 | `STLC_Core.preservation_result` | `STLC_Core_Soundness.lean` | 20 | §6.3 |
| 17 | `STLC_Core.progress_result` | `STLC_Core_Soundness.lean` | 38 | §6.4 |
| 18 | `beta_star_abs` | `Lambda_ChurchRosser.lean` | 125 | §6.7 |
| 19 | `beta_star_confluence` | `Lambda_ChurchRosser.lean` | 336 | §6.8 |
| 20 | `beta_church_rosser` | `Lambda_ChurchRosser.lean` | 342 | §6.8 |
| 21 | `BigStep.equivalence_result` | `BigStep_Equivalence.lean` | 116 | Rocq `BigStep_Equivalence.v` |
| 22 | `preservation_for_full_reduction` | `STLC_Core_FullBeta.lean` | 24 | Rocq `STLC_Core_FullBeta.v` |
| 23 | `typing_to_etyping`, `etyping_to_typing` | `STLC_Core_Adequacy.lean` | 137, 146 | Rocq `STLC_Core_Adequacy.v` |
| 24 | `cpssmall_characterization` | `STLC_Core_Safety.lean` | 168 | Rocq `STLC_Core_Safety.v` (a `Parameter` there) |
| 25 | `STLC_Exn.preservation_result` | `STLC_Exn_Soundness.lean` | 96 | Rocq `STLC_Exn_Soundness.v` |
| 26 | `STLC_Exn.progress_result` | `STLC_Exn_Soundness.lean` | 121 | Rocq `STLC_Exn_Soundness.v` |
| 27 | `ISK.para_diamond` | `ISK_Confluence.lean` | 134 | Rocq `ISK_Confluence.v` |
| 28 | `STLC_Data.typing_pattern_match` | `STLC_Data_Soundness.lean` | 136 | §7; Rocq `STLC_Data_Soundness.v` |
| 29 | `STLC_Data.preservation_result`, `progress_result` | `STLC_Data_Soundness.lean` | 171, 226 | Rocq `STLC_Data_Soundness.v` |
| 30 | `STLC_Ref.soundness_result` | `STLC_Ref_Soundness_Small.lean` | 188 | Rocq `STLC_Ref_Soundness_Small.v` |
| 31 | `CPS.cps_correctness` | `CPS_Correctness.lean` | 241 | §6.9; Rocq `CPS_Correctness.v` |
| 32 | `Fsub.sub_transitivity`, `sub_narrowing` | `Fsub_Soundness.lean` | 115, 159 | §6.5; POPLmark 1A |
| 33 | `Fsub.preservation_result`, `progress_result` | `Fsub_Soundness.lean` | 400, 468 | Rocq `Fsub_Soundness.v` |
| 34 | `CoC.church_rosser_beta` | `CoC_ChurchRosser.lean` | 305 | Rocq `CoC_ChurchRosser.v` |
| 35 | `CoC.subject_reduction_result`, `subject_reduction_star_result` | `CoC_Preservation.lean` | 448, 451 | Rocq `CoC_Preservation.v` |
| 36 | `ML.typing_stability` | `ML_Soundness.lean` | 246 | `Admitted` in Rocq `ML_Soundness.v` |
| 37 | `ML.preservation_result`, `progress_result` | `ML_Soundness.lean` | 521, 698 | §7; Rocq `ML_Soundness.v` |
