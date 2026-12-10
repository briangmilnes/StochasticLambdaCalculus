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


1. `LibVar.lean`, [N:V] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibVar.lean
Atoms, TLC's `LibVar.v` counterpart: {V|Atom}, {V|fresh}, {V|fresh_not_mem}, {V|exists_fresh}. Then lists of fresh atoms (§7.1): {V|fresh_names}, {V|fresh_list}, {V|fresh_list_spec}, {V|exists_fresh_names}, and the TLC lemmas moved from STLC_Data and ML: {V|fresh_names_one}, {V|fresh_names_two}, {V|exists_fresh_names_two}, {V|fresh_union_r1}, {V|fresh_cons_inv}. [T:V] theorems.

2. `LibEnv.lean`, [N:E] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibEnv.lean
The language-independent part: environments as association lists, generic in the bound type `A` ({E|env}), TLC's `LibEnv.v` counterpart. Read the TLC notation next: `x ~ v` is {E|single} and `E & F` is {E|concat}, defined as `F ++ E`, so `E & F & G` reads in the paper's order while the list head stays the newest binding. Then {E|dom}, {E|get}, `ok`, the rewriting lemmas {E|concat_single}, {E|concat_assoc}, {E|dom_concat}, and the lemmas §6.1–§6.2 need: {E|get_weaken}, {E|ok_remove}, {E|get_mid}, {E|get_remove}. The second half is TLC's vocabulary, used by STLC_Exn and the later families: {E|binds}, {E|map}, {E|env_ind}, the inversions {E|binds_push_inv}, {E|binds_concat_inv}, {E|binds_functional}, and {E|binds_weaken}, {E|binds_mid}, {E|ok_push_inv}, {E|ok_concat_inv}, {E|binds_map}, {E|ok_map}. Last, the groups moved from the families at the merges: TLC's {E|«extends»}, {E|binds_not_middle_inv}, {E|singles} (ML) and {E|iter_push} (STLC_Data; the same bindings in the reverse order), {E|fv_in_values}. [T:E] theorems.

3. `LibList.lean`, [N:LL] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibList.lean
TLC's {LL|list_for_n} (a predicate on every element and a fixed length) and {LL|list_for_n_concat}, used by ML. Mathlib has no counterpart that carries the length. [T:LL] theorem.

4. `LibRelation.lean`, [N:R] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibRelation.lean
Relation combinators generic in the term type, from `Lambda_Definitions.v` in Charguéraud's Rocq development: {R|Relation}, {R|star_}, {R|equiv_}, {R|iter_}, {R|simulated}, {R|confluence}, {R|church_rosser}. The reflexive rules of `star_` and `equiv_` take a well-formedness predicate (each family passes its `lc`). [T:R] theorems.

5. `LibLN.lean`, [N:LN] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibLN.lean
The tactics for cofinite quantification, Lean counterparts of TLC's `LibLN.v`: the class `HasFv` (each family declares how to read the free variables of its syntax), {LN|gatherVars}, TLC's `gather_vars`, which collects every finite set, atom and `HasFv.fv` in the local context; and the tactics `pick_fresh x`, `pick_fresh x from e₁, …, eₙ`, `pick_freshes n xs`, `apply_fresh R as y`, `apply_fresh R as y f` (two names), `exists_fresh`, `notin_solve` and `fresh_solve`. Read its header table, then one converted proof, {LC|para_red_all} in `Lambda_ChurchRosser.lean`. Every family uses it except BigStep and ISK.

6. `Models/Lambda/Lambda_Definitions.lean`, [N:LD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Definitions.lean
The trusted part, as in the Rocq file `Lambda_Definitions.v`: only what the main results' statements mention. Read the header table first. Then the term type {LD|trm}, {LD|open_rec} (tagged `@[simp]`) and opening `t ^ u` ({LD|open_trm}), the cofinite {LD|term} (the Rocq name; the paper's `lc` is an `abbrev`), {LD|body}. Then the relations with cofinite rules and local-closure premises: full β {LD|beta}, {LD|value}, call-by-value {LD|cbv}, {LD|beta_star}. Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. [T:LD] theorem.

7. `Models/Lambda/Lambda_Infrastructure.lean`, [N:LI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean
The definitions used only in proofs: the Rocq development's {LI|close_var_rec} and {LI|close_var}, {LI|lc_at}, {LI|size}, {LI|fv}, {LI|closed}, {LI|subst}; `close_var_rec`, `lc_at`, `fv` and `subst` are tagged `@[simp]`. Then the 19 lemmas of §3. Read the header tables, then:
   - the structural lemmas (§3.8, first category): {LI|close_open_var}, {LI|open_var_fv}, {LI|close_var_fv}, {LI|subst_fresh}, {LI|subst_intro}, {LI|subst_close_var}, {LI|close_var_rename};
   - local closure through `lc_at`: {LI|lc_iff_lc_at}, {LI|lc_abs_iff_body}, {LI|open_rec_lc}, {LI|open_close_var}, {LI|close_var_body} (alias `close_var_lc`). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: {LI|subst_open}, {LI|subst_open_var}, {LI|subst_lc}, {LI|open_term} (alias `open_lc`); the Rocq restatements {LI|open_rec_term}, {LI|subst_term}, {LI|term_abs_to_body}, {LI|body_to_term_abs}, {LI|close_var_open};
   - the paper error: {LI|subst_as_close_open_false} and the corrected {LI|subst_as_close_open};
   - regularity of the reductions: {LI|beta_regular}, {LI|value_regular}, {LI|cbv_regular}, {LI|value_of_lc_abs}, {LI|value_no_cbv}, parallel reduction {LI|para} with {LI|para_regular}, {LI|beta_star_regular};
   - the Rocq development's additions for Church–Rosser: {LI|open_var_inj}, {LI|close_var_fresh}, {LI|close_var_spec}, {LI|lc_abs_of_lc_open}, the `red_*` properties ({LI|red_regular} onward) and {LI|red_regular_para_iter}.

   [T:LI] theorems.

8. `Models/Lambda/Lambda_ChurchRosser.lean`, [N:LC] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_ChurchRosser.lean
Confluence of β (§6.7–§6.8) by Tait–Martin-Löf parallel reduction, after the Rocq file `Lambda_ChurchRosser.v`. β∗ under binders: {LC|beta_star_abs} (via {LC|beta_star_abs_core}). The diamond of parallel reduction {LC|para_confluence}, then {LC|para_iter_confluence}, the two inclusions {LC|beta_star_to_para_iter} and {LC|para_iter_to_beta_star}, and the results {LC|beta_star_confluence} and {LC|beta_church_rosser}. Each `apply_fresh` of the Rocq file is an explicit `exists_fresh` on a written-out finite set. [T:LC] theorems.

9. `Models/ISK/ISK_Confluence.lean`, [N:K] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ISK/ISK_Confluence.lean
Combinators I, S, K with no binders, in namespace `LN.ISK`: {K|term}, {K|base}, parallel reduction {K|para}, the diamond {K|para_diamond} and {K|para_confluence}. The Rocq file `ISK_Confluence.v` is marked "NOT COMPLETE" and stops at the diamond. [T:K] theorems.

10. `Models/BigStep/BigStep_Definitions.lean`, [N:BD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Definitions.lean
In `namespace LN.BigStep`, with the Rocq names: {BD|beta} (call-by-value reduction, an `abbrev` of Lambda's `cbv`), its closure {BD|beta_star}, big-step evaluation {BD|reds} (the paper's `bigstep` is an `abbrev`), the statement {BD|equivalence}, and {BD|bigstep_regular}. [T:BD] theorem.

11. `Models/BigStep/BigStep_Infrastructure.lean`, [N:BI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Infrastructure.lean
11 of the 15 lemmas of the Rocq file `BigStep_Infrastructure.v` are `Lambda_Infrastructure` theorems under the Rocq names. Here: {BI|subst_intro'}, {BI|beta_regular}, {BI|beta_star_regular}, {BI|reds_regular}. [T:BI] theorems.

12. `Models/BigStep/BigStep_Equivalence.lean`, [N:BE] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Equivalence.lean
Big-step ⇒ small-step {BE|reds_to_beta_star}; small-step ⇒ big-step {BE|beta_star_to_reds}; together {BE|equivalence_result}. The second proof of the Rocq file, by strong induction on the step count: {BE|beta_starn}, {BE|beta_starn_inv_app}, {BE|beta_star_to_red}. [T:BE] theorems.

13. `Models/STLC_Core/STLC_Core_Definitions.lean`, [N:SD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean
λ→ (§5.3), in `namespace LN.STLC_Core`: {SD|typ}, {SD|typing}, the Rocq development's {SD|red} (an `abbrev` of `cbv`) and the statements {SD|preservation}, {SD|progress}, over `Lambda`'s `trm` and `LibEnv`'s environments. [T:SD] theorems.

14. `Models/STLC_Core/STLC_Core_Infrastructure.lean`, [N:SI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean
{SI|typing_regular} (§5.3); {SI|typing_weaken_mid} then {SI|typing_weaken} (§6.1); {SI|typing_subst_mid} then {SI|typing_subst} (§6.2). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. [T:SI] theorems.

15. `Models/STLC_Core/STLC_Core_Soundness.lean`, [N:SS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean
{SS|preservation_result} (§6.3); {SS|progress_result} (§6.4), the Rocq names. [T:SS] theorems.

16. `Models/STLC_Core/STLC_Core_FullBeta.lean`, [N:SF] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_FullBeta.lean
{SF|preservation_for_full_reduction}: typing is preserved by full β, including under binders. [T:SF] theorem.

17. `Models/STLC_Core/STLC_Core_Adequacy.lean`, [N:SA] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Adequacy.lean
The existential-quantification versions {SA|eterm}, {SA|etyping}, {SA|evalue}, {SA|ered}; the renaming lemmas {SA|term_rename}, {SA|typing_rename}; the adequacy results {SA|typing_to_etyping} and {SA|etyping_to_typing}. [T:SA] theorems.

18. `Models/STLC_Core/STLC_Core_Safety.lean`, [N:SY] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Safety.lean
Safety statements: {SY|safe}, {SY|soundness}, {SY|soundness_result}; for deterministic semantics {SY|combined_deterministic_soundness_result}. Then {SY|cpssmall}, defined here where the Rocq development has a `Parameter`, its {SY|cpssmall_characterization}, and {SY|soundness_of_cpssmall_soundness}. [T:SY] theorems.

19. `Models/STLC_Exn/STLC_Exn_Definitions.lean`, [N:XD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Definitions.lean
The first family with its own syntax, in namespace `LN.STLC_Exn`. {XD|typ} takes the exception atoms `atm` as a type parameter (the Rocq `Parameter atm`); {XD|trm} adds `raise` and `catch`; then {XD|open_rec}, {XD|lc}, {XD|typing}, {XD|value}, {XD|fails}, {XD|red}, and the statements {XD|preservation}, {XD|progress}. Compare it with `Lambda_Definitions.lean` and `STLC_Core_Definitions.lean`: the same definitions with two more constructors. [T:XD] theorem.

20. `Models/STLC_Exn/STLC_Exn_Infrastructure.lean`, [N:XI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Infrastructure.lean
{XI|fv}, {XI|subst}, {XI|body}; the Rocq `open_rec_term_core` route {XI|open_rec_term_core}; the `subst_*` lemmas {XI|subst_fresh} to {XI|subst_term}; regularity {XI|typing_regular} to {XI|red_regular}. The family README measures that 13 of these 19 declarations (68%) copy Lambda's and STLC_Core's modulo names. [T:XI] theorems.

21. `Models/STLC_Exn/STLC_Exn_Soundness.lean`, [N:XS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Exn/STLC_Exn_Soundness.lean
{XS|typing_weaken}, {XS|typing_subst}, {XS|fails_to_exception}, {XS|preservation_result}, {XS|progress_result}. [T:XS] theorems.

22. `Models/STLC_Ref/STLC_Ref_Definitions.lean`, [N:RD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Definitions.lean
References, in `LN.STLC_Ref`: {RD|trm} with locations, stores {RD|sto} and store typings {RD|phi} as `env`, {RD|typing}, {RD|sto_typing}, configurations {RD|conf} and {RD|red} (nondeterministic through `rand`), {RD|soundness}. [T:RD] theorem.

23. `Models/STLC_Ref/STLC_Ref_Infrastructure.lean`, [N:RI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Infrastructure.lean
The STLC_Exn infrastructure with 7 more constructors, and {RI|sto_ok_binds}. [T:RI] theorems.

24. `Models/STLC_Ref/STLC_Ref_Soundness_Common.lean`, [N:RC] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Common.lean
{RC|typing_weaken}, {RC|typing_subst}, {RC|typing_stability}, {RC|sto_typing_push}. [T:RC] theorems.

25. `Models/STLC_Ref/STLC_Ref_Soundness_Small.lean`, [N:RS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Ref/STLC_Ref_Soundness_Small.lean
{RS|preservation_result}, {RS|progress_result}, {RS|soundness_result}. [T:RS] theorems.

26. `Models/STLC_Data/STLC_Data_Definitions.lean`, [N:DD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Definitions.lean
Multiple binders (paper §7.1), in `LN.STLC_Data`: patterns {DD|pat}, terms {DD|trm} with two-index bound variables, {DD|pat_match}, opening by a list {DD|opens_rec}/{DD|opens} (`t ^ us`), {DD|lc}, {DD|typing}, {DD|red}. [T:DD] theorem.

27. `Models/STLC_Data/STLC_Data_Infrastructure.lean`, [N:DI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Infrastructure.lean
{DI|fv}, {DI|subst}, {DI|substs}; {DI|subst_opens_rec_mid} and {DI|substs_intro}; the body lemmas for `fix` and `match` ({DI|term_fix_to_body}, {DI|term_match_to_body}); {DI|pat_match_terms}; regularity {DI|typing_regular}, {DI|red_regular}. [T:DI] theorems.

28. `Models/STLC_Data/STLC_Data_Soundness.lean`, [N:DS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Data/STLC_Data_Soundness.lean
{DS|typing_weaken}, {DS|typing_subst}, {DS|typing_substs}, {DS|typing_pattern_match}, {DS|preservation_result}, {DS|progress_result}. [T:DS] theorems.

29. `Models/CPS/CPS_Definitions.lean`, [N:CD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Definitions.lean
In `LN.CPS`, terms with constants {CD|trm}, {CD|eval}, the size measure {CD|trm_size}, the Rocq development's functional {CD|Cps} and the transformation {CD|cps} by well-founded recursion on size, choosing fresh names with `fresh`; {CD|cpsval}, {CD|cps_correctness_statement} (paper §5.5). [T:CD] theorems.

30. `Models/CPS/CPS_Infrastructure.lean`, [N:CI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Infrastructure.lean
Opening, closing and substitution lemmas for CPS terms, including {CI|close_var_fresh_ind}, which the Rocq file `CPS_Infrastructure.v` leaves as a "todo", and {CI|cps_fix}. [T:CI] theorems.

31. `Models/CPS/CPS_Correctness.lean`, [N:CC] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CPS/CPS_Correctness.lean
{CC|cps_rename_body} (the chosen fresh name does not matter), {CC|cps_subst}, {CC|cps_open}, {CC|cps_correct_ind}, {CC|cps_correctness} (paper §6.9). [T:CC] theorems.

32. `Models/Fsub/Fsub_Definitions.lean`, [N:FD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Definitions.lean
System F<: (paper §5.4), in `LN.Fsub`: two sorts {FD|typ}, {FD|trm}; three openings {FD|open_tt}, {FD|open_te}, {FD|open_ee}; {FD|bind}, {FD|wft}, {FD|okt}, {FD|sub}, {FD|typing}, {FD|red}. [T:FD] theorems.

33. `Models/Fsub/Fsub_Infrastructure.lean`, [N:FI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Infrastructure.lean
The largest infrastructure: substitution lemmas for the three openings, well-formedness and environment lemmas. Read its header table. [T:FI] theorems.

34. `Models/Fsub/Fsub_Soundness.lean`, [N:FS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Soundness.lean
{FS|sub_reflexivity}, {FS|transitivity_on}, {FS|sub_narrowing_aux}, {FS|sub_transitivity}, {FS|sub_narrowing} (paper §6.5), {FS|typing_through_subst_te}, {FS|preservation_result}, {FS|progress_result}. [T:FS] theorems.

35. `Models/Fsub/Fsub_Part1A.lean`, [N:FP] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Fsub/Fsub_Part1A.lean
POPLmark 1A standalone, in `LN.Fsub.Part1A`, with its own types and subtyping: {FP|sub_transitivity}, {FP|sub_narrowing}. [T:FP] theorems.

36. `Models/ML/ML_Definitions.lean`, [N:MD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Definitions.lean
mini-ML (paper §7), in `LN.ML`: type schemes {MD|scheme}, patterns {MD|pat}, {MD|trm}, {MD|opens}, {MD|lc}, stores {MD|sto}, {MD|red}, {MD|typing} parameterised by the exception type, {MD|preservation}, {MD|progress}. [T:MD] theorems.

37. `Models/ML/ML_Infrastructure.lean`, [N:MI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Infrastructure.lean
Term and type substitution, multiple opening, regularity. Read its header table. [T:MI] theorems.

38. `Models/ML/ML_Soundness.lean`, [N:MS] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/ML/ML_Soundness.lean
{MS|typing_typ_subst}, {MS|typing_weaken}, {MS|typing_stability} (`Admitted` in the Rocq file), {MS|typing_trm_substs}, {MS|typing_pattern_match}, {MS|sto_typing_push}, {MS|preservation_result}, {MS|progress_result}. [T:MS] theorems.

39. `Models/CoC/CoC_Definitions.lean`, [N:OD] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Definitions.lean
In `LN.CoC`, one syntax for terms and types {OD|trm}, {OD|beta}, conversion {OD|conv} (`equiv_ lc beta` from LibRelation), {OD|less}, the mutual {OD|typing}/{OD|wf}, {OD|subject_reduction}. [T:OD] theorem.

40. `Models/CoC/CoC_Infrastructure.lean`, [N:OI] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Infrastructure.lean
Opening and substitution lemmas, the Rocq development's `red_*` properties restated for CoC. [T:OI] theorems.

41. `Models/CoC/CoC_BetaStar.lean`, [N:OB] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_BetaStar.lean
β∗ under binders, as in `Lambda_ChurchRosser.lean`. [T:OB] theorems.

42. `Models/CoC/CoC_ChurchRosser.lean`, [N:OR] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_ChurchRosser.lean
The proof of `Lambda_ChurchRosser.lean` for CoC: {OR|para}, {OR|para_confluence}, {OR|confluence_beta_star}, {OR|church_rosser_beta}. [T:OR] theorems.

43. `Models/CoC/CoC_Conversion.lean`, [N:OC] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Conversion.lean
{OC|conv_prod_prod_inv}, {OC|conv_type_type_inv}, {OC|conv_type_prod_inv}. [T:OC] theorems.

44. `Models/CoC/CoC_Preservation.lean`, [N:OP] lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/CoC/CoC_Preservation.lean
Inversions ({OP|typing_prod_inv}, {OP|typing_abs_inv}), {OP|typing_weaken}, {OP|typing_substitution}, {OP|subject_reduction_result}, {OP|subject_reduction_star_result}. [T:OP] theorems.

45. `README.md`
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/README.md
Build status, the file and `Models/` tables, the findings, the differences from the paper, and the sections not yet modeled. Each `Models/<Family>/README.md` has the family's own table.

=====SPLIT=====
## 5. Main results

| # | Theorem | File | Line | Source |
| - | ------- | ---- | ---- | ------ |
| 1 | `close_open_var` | `Lambda_Infrastructure.lean` | {{LI|close_open_var}} | §3.2 |
| 2 | `open_close_var` | `Lambda_Infrastructure.lean` | {{LI|open_close_var}} | §3.2 |
| 3 | `lc_iff_lc_at` | `Lambda_Infrastructure.lean` | {{LI|lc_iff_lc_at}} | §3.3 |
| 4 | `lc_abs_iff_body` | `Lambda_Infrastructure.lean` | {{LI|lc_abs_iff_body}} | §3.4 |
| 5 | `subst_open_var` | `Lambda_Infrastructure.lean` | {{LI|subst_open_var}} | §3.5 |
| 6 | `subst_lc` | `Lambda_Infrastructure.lean` | {{LI|subst_lc}} | §3.5 |
| 7 | `open_term` (alias `open_lc`) | `Lambda_Infrastructure.lean` | {{LI|open_term}} | §3.6 |
| 8 | `subst_intro` | `Lambda_Infrastructure.lean` | {{LI|subst_intro}} | §3.7 |
| 9 | `subst_open` | `Lambda_Infrastructure.lean` | {{LI|subst_open}} | §3.7 |
| 10 | `close_var_rename` | `Lambda_Infrastructure.lean` | {{LI|close_var_rename}} | §3.7 |
| 11 | `subst_as_close_open_false` | `Lambda_Infrastructure.lean` | {{LI|subst_as_close_open_false}} | §3.7, paper error |
| 12 | `beta_regular` | `Lambda_Infrastructure.lean` | {{LI|beta_regular}} | §4.5 |
| 13 | `typing_regular` | `STLC_Core_Infrastructure.lean` | {{SI|typing_regular}} | §5.3 |
| 14 | `typing_weaken` | `STLC_Core_Infrastructure.lean` | {{SI|typing_weaken}} | §6.1 |
| 15 | `typing_subst` | `STLC_Core_Infrastructure.lean` | {{SI|typing_subst}} | §6.2 |
| 16 | `STLC_Core.preservation_result` | `STLC_Core_Soundness.lean` | {{SS|preservation_result}} | §6.3 |
| 17 | `STLC_Core.progress_result` | `STLC_Core_Soundness.lean` | {{SS|progress_result}} | §6.4 |
| 18 | `beta_star_abs` | `Lambda_ChurchRosser.lean` | {{LC|beta_star_abs}} | §6.7 |
| 19 | `beta_star_confluence` | `Lambda_ChurchRosser.lean` | {{LC|beta_star_confluence}} | §6.8 |
| 20 | `beta_church_rosser` | `Lambda_ChurchRosser.lean` | {{LC|beta_church_rosser}} | §6.8 |
| 21 | `BigStep.equivalence_result` | `BigStep_Equivalence.lean` | {{BE|equivalence_result}} | Rocq `BigStep_Equivalence.v` |
| 22 | `preservation_for_full_reduction` | `STLC_Core_FullBeta.lean` | {{SF|preservation_for_full_reduction}} | Rocq `STLC_Core_FullBeta.v` |
| 23 | `typing_to_etyping`, `etyping_to_typing` | `STLC_Core_Adequacy.lean` | {{SA|typing_to_etyping}}, {{SA|etyping_to_typing}} | Rocq `STLC_Core_Adequacy.v` |
| 24 | `cpssmall_characterization` | `STLC_Core_Safety.lean` | {{SY|cpssmall_characterization}} | Rocq `STLC_Core_Safety.v` (a `Parameter` there) |
| 25 | `STLC_Exn.preservation_result` | `STLC_Exn_Soundness.lean` | {{XS|preservation_result}} | Rocq `STLC_Exn_Soundness.v` |
| 26 | `STLC_Exn.progress_result` | `STLC_Exn_Soundness.lean` | {{XS|progress_result}} | Rocq `STLC_Exn_Soundness.v` |
| 27 | `ISK.para_diamond` | `ISK_Confluence.lean` | {{K|para_diamond}} | Rocq `ISK_Confluence.v` |
| 28 | `STLC_Data.typing_pattern_match` | `STLC_Data_Soundness.lean` | {{DS|typing_pattern_match}} | §7; Rocq `STLC_Data_Soundness.v` |
| 29 | `STLC_Data.preservation_result`, `progress_result` | `STLC_Data_Soundness.lean` | {{DS|preservation_result}}, {{DS|progress_result}} | Rocq `STLC_Data_Soundness.v` |
| 30 | `STLC_Ref.soundness_result` | `STLC_Ref_Soundness_Small.lean` | {{RS|soundness_result}} | Rocq `STLC_Ref_Soundness_Small.v` |
| 31 | `CPS.cps_correctness` | `CPS_Correctness.lean` | {{CC|cps_correctness}} | §6.9; Rocq `CPS_Correctness.v` |
| 32 | `Fsub.sub_transitivity`, `sub_narrowing` | `Fsub_Soundness.lean` | {{FS|sub_transitivity}}, {{FS|sub_narrowing}} | §6.5; POPLmark 1A |
| 33 | `Fsub.preservation_result`, `progress_result` | `Fsub_Soundness.lean` | {{FS|preservation_result}}, {{FS|progress_result}} | Rocq `Fsub_Soundness.v` |
| 34 | `CoC.church_rosser_beta` | `CoC_ChurchRosser.lean` | {{OR|church_rosser_beta}} | Rocq `CoC_ChurchRosser.v` |
| 35 | `CoC.subject_reduction_result`, `subject_reduction_star_result` | `CoC_Preservation.lean` | {{OP|subject_reduction_result}}, {{OP|subject_reduction_star_result}} | Rocq `CoC_Preservation.v` |
| 36 | `ML.typing_stability` | `ML_Soundness.lean` | {{MS|typing_stability}} | `Admitted` in Rocq `ML_Soundness.v` |
| 37 | `ML.preservation_result`, `progress_result` | `ML_Soundness.lean` | {{MS|preservation_result}}, {{MS|progress_result}} | §7; Rocq `ML_Soundness.v` |
