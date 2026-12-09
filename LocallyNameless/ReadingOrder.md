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
| 17 | §6.6–6.8 Introduction lemma proof, β∗ under binders, confluence | 28 | optional | not modeled |
| 18 | §7 Advanced binding structures | 32 | optional | not modeled |
| 19 | §8 Related work, §9 Conclusion | 40 | optional | none |

## 2. Lean files

1. `LibVar.lean`, 33 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibVar.lean
Atoms, TLC's `LibVar.v` counterpart: `Atom := ℕ` (line 21), `fresh` (line 24), `fresh_not_mem` (line 26), `exists_fresh` (line 31). 2 theorems.

2. `LibEnv.lean`, 183 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/LibEnv.lean
The language-independent part: environments as association lists, generic in the bound type `A` (`env`, line 34), TLC's `LibEnv.v` counterpart. Read the TLC notation next: `x ~ v` is `single` (line 39) and `E & F` is `concat` (line 42), defined as `F ++ E`, so `E & F & G` reads in the paper's order while the list head stays the newest binding. Then `dom` (line 48), `get` (line 53), `ok` (line 58), the rewriting lemmas `concat_single`, `concat_assoc`, `dom_concat` (lines 62–74), and the lemmas §6.1–§6.2 need: `get_weaken` (line 140), `ok_remove` (line 153), `get_mid` (line 166), `get_remove` (line 173). 21 theorems.

3. `Models/Lambda/Lambda_Definitions.lean`, 102 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Definitions.lean
The trusted part, as in Arthur's `Lambda_Definitions.v`: only what the main results' statements mention. Read the header table first. Then the term type `trm` (line 40), `open_rec` (line 52, tagged `@[simp]`) and opening `t ^ u` (lines 59–64), the cofinite `lc` (line 69), `body` (line 75). Then the relations with cofinite rules and local-closure premises: full β `beta` (line 79), `value` (line 88), call-by-value `cbv` (line 91), `beta_star` (line 98). Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. 1 theorem.

4. `Models/Lambda/Lambda_Infrastructure.lean`, 505 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean
The definitions used only in proofs: `close_rec` (line 81) and `close_var` (line 88), `lc_at` (line 94), `size` (line 101), `fv` (line 110), `closed` (line 117), `subst` (line 120); `close_rec`, `lc_at`, `fv` and `subst` are tagged `@[simp]`. Then the 19 lemmas of §3. Read the two header tables, then:
   - the structural lemmas (§3.8, first category): `close_open_var` (line 142), `open_var_fv` (line 158), `close_var_fv` (line 177), `subst_fresh` (line 181), `subst_intro` (line 206), `subst_close_var` (line 236), `close_var_rename` (line 256);
   - local closure through `lc_at`: `lc_iff_lc_at` (line 314), `lc_abs_iff_body` (line 327), `open_rec_lc` (line 350), `open_close_var` (line 365), `close_var_lc` (line 377). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: `subst_open` (line 396), `subst_open_var` (line 401), `subst_lc` (line 406), `open_lc` (line 422);
   - the paper error: `subst_as_close_open_false` (line 449) and the corrected `subst_as_close_open` (line 444);
   - regularity of the reductions: `beta_regular` (line 458), `value_regular` (line 467), `cbv_regular` (line 471), parallel reduction `para` (line 480) with `para_regular` (line 489), `beta_star_regular` (line 500).

   44 theorems.

5. `Models/BigStep/BigStep_Definitions.lean`, 27 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/BigStep/BigStep_Definitions.lean
Big-step reduction `bigstep` (line 17) and `bigstep_regular` (line 22). 1 theorem.

6. `Models/STLC_Core/STLC_Core_Definitions.lean`, 37 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean
λ→ (§5.3): `typ` (line 24), `typing` (line 30), over `Lambda`'s `trm` and `LibEnv`'s environments. 0 theorems.

7. `Models/STLC_Core/STLC_Core_Infrastructure.lean`, 87 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean
`typing_regular` (line 25) (§5.3); `typing_weaken_mid` (line 34) then `typing_weaken` (line 51) (§6.1); `typing_subst_mid` (line 56) then `typing_subst` (line 83) (§6.2). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. 5 theorems.

8. `Models/STLC_Core/STLC_Core_Soundness.lean`, 54 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean
`preservation` (line 19) (§6.3); `progress` (line 37) (§6.4). 2 theorems.

9. `README.md`
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/README.md
Build status, the file and `Models/` tables, the paper error, the differences from the paper, and the sections not yet modeled.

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
| 1 | `close_open_var` | `Lambda_Infrastructure.lean` | 142 | §3.2 |
| 2 | `open_close_var` | `Lambda_Infrastructure.lean` | 365 | §3.2 |
| 3 | `lc_iff_lc_at` | `Lambda_Infrastructure.lean` | 314 | §3.3 |
| 4 | `lc_abs_iff_body` | `Lambda_Infrastructure.lean` | 327 | §3.4 |
| 5 | `subst_open_var` | `Lambda_Infrastructure.lean` | 401 | §3.5 |
| 6 | `subst_lc` | `Lambda_Infrastructure.lean` | 406 | §3.5 |
| 7 | `open_lc` | `Lambda_Infrastructure.lean` | 422 | §3.6 |
| 8 | `subst_intro` | `Lambda_Infrastructure.lean` | 206 | §3.7 |
| 9 | `subst_open` | `Lambda_Infrastructure.lean` | 396 | §3.7 |
| 10 | `close_var_rename` | `Lambda_Infrastructure.lean` | 256 | §3.7 |
| 11 | `subst_as_close_open_false` | `Lambda_Infrastructure.lean` | 449 | §3.7, paper error |
| 12 | `beta_regular` | `Lambda_Infrastructure.lean` | 458 | §4.5 |
| 13 | `typing_regular` | `STLC_Core_Infrastructure.lean` | 25 | §5.3 |
| 14 | `typing_weaken` | `STLC_Core_Infrastructure.lean` | 51 | §6.1 |
| 15 | `typing_subst` | `STLC_Core_Infrastructure.lean` | 83 | §6.2 |
| 16 | `preservation` | `STLC_Core_Soundness.lean` | 19 | §6.3 |
| 17 | `progress` | `STLC_Core_Soundness.lean` | 37 | §6.4 |
