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
| 3 | §2.4 The locally nameless representation | 4 | yes | `Syntax.lean`: `Atom`, `fresh`, `trm` |
| 4 | §3.1–3.2 Variable opening and closing | 5 | yes | `Syntax.lean`: `open_rec`, `close_rec`, `close_var` |
| 5 | §3.3–3.4 Locally closed terms, restriction to them | 7 | yes | `Syntax.lean`: `lc`, `lc_at`, `body`; `Properties.lean`: `lc_iff_lc_at`, `lc_abs_iff_body` |
| 6 | §3.5 Free variables and substitution | 9 | yes | `Syntax.lean`: `fv`, `subst`; `Properties.lean` |
| 7 | §3.6 β-reduction and opening | 10 | yes | `Syntax.lean`: `t ^ u`; `Properties.lean`: `open_lc` |
| 8 | §3.7 Connections between substitution and opening | 11 | yes | `Properties.lean`: `subst_intro`, `subst_open`, `close_var_rename`, `subst_as_close_open` |
| 9 | §3.8 Proofs, §3.9 Summary | 12 | yes | `Properties.lean`; the proof route differs, see entry 2 of §2 below |
| 10 | §4.1–4.4 Opening in rules, cofinite quantification, introduction lemma, induction principle | 13 | yes | `Syntax.lean`: rule `lc.abs`; the introduction lemma (§4.3) is not modeled |
| 11 | §4.5 Restriction to locally closed terms | 16 | yes | `Reduction.lean`: `beta`, `beta_regular` |
| 12 | §5.1–5.2 Small-step, multiple-step and big-step reductions | 17 | yes | `Reduction.lean` |
| 13 | §5.3 Simply-typed λ-calculus | 19 | yes | `Env.lean`; `Stlc.lean`: `typ`, `typing`, `typing_regular` |
| 14 | §6.1–6.4 Weakening, substitution, preservation, progress | 24 | yes | `Stlc.lean` |
| 15 | §5.4 System F<:, §6.5 transitivity of subtyping | 19, 27 | optional | not modeled |
| 16 | §5.5 CPS transformation, §6.9 its properties | 22 | optional | not modeled |
| 17 | §6.6–6.8 Introduction lemma proof, β∗ under binders, confluence | 28 | optional | not modeled |
| 18 | §7 Advanced binding structures | 32 | optional | not modeled |
| 19 | §8 Related work, §9 Conclusion | 40 | optional | none |

## 2. Lean files

1. `Syntax.lean`, 136 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Syntax.lean
Read the header table first: it maps each paper notation to its Lean name. Then atoms and `fresh` (line 38), the term type `trm` (line 53), `open_rec` (line 65) and opening `t ^ u` (lines 72–77), `close_rec` and `close_var` (lines 82–89), the cofinite `lc` (line 94), `lc_at` (line 101), `body` (line 108), `fv` (line 113), `subst` (line 123). 3 theorems.

2. `Properties.lean`, 405 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Properties.lean
The 19 lemmas of §3. Read the header table, then:
   - the structural lemmas (§3.8, first category): `close_open_var` (line 92), `open_var_fv` (line 108), `close_var_fv` (line 127), `subst_fresh` (line 131), `subst_intro` (line 156), `subst_close_var` (line 186), `close_var_rename` (line 206);
   - local closure through `lc_at`: `lc_iff_lc_at` (line 264), `lc_abs_iff_body` (line 277), `open_rec_lc` (line 300), `open_close_var` (line 315), `close_var_lc` (line 327). The paper proves these by induction on `lc` with two technical lemmas; this file takes the `lc_at` route that §3.8 names as the alternative;
   - substitution and opening: `subst_open` (line 346), `subst_open_var` (line 351), `subst_lc` (line 356), `open_lc` (line 372);
   - the paper error: `subst_as_close_open_false` (line 399) and the corrected `subst_as_close_open` (line 394).

   59 theorems, counting the per-constructor simp lemmas at the top.

3. `Reduction.lean`, 103 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Reduction.lean
Relations with cofinite rules and local-closure premises: full β `beta` (line 26) with `beta_regular` (line 34), `value` (line 43), call-by-value `cbv` (line 50), parallel reduction `para` (line 64), `beta_star` (line 84), `bigstep` (line 93). Compare the premises with the paper's rule of thumb in §4.5: one `lc` premise per term not already covered by another premise. 6 theorems.

4. `Env.lean`, 183 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Env.lean
The language-independent part: environments as association lists, generic in the bound type (`env`, line 34). Read the TLC notation next: `x ~ v` is `single` (line 39) and `E & F` is `concat` (line 42), defined as `F ++ E`, so `E & F & G` reads in the paper's order while the list head stays the newest binding. Then `dom` (line 48), `get` (line 53), `ok` (line 58), the rewriting lemmas `concat_single`, `concat_assoc`, `dom_concat` (lines 62–74), and the lemmas §6.1–§6.2 need: `get_weaken` (line 140), `ok_remove` (line 153), `get_mid` (line 166), `get_remove` (line 173). 21 theorems.

5. `Stlc.lean`, 146 lines
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/Stlc.lean
λ→ and its type soundness, in the paper's order: `typ` (line 34), `typing` (line 40), `typing_regular` (line 48) (§5.3); `typing_weaken_mid` (line 57) then `typing_weaken` (line 74) (§6.1); `typing_subst_mid` (line 79) then `typing_subst` (line 106) (§6.2); `preservation` (line 111) (§6.3); `progress` (line 129) (§6.4). In each abstraction case, look at the cofinite set chosen: `L ∪ dom (E & F & G)` for weakening, `L ∪ {z}` for substitution, exactly as §6.1 and §6.2 describe. 7 theorems.

6. `README.md`
/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/README.md
Build status, the paper error, the differences from the paper, and the sections not yet modeled.

## 3. TLC's locally nameless library (Rocq)

Read in import order; each file uses only the ones before it. The directory is `~/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/`.

1. `LibFset.v`
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibFset.v
Finite sets, the type of `vars` and `dom`. The Lean counterpart is Mathlib's `Finset`.

2. `LibVar.v`, 504 lines, 23 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibVar.v
Variables, `var_fresh`, and the freshness tactics. The Lean counterpart is `Atom`, `fresh` and `exists_fresh` in `Syntax.lean`.

3. `LibEnv.v`, 1,277 lines, 108 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibEnv.v
Environments: `concat` (`E & F := F ++ E`, line 105), `single` (`x ~ a`), `binds`, `dom`, `ok`, `map`. The Lean counterpart is `Env.lean`, with 16 lemmas.

4. `LibLN.v`, 252 lines, 2 lemmas
/home/milnes/.opam/default/.opam-switch/sources/coq-tlc.20260120/src/LibLN.v
Re-exports the two files above and adds the cofinite tactics `apply_fresh` and `pick_fresh`. The Lean model has no tactics; it picks fresh names with `exists_fresh` explicitly.

## 4. Mathlib

1. Mathlib `Finset` and `Finset.sup`
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Finset/Lattice/Fold.lean
`Finset.sup` and `Finset.le_sup`, which `fresh` and `fresh_not_mem` in `Syntax.lean` use.

## 5. Main results

| # | Theorem | File | Line | Paper |
| - | ------- | ---- | ---- | ----- |
| 1 | `close_open_var` | `Properties.lean` | 92 | §3.2 |
| 2 | `open_close_var` | `Properties.lean` | 315 | §3.2 |
| 3 | `lc_iff_lc_at` | `Properties.lean` | 264 | §3.3 |
| 4 | `lc_abs_iff_body` | `Properties.lean` | 277 | §3.4 |
| 5 | `subst_open_var` | `Properties.lean` | 351 | §3.5 |
| 6 | `subst_lc` | `Properties.lean` | 356 | §3.5 |
| 7 | `open_lc` | `Properties.lean` | 372 | §3.6 |
| 8 | `subst_intro` | `Properties.lean` | 156 | §3.7 |
| 9 | `subst_open` | `Properties.lean` | 346 | §3.7 |
| 10 | `close_var_rename` | `Properties.lean` | 206 | §3.7 |
| 11 | `subst_as_close_open_false` | `Properties.lean` | 399 | §3.7, paper error |
| 12 | `beta_regular` | `Reduction.lean` | 34 | §4.5 |
| 13 | `typing_regular` | `Stlc.lean` | 48 | §5.3 |
| 14 | `typing_weaken` | `Stlc.lean` | 74 | §6.1 |
| 15 | `typing_subst` | `Stlc.lean` | 106 | §6.2 |
| 16 | `preservation` | `Stlc.lean` | 111 | §6.3 |
| 17 | `progress` | `Stlc.lean` | 129 | §6.4 |
