# Locally nameless representation in Lean

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

A fresh Lean 4 model of Arthur Charguéraud, "The Locally Nameless Representation", Journal of
Automated Reasoning 49(3), 2012, written from the paper rather than ported from Rocq:

/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

The 2012 article is the journal follow-up of B. Aydemir, A. Charguéraud, B. C. Pierce, R. Pollack,
and S. Weirich, "Engineering Formal Metatheory", POPL 2008, which introduced the locally nameless
representation with cofinite quantification. In the Rocq development, the Lambda, Fsub, STLC_Core,
STLC_Exn, STLC_Data, STLC_Ref, CoC, and ML files are dated March–July 2007 and come from that
work; the Fsub and STLC_Core files are headed "Brian Aydemir & Arthur Charguéraud". The CPS, ISK,
and BigStep files are dated 2009. `STLC_Core_Safety.v` (2021), `Fsub_Definitions.v`, and the
STLC_Ref soundness files (2023) are later rewrites.

It depends on Mathlib only, for `Finset`; it does not use CSLib's locally nameless library or
TLC. It shares the repository's dependency checkout (`packagesDir = "../.lake/packages"`) at
Mathlib `31ce06ea`, the revision CSLib `5d861be6` uses.

## Build status

`lake build` (2026-12-10, after all 11 families, the library consolidation, and the Rocq-name and attribution changes): 18,381
jobs, 0 errors, 0 warnings, 0 `sorry`, 0 `axiom`. `#print axioms` for 23 main theorems across the 11
families (`beta_church_rosser`, `BigStep.equivalence_result`, `STLC_Core.cpssmall_characterization`, and
`preservation_result`/`progress_result`, `cps_correctness`, `sub_transitivity`, `sub_narrowing`,
`church_rosser_beta`, `subject_reduction_result`, `subject_reduction_star_result`,
`typing_stability` in their family namespaces): `propext`, `Classical.choice`, `Quot.sound`.
`ISK.para_diamond` depends on no axioms. `subst_as_close_open_false`: `propext` only.

```
cd /home/milnes/projects/StochasticLambdaCalculus/LocallyNameless && lake build
```

## Files

The language-independent files carry the names of TLC's files (`LibVar.v`, `LibEnv.v`); the
language files live under `LocallyNameless/Models/<Family>/` and carry the names of the files of
Charguéraud's Rocq development in `/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`.
Each file opens with a table mapping the paper's definitions and lemmas to Lean names.
Every declaration is in namespace `LN`; families with their own term syntax use a sub-namespace
(`LN.<Family>`). Per-file counts are in each `Models/<Family>/README.md`. Theorem counts are `grep -cE '^(@[...] )?(theorem|lemma)'`.

| # | File or directory | Files | Lines | Theorems | Paper sections | Contents |
| - | ----------------- | ----- | ----- | -------- | -------------- | -------- |
| 1 | `LocallyNameless/LibVar.lean` | 1 | 137 | 16 | §2.4, §7.1 | `Atom := ℕ`, `fresh`, `exists_fresh`; lists of fresh atoms `fresh_names`, `fresh_list` and TLC's `fresh_*` lemmas |
| 2 | `LocallyNameless/LibEnv.lean` | 1 | 451 | 56 | §5.3 | environments `env A`, TLC notation `x ~ v`, `E & F`; `dom`, `get`, `ok`, `binds`, `map`, `extends`, `singles`, `iter_push`, and TLC-named lemmas |
| 3 | `LocallyNameless/LibList.lean` | 1 | 33 | 1 |  | `list_for_n` (TLC), `list_for_n_concat` |
| 4 | `LocallyNameless/LibRelation.lean` | 1 | 64 | 0 |  | `star_`, `equiv_`, `iter_`, `simulated`, `confluence`, `church_rosser`, generic in the term type and a well-formedness predicate |
| 5 | `LocallyNameless/LibLN.lean` | 1 | 92 | 0 |  | TLC `LibLN.v` tactics: `gather_vars` (`HasFv`), `pick_fresh`, `apply_fresh`, `notin_solve` |
| 6 | `LocallyNameless/Models/Lambda/` | 3 | 1,122 | 86 | §2.4–§4.5, §5.1–§5.2, §6.7–§6.8 | pure λ-calculus: terms, opening, closing, `term` (paper: `lc`), substitution, the §3 lemmas, parallel reduction, Church–Rosser |
| 7 | `LocallyNameless/Models/BigStep/` | 3 | 363 | 21 | §5.2 | big-step ⇔ call-by-value small-step (`LN.BigStep.equivalence_result`, the Rocq names) |
| 8 | `LocallyNameless/Models/STLC_Core/` | 6 | 648 | 31 | §5.3, §6.1–§6.4 | λ→: typing, weakening, substitution, preservation, progress; full-β preservation; cofinite ⇔ existential typing; safety, `cpssmall` |
| 9 | `LocallyNameless/Models/STLC_Exn/` | 3 | 541 | 22 |  | λ→ with exceptions (own syntax) |
| 10 | `LocallyNameless/Models/STLC_Data/` | 3 | 1,068 | 37 | §7 | λ→ with datatypes and pattern matching; multiple binders |
| 11 | `LocallyNameless/Models/STLC_Ref/` | 4 | 881 | 24 |  | λ→ with references and a store |
| 12 | `LocallyNameless/Models/CPS/` | 3 | 938 | 59 | §5.5, §6.9 | CPS transformation and `cps_correctness` |
| 13 | `LocallyNameless/Models/Fsub/` | 4 | 1,954 | 88 | §5.4, §6.5 | System F<:, POPLmark 1A, preservation, progress |
| 14 | `LocallyNameless/Models/CoC/` | 6 | 1,887 | 106 |  | Calculus of Constructions: Church–Rosser, conversion inversions, subject reduction |
| 15 | `LocallyNameless/Models/ML/` | 3 | 2,287 | 87 | §7 | mini-ML: patterns, `let`, recursion, references, exceptions; preservation, progress |
| 16 | `LocallyNameless/Models/ISK/` | 1 | 161 | 12 |  | I, S, K combinators: diamond of parallel reduction |
| | Total | 44 | 12,627 | 646 | | |

`STLC_Core` uses the terms, `value` and `cbv` of `Lambda`; unlike `STLC_Core_Definitions.v`
in the Rocq development, it does not redefine them.

## Models

One directory per language family of `ln/` in the Rocq development, 11 in all. Line counts of
the Rocq files are from `wc -l` at formalmetacoq commit `1308fc39`. The three omnisemantics
proofs of the Rocq development are not
modeled here; they are ported in
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/`.

| # | Directory | Status (Rocq lemmas proved) | Remaining | Not modeled here |
| - | --------- | ------ | ------------------------------- | ---------------- |
| 1 | `Models/Lambda/` | done: 25 of 25 lemmas of `Lambda_ChurchRosser` | | `Lambda_JAR_paper` (723): the paper's appendix |
| 2 | `Models/BigStep/` | done: 32 of 32 | | |
| 3 | `Models/STLC_Core/` | done: 19 of 19, plus `cpssmall` defined | | `_Light` (267), `_Tutorial` (956): contain axioms |
| 4 | `Models/STLC_Data/` | done: 32 of 32 | | |
| 5 | `Models/STLC_Exn/` | done: 19 of 19 | | |
| 6 | `Models/STLC_Ref/` | done: 21 of 21 | | `_Soundness_OmniBig` (311), `_Soundness_OmniSmall` (196): in `omnisemantics/Omnisemantics/Models/STLC/` |
| 7 | `Models/Fsub/` | done: 83 of 83 | | `_Soundness_OmniSmall` (109): in `omnisemantics/Omnisemantics/Models/Fsub/` |
| 8 | `Models/CPS/` | done: 45 of 45 | | |
| 9 | `Models/ML/` | done: 82 of 82, including `typing_stability`, `Admitted` in the Rocq development | | |
| 10 | `Models/CoC/` | done: 92 of 92 | | |
| 11 | `Models/ISK/` | done: 11 of 11 | | |

## Comparison with CSLib

CSLib (`5d861be6`, `Cslib/Languages/LambdaCalculus/LocallyNameless/`, in
`/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/`) is the other locally
nameless development in Lean. Counts are `wc -l` and the regex
`^(@[...] )?(private )?(theorem|lemma)`; measured 2026-12-10.

| # | Measure | CSLib | This project |
| - | ------- | ----- | ------------ |
| 1 | Files | 28 | 44 |
| 2 | Lines | 4,515 | 12,627 |
| 3 | Theorems and lemmas | 321 | 646 |
| 4 | Rocq development's 11 families covered | 3, in part | 11 (all 461 in-scope lemmas) |

Coverage of the Rocq development's families:

| # | Rocq family | CSLib | This project |
| - | ----------- | ----- | ------------ |
| 1 | Lambda (Church–Rosser) | `Untyped/FullBetaConfluence.lean`: `parallel_diamond`, by parallel reduction | `Lambda_ChurchRosser.lean` |
| 2 | BigStep (big-step ⇔ call-by-value) | no | yes |
| 3 | STLC_Core | `Stlc/Safety.lean`: `preservation`, `progress` (for full β); no Adequacy, no Safety/`cpssmall` | all files |
| 4 | STLC_Exn, STLC_Data, STLC_Ref | no | yes |
| 5 | CPS | no | yes |
| 6 | Fsub | `Fsub/`: `Sub.trans`, `Sub.narrow`, preservation, progress (call-by-value); no standalone Part1A | yes, including `Fsub_Part1A` |
| 7 | CoC | no | yes |
| 8 | ML | no | yes, including `typing_stability` (`Admitted` in the Rocq development) |
| 9 | ISK | no | yes |

Results in CSLib that neither the Rocq development nor this project has: η-reduction and its confluence
(`FullEta`, `FullEtaConfluence`), βη confluence (`confluent_beta_eta`), call-by-name reduction
(`CallByName`), the standardization theorem (`Standard.standardization`) and leftmost
normalization (`Leftmost.normalization`), strong normalization (untyped helper lemmas;
`strong_norm` for STLC by saturated sets), and multi-substitution and multiple application
(`MultiSubst`, `MultiApp`; the paper's §3.5 describes multi-substitution without defining it).

Differences in design:

| # | Aspect | CSLib | This project |
| - | ------ | ----- | ------------ |
| 1 | Organization and names | by topic (`Untyped`, `Stlc`, `Fsub`); its own names (`Term`, `LC`, `FullBeta`, `Typing.preservation`) | the Rocq development's 11 families, file names and lemma names, kept even where a descriptive name would read better (for example `red_out` for "an `R` step is preserved by substituting a locally closed term"); each file's header table maps Rocq name → Lean name |
| 2 | Atoms | generic `Term (Var : Type u)`; fresh names from the class `HasFresh Var` (`fresh : Finset α → α`, `fresh_notMem`) | `Atom := ℕ`, `fresh L := L.sup id + 1` |
| 3 | Trusted part | not separated | the Rocq development's `_Definitions` (trusted) / `_Infrastructure` (proofs only) split |
| 4 | Automation | `grind`: 548 uses in the 28 files | no `grind`, no custom tactics; each `apply_fresh` of the Rocq development is an explicit `exists_fresh` on a written-out finite set |
| 5 | Closures of relations | Mathlib `Relation.ReflTransGen` | `LibRelation.star_ wf R`, whose reflexive rule has the Rocq development's well-formedness premise |
| 6 | Environments | `Context` with class interfaces (`HasWellFormed`, …) | TLC's `LibEnv`: `E & x ~ v`, `binds`, `ok`, `extends`, under TLC's names |
| 7 | Source | its own development | the paper first (Lambda, STLC_Core), then the Rocq development; the paper's §3.7 error recorded as `subst_as_close_open_false` |
| 8 | Repetition across languages | a separate `Term` for `Untyped` and for `Fsub`; no generic syntax | a separate `trm` per family; no generic syntax; copying measured at 43–89% of infrastructure declarations (STLC_Data, STLC_Exn, STLC_Ref READMEs) |

## Findings

| # | Paper statement | Finding | Lean |
| - | --------------- | ------- | ---- |
| 1 | subst as close open (§3.7): `[x → u] t = (\x t)^u`, stated with no hypothesis | False. Counterexample `t = bvar 0`: the left side is `bvar 0`, the right side is `u`. It holds under `lc t`. | `subst_as_close_open_false`; `subst_as_close_open` with `lc t` |
| 2 | subst intro (§3.7), footnote 1: holds without `lc u` | Confirmed; proved without `lc u`. | `subst_intro` |
| 3 | The Rocq file `STLC_Core_Safety.v` assumes `Parameter cpssmall` and its characterization | Removed: `cpssmall` is an inductive judgment and the characterization is a theorem. | `cpssmall_characterization` |
| 4 | The Rocq lemmas `red_all_to_through` (`Lambda_Infrastructure.v`) and `beta_reds_to_reds` (`BigStep_Equivalence.v`) | One hypothesis of each is unused (`red_regular R`; `value v`); kept, prefixed `_`, to match the Rocq statements. | `red_all_to_through`, `BigStep.beta_reds_to_reds` |
| 5 | The Rocq files `BigStep_*.v` reuse the names `beta`, `beta_star` for call-by-value reduction | Kept: the family is in `namespace LN.BigStep`, where `beta` is an `abbrev` of the paper's `cbv`; Lambda's `LN.beta` is full β (paper §4.5). | `BigStep_Definitions.lean` |
| 6 | The Rocq file `ML_Soundness.v` ends `typing_stability` with `Admitted` ("COQBUG") | True; proved by a 19-case induction on typing, so ML preservation has no unproved dependency. | `LN.ML.typing_stability` |
| 7 | The Rocq declarations `Parameter typ_exn` and `typ_exn_fresh` (`ML_Definitions.v`), `Parameter atm` (`STLC_Exn_Definitions.v`) | Became a parameter (`typ_exn`, `atm`) and a hypothesis (`typ_fv typ_exn = ∅`, needed only for preservation). | `LN.ML.preservation_result`, `LN.STLC_Exn` |
| 8 | `close_var_fresh_ind` in a comment of `CPS_Infrastructure.v` ("todo: prove and use") | Proved at every level and used. | `LN.CPS.close_var_fresh_ind` |
| 9 | All 461 in-scope Rocq lemmas | None is false as stated; several have unused hypotheses (`term u` in every `subst_intro`; listed in the family READMEs). | |
| 10 | Names | Every name declared in an in-scope Rocq file exists in the Lean family under the same name, except `open` (a Lean keyword), `relation` (Mathlib-style `Relation`), `fullred`/`fullred_regular` (identical to `beta`/`beta_regular`), and `open_rec_term_core`/`close_var_rec_open` (replaced by the `lc_at` route). The paper's names are `alias`es or `abbrev`s (`lc`, `open_lc`, `close_var_lc`, `bigstep`, …). Plan: `/home/milnes/projects/StochasticLambdaCalculus/plans/LocallyNameless-Rocq-Names.md`. | |

## Differences from the paper

| # | Paper | Lean | Reason |
| - | ----- | ---- | ------ |
| 1 | §3.8 proves open close var, close var lc, open rec lc by induction on `lc` with two technical lemmas | proved by structural induction on `lc_at k`, after `lc_iff_lc_at` | §3.8 names this as the alternative; it needs no technical lemmas |
| 2 | superscript `t^u`, `t^x` | `t ^ u`, `t ^ fvar x`, through `instance : HPow trm trm trm` | `^^` is Boolean `xor` in Lean; `open` is a keyword |
| 3 | environments grow to the right: `E, F, G`, `E, x : T` | TLC notation `E & F & G`, `E & x ~ T`; internally the lists `G ++ F ++ E`, `(x, T) :: E` | `E & F := F ++ E` keeps the paper's left-to-right order; the list head is the newest binding, and `E, x : T` is `(x, T) :: E`, as the paper says |
| 4 | `(x : T) ∈ E` | `get x E = some T` | `get` returns the most recent binding; under `ok` it is the only one |
| 5 | atomic types `A` | `typ.base n`, `n : ℕ` | |

## Not yet modeled

| # | Section | Topic |
| - | ------- | ----- |
| 1 | §2.1–§2.3 | named, locally named, and de Bruijn representations (motivation only) |
| 2 | §3.5 | multi-substitution (described, not defined, in the paper) |
| 3 | §4.3, §6.6 | introduction lemma and renaming lemma (`typing-abs-intro`, `typing rename`) |
