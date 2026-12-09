# Locally nameless representation in Lean

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

A fresh Lean 4 model of Arthur Charguéraud, "The Locally Nameless Representation", Journal of
Automated Reasoning 49(3), 2012, written from the paper rather than ported from Rocq:

/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

It depends on Mathlib only, for `Finset`; it does not use CSLib's locally nameless library or
TLC. It shares the repository's dependency checkout (`packagesDir = "../.lake/packages"`) at
Mathlib `31ce06ea`, the revision CSLib `5d861be6` uses.

## Build status

`lake build` (2026-12-08, after the wave-1 merge): 18,331 jobs, 0 errors, 0 warnings, 0 `sorry`,
0 `axiom`. `#print axioms` for the 13 main theorems of Lambda, BigStep, STLC_Core and STLC_Exn
(`para_confluence`, `beta_star_confluence`, `beta_church_rosser`, `equivalence_result`,
`cbv_star_to_bigstep'`, `preservation_for_full_reduction`, `typing_to_etyping`,
`etyping_to_typing`, `cpssmall_characterization`, `soundness_of_cpssmall_soundness`,
`combined_deterministic_soundness_result`, `STLC_Exn.preservation_result`,
`STLC_Exn.progress_result`): `propext`, `Classical.choice`, `Quot.sound`. `ISK.para_diamond` and
`ISK.para_confluence` depend on no axioms. `subst_as_close_open_false`: `propext` only.

```
cd /home/milnes/projects/StochasticLambdaCalculus/LocallyNameless && lake build
```

## Files

The language-independent files carry the names of TLC's files (`LibVar.v`, `LibEnv.v`); the
language files live under `LocallyNameless/Models/<Family>/` and carry the names of Arthur's
files in `/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`.
Each file opens with a table mapping the paper's definitions and lemmas to Lean names.
Every declaration is in namespace `LN`; families with their own term syntax use a sub-namespace
(`LN.STLC_Exn`, `LN.ISK`). Theorem counts are `grep -cE '^(@[...] )?(theorem|lemma)'`.

| # | File | Lines | Theorems | Paper sections | Contents |
| - | ---- | ----- | -------- | -------------- | -------- |
| 1 | `LocallyNameless/LibVar.lean` | 64 | 4 | §2.4, §7.1 | `Atom := ℕ`, `fresh`, `fresh_not_mem`, `exists_fresh`; lists of fresh atoms `fresh_names`, `fresh_list` |
| 2 | `LocallyNameless/LibEnv.lean` | 330 | 45 | §5.3 | environments `env A := List (Atom × A)`, TLC notation `x ~ v` and `E & F`, `dom`, `get`, `ok`, the lemmas §6.1–§6.2 use; TLC's `binds`, `map`, `env_ind` and `binds`/`ok` inversion lemmas |
| 2a | `LocallyNameless/LibRelation.lean` | 63 | 0 | (Arthur's `Lambda_Definitions.v`) | relation combinators `star_`, `equiv_`, `iter_`, `simulated`, `confluence`, `church_rosser`, generic in the term type and its well-formedness predicate |
| 3 | `LocallyNameless/Models/Lambda/Lambda_Definitions.lean` | 102 | 1 | §2.4, §3.3–§3.4, §3.6, §4.5, §5.1, §5.2 | the trusted part: `trm`, `open_rec`, `t ^ u`, `lc`, `body`, `beta`, `value`, `cbv`, `beta_star` |
| 4 | `LocallyNameless/Models/Lambda/Lambda_Infrastructure.lean` | 618 | 55 | §3.2–§3.8, §4.5, §5.1, §5.2 | proof-only definitions `close_rec`, `close_var`, `lc_at`, `size`, `fv`, `closed`, `subst`, `para`; the 19 lemmas of §3; regularity; Arthur's `red_*` properties, `open_var_inj`, `close_var_spec`, `value_of_lc_abs`, `value_no_cbv` |
| 5 | `LocallyNameless/Models/Lambda/Lambda_ChurchRosser.lean` | 360 | 26 | §6.7–§6.8 | `para_confluence`, `para_iter_confluence`, `beta_star_confluence`, `beta_church_rosser` |
| 6 | `LocallyNameless/Models/BigStep/BigStep_Definitions.lean` | 62 | 1 | §5.2 | `bigstep`, `bigstep_regular`, `cbv_star`, `equivalence` |
| 7 | `LocallyNameless/Models/BigStep/BigStep_Infrastructure.lean` | 51 | 2 | | `cbv_star_regular`, `bigstep_lc_regular` |
| 8 | `LocallyNameless/Models/BigStep/BigStep_Equivalence.lean` | 222 | 17 | | `equivalence_result`: `bigstep t v ↔ cbv_star t v ∧ value v` |
| 9 | `LocallyNameless/Models/STLC_Core/STLC_Core_Definitions.lean` | 37 | 0 | §5.3 | λ→: `typ`, `typing` |
| 10 | `LocallyNameless/Models/STLC_Core/STLC_Core_Infrastructure.lean` | 87 | 5 | §5.3, §6.1–§6.2 | `typing_regular`, weakening, substitution |
| 11 | `LocallyNameless/Models/STLC_Core/STLC_Core_Soundness.lean` | 54 | 2 | §6.3–§6.4 | `preservation`, `progress` |
| 12 | `LocallyNameless/Models/STLC_Core/STLC_Core_FullBeta.lean` | 46 | 1 | | `preservation_for_full_reduction` |
| 13 | `LocallyNameless/Models/STLC_Core/STLC_Core_Adequacy.lean` | 165 | 12 | | `typing_to_etyping`, `etyping_to_typing` (cofinite ⇔ existential typing) |
| 14 | `LocallyNameless/Models/STLC_Core/STLC_Core_Safety.lean` | 232 | 10 | | `cpssmall` (defined; Arthur's `Parameter`), `cpssmall_characterization`, `combined_deterministic_soundness_result`, `soundness_of_cpssmall_soundness` |
| 15 | `LocallyNameless/Models/STLC_Exn/STLC_Exn_Definitions.lean` | 143 | 1 | | λ→ with `raise`/`catch`; exception atoms `atm` a type parameter (Arthur's `Parameter atm`) |
| 16 | `LocallyNameless/Models/STLC_Exn/STLC_Exn_Infrastructure.lean` | 235 | 16 | | `fv`, `subst`, the `subst_*` lemmas, regularity |
| 17 | `LocallyNameless/Models/STLC_Exn/STLC_Exn_Soundness.lean` | 155 | 5 | | `preservation_result`, `progress_result` |
| 18 | `LocallyNameless/Models/ISK/ISK_Confluence.lean` | 161 | 12 | | combinators I, S, K; `para_diamond`, `para_confluence` |
| | Total | 3,187 | 215 | | |

`STLC_Core` uses the terms, `value` and `cbv` of `Lambda`; unlike Arthur's
`STLC_Core_Definitions.v`, it does not redefine them.

## Models

One directory per language family of Arthur's `ln/`, 11 in all. Line counts of Arthur's files
are from `wc -l` at formalmetacoq commit `1308fc39`. Arthur's three omnisemantics proofs are not
modeled here; they are ported in
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/`.

| # | Directory | Status | Arthur's files to model (lines) | Not modeled here |
| - | --------- | ------ | ------------------------------- | ---------------- |
| 1 | `Models/Lambda/` | Files rows 3–5 | `Lambda_JAR_paper` (723) remains (out of scope) | |
| 2 | `Models/BigStep/` | Files rows 6–8; done | | |
| 3 | `Models/STLC_Core/` | Files rows 9–14; done | `_Light` (267), `_Tutorial` (956) out of scope (axioms) | |
| 4 | `Models/STLC_Data/` | `README.md` only | `STLC_Data_Definitions` (307), `_Infrastructure` (434), `_Soundness` (161) | |
| 5 | `Models/STLC_Exn/` | Files rows 15–17; done | | |
| 6 | `Models/STLC_Ref/` | `README.md` only | `STLC_Ref_Definitions` (274), `_Infrastructure` (251), `_Soundness_Common` (85), `_Soundness_Small` (138) | `_Soundness_OmniBig` (311), `_Soundness_OmniSmall` (196): in `omnisemantics/Omnisemantics/Models/STLC/` |
| 7 | `Models/Fsub/` | `README.md` only | `Fsub_Definitions` (264), `_Infrastructure` (842), `_Part1A` (451), `_Soundness` (373) | `_Soundness_OmniSmall` (109): in `omnisemantics/Omnisemantics/Models/Fsub/` |
| 8 | `Models/CPS/` | `README.md` only | `CPS_Definitions` (193), `_Infrastructure` (489), `_Correctness` (231) | |
| 9 | `Models/ML/` | `README.md` only | `ML_Definitions` (705), `_Infrastructure` (968), `_Soundness` (500) | |
| 10 | `Models/CoC/` | `README.md` only | `CoC_Definitions` (234), `_Infrastructure` (583), `_BetaStar` (172), `_Conversion` (124), `_ChurchRosser` (285), `_Preservation` (374) | |
| 11 | `Models/ISK/` | Files row 18; done | | |

## Findings

| # | Paper statement | Finding | Lean |
| - | --------------- | ------- | ---- |
| 1 | subst as close open (§3.7): `[x → u] t = (\x t)^u`, stated with no hypothesis | False. Counterexample `t = bvar 0`: the left side is `bvar 0`, the right side is `u`. It holds under `lc t`. | `subst_as_close_open_false`; `subst_as_close_open` with `lc t` |
| 2 | subst intro (§3.7), footnote 1: holds without `lc u` | Confirmed; proved without `lc u`. | `subst_intro` |
| 3 | Arthur's `STLC_Core_Safety.v` assumes `Parameter cpssmall` and its characterization | Removed: `cpssmall` is an inductive judgment and the characterization is a theorem. | `cpssmall_characterization` |
| 4 | Arthur's `red_all_to_through` (`Lambda_Infrastructure.v`) and `beta_reds_to_reds` (`BigStep_Equivalence.v`) | One hypothesis of each is unused (`red_regular R`; `value v`); kept, prefixed `_`, to match Arthur's statements. | `red_all_to_through`, `cbv_bigstep_to_bigstep` |
| 5 | Arthur's `BigStep_*.v` reuse the names `beta`, `beta_star` for call-by-value reduction | Renamed to `cbv`, `cbv_star`; `beta` here is full β (paper §4.5). | `BigStep_Definitions.lean` |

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
| 4 | §5.4, §6.5 | System F<: and transitivity of subtyping |
| 5 | §5.5, §6.9 | CPS transformation and its properties |
| 6 | §7 | lists of fresh atoms, multiple bindings, pattern matching, recursive bindings |
