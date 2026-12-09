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

`lake build` from a clean `.lake/build`: 18,303 jobs, 0 errors, 0 warnings, 0 `sorry`.
`#print axioms` for `preservation`, `progress`, `lc_iff_lc_at`, `close_var_rename` and
`para_regular`: `propext`, `Classical.choice`, `Quot.sound`.

```
cd /home/milnes/projects/StochasticLambdaCalculus/LocallyNameless && lake build
```

## Files

Each file opens with a table mapping the paper's definitions and lemmas to Lean names.

| # | File | Lines | Theorems | Paper sections | Contents |
| - | ---- | ----- | -------- | -------------- | -------- |
| 1 | `LocallyNameless/Syntax.lean` | 136 | 3 | §2.4, §3.1–§3.6 | `Atom := ℕ`, `fresh`, `trm`, `open_rec`, `t ^ u`, `close_rec`, `close_var`, `lc`, `lc_at`, `body`, `fv`, `closed`, `subst` |
| 2 | `LocallyNameless/Properties.lean` | 405 | 59 | §3.2–§3.8 | the 19 lemmas of §3 |
| 3 | `LocallyNameless/Reduction.lean` | 103 | 6 | §4.5, §5.1, §5.2 | `beta`, `value`, `cbv`, `para`, `beta_star`, `bigstep`, and a regularity lemma for each |
| 4 | `LocallyNameless/Env.lean` | 183 | 21 | §5.3 | environments `env β := List (Atom × β)`, TLC notation `x ~ v` and `E & F`, `dom`, `get`, `ok`, and the lemmas §6.1–§6.2 use |
| 5 | `LocallyNameless/Stlc.lean` | 146 | 7 | §5.3, §6.1–§6.4 | λ→: `typ`, `typing`, `typing_regular`, weakening, substitution, `preservation`, `progress` |
| | Total | 973 | 96 | | |

## Findings

| # | Paper statement | Finding | Lean |
| - | --------------- | ------- | ---- |
| 1 | subst as close open (§3.7): `[x → u] t = (\x t)^u`, stated with no hypothesis | False. Counterexample `t = bvar 0`: the left side is `bvar 0`, the right side is `u`. It holds under `lc t`. | `subst_as_close_open_false`; `subst_as_close_open` with `lc t` |
| 2 | subst intro (§3.7), footnote 1: holds without `lc u` | Confirmed; proved without `lc u`. | `subst_intro` |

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
| 6 | §6.7, §6.8 | β∗ under binders and confluence of β-reduction |
| 7 | §7 | lists of fresh atoms, multiple bindings, pattern matching, recursive bindings |
