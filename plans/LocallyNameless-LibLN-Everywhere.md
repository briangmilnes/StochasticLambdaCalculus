# Plan: use the LibLN tactics in every LocallyNameless family

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: DONE (2026-12-10). Phases 0–6 complete. `lake build`: 18,381 jobs, 0 errors, 0 warnings,
0 `sorry` (all 45 LocallyNameless modules rebuilt from scratch). The LibLN tactics are now called at
134 places in 9 families, up from 10 places in 1 family. 31 grep-visible hand-written sites remain,
down from 151. The theorem dump is identical (649 = 646 theorems + 3 aliases), and axioms are
unchanged. Not committed; it will not be until the user asks.

Phase 7 DONE (2026-12-10): `pick_fresh x from e₁, …, eₙ`, `apply_fresh R as y f` and
`exists_fresh` added to `LibLN.lean`. 17 more sites converted (LibLN calls 134 → 151); 18
grep-visible hand-written sites remain, down from 31. `lake build`: 18,381 jobs, 0 errors,
0 warnings, 0 `sorry`. Theorem dump identical; axioms unchanged. See "Phase 7 results" at the end.

## Goal

Every fresh-name site in `LocallyNameless/LocallyNameless/Models/` uses the LibLN tactics
(`pick_fresh`, `apply_fresh`, `notin_solve`, and a new `pick_freshes`) where they apply. Today
only `Models/Lambda/Lambda_ChurchRosser.lean` does (11 sites). Theorem statements do not change;
only proofs and the `HasFv` instances do.

## Measurements before (2026-12-10, grep, approximate)

| # | Family | `exists_fresh` by hand | cofinite rule with explicit `L ∪ …` | `simp … Finset.mem_union` side goals | multi-binder `fresh_names`/`fresh_list` |
| - | ------ | ---------------------- | ----------------------------------- | ------------------------------------ | --------------------------------------- |
| 1 | Lambda (Definitions, Infrastructure) | 3 | 1 | 1 | 0 |
| 2 | BigStep | 1 | 0 | 0 | 0 |
| 3 | STLC_Core | 6 | 3 | 11 | 0 |
| 4 | STLC_Exn | 4 | 3 | 5 | 0 |
| 5 | STLC_Data | 8 | 9 | 0 | 39 |
| 6 | STLC_Ref | 5 | 3 | 5 | 0 |
| 7 | CPS | 6 | 2 | 7 | 0 |
| 8 | Fsub | 13 | 19 | 28 | 0 |
| 9 | CoC | 20 | 17 | 45 | 0 |
| 10 | ML | 15 | 10 | 13 | 42 |
| 11 | ISK | 0 | 0 | 0 | 0 |
| | Total | 81 | 67 | 115 | 81 |

Phase 0 replaces these with exact counts and per-family line counts.

## Phases

| # | Phase | Files | Check |
| - | ----- | ----- | ----- |
| 0 | Baseline: exact site counts per file; line counts; a dump of every theorem's name and type (`#check`-style, from a scratch Lean file or `Lean.Environment` traversal) to compare at the end | none changed | dump saved in scratchpad |
| 1 | LibLN: move `instance : HasFv trm` from `Lambda_ChurchRosser.lean` to `Lambda_Infrastructure.lean`; add `pick_freshes n xs` (fresh list of `n` atoms avoiding the gathered set, using `fresh_names`/`fresh_list` of `LibVar`); add `HasFv` handling of `List Atom` locals if needed; test on 2 STLC_Data sites | `LibLN.lean`, Lambda | build |
| 2 | Lambda (rest), BigStep, STLC_Core | 3 families | build |
| 3 | STLC_Exn, STLC_Data, STLC_Ref, CPS: one `HasFv` instance per syntax | 4 families | build |
| 4 | Fsub (instances for `trm` and `typ`), CoC, ML | 3 families | build |
| 5 | Docs: family READMEs (line counts), `LocallyNameless/README.md` Files table and LibLN row, regenerate `ReadingOrder.md` with `LocallyNameless/scripts/ro.py` | docs | 54 entries, same order |
| 6 | Final audit | all | acceptance criteria |

Phases 2–4 touch disjoint files and may run in parallel after phase 1.

## Rules

1. Lean edits with the Edit tool only; no regex or script rewriting of `.lean` files.
2. Do not change any theorem statement, name, or `def`/`inductive`. Only proof bodies and the new
   `HasFv` instances.
3. A site stays hand-written when converting it would make the proof longer or less clear, e.g.
   when a later step depends on the exact shape of a chosen `L` (such as `L ∪ {x}` destructed by
   membership). Each such site is listed with its reason in the "Left by hand" table below.
4. Comments that describe the Rocq proof as using `pick_fresh` etc. may now be updated to say the
   Lean proof does too.
5. Do not commit or push.

## Acceptance criteria

1. `lake build`: 18,381 jobs (or the new job count, stated), 0 errors, 0 warnings, 0 `sorry`.
2. Theorem name/type dump identical to phase 0's: 646 theorems, same statements.
3. `#print axioms` on the 15 main theorems unchanged (`propext`, `Classical.choice`,
   `Quot.sound`; `LN.ISK.para_diamond` none).
4. Exact before/after counts per family of: hand-written sites, converted sites, sites left by
   hand; and lines per file before/after.
5. `ReadingOrder.md` regenerated: 54 entries, same order.

## Results

### Method

The measurement script `counts.sh` (scratchpad, `libln/`) greps `Models/*/*.lean`. It skips lines
with backticks and `--` comments. A **hand-written site** is one of these lines:

- a call of `exists_fresh`;
- a call of `exists_fresh_names`, `exists_fresh_names_two` or `fresh_list`;
- a rule applied to an explicit `(… ∪ …)` set.

Two `def` lines in `ML_Infrastructure.lean` (`typ_fv_list`, `trm_fv_list`) match the last pattern
and are subtracted from both counts. A **LibLN call** is one use of `pick_fresh`, `apply_fresh` or
`pick_freshes`. "Converted" is LibLN calls after minus LibLN calls before.

The theorem dump is `libln/dump.lean`. It iterates `(← getEnv).constants` over modules under
`LocallyNameless.` and keeps theorem constants with declaration ranges. Each entry records the name,
the module, `Expr.hash` of the type and the pretty-printed type. The files are
`before_user.txt` and `after_user.txt`; `*_all.txt` holds all theorem constants.

### Per family

| # | Family | Lines before | Lines after | Hand-written before | Hand-written after | LibLN calls before | LibLN calls after | Converted |
| - | ------ | ------------ | ----------- | ------------------- | ------------------ | ------------------ | ----------------- | --------- |
| 1 | Lambda | 1,122 | 1,123 | 4 | 0 | 10 | 14 | 4 |
| 2 | BigStep | 363 | 363 | 0 | 0 | 0 | 0 | 0 |
| 3 | STLC_Core | 648 | 643 | 10 | 1 | 0 | 9 | 9 |
| 4 | STLC_Exn | 541 | 544 | 7 | 0 | 0 | 7 | 7 |
| 5 | STLC_Data | 1,068 | 1,071 | 16 | 7 | 0 | 9 | 9 |
| 6 | STLC_Ref | 881 | 884 | 8 | 1 | 0 | 7 | 7 |
| 7 | CPS | 938 | 940 | 7 | 3 | 0 | 4 | 4 |
| 8 | Fsub | 1,954 | 1,956 | 34 | 0 | 0 | 34 | 34 |
| 9 | CoC | 1,887 | 1,869 | 40 | 5 | 0 | 37 | 37 |
| 10 | ML | 2,287 | 2,296 | 25 | 14 | 0 | 13 | 13 |
| 11 | ISK | 161 | 161 | 0 | 0 | 0 | 0 | 0 |
| | Total (Models) | 11,850 | 11,850 | 151 | 31 | 10 | 134 | 124 |

`LibLN.lean` grew from 92 to 118 lines. The whole project grew from 12,627 to 12,653 lines.

Two other counts moved:

- Lines with `Finset.mem_union` (side goals written by hand): 192 → 93.
- `notin_solve` uses: 21 → 226.

### LibLN additions

1. `pick_freshes n xs` (TLC `pick_freshes`). It introduces `xs : List Atom` and
   `Fr : fresh_names S n xs`, where `S` is the gathered set; the proof term is
   `exists_fresh_names S n`. `n` is parsed as `term:max`, so an application needs parentheses:
   `pick_freshes (pat_arity p) xs`.
2. `fresh_solve` (TLC `fresh_solve`). It proves `fresh_names A n xs` from
   `Fr : fresh_names S n xs` by `fresh_names_mono`, unfolding union, singleton, `insert` and `dom`.
3. Two fixes to `notin_solve`:
   - It now has `false_or`, `or_false` and `or_self`. Before, it failed on every goal `x ∉ A ∪ B`
     with two or more parts; three agents observed this independently.
   - It now unfolds `dom_concat`, `dom_single`, `dom_cons`, `dom_map` and `Finset.mem_insert`, so it
     proves `x ∉ dom (E & F & G)`.
4. `instance : HasFv trm` for the Lambda terms moved from `Lambda_ChurchRosser.lean` to
   `Lambda_Infrastructure.lean`, which now imports `LibLN`.
5. New `HasFv` instances:

   | # | Family | Instances |
   | - | ------ | --------- |
   | 1 | STLC_Exn | `trm` |
   | 2 | STLC_Ref | `trm` |
   | 3 | STLC_Data | `trm`, `List trm` (`fv_list`) |
   | 4 | CPS | `trm` |
   | 5 | Fsub | `typ` (`fv_tt`), `trm` (`fv_te ∪ fv_ee`) |
   | 6 | Fsub_Part1A | its own `typ` |
   | 7 | CoC | `trm` |
   | 8 | ML | `typ`, `List typ`, `sch`, `trm`, `List trm`, `env sch` (`dom ∪ env_fv`), `phi` (`dom ∪ phi_fv`) |

   The ML `env sch` and `phi` instances are declared after the generic `env A` instance, so
   instance resolution prefers them.

A pattern recurs at many sites. When the cofinite premise of a rule is not its first premise
(`wft.all`, `sub.all`, `lc.match`, `typing.prod` and others), the proof uses
`apply_fresh (rule · h1 · h2) as x`.

### Acceptance criteria

1. `lake build`: 18,381 jobs, 0 errors, 0 warnings, 0 `sorry`. The last run rebuilt all 45
   `LocallyNameless` modules from scratch; log at `libln/final_build.log`. No `axiom` declaration
   exists.
2. Theorem dump: 649 entries before, 649 after, `diff` empty. The entries are 646 theorems by the
   README regex plus 3 aliases (`close_var_lc`, `open_lc`, `subst_intro'`). Names, modules,
   `Expr.hash` of every type and the pretty-printed types are identical. Among all theorem
   constants, the non-internal ones are also identical. The internal auxiliary theorems
   (`isInternalDetail`, e.g. `proof_N`) changed from 1,565 to 1,762; these are generated from
   proof bodies.
3. `#print axioms` on the 15 main theorems (`axioms4.lean`): 14 give
   `[propext, Classical.choice, Quot.sound]`, and `LN.ISK.para_diamond` gives none. This is
   unchanged.
4. Counts per family: table above. The left-by-hand sites are listed below.
5. `ReadingOrder.md` was regenerated by `python3 LocallyNameless/scripts/ro.py`, run from
   `StochasticLambdaCalculus/`. It still has 54 numbered entries, and the titles are in the same
   order as at HEAD. Line counts and line numbers were recomputed (80 lines changed). The date
   sentence in `scripts/ro_template.md` now reads 2026-12-10.

### Docs

- Family READMEs: per-file line counts and totals are set to `wc -l`. Five READMEs (CoC, ML,
  STLC_Data, STLC_Exn, STLC_Ref) had stale counts for their `_Definitions` files before this plan.
- Prose that said "no custom tactics" was corrected in the Fsub, STLC_Data and STLC_Ref READMEs and
  in the file header tables.
- `README.md`:
  - Files table: line counts, the LibLN row and the total (12,653).
  - CSLib comparison: line count (12,653) and the "Automation" row.
  - Build-status sentence.

## Left by hand

State after phase 7: the 18 grep-visible sites, followed by 4 sites the grep does not see. Row
numbers are those of the phase 6 table (38 rows); the 16 rows phase 7 converted (4, 6, 7, 8,
10–12, 15, 16, 22, 26, 27, 30, 34, 36, 37) are omitted. Line numbers are in the final files.

| # | File:line | Reason |
| - | --------- | ------ |
| 1 | `STLC_Core/STLC_Core_Adequacy.lean:152` | one-line `typing.abs (dom E ∪ fv t1) fun y hy => typing_rename ih hx hy`; `apply_fresh` makes it 2 lines and `typing_rename` takes exactly this set |
| 2 | `STLC_Ref/STLC_Ref_Soundness_Small.lean:144` | `exists_fresh (dom mu)` picks a store location, not a bound variable; the Rocq proof also uses `var_fresh (dom mu)` |
| 3 | `STLC_Data/STLC_Data_Infrastructure.lean:194` | `exists_fresh_names_two L`: the proof needs the `[x, f]` shape |
| 5 | `STLC_Data/STLC_Data_Infrastructure.lean:489` | `[x, f]` shape, as row 3 |
| 9 | `STLC_Data/STLC_Data_Soundness.lean:200` | `exists_fresh_names_two`: `[x, f]` shape, with `fresh_names` of `fv_list [t2, fix t0]`; `pick_freshes 2 xs` gives a list `xs`, not `[x, f]` |
| 13 | `CoC/CoC_Infrastructure.lean:174` | `exists_fresh L` is minimal; `pick_fresh` plus `notin_solve` adds a line |
| 14 | `CoC/CoC_Infrastructure.lean:179` | as row 13 |
| 17 | `CoC/CoC_ChurchRosser.lean:217` | `para.red (fv t2x ∪ fv u1) … (fun y _ => …)`: the premise ignores the freshness hypothesis, so the set is not used as a fresh-name source |
| 18 | `ML/ML_Infrastructure.lean:344` | `exists_fresh L` is minimal |
| 19 | `ML/ML_Infrastructure.lean:349` | `exists_fresh_names_two L`: `[x, f]` shape |
| 20 | `ML/ML_Infrastructure.lean:354` | `exists_fresh L` is minimal |
| 21 | `ML/ML_Infrastructure.lean:360` | `exists_fresh_names L (pat_arity p)` is minimal |
| 23 | `ML/ML_Infrastructure.lean:862` | `exists_fresh L` is minimal |
| 24 | `ML/ML_Infrastructure.lean:866` | `[x, f]` shape |
| 25 | `ML/ML_Infrastructure.lean:871` | `exists_fresh L2` is minimal |
| 28 | `ML/ML_Soundness.lean:451` | `exists_fresh_names L1 _` is minimal |
| 29 | `ML/ML_Soundness.lean:533` | `pick_fresh x from [t1]` was tried (as row 30, which converted): both `notin_solve` calls fail with "maximum recursion depth has been reached" in `simp_all` in this context (preservation, `let` case) |
| 31 | `ML/ML_Soundness.lean:571` | `exists_fresh_names_two`: `[x, f]` shape, as row 9 |
| 32 | `STLC_Data/STLC_Data_Infrastructure.lean:187` | `fresh_names_one.2 (fresh_not_mem L)` is shorter than `pick_fresh` plus `notin_solve` |
| 33 | `STLC_Data/STLC_Data_Infrastructure.lean:486` | as row 32 |
| 35 | `CPS/CPS_Infrastructure.lean:308` | `close_var_body`: witness `{x}`. `exists_fresh` would gather `fv t` too, and the `induction h` on `h : lc t` that follows would then generalize the freshness hypothesis and change the induction hypothesis; the CoC copy (`CoC_Infrastructure.lean:394`) is the same |
| 38 | `ML/ML_Soundness.lean:105` | `typing.let` with two cofinite sets, `L2` passed through unchanged; the Rocq proof also names `L1 \u \{Z}` |

Not counted as fresh-name sites:

- 5 CoC existential witnesses such as `⟨…, L1 ∪ L2, …⟩` (6 before phase 7; `body_subst` in
  `CoC_Infrastructure.lean` now uses `exists_fresh as y`). The rest are components of an
  anonymous-constructor tuple, not a goal `∃ L, …`, so `exists_fresh` would need a separate
  `refine` and add a line. Their side goals use `notin_solve`. The same holds for
  `Fsub_Soundness.lean:391`.
- 17 Fsub rule applications that reuse the induction hypothesis's own `L` with no new freshness
  condition. Examples are `wft.all L … fun Y hY => ih2 Y hY …` and `typing.tabs L`.
- 2 Fsub inversion lemmas (`typing_inv_abs`, `typing_inv_tabs`) whose `L` is the witness of an `∃`
  in the statement.

## Phase 7 (added 2026-12-10): three more LibLN tactics

Requested by the user after phases 0–6. Each tactic is a Lean counterpart of a TLC `LibLN.v`
tactic, and each one converts sites now in the "Left by hand" table.

| # | Tactic | TLC counterpart | Sites expected (phase 6 count) |
| - | ------ | --------------- | ------------------------------ |
| 1 | `pick_fresh x from E` (and `pick_fresh x from E₁, E₂`): add the free variables of terms `Eᵢ` that are not locals, plus everything `gatherVars` finds | `pick_fresh x from E` | 5 |
| 2 | `apply_fresh R as x f` (two-binder rules, e.g. ML `fix`): apply a rule whose cofinite premise binds two names, introduce both and their freshness facts | `apply_fresh R as x f` / `pick_fresh x; pick_fresh f` | 6 |
| 3 | `exists_fresh` tactic for goals `∃ L, ∀ x ∉ L, …`: supply the gathered set as the witness | `exists_fresh` | 4 |

Also correct the `LibLN.lean` header: it says every rule takes the cofinite set first, but
`wft.all`, `lc.match`, `typing.prod` and others take a non-cofinite premise first and are used
as `apply_fresh (rule · h1 · h2) as x`.

The same rules and acceptance criteria as phases 0–6 apply: statements unchanged (theorem dump
identical to `before_user.txt`), build 0 errors, 0 warnings, 0 `sorry`, axioms unchanged,
ReadingOrder regenerated (55 entries, `LibLN.lean` is entry 5 since 2026-12-10), sites
converted and sites still left by hand reported per family, the "Left by hand" table updated.

## Phase 7 results

### Tactics

`LibLN.lean` grew from 118 to 163 lines. The per-term logic of `gatherVars` moved into
`gatherVars.atomsOf?`, which the new `from` clause reuses; `gatherVarsSyntax` takes the extra
parts as an optional argument.

| # | Syntax | Semantics | TLC / Rocq counterpart |
| - | ------ | --------- | ---------------------- |
| 1 | `pick_fresh x from e₁, …, eₙ` | as `pick_fresh x`, with the set `S ∪ P₁ ∪ … ∪ Pₙ`. Each `eᵢ` is elaborated; `Pᵢ` is `eᵢ` if it has type `Finset Atom`, `{eᵢ}` if it has type `Atom`, and `HasFv.fv eᵢ` unfolded through its instance otherwise (e.g. `fv (subst x (fvar y) t1)`, `fv_list [t2]`). Any other type is an error. | `pick_fresh x from E` of `CPS_Infrastructure.v` and `Lambda_JAR_paper.v`: `pick_fresh_gen (gather_vars \u E) x` |
| 2 | `apply_fresh R as y f` | `apply R S`, then `intro y f Fr`. The second name is optional (`ppSpace colGt ident`), so `apply_fresh R as y` is unchanged. For the `fix` rules, `Fr : fresh_names S 2 [y, f]` (STLC_Data, binder order `∀ x f`) or `fresh_names S 2 [x, f]` after `as f x` (ML, binder order `∀ f x`). | `apply_fresh* typing_fix. intros y f Fr.` |
| 3 | `exists_fresh` / `exists_fresh as y` | `refine ⟨S, ?_⟩` on a goal `∃ L, …` (after unfolding, e.g. `body t`, `bodys n t`, `scheme M`); with `as y`, then `intro y Fr`. | `exists_fresh` of `CoC_Infrastructure.v` (witness only) and of `CPS_Infrastructure.v` / `Lambda_JAR_paper.v` (witness, then `intros y Fry`) |

The tactic keyword `exists_fresh` does not shadow the lemma `LN.exists_fresh`: term-position uses
(`obtain ⟨x, hx⟩ := exists_fresh L`) still parse. (The tactic category is declared with
`LeadingIdentBehavior.both`, under which an identifier-like leading atom is not reserved as a token.) A scratch test (`libln/tok7.lean`, `libln/p7test.lean`)
checked this before any site was converted.

The `LibLN.lean` header's false claim that every rule takes the cofinite premise first is
replaced: every rule takes its cofinite set as its first explicit argument, and rules whose
cofinite premise is not the first premise (`wft.all`, `lc.match`, `typing.prod`) are passed as a
function, `apply_fresh (wft.all · h1) as X`.

### Sites converted

| # | Family | `pick_fresh … from` | `apply_fresh … as y f` | `exists_fresh as y` | Total |
| - | ------ | ------------------- | ---------------------- | ------------------- | ----- |
| 1 | STLC_Data | 1 (row 8) | 3 (rows 4, 6, 7) | 0 | 4 |
| 2 | CPS | 3 (rows 10, 11, 12) | 0 | 1 (row 34) | 4 |
| 3 | CoC | 2 (rows 15, 16) | 0 | 1 (`body_subst`, not in the table) | 3 |
| 4 | ML | 1 (row 30) | 3 (rows 22, 26, 27) | 2 (rows 36, 37) | 6 |
| | Total | 7 | 6 | 4 | 17 |

The plan expected 5 + 6 + 4. `pick_fresh … from` also covered rows 8 and 30 (the set part
`fv_list [t2]` is now supplied with `from [t2]`); row 29, the same shape, was tried and left by
hand (see the table). Row 35 was tried and left by hand (scratch test `libln/row35.lean`: the
induction hypothesis acquires the freshness premise). The `refine`/`rw` steps after a new tactic
name implicit arguments where a `by notin_solve` argument would otherwise be elaborated before
they are known (`open_var_inj (x := y)`, `cps_rename_body (y := a)`).

Header tables of `CPS_Infrastructure.lean` (row 4: `pick_fresh x from E`, `exists_fresh`) and
`CoC_Infrastructure.lean` (row 8) now name the new tactics.

### Per family

Same method as phases 0–6 (`libln/counts7.sh`, which also excludes the `exists_fresh` tactic
from the hand-written count and adds it to the LibLN calls).

| # | Family | Lines before | Lines after | Hand-written before | Hand-written after | LibLN calls before | LibLN calls after |
| - | ------ | ------------ | ----------- | ------------------- | ------------------ | ------------------ | ----------------- |
| 1 | STLC_Data | 1,071 | 1,067 | 7 | 3 | 9 | 13 |
| 2 | CPS | 940 | 935 | 3 | 0 | 4 | 8 |
| 3 | CoC | 1,869 | 1,865 | 5 | 3 | 37 | 40 |
| 4 | ML | 2,296 | 2,295 | 14 | 10 | 13 | 19 |
| 5 | other 7 families | 5,674 | 5,674 | 2 | 2 | 71 | 71 |
| | Total (Models) | 11,850 | 11,836 | 31 | 18 | 134 | 151 |

Files changed: `STLC_Data_Infrastructure.lean` 532 → 531, `STLC_Data_Soundness.lean` 282 → 279,
`CPS_Infrastructure.lean` 462 → 458, `CPS_Correctness.lean` 253 → 252,
`CoC_Infrastructure.lean` 603 → 599, `ML_Infrastructure.lean` 975 → 975,
`ML_Soundness.lean` 809 → 808. The whole project (44 files) grew from 12,653 to 12,684 lines.

### Acceptance criteria

1. `lake build`: 18,381 jobs, 0 errors, 0 warnings, 0 `sorry`, no `axiom` declaration. Every
   module that imports `LibLN.lean` was rebuilt after the `LibLN.lean` change. Log:
   `libln/phase7_build.log`.
2. Theorem dump (`TAG=phase7`): 649 entries, `diff` against `before_user.txt` empty. The
   non-internal entries of `phase7_all.txt` equal those of `before_all.txt`; the internal
   auxiliary theorems are 1,773 (1,762 after phase 6).
3. `axioms23.lean` (27 `#print axioms`): 25 give `[propext, Classical.choice, Quot.sound]`,
   `LN.ISK.para_diamond` none, `LN.subst_as_close_open_false` `[propext]`. Output:
   `libln/phase7_axioms.txt`.
4. `ReadingOrder.md` regenerated with `python3 LocallyNameless/scripts/ro.py`: 49 numbered lines
   (`grep -c '^[0-9]*\. `'`), file-entry order identical to the pre-phase-7 copy
   (`libln/RO_before_phase7.md`). Entry 5's tactic list (in `scripts/ro_template.md`) and the
   static §3 entry 4 (`LibLN.v`) were updated by hand.
