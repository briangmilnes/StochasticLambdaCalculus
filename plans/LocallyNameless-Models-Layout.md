# Plan: split LocallyNameless into the Rocq file names under Models/

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

STATUS: done 2026-12-08. DATE: 2026-12-08. Base commit: `ad50e25`.

## Goal

Rename and split the five files of `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/`
so that:

1. the language-independent files carry TLC's names (`LibVar`, `LibEnv`);
2. each of the 11 language families of Charguéraud's Rocq development in `/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`
   has its own directory under `Models/`, and the Lean files carry the names of the Rocq files
   (`<Family>_Definitions`, `<Family>_Infrastructure`, `<Family>_Soundness`);
3. `LocallyNameless/` holds locally nameless syntax with plain (small-step and big-step)
   semantics; the 3 omnisemantics proofs of the Rocq development stay in `/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/`;
4. no definition or theorem changes; only its file, its imports, and the documentation move.
   The one exception is decision 6, the bound variable `β` renamed to `A` in `LibEnv.lean`.

## Decisions

| # | Question | Decision | Source |
| - | -------- | -------- | ------ |
| 1 | Where does `bigstep` go? | its own family, `Models/BigStep/BigStep_Definitions.lean`, as the Rocq file `BigStep_Definitions.v` | decided 2026-12-08 |
| 2 | Does STLC_Core redefine `trm` as the Rocq file `STLC_Core_Definitions.v` does, or import Lambda's? | import Lambda's `trm`; no duplicated syntax or lemmas | applied 2026-12-08 as recommended; pending review |
| 3 | Where do `value` and `cbv` go? The Rocq development has no `value` in `Lambda_*`; its `STLC_Core_Definitions.v` defines `value` and `red`. | `Lambda_Definitions.lean`, because the paper defines them for the pure λ-calculus (§5.1) and both `BigStep` and `STLC_Core` use `value` | applied 2026-12-08 as recommended; pending review |
| 4 | Module paths | one Lake library: `LocallyNameless/Models/<Family>/<File>.lean`, modules `LocallyNameless.Models.<Family>.<File>`, as `omnisemantics/Omnisemantics/Models/` | keeps `lakefile.toml` unchanged |
| 5 | Namespaces | keep `namespace LN` in every file | no name changes; `LN.preservation` etc. stay valid |
| 6 | Type variable of environments | rename `β` to `A` in `LibEnv.lean` (32 occurrences in `Env.lean` at `ad50e25`), matching TLC's `Definition env (A:Type) := list (var * A).` (`LibEnv.v` line 22); a second type, if one is ever needed, is `B` | decided 2026-12-08 |
| 7 | Directories | one directory per Rocq family, 11 in all: `Lambda`, `BigStep`, `STLC_Core`, `STLC_Data`, `STLC_Exn`, `STLC_Ref`, `Fsub`, `CPS`, `ML`, `CoC`, `ISK` | decided 2026-12-08 |
| 8 | Omnisemantics | The Rocq files `STLC_Ref_Soundness_OmniBig.v`, `STLC_Ref_Soundness_OmniSmall.v`, `Fsub_Soundness_OmniSmall.v` are not modeled in `LocallyNameless/`; they are already ported in `omnisemantics/Omnisemantics/Models/`. `STLC_Ref_Soundness_Common.v` belongs to `LocallyNameless/`, because the small-step proof uses it too | decided 2026-12-08 |
| 9 | Families not yet modeled | the directory holds only a `README.md` (git records no empty directories) listing the Rocq files of that family, their line counts, and "not modeled" | follows from decision 7 |

## Target layout

All paths are under `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless/`.

### Lean files (8)

| # | New file | Rocq / TLC counterpart | Contents, moved from |
| - | -------- | ---------------------------- | -------------------- |
| 1 | `LibVar.lean` | TLC `LibVar.v` | `Atom`, `fresh`, `fresh_not_mem`, `exists_fresh` (from `Syntax.lean`) |
| 2 | `LibEnv.lean` | TLC `LibEnv.v` | all of `Env.lean`; imports `LibVar` instead of `Syntax` |
| 3 | `Models/Lambda/Lambda_Definitions.lean` | `Lambda_Definitions.v` | `trm`, `open_rec`, `open_trm`, the `HPow` instance and `hpow_eq_open_trm`, `close_rec`, `close_var`, `lc`, `lc_at`, `body`, `size` (from `Syntax.lean`); `beta`, `beta_star`, `value`, `cbv` (from `Reduction.lean`) |
| 4 | `Models/Lambda/Lambda_Infrastructure.lean` | `Lambda_Infrastructure.v` | `fv`, `closed`, `subst` (from `Syntax.lean`); all of `Properties.lean`; `para`; `beta_regular`, `value_regular`, `cbv_regular`, `para_regular`, `beta_star_regular` (from `Reduction.lean`) |
| 5 | `Models/BigStep/BigStep_Definitions.lean` | `BigStep_Definitions.v` | `bigstep`, `bigstep_regular` (from `Reduction.lean`) |
| 6 | `Models/STLC_Core/STLC_Core_Definitions.lean` | `STLC_Core_Definitions.v` | `typ`, `typing` (from `Stlc.lean`) |
| 7 | `Models/STLC_Core/STLC_Core_Infrastructure.lean` | `STLC_Core_Infrastructure.v` | `typing_regular`, `typing_weaken_mid`, `typing_weaken`, `typing_subst_mid`, `typing_subst` (from `Stlc.lean`) |
| 8 | `Models/STLC_Core/STLC_Core_Soundness.lean` | `STLC_Core_Soundness.v` | `preservation`, `progress` (from `Stlc.lean`) |

Removed after the move: `Syntax.lean`, `Properties.lean`, `Reduction.lean`, `Env.lean`, `Stlc.lean`.
The root `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless.lean` imports the 8 new modules.

Problem to check during step 3: `fv` and `subst` are defined in `Syntax.lean` today, and
`Lambda_Definitions` would no longer contain them. Nothing in row 3's definitions uses `fv` or
`subst`, so moving them to `Lambda_Infrastructure` (where the Rocq development defines them) should compile;
if a definition in row 3 needs one of them, keep it in `Lambda_Definitions` and record that.

### Directories (11)

The Rocq files, line counts from `wc -l` at formalmetacoq commit `1308fc39`.

| # | Directory | Status | Rocq files to model (lines) | Not modeled here |
| - | --------- | ------ | ------------------------------- | ---------------- |
| 1 | `Models/Lambda/` | Lean rows 3–4 | `Lambda_ChurchRosser` (307), `Lambda_JAR_paper` (723) remain | |
| 2 | `Models/BigStep/` | Lean row 5 | `BigStep_Infrastructure` (240), `BigStep_Equivalence` (238) remain | |
| 3 | `Models/STLC_Core/` | Lean rows 6–8 | `STLC_Core_Adequacy` (217), `_FullBeta` (70), `_Light` (267), `_Safety` (199), `_Tutorial` (956) remain | |
| 4 | `Models/STLC_Data/` | `README.md` only | `STLC_Data_Definitions` (307), `_Infrastructure` (434), `_Soundness` (161) | |
| 5 | `Models/STLC_Exn/` | `README.md` only | `STLC_Exn_Definitions` (162), `_Infrastructure` (226), `_Soundness` (101) | |
| 6 | `Models/STLC_Ref/` | `README.md` only | `STLC_Ref_Definitions` (274), `_Infrastructure` (251), `_Soundness_Common` (85), `_Soundness_Small` (138) | `_Soundness_OmniBig` (311), `_Soundness_OmniSmall` (196): in `omnisemantics/Omnisemantics/Models/STLC/` |
| 7 | `Models/Fsub/` | `README.md` only | `Fsub_Definitions` (264), `_Infrastructure` (842), `_Part1A` (451), `_Soundness` (373) | `_Soundness_OmniSmall` (109): in `omnisemantics/Omnisemantics/Models/Fsub/` |
| 8 | `Models/CPS/` | `README.md` only | `CPS_Definitions` (193), `_Infrastructure` (489), `_Correctness` (231) | |
| 9 | `Models/ML/` | `README.md` only | `ML_Definitions` (705), `_Infrastructure` (968), `_Soundness` (500) | |
| 10 | `Models/CoC/` | `README.md` only | `CoC_Definitions` (234), `_Infrastructure` (583), `_BetaStar` (172), `_Conversion` (124), `_ChurchRosser` (285), `_Preservation` (374) | |
| 11 | `Models/ISK/` | `README.md` only | `ISK_Confluence` (147) | |

Each README in rows 4–11 states: the family's language (from the header comments of the Rocq files),
the table row above, and that nothing is modeled yet. Rows 6 and 7 also point to the omni proofs
in `omnisemantics/`. Use the same full-width style block after the first heading as the other
Markdown files in the repository. Note in the `Fsub` README that the header comments in
`Fsub_Definitions.v` ("Omni-Small-Step Proof") and `Fsub_Soundness_OmniSmall.v` ("Safety for STLC
with References") are copied from other files and do not describe their contents.

## Steps

1. Create `Models/` and its 11 directories (decision 7).
   Verify: `ls Models | wc -l` is 11.
2. Write `LibVar.lean` and `LibEnv.lean` (Lean rows 1–2). Use `git mv Env.lean LibEnv.lean` so history follows the file.
   In `LibEnv.lean`, rename the type variable `β` to `A` (decision 6) with the Edit tool, including
   the header table and doc comments; check that no `A` already occurs as an identifier there first.
   Verify: `lake build LocallyNameless.LibEnv` reports 0 errors, 0 warnings; `grep -c 'β' LibEnv.lean` is 0.
3. Write the two Lambda files (Lean rows 3–4). Use `git mv Properties.lean Models/Lambda/Lambda_Infrastructure.lean`
   and `git mv Syntax.lean Models/Lambda/Lambda_Definitions.lean`, then move the declarations with the Edit tool.
   Split each file's header table so every table lists only the declarations in its own file.
   Verify: `lake build LocallyNameless.Models.Lambda.Lambda_Infrastructure`, 0 errors, 0 warnings.
4. Write `BigStep_Definitions.lean` (Lean row 5); delete `Reduction.lean` once it is empty.
   Verify: builds, 0 errors, 0 warnings.
5. Write the three STLC_Core files (Lean rows 6–8) in `Models/STLC_Core/`. Use `git mv Stlc.lean Models/STLC_Core/STLC_Core_Infrastructure.lean`.
   Verify: builds, 0 errors, 0 warnings.
6. Write the 8 READMEs of directory rows 4–11 (decision 9).
   Verify: each of the 11 directories is non-empty; every Rocq file named exists in `ln/` with the stated line count.
7. Update the root `LocallyNameless.lean` imports; `rm -rf .lake/build && lake build`.
   Verify: 0 errors, 0 warnings, 0 `sorry`, every job built; `#print axioms` on `LN.preservation`,
   `LN.progress`, `LN.typing_subst`, `LN.lc_iff_lc_at`, `LN.subst_as_close_open_false` matches the
   current output (`propext`, `Classical.choice`, `Quot.sound`; `propext` only for the last).
8. Check that nothing was lost: the set of declaration names in the 8 new Lean files equals the set in
   the 5 old files at commit `ad50e25` (compare `grep -E '^(@\[simp\] )?(theorem|def|inductive|abbrev|instance)'`
   name lists). Verify: the two sorted lists are identical.
9. Update the documentation:
   - `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/README.md`: Files table (8 rows, line and theorem counts), a Models table (11 directories, status), the build line;
   - `/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/ReadingOrder.md`: §2 entries, every line number, the §1 paper table's Lean-file column, the §5 results table;
   - `/home/milnes/projects/StochasticLambdaCalculus/README.md`: Layout row 10 if it names files.
   Verify: every `file:line` cited in `ReadingOrder.md` points at the named declaration.

## Rules for whoever runs this

- Edit Lean files only with the Edit/Write tools; no sed, awk, python or other scripted edits of Lean source. `git mv` for renames is allowed.
- Drive errors and warnings to zero after each step.
- Do not change any definition, statement, or proof beyond what a move forces (imports, an `open`), except the `β` → `A` rename of decision 6.
- Do not run `lake update`; do not touch `../.lake/packages`.
- Do not commit or push.
- Report: the 8 Lean files with line and theorem counts, the 11 directories with their contents, the build result, the axioms output, the step-8 comparison result, and anything that could not be moved as planned.
