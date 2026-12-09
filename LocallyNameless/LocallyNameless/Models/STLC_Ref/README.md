# STLC_Ref: STLC with references

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of Arthur's `STLC_Ref_Definitions.v`: "Safety for STLC with References".
Besides `ref`, `get`, and `set` it has unit, natural-number literals, and a nondeterministic
`rand n`, which steps to any `m < max 1 n`.
Arthur's files are in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All four files in scope are modeled, in `namespace LN.STLC_Ref`. They build with 0 errors,
0 warnings, 0 `sorry`, and no `axiom`. `#print axioms` of `preservation_result`,
`progress_result`, and `soundness_result` lists only `propext`, `Classical.choice`, and
`Quot.sound`.

| # | Lean file | Lines | Theorems | Arthur's file (lines / lemmas) |
| - | --------- | ----- | -------- | ------------------------------ |
| 1 | `STLC_Ref_Definitions.lean` | 230 | 1 (`hpow_eq_open_trm`) | `STLC_Ref_Definitions.v` (274 / 0) |
| 2 | `STLC_Ref_Infrastructure.lean` | 302 | 16 | `STLC_Ref_Infrastructure.v` (251 / 14) |
| 3 | `STLC_Ref_Soundness_Common.lean` | 155 | 6 (4 + 2 `HOIST`) | `STLC_Ref_Soundness_Common.v` (85 / 4) |
| 4 | `STLC_Ref_Soundness_Small.lean` | 200 | 3 | `STLC_Ref_Soundness_Small.v` (138 / 3) |
| | Total | 887 | 26 | 748 / 21 |

Not modeled here: `STLC_Ref_Soundness_OmniBig.v` (311) and `STLC_Ref_Soundness_OmniSmall.v`
(196), ported in
`/home/milnes/projects/StochasticLambdaCalculus/omnisemantics/Omnisemantics/Models/STLC/`
together with that project's own copies of the definitions, infrastructure, and common lemmas.

All 21 of Arthur's lemmas are proved under his names; none is "not needed". Not needed: the
`Ltac`s `gather_vars`, `pick_fresh`, `apply_fresh`, and `pres`, and the `Hint`/`Hint Extern`
declarations (no custom tactics, user decision). The 5 extra theorems are `hpow_eq_open_trm`
(the `t ^ u` notation), the level-`k` helpers `subst_open_rec` and `subst_intro_rec`, and the
`HOIST` lemmas `extends_refl` and `extends_push`. Arthur's `subst_intro` takes `term u`; the
Lean `subst_intro` drops it.

## Store representation

Stores `sto` and store typings `phi` are `LibEnv.lean`'s `env A = List (Atom × A)`, Arthur's
`LibEnv.env trm` and `LibEnv.env typ`; locations are atoms, and `l # mu` is `l ∉ dom mu`.
`binds` reads the newest binding, so `red.set` pushes `l ~ t2` and the old binding of `l` is
shadowed, as in Arthur's development. `sto_ok` requires only locally closed contents, not
distinct keys: a store grows by one entry on every `set`. Configurations are pairs
`conf := trm × sto`, and `red : conf → conf → Prop` is indexed by them, as in Arthur's file.

## HOIST

`STLC_Ref_Soundness_Common.lean` opens with a section `HOIST: to LibEnv.lean` in `namespace LN`:
TLC's `extends E F` (`∀ x v, binds x v E → binds x v F`; the name is a Lean keyword, so it is
`«extends»`), `extends_refl`, and `extends_push` (`x ∉ dom E → extends E (E & x ~ v)`).
3 declarations, 8 lines.

## Repetition measurement (plan, "Repetition")

Counted over the 19 declarations of `STLC_Ref_Infrastructure.lean` (228 of its 302 lines,
doc comments included; the other 74 are the header table, section headers, blank lines, and
the namespace). "Copy" means the statement and proof text are those of a declaration in
`Models/Lambda/`, `Models/STLC_Core/`, or `Models/STLC_Exn/STLC_Exn_Infrastructure.lean`, modulo
names and one extra case per new constructor (`unit`, `int`, `loc`, `ref`, `get`, `set`,
`rand`). The classes are those of `Models/STLC_Exn/README.md`.

| # | Class | Declarations | Count | Lines |
| - | ----- | ------------ | ----- | ----- |
| 1 | copy, definition | `fv`, `subst` (Lambda + 7 cases each), `body` (verbatim) | 3 | 28 |
| 2 | copy, lemma (Lambda / STLC_Core counterpart) | `subst_fresh`, `subst_open_rec`, `subst_open`, `subst_open_var`, `subst_intro_rec`, `subst_intro`, `subst_term`, `value_regular`, `typing_regular` | 9 | 108 |
| 3 | copy of STLC_Exn (new proof text relative to Lambda's `lc_at` route) | `open_rec_term_core`, `open_rec_term`, `term_abs_to_body`, `body_to_term_abs`, `open_term` | 5 | 60 |
| 4 | adapted: counterpart exists, statement changed | `red_regular` (adds the `sto_ok` conjunct over configurations; 4 store rules use `sto_ok.push`/`sto_ok_binds`) | 1 | 23 |
| 5 | new, no counterpart | `sto_ok_binds` (stores are new) | 1 | 9 |
| | Total | | 19 | 228 |

Copies (rows 1–3): 17 of 19 declarations (89%), 196 of 228 declaration lines (86%). Of the 196
copied lines, 78 (40%) are the cases for the 7 new constructors (14 in `fv`/`subst`, 64 in the
lemmas; `open_rec_term_core` alone has 15). With STLC_Exn's figures (13 of 19 copies, 108 of 160
lines) this is the second family in which the copied share of infrastructure is at least 68%;
the copied text grows linearly in the number of constructors. Genuinely language-specific: 1
lemma, 9 lines, plus the store half of `red_regular`.

In `STLC_Ref_Soundness_Common.lean`, `typing_weaken` (37 lines) and `typing_subst` (46) are
STLC_Exn's lemmas with the `Y` index threaded through and 7 constructor cases instead of 2
(`typing_subst` also passes `hu` to each induction hypothesis, because `Y` is an index of
`typing` that `induction` generalizes). `typing_stability` (14) has a counterpart only in its
shape: it is one more induction on `typing` with one case per rule. `sto_typing_push` (13), the
`HOIST` section (8), and all of `STLC_Ref_Soundness_Small.lean` are new.

## Findings

No Rocq lemma is false or unprovable as stated. Observations:

1. Arthur's `subst_intro` hypothesis `term u` is unused (as in STLC_Exn).
2. `red_rand`'s `0 <= m` is vacuous on `nat`; the Lean rule states only `m < max 1 n`.
3. `rand` makes `red` nondeterministic, so preservation and progress are stated per step and no
   determinism lemma exists or is needed.
4. Preservation's `ref` case needs `l # Y` from `l # mu`; that is exactly the second conjunct of
   `sto_typing`. No `extends_trans` is needed: `soundness_result` re-applies
   `preservation_result` at each step with the new store typing.
