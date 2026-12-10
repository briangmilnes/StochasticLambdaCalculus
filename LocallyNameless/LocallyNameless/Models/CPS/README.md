# CPS: correctness of the CPS transformation

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Language, from the header of `CPS_Definitions.v` in Charguéraud's Rocq development: "Correctness of the
CPS-transformation", on λ-terms with constants. Paper: Charguéraud 2012, §5.5 and §6.9 — the
first recursive function on terms in the Rocq development that needs fresh names.
The Rocq development is in
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/`;
line counts are from `wc -l` at formalmetacoq commit `1308fc39`.

All three files are modeled, in `namespace LN.CPS`. The Rocq `trm` has a constructor
`trm_cst` that `Models/Lambda` lacks, so the family defines its own syntax and imports only
`LibVar.lean`. The files build with 0 errors, 0 warnings, 0 `sorry`, and no `axiom`.
`#print axioms` of `cps_correctness`, `cps_correct_ind`, and `cps_fix` lists only `propext`,
`Classical.choice`, and `Quot.sound`.

| # | Lean file | Lines | Theorems | Rocq file (lines / lemmas) |
| - | --------- | ----- | -------- | -------------------------- |
| 1 | `CPS_Definitions.lean` | 225 | 2 (`hpow_eq_open_trm`, `trm_size_open_rec`) | `CPS_Definitions.v` (193 / 0) |
| 2 | `CPS_Infrastructure.lean` | 458 | 38 (32 Rocq + 6 helpers) | `CPS_Infrastructure.v` (489 / 32) |
| 3 | `CPS_Correctness.lean` | 252 | 19 (13 Rocq + 6 helpers) | `CPS_Correctness.v` (231 / 13) |
| | Total | 935 | 59 | 913 / 45 |

All 45 `Lemma` lines of the Rocq files are proved under the Rocq names; none is "not needed". One of
them, `close_var_fresh_ind`, is inside a Rocq comment ("todo: prove and use") in the Rocq
file; it is proved here and used, as the comment proposes, for `close_var_notin` and
`close_var_notin_keep`. Main result: `cps_correctness : cps_correctness_statement`, i.e.
`∀ v t, eval t v → value v → eval (app (cps t) trm_id) (cpsval v)`.

## How the CPS transformation is modeled

1. The Rocq development defines `cps := FixFun Cps`: TLC's combinator picks the fixed point of the functional
   `Cps`, and `cps_fix : cps t = Cps cps t` is proved afterwards from the measure `trm_size`.
   Here `cps` is defined directly by well-founded recursion, `termination_by trm_size t`, with
   the same five clauses as `Cps`; `Cps` is also defined, and `cps_fix` is proved by unfolding.
   The termination proof needs `trm_size (t ^ fvar x) = trm_size t`, so `trm_size` (from the Rocq file
   `CPS_Infrastructure.v`) and `trm_size_open_rec` are in `CPS_Definitions.lean`.
2. Fresh names: the Rocq `var_gen (fv t1)` is `fresh (fv t1)` of `LibVar.lean`. Both are
   deterministic functions of `fv t1`; the proofs use only `fresh_not_mem`, and
   `cps_rename_body` shows the result does not depend on which fresh name is chosen.
3. The Rocq `arbitrary` in the `trm_bvar` clause (and in `cpsval`) is `trm_bvar 0` by the
   Rocq `Inhab` instance `trm_inhab`; here it is `default`, with `Inhabited trm := ⟨bvar 0⟩`.

## Differences in proofs

- `subst_intro` drops the Rocq hypothesis `term u` (not needed at any level).
- `open_var_inj` is proved by closing (`close_open_var_rec`), not by the Rocq proof's double induction.
- `cps_correct_ind` uses the induction hypothesis for `t3 ^^ v2` directly in its last step;
  the Rocq proof inverts it and rebuilds the same derivation.
- The Rocq `protect_left`/`simpl_cps` workaround for `rewrite cps_fix at 2` is not needed:
  `simp only [cps]` uses Lean's per-clause unfolding equations, which apply only at a
  constructor-headed argument.
- 12 Lean helpers replace the Rocq `calc_open` and `Hint Extern` automation and give the level-`k`
  forms of Rocq lemmas; each is listed in the header of its file.

No `HOIST` section: no lemma about `Models/Lambda` terms or the generic library was needed.
No finding: every Rocq lemma is true as stated (with the one hypothesis dropped above).
