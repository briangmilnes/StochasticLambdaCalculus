/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4, §3.3–§3.4, §3.6, §4.5, §5.1, §5.2: locally nameless terms, opening, local closure, and
the reduction relations. The counterpart in Charguéraud's Rocq development is `ln/Lambda_Definitions.v`.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

Following the split of the Rocq file ("Description of the Task (only part which has to be trusted)",
`Lambda_Definitions.v` line 11), this file holds only what the statements of the main results
mention. Closing, `lc_at`, `size`, free variables, substitution, and parallel reduction are
used only inside proofs and are in `Lambda_Infrastructure.lean`.

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | terms (§2.4)                    | bvar i, fvar x, abs t, app t t | `trm`                  |
| 2  | opening, recursive (§3.6)       | {k → u} t               | `open_rec k u t`              |
| 3  | opening (§3.6)                  | t^u                     | `t ^ u` (`open_trm t u`)      |
| 4  | variable opening (§3.1, §3.6)   | t^x ≡ t^(fvar x)        | `t ^ fvar x`                  |
| 5  | local closure (§3.3)            | lc t                    | the Rocq name `term t`; the paper's name `lc` is an `abbrev` |
| 6  | body (§3.4)                     | body t                  | `body t`                      |
| 7  | full β-reduction (§4.5)         | t −→ t'                 | `beta`                        |
| 8  | values (§5.1)                   | value t                 | `value`                       |
| 9  | call-by-value reduction (§5.1)  | t −→cbv t'              | `cbv`                         |
| 10 | reflexive-transitive β (§5.2)   | t −→∗ t'                | `beta_star`                   |

Atoms and `fresh` are in `LibVar.lean`.
The paper (§3.6) defines variable opening as an instance of opening; so does this file:
there is no separate `open_var` function. `open` is a Lean keyword, hence `open_trm`.
`open_rec` is tagged `@[simp]`, so `simp` uses its generated equation lemmas
(`open_rec.eq_1` …) to unfold it on a constructor; no hand-written restatements.
The constructor names of the reductions are the paper's rule names: beta-reduce is
`beta.reduce`, cbv-app-1 is `cbv.app_1`, and so on.
-/
import LocallyNameless.LibVar

namespace LN

/-! ## Terms (§2.4) -/

/-- Locally nameless λ-terms: `t := bvar i | fvar x | abs t | app t t`. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | abs  : trm → trm
  | app  : trm → trm → trm
  deriving DecidableEq, Repr

open trm

/-! ## Opening (§3.1, §3.6) -/

/-- `{k → u} t`: replace the bound variables of index `k` (relative to depth) with `u`. -/
@[simp] def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i    => if i = k then u else bvar i
  | fvar y    => fvar y
  | .abs t    => abs (open_rec (k + 1) u t)
  | app t1 t2 => app (open_rec k u t1) (open_rec k u t2)

/-- `t^u ≡ {0 → u} t`. -/
def open_trm (t u : trm) : trm := open_rec 0 u t

/-- `t ^ u` is opening, the paper's superscript `t^u`. (`^^` is taken by Boolean `xor`.) -/
instance : HPow trm trm trm := ⟨open_trm⟩

@[simp] theorem hpow_eq_open_trm (t u : trm) : t ^ u = open_trm t u := rfl

/-! ## Local closure (§3.3, §3.4) -/

/-- The Rocq name `term t`, the paper's `lc t` (locally closed), with the cofinitely quantified rule
lc-abs. -/
inductive term : trm → Prop
  | var (x : Atom) : term (fvar x)
  | app {t1 t2 : trm} : term t1 → term t2 → term (app t1 t2)
  | abs {t : trm} (L : Finset Atom) : (∀ x ∉ L, term (t ^ fvar x)) → term (abs t)

/-- The paper's name for `term` (§3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.app := term.app
alias lc.abs := term.abs

/-- `body t ≡ ∃ L, ∀ x ∉ L, lc (t^x)`. -/
def body (t : trm) : Prop := ∃ L : Finset Atom, ∀ x ∉ L, term (t ^ fvar x)

/-! ## Full β-reduction (§4.5) -/

inductive beta : trm → trm → Prop
  | reduce {t u : trm} : body t → lc u → beta (app (abs t) u) (t ^ u)
  | app_1 {t1 t1' t2 : trm} : beta t1 t1' → lc t2 → beta (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : lc t1 → beta t2 t2' → beta (app t1 t2) (app t1 t2')
  | abs {t t' : trm} (L : Finset Atom) :
      (∀ x ∉ L, beta (t ^ fvar x) (t' ^ fvar x)) → beta (abs t) (abs t')

/-! ## Call-by-value reduction (§5.1) -/

inductive value : trm → Prop
  | abs {t : trm} : body t → value (abs t)

inductive cbv : trm → trm → Prop
  | reduce {t u : trm} : body t → value u → cbv (app (abs t) u) (t ^ u)
  | app_1 {t1 t1' t2 : trm} : cbv t1 t1' → lc t2 → cbv (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : value t1 → cbv t2 t2' → cbv (app t1 t2) (app t1 t2')

/-! ## Multiple-step reductions (§5.2) -/

inductive beta_star : trm → trm → Prop
  | refl {t : trm} : lc t → beta_star t t
  | head {t t' t'' : trm} : beta t t' → beta_star t' t'' → beta_star t t''

end LN


