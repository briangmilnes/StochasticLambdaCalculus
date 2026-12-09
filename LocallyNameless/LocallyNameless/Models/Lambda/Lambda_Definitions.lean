/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4, §3.1–§3.4, §3.6, §4.5, §5.1, §5.2: locally nameless terms, the operations on them,
and reduction relations. Arthur's counterpart is `ln/Lambda_Definitions.v`.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | terms (§2.4)                    | bvar i, fvar x, abs t, app t t | `trm`                  |
| 2  | opening, recursive (§3.6)       | {k → u} t               | `open_rec k u t`              |
| 3  | opening (§3.6)                  | t^u                     | `t ^ u` (`open_trm t u`)      |
| 4  | variable opening (§3.1, §3.6)   | t^x ≡ t^(fvar x)        | `t ^ fvar x`                  |
| 5  | variable closing, recursive (§3.2) | {k ← x} t            | `close_rec k x t`             |
| 6  | variable closing (§3.2)         | \x t                    | `close_var x t`               |
| 7  | local closure (§3.3)            | lc t                    | `lc t` (cofinite rule lc-abs) |
| 8  | closed at level k (§3.3)        | lc at k t               | `lc_at k t`                   |
| 9  | body (§3.4)                     | body t                  | `body t`                      |
| 10 | full β-reduction (§4.5)         | t −→ t'                 | `beta`                        |
| 11 | values (§5.1)                   | value t                 | `value`                       |
| 12 | call-by-value reduction (§5.1)  | t −→cbv t'              | `cbv`                         |
| 13 | reflexive-transitive β (§5.2)   | t −→∗ t'                | `beta_star`                   |

Atoms and `fresh` are in `LibVar.lean`; free variables, closed terms, substitution, parallel
reduction, and the regularity lemmas are in `Lambda_Infrastructure.lean`.
The paper (§3.6) defines variable opening as an instance of opening; so does this file:
there is no separate `open_var` function. `open` is a Lean keyword, hence `open_trm`.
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
def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i    => if i = k then u else bvar i
  | fvar y    => fvar y
  | .abs t    => abs (open_rec (k + 1) u t)
  | app t1 t2 => app (open_rec k u t1) (open_rec k u t2)

/-- `t^u ≡ {0 → u} t`. -/
def open_trm (t u : trm) : trm := open_rec 0 u t

/-- `t ^ u` is opening, the paper's superscript `t^u`. (`^^` is taken by Boolean `xor`.) -/
instance : HPow trm trm trm := ⟨open_trm⟩

@[simp] theorem hpow_eq_open_trm (t u : trm) : t ^ u = open_trm t u := rfl

/-! ## Variable closing (§3.2) -/

/-- `{k ← x} t`: replace the free variable `x` with the bound variable of index `k`. -/
def close_rec (k : ℕ) (x : Atom) : trm → trm
  | bvar i    => bvar i
  | fvar y    => if x = y then bvar k else fvar y
  | .abs t    => abs (close_rec (k + 1) x t)
  | app t1 t2 => app (close_rec k x t1) (close_rec k x t2)

/-- `\x t ≡ {0 ← x} t`. -/
def close_var (x : Atom) (t : trm) : trm := close_rec 0 x t

/-! ## Local closure (§3.3, §3.4) -/

/-- `lc t`, with the cofinitely quantified rule lc-abs. -/
inductive lc : trm → Prop
  | var (x : Atom) : lc (fvar x)
  | app {t1 t2 : trm} : lc t1 → lc t2 → lc (app t1 t2)
  | abs {t : trm} (L : Finset Atom) : (∀ x ∉ L, lc (t ^fvar x)) → lc (abs t)

/-- `lc at k t`: every bound variable has an index smaller than its number of enclosing
abstractions plus `k`. -/
def lc_at (k : ℕ) : trm → Prop
  | bvar i    => i < k
  | fvar _    => True
  | .abs t    => lc_at (k + 1) t
  | app t1 t2 => lc_at k t1 ∧ lc_at k t2

/-- `body t ≡ ∃ L, ∀ x ∉ L, lc (t^x)`. -/
def body (t : trm) : Prop := ∃ L : Finset Atom, ∀ x ∉ L, lc (t ^fvar x)

/-- Number of constructors; opening with a variable preserves it (used in
`Lambda_Infrastructure`). -/
def size : trm → ℕ
  | bvar _    => 1
  | fvar _    => 1
  | .abs t    => size t + 1
  | app t1 t2 => size t1 + size t2 + 1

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
