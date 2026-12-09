/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4 and §3.1–§3.6: atoms, locally nameless terms, and the operations on them.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | atoms (§2.4)                    | x, y, z                 | `Atom := ℕ`                   |
| 2  | fresh name generator (§2.4)     | fresh L                 | `fresh L`, `fresh_not_mem`    |
| 3  | terms (§2.4)                    | bvar i, fvar x, abs t, app t t | `trm`                  |
| 4  | opening, recursive (§3.6)       | {k → u} t               | `open_rec k u t`              |
| 5  | opening (§3.6)                  | t^u                     | `t ^ u` (`open_trm t u`)      |
| 6  | variable opening (§3.1, §3.6)   | t^x ≡ t^(fvar x)        | `t ^ fvar x`                  |
| 7  | variable closing, recursive (§3.2) | {k ← x} t            | `close_rec k x t`             |
| 8  | variable closing (§3.2)         | \x t                    | `close_var x t`               |
| 9  | local closure (§3.3)            | lc t                    | `lc t` (cofinite rule lc-abs) |
| 10 | closed at level k (§3.3)        | lc at k t               | `lc_at k t`                   |
| 11 | body (§3.4)                     | body t                  | `body t`                      |
| 12 | free variables (§3.5)           | fv(t)                   | `fv t : Finset Atom`          |
| 13 | freshness (§3.5)                | x # t                   | `x ∉ fv t`                    |
| 14 | closed term (§3.5)              | closed t                | `closed t`                    |
| 15 | substitution (§3.5)             | [x → u] t               | `subst x u t`                 |

The paper (§3.6) defines variable opening as an instance of opening; so does this file:
there is no separate `open_var` function. `open` is a Lean keyword, hence `open_trm`.
Multi-substitution (end of §3.5) is described but not defined in the paper; it is not here.
-/
import Mathlib

namespace LN

/-! ## Atoms (§2.4)

"Atoms can be implemented using any datatype that support a comparison function and a fresh
name generator. ... In practice, we usually implement atoms using natural numbers." -/

/-- Names of free variables. -/
abbrev Atom := ℕ

/-- A name not in the finite set `L`: one more than its maximum. -/
def fresh (L : Finset Atom) : Atom := L.sup id + 1

theorem fresh_not_mem (L : Finset Atom) : fresh L ∉ L := by
  intro h
  have h2 : fresh L ≤ L.sup id := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ h2

theorem exists_fresh (L : Finset Atom) : ∃ x, x ∉ L := ⟨fresh L, fresh_not_mem L⟩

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

/-! ## Free variables and substitution (§3.5) -/

/-- `fv(t)`. -/
def fv : trm → Finset Atom
  | bvar _    => ∅
  | fvar x    => {x}
  | .abs t    => fv t
  | app t1 t2 => fv t1 ∪ fv t2

/-- `closed t ≡ fv(t) = ∅`. -/
def closed (t : trm) : Prop := fv t = ∅

/-- `[z → u] t`. -/
def subst (z : Atom) (u : trm) : trm → trm
  | bvar i    => bvar i
  | fvar y    => if y = z then u else fvar y
  | .abs t    => abs (subst z u t)
  | app t1 t2 => app (subst z u t1) (subst z u t2)

/-- Number of constructors; opening with a variable preserves it (used in `Properties`). -/
def size : trm → ℕ
  | bvar _    => 1
  | fvar _    => 1
  | .abs t    => size t + 1
  | app t1 t2 => size t1 + size t2 + 1

end LN
