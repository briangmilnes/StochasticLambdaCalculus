/-
Correctness of the CPS transformation: the definitions the statement of the main result
mentions. The counterpart in Charguéraud's Rocq development is `ln/CPS_Definitions.v` (January 2009).
Paper: Charguéraud 2012, §5.5 and §6.9 (a recursive function on terms that needs fresh names).

The CPS files of the Rocq development do not reuse the pure λ-calculus: `trm` has a fifth constructor `trm_cst`
for constants. So the whole family has its own syntax, in `namespace LN.CPS`.

| #  | Rocq                                       | Lean                                   | Note |
| -- | ------------------------------------------ | -------------------------------------- | ---- |
| 1  | `trm` (`trm_bvar` … `trm_abs`)             | `trm` (`.bvar`, `.fvar`, `.cst`, `.app`, `.abs`) | |
| 2  | `trm_inhab` (`Inhab_of_val (trm_bvar 0)`)  | `instance : Inhabited trm := ⟨bvar 0⟩` | |
| 3  | `open_rec k u t`, `{k ~> u} t`             | `open_rec k u t`                       | |
| 4  | `open t u`, `t ^^ u`                       | `open_trm t u`, `t ^ u`                | |
| 5  | `t ^ x`                                    | `t ^ fvar x`                           | |
| 6  | `close_var_rec k z t`                      | `close_var_rec k z t`                  | |
| 7  | `close_var z t`                            | `close_var z t`                        | |
| 8  | `term`                                     | `term` (paper's `lc` is an `abbrev`)   | |
| 9  | `body`                                     | `body`                                 | |
| 10 | `fv`                                       | `fv : trm → Finset Atom`               | |
| 11 | `subst z u t`, `[z ~> u] t`                | `subst z u t`                          | |
| 12 | `value` (`value_cst`, `value_abs`)         | `value` (`.cst`, `.abs`)               | |
| 13 | `eval` (`eval_val`, `eval_red`)            | `eval` (`.val`, `.red`)                | |
| 14 | `Cps` (the functional)                     | `Cps`                                  | |
| 15 | `cps := FixFun Cps`                        | `cps`, by well-founded recursion on `trm_size` | see 1 |
| 16 | `cps_abs_body`                             | `cps_abs_body`                         | |
| 17 | `cpsval`                                   | `cpsval`                               | |
| 18 | `trm_id`                                   | `trm_id`                               | |
| 19 | `cps_correctness_statement`                | `cps_correctness_statement`            | |
| 20 | `trm_size` (in `CPS_Infrastructure.v`)     | `trm_size`                             | see 1 |
| 21 | (not in the Rocq file)                     | `trm_size_open_rec`                    | see 1 |

Modeling notes.

1. The Rocq development defines `cps` as `FixFun Cps`, TLC's fixed-point combinator (it picks, by
   `Classical.choice`, the unique fixed point of a functional that is contractive for a
   well-founded measure), and proves the fixed-point equation `cps_fix : cps t = Cps cps t`
   afterwards, by the measure `trm_size`. Lean has well-founded recursion built in, so `cps`
   is defined directly by `termination_by trm_size t`, with the same five clauses as `Cps`.
   The termination proof needs `trm_size (t ^ fvar x) = trm_size t` at definition time, so
   `trm_size` (from the Rocq file `CPS_Infrastructure.v`) and the level-`k` size lemma
   `trm_size_open_rec` are in this file. `Cps` is also defined, clause for clause as in
   the Rocq file, and `cps_fix` in `CPS_Infrastructure.lean` proves `cps t = Cps cps t`.
2. Fresh names. The Rocq abstraction clause takes `x := var_gen (fv t1)`, TLC's deterministic
   generator of a name outside a finite set. Its Lean counterpart is `fresh (fv t1)` of
   `LibVar.lean` (one more than the maximum), also a deterministic function of `fv t1`. Only
   `x ∉ fv t1` (`fresh_not_mem`) is used in the proofs; `cps_rename_body` shows that any
   other name fresh for `t1` gives the same result.
3. The Rocq clause for a bound variable `trm_bvar i` returns `arbitrary`, which TLC's
   `Inhab` instance `trm_inhab` fixes to `trm_bvar 0`. The Lean clause returns
   `default = bvar 0`. The clause is never reached on a locally closed term.
-/
import LocallyNameless.LibVar

namespace LN.CPS

/-! ## Syntax of λ-terms with constants -/

/-- Locally nameless pre-terms with constants. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | cst : ℕ → trm
  | app : trm → trm → trm
  | abs : trm → trm
  deriving DecidableEq, Repr

open trm

/-- The Rocq instance `trm_inhab`: `arbitrary` is `trm_bvar 0`. -/
instance : Inhabited trm := ⟨bvar 0⟩

/-! ## Opening -/

/-- `{k ~> u} t`. -/
@[simp] def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i    => if i = k then u else bvar i
  | fvar x    => fvar x
  | cst n     => cst n
  | app t1 t2 => app (open_rec k u t1) (open_rec k u t2)
  | .abs t1   => abs (open_rec (k + 1) u t1)

/-- `t ^^ u ≡ {0 ~> u} t`. -/
def open_trm (t u : trm) : trm := open_rec 0 u t

/-- `t ^ u` is opening; the Rocq notation `t ^ x` is `t ^ fvar x`. -/
instance : HPow trm trm trm := ⟨open_trm⟩

@[simp] theorem hpow_eq_open_trm (t u : trm) : t ^ u = open_trm t u := rfl

/-! ## Closing -/

/-- Replace the free variable `z` by the bound variable `k`. -/
@[simp] def close_var_rec (k : ℕ) (z : Atom) : trm → trm
  | bvar i    => bvar i
  | fvar x    => if x = z then bvar k else fvar x
  | cst n     => cst n
  | app t1 t2 => app (close_var_rec k z t1) (close_var_rec k z t2)
  | .abs t1   => abs (close_var_rec (k + 1) z t1)

def close_var (z : Atom) (t : trm) : trm := close_var_rec 0 z t

/-! ## Local closure -/

/-- The Rocq name `term`: locally closed pre-terms, with the cofinite rule for `abs`. -/
inductive term : trm → Prop
  | var (x : Atom) : term (fvar x)
  | cst (n : ℕ) : term (cst n)
  | app {t1 t2 : trm} : term t1 → term t2 → term (app t1 t2)
  | abs {t1 : trm} (L : Finset Atom) : (∀ x ∉ L, term (t1 ^ fvar x)) → term (abs t1)

/-- The paper's name for the Rocq development's `term` (locally closed, §3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.cst := term.cst
alias lc.app := term.app
alias lc.abs := term.abs

/-- The body of an abstraction. -/
def body (t : trm) : Prop := ∃ L : Finset Atom, ∀ x ∉ L, lc (t ^ fvar x)

/-! ## Free variables and substitution -/

@[simp] def fv : trm → Finset Atom
  | bvar _    => ∅
  | fvar x    => {x}
  | cst _     => ∅
  | app t1 t2 => fv t1 ∪ fv t2
  | .abs t1   => fv t1

/-- `[z ~> u] t`. -/
@[simp] def subst (z : Atom) (u : trm) : trm → trm
  | bvar i    => bvar i
  | fvar x    => if x = z then u else fvar x
  | cst n     => cst n
  | app t1 t2 => app (subst z u t1) (subst z u t2)
  | .abs t1   => abs (subst z u t1)

/-! ## Semantics -/

/-- Values: constants and locally closed abstractions. -/
inductive value : trm → Prop
  | cst (n : ℕ) : value (cst n)
  | abs {t1 : trm} : lc (abs t1) → value (abs t1)

/-- Big-step call-by-value evaluation. -/
inductive eval : trm → trm → Prop
  | val {t1 : trm} : value t1 → eval t1 t1
  | red {v2 t3 v3 t1 t2 : trm} :
      eval t1 (abs t3) → eval t2 v2 → eval (t3 ^ v2) v3 → eval (app t1 t2) v3

/-! ## Size of a term (from the Rocq file `CPS_Infrastructure.v`, needed here for termination) -/

@[simp] def trm_size : trm → ℕ
  | bvar _    => 1
  | fvar _    => 1
  | cst _     => 1
  | .abs t1   => 1 + trm_size t1
  | app t1 t2 => 1 + trm_size t1 + trm_size t2

/-- Opening with a variable preserves the size, at every level. -/
theorem trm_size_open_rec (k : ℕ) (x : Atom) (t : trm) :
    trm_size (open_rec k (fvar x) t) = trm_size t := by
  induction t generalizing k with
  | bvar i => by_cases h : i = k <;> simp [h]
  | fvar y => rfl
  | cst n => rfl
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | abs t ih => simp [ih]

/-! ## The CPS transformation -/

/-- The Rocq functional `Cps`, whose fixed point is `cps`. -/
def Cps (cps : trm → trm) (t : trm) : trm :=
  match t with
  | bvar _ => default
  | fvar x => abs (app (bvar 0) (fvar x))
  | cst n => abs (app (bvar 0) (cst n))
  | .abs t1 =>
      let x := fresh (fv t1)
      let t1' := close_var x (cps (t1 ^ fvar x))
      abs (app (bvar 0) (abs t1'))
  | app t1 t2 =>
      let k := abs (app (app (bvar 1) (bvar 0)) (bvar 2))
      abs (app (cps t1) (abs (app (cps t2) k)))

/-- The CPS transformation: the fixed point of `Cps`, by well-founded recursion on
`trm_size` (Rocq: `FixFun Cps`). -/
def cps (t : trm) : trm :=
  match t with
  | bvar _ => default
  | fvar x => abs (app (bvar 0) (fvar x))
  | cst n => abs (app (bvar 0) (cst n))
  | .abs t1 =>
      let x := fresh (fv t1)
      let t1' := close_var x (cps (t1 ^ fvar x))
      abs (app (bvar 0) (abs t1'))
  | app t1 t2 =>
      let k := abs (app (app (bvar 1) (bvar 0)) (bvar 2))
      abs (app (cps t1) (abs (app (cps t2) k)))
termination_by trm_size t
decreasing_by
  all_goals simp only [hpow_eq_open_trm, open_trm, trm_size_open_rec, trm_size]
  all_goals omega

/-! ## CPS transformation of values -/

def cps_abs_body (t1 : trm) : trm :=
  let x := fresh (fv t1)
  close_var x (cps (t1 ^ fvar x))

def cpsval (t : trm) : trm :=
  match t with
  | cst n    => cst n
  | .abs t1  => abs (cps_abs_body t1)
  | _        => default

/-! ## The statement to prove -/

def trm_id : trm := abs (bvar 0)

def cps_correctness_statement : Prop :=
  ∀ v t, eval t v → value v → eval (app (cps t) trm_id) (cpsval v)

end LN.CPS
