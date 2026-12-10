/-
Safety for the simply-typed λ-calculus with exceptions: the definitions the statements of the
main results mention. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Exn_Definitions.v` (July 2007).

| # | Rocq                                 | Lean                                   |
| - | ------------------------------------ | -------------------------------------- |
| 1 | `Parameter atm : Set`                | type parameter `atm` of `typ` (gap 4)  |
| 2 | `typ` (`typ_exn`, `typ_var`, `typ_arrow`) | `typ atm` (`.exn`, `.var`, `.arrow`) |
| 3 | `trm` (`trm_bvar` … `trm_catch`)      | `trm` (`.bvar`, `.fvar`, `.abs`, `.app`, `.raise`, `.catch`) |
| 4 | `open_rec k u t`, `{k ~> u} t`        | `open_rec k u t`                       |
| 5 | `open t u`, `t ^^ u`                  | `open_trm t u`, `t ^ u`                |
| 6 | `t ^ x`                              | `t ^ fvar x`                           |
| 7 | `term`                               | `term` (paper's `lc` is an `abbrev`)   |
| 8 | `env`                                | `env (typ atm)` of `LibEnv.lean`       |
| 9 | `typing`, `E |= t ~: T`               | `typing E t T`                         |
| 10 | `value`                             | `value`                                |
| 11 | `fails`                             | `fails`                                |
| 12 | `red`, `t --> t'`                   | `red t t'`                             |
| 13 | `preservation`                      | `preservation atm`                     |
| 14 | `progress`                          | `progress atm`                         |

Gap 4 (plan `plans/LocallyNameless-Rocq-Proofs.md`): the Rocq development declares the type of
exception atoms with `Parameter atm : Set`, an axiom of that development. Here `atm` is an explicit type
parameter of `typ`, so every statement is universally quantified over `atm : Type` and no
axiom is introduced. Atoms appear only in types, so `trm`, `lc`, `value`, `fails`, and `red`
do not depend on `atm`.

Everything is in `namespace LN.STLC_Exn`, so this family's `trm`, `open_rec`, `lc`, … do not
clash with those of `Models/Lambda`. The Rocq rule names become constructor names:
`red_catch_exn` is `red.catch_exn`, `fails_raise_val` is `fails.raise_val`, and so on.
The Rocq `value` and `red_beta` take `term (trm_abs t1)`; the Lean rules take `lc (abs t)`,
the same premise. `catch` is a Lean keyword, so the constructor is written `.catch` (or
`trm.catch`) in terms; `open trm` does not make a bare `catch` parse.
-/
import LocallyNameless.LibEnv

namespace LN.STLC_Exn

/-! ## Types -/

/-- Types: `T := exn | A | T1 → T2`, where the atoms `A` range over `atm` (gap 4). -/
inductive typ (atm : Type) : Type
  | exn : typ atm
  | var : atm → typ atm
  | arrow : typ atm → typ atm → typ atm

/-! ## Pre-terms -/

/-- Locally nameless pre-terms with `raise` and `catch`. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | abs : trm → trm
  | app : trm → trm → trm
  | raise : trm → trm
  | catch : trm → trm → trm
  deriving DecidableEq, Repr

open trm

/-! ## Opening -/

/-- `{k ~> u} t`. -/
@[simp] def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i      => if i = k then u else bvar i
  | fvar y      => fvar y
  | .abs t      => abs (open_rec (k + 1) u t)
  | app t1 t2   => app (open_rec k u t1) (open_rec k u t2)
  | .raise t    => raise (open_rec k u t)
  | .catch t1 t2 => .catch (open_rec k u t1) (open_rec k u t2)

/-- `t ^^ u ≡ {0 ~> u} t`. -/
def open_trm (t u : trm) : trm := open_rec 0 u t

/-- `t ^ u` is opening; the Rocq notation `t ^ x` is `t ^ fvar x`. -/
instance : HPow trm trm trm := ⟨open_trm⟩

@[simp] theorem hpow_eq_open_trm (t u : trm) : t ^ u = open_trm t u := rfl

/-! ## Local closure -/

/-- The Rocq name `term`: locally closed pre-terms, with the cofinite rule for `abs`. -/
inductive term : trm → Prop
  | var (x : Atom) : term (fvar x)
  | abs {t : trm} (L : Finset Atom) : (∀ x ∉ L, term (t ^ fvar x)) → term (abs t)
  | app {t1 t2 : trm} : term t1 → term t2 → term (app t1 t2)
  | raise {t : trm} : term t → term (raise t)
  | catch {t1 t2 : trm} : term t1 → term t2 → term (.catch t1 t2)

/-- The paper's name for the Rocq development's `term` (locally closed, §3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.abs := term.abs
alias lc.app := term.app
alias lc.raise := term.raise
alias lc.«catch» := term.«catch»

/-! ## Typing -/

variable {atm : Type}

/-- `E |= t ~: T`. -/
inductive typing : env (typ atm) → trm → typ atm → Prop
  | var {E : env (typ atm)} {x : Atom} {T : typ atm} : ok E → binds x T E → typing E (fvar x) T
  | abs {E : env (typ atm)} {U T : typ atm} {t : trm} (L : Finset Atom) :
      (∀ x ∉ L, typing (E & x ~ U) (t ^ fvar x) T) → typing E (abs t) (typ.arrow U T)
  | app {E : env (typ atm)} {S T : typ atm} {t1 t2 : trm} :
      typing E t1 (typ.arrow S T) → typing E t2 S → typing E (app t1 t2) T
  | raise {E : env (typ atm)} {t : trm} {T : typ atm} :
      typing E t typ.exn → typing E (raise t) T
  | catch {E : env (typ atm)} {t1 t2 : trm} {T : typ atm} :
      typing E t1 (typ.arrow typ.exn T) → typing E t2 T → typing E (.catch t1 t2) T

/-! ## Values, exception generation, reduction -/

/-- Only abstractions are values. -/
inductive value : trm → Prop
  | abs {t : trm} : lc (abs t) → value (abs t)

/-- `fails t e`: evaluating `t` raises the exception value `e`. -/
inductive fails : trm → trm → Prop
  | raise_val {t : trm} : value t → fails (raise t) t
  | raise_1 {t e : trm} : fails t e → fails (raise t) e
  | app_1 {t1 t2 e : trm} : lc t2 → fails t1 e → fails (app t1 t2) e
  | app_2 {t1 t2 e : trm} : value t1 → fails t2 e → fails (app t1 t2) e

/-- One step of call-by-value reduction, `t --> t'`. -/
inductive red : trm → trm → Prop
  | beta {t1 t2 : trm} : lc (abs t1) → value t2 → red (app (abs t1) t2) (t1 ^ t2)
  | app_1 {t1 t1' t2 : trm} : lc t2 → red t1 t1' → red (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : value t1 → red t2 t2' → red (app t1 t2) (app t1 t2')
  | catch_2 {t1 t2 t2' : trm} : lc t1 → red t2 t2' → red (.catch t1 t2) (.catch t1 t2')
  | catch_val {t1 t2 : trm} : lc t1 → value t2 → red (.catch t1 t2) t2
  | catch_exn {t1 t2 e : trm} : lc t1 → fails t2 e → red (.catch t1 t2) (app t1 e)
  | raise_1 {t1 t1' : trm} : red t1 t1' → red (raise t1) (raise t1')

/-! ## The statements to prove -/

variable (atm) in
/-- Typing is preserved by reduction. -/
def preservation : Prop :=
  ∀ (E : env (typ atm)) (t t' : trm) (T : typ atm), typing E t T → red t t' → typing E t' T

variable (atm) in
/-- A closed well-typed term is a value, raises an exception, or reduces. -/
def progress : Prop :=
  ∀ (t : trm) (T : typ atm), typing ([] : env (typ atm)) t T →
    value t ∨ (∃ e, fails t e) ∨ (∃ t', red t t')

end LN.STLC_Exn
