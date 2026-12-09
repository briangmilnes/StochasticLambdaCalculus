/-
Safety for the simply-typed λ-calculus with datatypes (unit, products, sums) and pattern
matching: the definitions the statements of the main results mention. Arthur's counterpart is
`ln/STLC_Data_Definitions.v` (Charguéraud, July 2007).

| #  | Arthur (Rocq)                          | Lean                                         |
| -- | -------------------------------------- | -------------------------------------------- |
| 1  | `typ` (`typ_var` … `typ_sum`)          | `typ` (`.var`, `.arrow`, `.unit`, `.prod`, `.sum`) |
| 2  | `pat` (`pat_bvar` … `pat_inj2`)        | `pat` (`.bvar`, `.wild`, `.unit`, `.pair`, `.inj1`, `.inj2`) |
| 3  | `trm` (`trm_bvar` … `trm_inj2`)        | `trm` (`.bvar`, `.fvar`, `.abs`, `.fix`, `.match`, `.app`, `.unit`, `.pair`, `.inj1`, `.inj2`) |
| 4  | `pat_arity`                            | `pat_arity`                                  |
| 5  | `pat_match`                            | `pat_match`                                  |
| 6  | `trm_def`, `trm_nth`                   | `trm_def`, `trm_nth`                         |
| 7  | `opens_rec k us t`, `{k ~> us} t`      | `opens_rec k us t`                           |
| 8  | `opens t us`, `t ^^ us`                | `opens t us`, `t ^ us` (`HPow trm (List trm) trm`) |
| 9  | `open t u`                             | `opens t [u]`                                |
| 10 | `trm_fvars`, `t ^ xs`                  | `trm_fvars`, `t ^ trm_fvars xs`              |
| 11 | `term`                                 | `lc`                                         |
| 12 | `bodys n t`                            | `bodys n t`                                  |
| 13 | `env`                                  | `env typ` of `LibEnv.lean`                   |
| 14 | TLC `iter_push`, `xs ~* Us`            | `iter_push xs Us` (HOIST section below)      |
| 15 | `pat_typing`, `Us \= p ~: T`           | `pat_typing Us p T`                          |
| 16 | `typing`, `E |= t ~: T`                | `typing E t T`                               |
| 17 | `value`                                | `value`                                      |
| 18 | `red`, `t --> t'`                      | `red t t'`                                   |
| 19 | `preservation`                         | `preservation`                               |
| 20 | `progress`                             | `progress`                                   |

A bound variable is a pair `bvar i j`: `i` is the de Bruijn index of the binder and `j` the
position of the variable among the names that binder introduces (paper §7.1, "multiple
binders"). `abs` binds 1 name, `fix` binds 2 (index `0 0` is the argument `x`, `0 1` is the
function `f`), and the first branch of `match t p e t2` binds `pat_arity p` names. TLC's
`fresh L n xs` is `fresh_names L n xs` of `LibVar.lean`.

Everything is in `namespace LN.STLC_Data`. Arthur's rule names become constructor names:
`red_match_some` is `red.match_some`, `pat_typing_pair` is `pat_typing.pair`, and so on.
The one exception is `red_match_1`, which is `red.match_t1`: Lean reserves `match_1` for
auxiliary declarations generated from `match` expressions (linter `auxLemma`).
`match` is a Lean keyword, so the constructor is written `.match` or `trm.match`.
-/
import LocallyNameless.LibEnv

namespace LN.STLC_Data

/-! ## HOIST: to LibEnv.lean

TLC `iter_push xs vs`, notation `xs ~* vs`: push `x₁ ~ v₁`, then `x₂ ~ v₂`, …, so the last
pair is the most recent binding. With the newest-first list representation of `LibEnv.lean`
this is the reversed `zip`. -/

/-- TLC `iter_push xs vs` (`xs ~* vs`). -/
def iter_push {A : Type} (xs : List Atom) (vs : List A) : env A := (List.zip xs vs).reverse

/-- TLC `iter_push_cons`: `(x :: xs) ~* (v :: vs) = (x ~ v) & (xs ~* vs)`, applied under `E`. -/
theorem iter_push_cons {A : Type} (E : env A) (x : Atom) (v : A) (xs : List Atom) (vs : List A) :
    E & iter_push (x :: xs) (v :: vs) = E & x ~ v & iter_push xs vs := by
  simp [iter_push, concat, single]

/-! ## Types, patterns, pre-terms -/

/-- Types: `T := A | T1 → T2 | unit | T1 × T2 | T1 + T2`. -/
inductive typ : Type
  | var : Atom → typ
  | arrow : typ → typ → typ
  | unit : typ
  | prod : typ → typ → typ
  | sum : typ → typ → typ
  deriving DecidableEq, Repr

/-- Patterns; `bvar` binds one name, the other leaves bind none. -/
inductive pat : Type
  | bvar : pat
  | wild : pat
  | unit : pat
  | pair : pat → pat → pat
  | inj1 : pat → pat
  | inj2 : pat → pat
  deriving DecidableEq, Repr

/-- Locally nameless pre-terms with multiple binders. -/
inductive trm : Type
  | bvar : ℕ → ℕ → trm
  | fvar : Atom → trm
  | abs : trm → trm
  | fix : trm → trm
  | «match» : trm → pat → trm → trm → trm
  | app : trm → trm → trm
  | unit : trm
  | pair : trm → trm → trm
  | inj1 : trm → trm
  | inj2 : trm → trm
  deriving DecidableEq, Repr

open trm

/-- The number of names a pattern binds. -/
@[simp] def pat_arity : pat → ℕ
  | .bvar      => 1
  | .wild      => 0
  | .unit      => 0
  | .pair p1 p2 => pat_arity p1 + pat_arity p2
  | .inj1 p1   => pat_arity p1
  | .inj2 p1   => pat_arity p1

/-- Pattern matching: the list of terms bound by the pattern's variables, left to right. -/
@[simp] def pat_match : pat → trm → Option (List trm)
  | .bvar, t1 => some [t1]
  | .wild, _ => some []
  | .unit, .unit => some []
  | .pair p1 p2, .pair t1 t2 =>
    match pat_match p1 t1, pat_match p2 t2 with
    | some r1, some r2 => some (r1 ++ r2)
    | _, _ => none
  | .inj1 p1, .inj1 t1 => pat_match p1 t1
  | .inj2 p1, .inj2 t1 => pat_match p1 t1
  | _, _ => none

/-- The default term returned by `trm_nth` past the end of the list. -/
def trm_def : trm := bvar 0 0

/-- `List.nth n ts trm_def`. -/
def trm_nth (n : ℕ) (ts : List trm) : trm := ts.getD n trm_def

/-! ## Opening -/

/-- `{k ~> us} t`: replace `bvar k j` by the `j`-th term of `us`.

As in Arthur's file, the default branch `t2` of `match t1 p e t2` is opened at `k + 1`,
although `lc` and `typing` treat `t2` as outside the pattern's binder. The convention is
consistent (inside `t2` the enclosing binder at depth `k` is `bvar (k + 1) j`, and no
`bvar 0 j` in `t2` is ever locally closed), and every result below holds with it. -/
@[simp] def opens_rec (k : ℕ) (us : List trm) : trm → trm
  | bvar i j       => if k = i then trm_nth j us else bvar i j
  | fvar x         => fvar x
  | .abs t1        => abs (opens_rec (k + 1) us t1)
  | .fix t1        => fix (opens_rec (k + 1) us t1)
  | .match t1 p e t2 => .match (opens_rec k us t1) p (opens_rec (k + 1) us e)
                        (opens_rec (k + 1) us t2)
  | app t1 t2      => app (opens_rec k us t1) (opens_rec k us t2)
  | .unit          => unit
  | pair t1 t2     => pair (opens_rec k us t1) (opens_rec k us t2)
  | inj1 t1        => inj1 (opens_rec k us t1)
  | inj2 t1        => inj2 (opens_rec k us t1)

/-- `t ^^ us ≡ {0 ~> us} t`. -/
def opens (t : trm) (us : List trm) : trm := opens_rec 0 us t

/-- `t ^ us` is opening with a list of terms; Arthur's `t ^ xs` is `t ^ trm_fvars xs`. -/
instance : HPow trm (List trm) trm := ⟨opens⟩

@[simp] theorem hpow_eq_opens (t : trm) (us : List trm) : t ^ us = opens t us := rfl

/-- The list of free variables `fvar x` for `x ∈ xs`. -/
def trm_fvars (xs : List Atom) : List trm := xs.map fvar

/-! ## Local closure -/

/-- Arthur's `term`: locally closed pre-terms, with cofinite rules for the three binders. -/
inductive lc : trm → Prop
  | var (x : Atom) : lc (fvar x)
  | abs {t1 : trm} (L : Finset Atom) :
      (∀ x, fresh_names L 1 [x] → lc (t1 ^ trm_fvars [x])) → lc (abs t1)
  | fix {t1 : trm} (L : Finset Atom) :
      (∀ x f, fresh_names L 2 [x, f] → lc (t1 ^ trm_fvars [x, f])) → lc (fix t1)
  | app {t1 t2 : trm} : lc t1 → lc t2 → lc (app t1 t2)
  | «match» {t1 : trm} {p : pat} {e t2 : trm} (L : Finset Atom) :
      lc t1 → (∀ xs, fresh_names L (pat_arity p) xs → lc (e ^ trm_fvars xs)) → lc t2 →
      lc (.match t1 p e t2)
  | unit : lc unit
  | pair {t1 t2 : trm} : lc t1 → lc t2 → lc (pair t1 t2)
  | inj1 {t1 : trm} : lc t1 → lc (inj1 t1)
  | inj2 {t1 : trm} : lc t1 → lc (inj2 t1)

/-- `bodys n t`: `t ^ xs` is locally closed for every list `xs` of `n` fresh names. -/
def bodys (n : ℕ) (t : trm) : Prop :=
  ∃ L : Finset Atom, ∀ xs, fresh_names L n xs → lc (t ^ trm_fvars xs)

/-! ## Typing -/

/-- `Us \= p ~: T`: the pattern `p` matches values of type `T` and binds names of types `Us`. -/
inductive pat_typing : List typ → pat → typ → Prop
  | bvar (T : typ) : pat_typing [T] .bvar T
  | wild (T : typ) : pat_typing [] .wild T
  | unit : pat_typing [] .unit .unit
  | pair {p1 p2 : pat} {T1 T2 : typ} {Us1 Us2 : List typ} :
      pat_typing Us1 p1 T1 → pat_typing Us2 p2 T2 →
      pat_typing (Us1 ++ Us2) (.pair p1 p2) (.prod T1 T2)
  | inj1 {T2 : typ} {p1 : pat} {T1 : typ} {Us1 : List typ} :
      pat_typing Us1 p1 T1 → pat_typing Us1 (.inj1 p1) (.sum T1 T2)
  | inj2 {T2 : typ} {p1 : pat} {T1 : typ} {Us1 : List typ} :
      pat_typing Us1 p1 T2 → pat_typing Us1 (.inj2 p1) (.sum T1 T2)

/-- `E |= t ~: T`. -/
inductive typing : env typ → trm → typ → Prop
  | var {E : env typ} {x : Atom} {T : typ} : ok E → binds x T E → typing E (fvar x) T
  | abs {E : env typ} {U T : typ} {t1 : trm} (L : Finset Atom) :
      (∀ x, fresh_names L 1 [x] → typing (E & x ~ U) (t1 ^ trm_fvars [x]) T) →
      typing E (abs t1) (.arrow U T)
  | fix {E : env typ} {U T : typ} {t1 : trm} (L : Finset Atom) :
      (∀ x f, fresh_names L 2 [x, f] →
        typing (E & f ~ .arrow U T & x ~ U) (t1 ^ trm_fvars [x, f]) T) →
      typing E (fix t1) (.arrow U T)
  | «match» {T : typ} {Us : List typ} (L : Finset Atom) {R : typ} {E : env typ}
      {t1 : trm} {p : pat} {e t2 : trm} :
      typing E t1 T → pat_typing Us p T →
      (∀ xs, fresh_names L (pat_arity p) xs → typing (E & iter_push xs Us) (e ^ trm_fvars xs) R) →
      typing E t2 R → typing E (.match t1 p e t2) R
  | app {S T : typ} {E : env typ} {t1 t2 : trm} :
      typing E t1 (.arrow S T) → typing E t2 S → typing E (app t1 t2) T
  | unit {E : env typ} : ok E → typing E unit .unit
  | pair {E : env typ} {t1 t2 : trm} {T1 T2 : typ} :
      typing E t1 T1 → typing E t2 T2 → typing E (pair t1 t2) (.prod T1 T2)
  | inj1 {T2 : typ} {E : env typ} {t1 : trm} {T1 : typ} :
      typing E t1 T1 → typing E (inj1 t1) (.sum T1 T2)
  | inj2 {T1 : typ} {E : env typ} {t1 : trm} {T2 : typ} :
      typing E t1 T2 → typing E (inj2 t1) (.sum T1 T2)

/-! ## Values and reduction -/

/-- Values: abstractions, fixpoints, unit, and pairs and injections of values. -/
inductive value : trm → Prop
  | abs {t1 : trm} : bodys 1 t1 → value (abs t1)
  | fix {t1 : trm} : bodys 2 t1 → value (fix t1)
  | unit : value unit
  | pair {v1 v2 : trm} : value v1 → value v2 → value (pair v1 v2)
  | inj1 {v1 : trm} : value v1 → value (inj1 v1)
  | inj2 {v1 : trm} : value v1 → value (inj2 v1)

/-- One step of call-by-value reduction, `t --> t'`. -/
inductive red : trm → trm → Prop
  | beta {t1 t2 : trm} : lc (abs t1) → value t2 → red (app (abs t1) t2) (t1 ^ [t2])
  | fix {t1 t2 : trm} : lc (fix t1) → value t2 →
      red (app (fix t1) t2) (t1 ^ [t2, fix t1])
  | match_some {ts : List trm} {t1 : trm} {p : pat} {e t2 : trm} :
      value t1 → bodys (pat_arity p) e → lc t2 → pat_match p t1 = some ts →
      red (.match t1 p e t2) (e ^ ts)
  | match_none {t1 : trm} {p : pat} {e t2 : trm} :
      value t1 → bodys (pat_arity p) e → lc t2 → pat_match p t1 = none →
      red (.match t1 p e t2) t2
  | app_1 {t1 t1' t2 : trm} : red t1 t1' → lc t2 → red (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : value t1 → red t2 t2' → red (app t1 t2) (app t1 t2')
  | match_t1 {t1 t1' : trm} {p : pat} {e t2 : trm} :
      red t1 t1' → bodys (pat_arity p) e → lc t2 → red (.match t1 p e t2) (.match t1' p e t2)
  | pair_1 {t1 t1' t2 : trm} : red t1 t1' → lc t2 → red (pair t1 t2) (pair t1' t2)
  | pair_2 {t1 t2 t2' : trm} : value t1 → red t2 t2' → red (pair t1 t2) (pair t1 t2')
  | inj1_1 {t1 t1' : trm} : red t1 t1' → red (inj1 t1) (inj1 t1')
  | inj2_1 {t1 t1' : trm} : red t1 t1' → red (inj2 t1) (inj2 t1')

/-! ## The statements to prove -/

/-- Typing is preserved by reduction. -/
def preservation : Prop :=
  ∀ (E : env typ) (t t' : trm) (T : typ), typing E t T → red t t' → typing E t' T

/-- A closed well-typed term is a value or reduces. -/
def progress : Prop :=
  ∀ (t : trm) (T : typ), typing ([] : env typ) t T → value t ∨ ∃ t', red t t'

end LN.STLC_Data
