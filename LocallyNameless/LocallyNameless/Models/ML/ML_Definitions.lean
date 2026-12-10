/-
Preservation and progress for mini-ML (call-by-value): the definitions the statements of the
main results mention. The counterpart in Charguéraud's Rocq development is
`ln/ML_Definitions.v` (July 2007).
The language has ML type schemes (let-polymorphism), patterns, `let`, recursive functions,
natural numbers with addition, pairs, sums, references with a store, and exceptions.

| #  | Rocq                                       | Lean                                          |
| -- | ------------------------------------------ | --------------------------------------------- |
| 1  | `typ` (`typ_bvar` … `typ_ref`)             | `typ` (`.bvar`, `.fvar`, `.arrow`, `.unit`, `.nat`, `.prod`, `.sum`, `.ref`) |
| 2  | `typ_def`, `typ_inhab`                     | `typ_def`, `Inhabited typ`                    |
| 3  | `typ_fv`                                   | `typ_fv`                                      |
| 4  | `Parameter typ_exn`, `typ_exn_fresh`       | section variable `typ_exn : typ`; hypothesis `typ_exn_fresh : typ_fv typ_exn = ∅` where used (gap 3) |
| 5  | `sch`, `Sch n T`, `sch_arity`, `sch_type`  | `sch`, `sch.mk n T`, `sch.arity`, `sch.type`  |
| 6  | `typ_open T Vs`                            | `typ_open T Vs` (`List.getD`, default `typ_def`) |
| 7  | `typ_fvars`, `typ_open_vars`               | `typ_fvars`, `typ_open_vars`                  |
| 8  | `sch_open M Vs` (`M ^^ Vs`)                | `sch_open M Vs`                               |
| 9  | `sch_open_vars M Xs` (`M ^ Xs`)            | `sch_open_vars M Xs`, written `M ^ Xs`        |
| 10 | `type`                                     | `type`                                        |
| 11 | `types` (`list_for_n type`)                | `types`; TLC `list_for_n` of `LibList.lean`   |
| 12 | `typ_body`, `scheme`                       | `typ_body`, `scheme`                          |
| 13 | `loc := var`                               | `loc := Atom`                                 |
| 14 | `pat` (`pat_bvar` … `pat_inj2`)            | `pat` (`.bvar`, `.wild`, `.unit`, `.pair`, `.inj1`, `.inj2`) |
| 15 | `trm` (`trm_bvar` … `trm_catch`)           | `trm` (`.bvar`, `.fvar`, `.abs`, `.fix`, `.let`, `.match`, `.app`, `.unit`, `.nat`, `.add`, `.pair`, `.inj1`, `.inj2`, `.loc`, `.ref`, `.get`, `.set`, `.raise`, `.catch`) |
| 16 | `trm_def`, `trm_inhab`                     | `trm_def`, `Inhabited trm`                    |
| 17 | `pat_arity`, `pat_match`                   | `pat_arity`, `pat_match`                      |
| 18 | `trm_nth`                                  | `trm_nth` (`List.getD`, default `trm_def`)    |
| 19 | `opens_rec k us t` (`{k ~> us} t`)         | `opens_rec k us t`                            |
| 20 | `opens t us` (`t ^^ us`), `open`           | `opens t us`; `open t u` is `opens t [u]`     |
| 21 | `trm_fvars`, `t ^ xs`                      | `trm_fvars`, `t ^ xs`                         |
| 22 | `term`                                     | `term` (paper's `lc` is an `abbrev`)          |
| 23 | `bodys`                                    | `bodys`                                       |
| 24 | `sto`, `sto_ok`                            | `sto := env trm`, `sto_ok`                    |
| 25 | `value`, `fails`                           | `value`, `fails`                              |
| 26 | `conf := trm * sto`, `red`, `c --> c'`     | `conf := trm × sto`; `red t mu t' mu'` (the pair `(t, mu)` is two arguments) |
| 27 | `env := LibEnv.env sch`                    | `env sch` of `LibEnv.lean`                    |
| 28 | `phi`, `phi_ok`                            | `phi := env typ`, `phi_ok`                    |
| 29 | `pat_typing`, `Us \= p ~: T`               | `pat_typing Us p T`                           |
| 30 | `typing`, `E ! P |= t ~: T`                | `typing typ_exn E P t T`                      |
| 31 | `sto_typing`, `P |== mu`                   | `sto_typing typ_exn P mu`                     |
| 32 | `preservation`, `progress`                 | `preservation typ_exn`, `progress typ_exn`    |
| 33 | TLC `fresh L n xs`                         | `fresh_names L n xs` of `LibVar.lean`         |
| 34 | TLC `xs ~* vs` (`singles`)                 | `singles xs vs` of `LibEnv.lean`              |
| 35 | TLC `extends E F`                          | `«extends» E F` of `LibEnv.lean`              |
| 36 | TLC `x # E`                                | `x ∉ dom E`                                   |

Gap 3 (plan `plans/LocallyNameless-Rocq-Proofs.md`): the Rocq file declares the exception type
with `Parameter typ_exn : typ` and the axiom `typ_exn_fresh : typ_fv typ_exn = \{}`. Here
`typ_exn` is a section variable, so `typing`, `sto_typing`, `preservation`, and `progress` take
it as their first explicit argument, and every result holds for every `typ_exn : typ`. The
freshness axiom becomes a hypothesis `typ_exn_fresh` of exactly the results that use it
(type substitution, hence preservation); progress holds without it. A concrete closed type
such as `typ.unit` would also work; the section variable keeps the generality of the Rocq file.

Binders. A bound variable is `bvar i j`: `i` counts enclosing binders (de Bruijn level of
the binder, relative to depth) and `j` selects one of the several names that binder
introduces (paper §7). `abs` and `let` bind one name, `fix` binds two (`bvar 0 0` is the
argument, `bvar 0 1` the function itself), and the branch `b` of `match t1 p b t2` binds
`pat_arity p` names. The single-binder rules of `lc` and `typing` quantify `∀ x ∉ L`, the
paper's cofinite form; the Rocq file writes `fresh L 1 (x::nil)`, the same condition. The others use
`fresh_names L n xs` of `LibVar.lean`, TLC's `fresh L n xs`.

The Rocq `opens_rec` opens the `else` branch `t2` of `match t1 p b t2` at level `k + 1`, as if
it were under the pattern's binder, though it is not. This file copies the definition; it is
harmless because `lc` requires `t2` to be locally closed, so opening `t2` at any level is the
identity (`open_rec_term`).

Everything is in `namespace LN.ML`. `let`, `match`, and `catch` are Lean keywords, so those
constructors are written `.«let»`, `.«match»`, `.«catch»` in terms. The Rocq rule names become
constructor names (`red_beta` is `red.beta`, `fails_raise_val` is `fails.raise_val`), except
`red_match_1`, which is `red.mat_1`: Lean reserves `match_1` for auxiliary declarations
(the name `fails_mat_1` is the Rocq development's own).
-/
import LocallyNameless.LibEnv
import LocallyNameless.LibList

namespace LN.ML

/-! ## Types -/

/-- Grammar of types. -/
inductive typ : Type
  | bvar : ℕ → typ
  | fvar : Atom → typ
  | arrow : typ → typ → typ
  | unit : typ
  | nat : typ
  | prod : typ → typ → typ
  | sum : typ → typ → typ
  | ref : typ → typ
  deriving DecidableEq, Repr

/-- The default type, returned by `typ_open` for an index past the end of the list. -/
def typ_def : typ := typ.unit

instance : Inhabited typ := ⟨typ_def⟩

/-- Free variables of a type. -/
@[simp] def typ_fv : typ → Finset Atom
  | .bvar _      => ∅
  | .fvar x      => {x}
  | .arrow T1 T2 => typ_fv T1 ∪ typ_fv T2
  | .unit        => ∅
  | .nat         => ∅
  | .prod T1 T2  => typ_fv T1 ∪ typ_fv T2
  | .sum T1 T2   => typ_fv T1 ∪ typ_fv T2
  | .ref T1      => typ_fv T1

/-- Type schemes `∀ (arity). type`. -/
structure sch : Type where
  arity : ℕ
  type : typ

/-- Opening the body of a type scheme with a list of types. -/
@[simp] def typ_open : typ → List typ → typ
  | .bvar i, Vs      => Vs.getD i typ_def
  | .fvar x, _       => .fvar x
  | .arrow T1 T2, Vs => .arrow (typ_open T1 Vs) (typ_open T2 Vs)
  | .unit, _         => .unit
  | .nat, _          => .nat
  | .prod T1 T2, Vs  => .prod (typ_open T1 Vs) (typ_open T2 Vs)
  | .sum T1 T2, Vs   => .sum (typ_open T1 Vs) (typ_open T2 Vs)
  | .ref T1, Vs      => .ref (typ_open T1 Vs)

/-- Type variables as types. -/
def typ_fvars (Xs : List Atom) : List typ := Xs.map typ.fvar

/-- Opening the body of a type scheme with type variables. -/
def typ_open_vars (T : typ) (Xs : List Atom) : typ := typ_open T (typ_fvars Xs)

/-- Instantiation of a type scheme, the Rocq `M ^^ Vs`. -/
def sch_open (M : sch) (Vs : List typ) : typ := typ_open M.type Vs

/-- Instantiation of a type scheme with type variables, the Rocq `M ^ Xs`. -/
def sch_open_vars (M : sch) (Xs : List Atom) : typ := typ_open_vars M.type Xs

instance : HPow sch (List Atom) typ := ⟨sch_open_vars⟩

@[simp] theorem hpow_sch_eq (M : sch) (Xs : List Atom) : M ^ Xs = sch_open_vars M Xs := rfl

/-- Locally closed types. -/
inductive type : typ → Prop
  | fvar (X : Atom) : type (.fvar X)
  | arrow {T1 T2 : typ} : type T1 → type T2 → type (.arrow T1 T2)
  | unit : type .unit
  | nat : type .nat
  | prod {T1 T2 : typ} : type T1 → type T2 → type (.prod T1 T2)
  | sum {T1 T2 : typ} : type T1 → type T2 → type (.sum T1 T2)
  | ref {T1 : typ} : type T1 → type (.ref T1)

/-- A list of `n` locally closed types. -/
def types : ℕ → List typ → Prop := list_for_n type

/-- `T` is the body of a scheme of arity `n`. -/
def typ_body (n : ℕ) (T : typ) : Prop :=
  ∃ L : Finset Atom, ∀ Xs, fresh_names L n Xs → type (typ_open_vars T Xs)

/-- A well-formed type scheme. -/
def scheme (M : sch) : Prop := typ_body M.arity M.type

/-! ## Terms -/

/-- Store locations. -/
abbrev loc := Atom

/-- Grammar of patterns. -/
inductive pat : Type
  | bvar : pat
  | wild : pat
  | unit : pat
  | pair : pat → pat → pat
  | inj1 : pat → pat
  | inj2 : pat → pat
  deriving DecidableEq, Repr

/-- Grammar of terms. `bvar i j` is the `j`-th name bound by the `i`-th enclosing binder. -/
inductive trm : Type
  | bvar : ℕ → ℕ → trm
  | fvar : Atom → trm
  | abs : trm → trm
  | fix : trm → trm
  | «let» : trm → trm → trm
  | «match» : trm → pat → trm → trm → trm
  | app : trm → trm → trm
  | unit : trm
  | nat : ℕ → trm
  | add : trm
  | pair : trm → trm → trm
  | inj1 : trm → trm
  | inj2 : trm → trm
  | loc : loc → trm
  | ref : trm → trm
  | get : trm → trm
  | set : trm → trm → trm
  | raise : trm → trm
  | «catch» : trm → trm → trm
  deriving DecidableEq, Repr

/-- The default term, returned by `trm_nth` for an index past the end of the list. -/
def trm_def : trm := trm.unit

instance : Inhabited trm := ⟨trm_def⟩

/-- The number of names a pattern binds. -/
@[simp] def pat_arity : pat → ℕ
  | .bvar       => 1
  | .wild       => 0
  | .unit       => 0
  | .pair p1 p2 => pat_arity p1 + pat_arity p2
  | .inj1 p1    => pat_arity p1
  | .inj2 p1    => pat_arity p1

/-- Pattern matching: the list of terms bound by the pattern, or `none` on mismatch. -/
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

/-- The `n`-th term of a list. -/
def trm_nth (n : ℕ) (ts : List trm) : trm := ts.getD n trm_def

/-- `{k ~> us} t`: replace the names bound by the binder of index `k` with `us`. -/
@[simp] def opens_rec (k : ℕ) (us : List trm) : trm → trm
  | .bvar i j => if k = i then trm_nth j us else .bvar i j
  | .fvar x => .fvar x
  | .abs t1 => .abs (opens_rec (k + 1) us t1)
  | .fix t1 => .fix (opens_rec (k + 1) us t1)
  | .«let» t1 t2 => .«let» (opens_rec k us t1) (opens_rec (k + 1) us t2)
  | .«match» t1 p1 b t2 =>
    .«match» (opens_rec k us t1) p1 (opens_rec (k + 1) us b) (opens_rec (k + 1) us t2)
  | .app t1 t2 => .app (opens_rec k us t1) (opens_rec k us t2)
  | .unit => .unit
  | .nat n => .nat n
  | .add => .add
  | .pair t1 t2 => .pair (opens_rec k us t1) (opens_rec k us t2)
  | .inj1 t1 => .inj1 (opens_rec k us t1)
  | .inj2 t1 => .inj2 (opens_rec k us t1)
  | .loc l => .loc l
  | .ref t1 => .ref (opens_rec k us t1)
  | .get t1 => .get (opens_rec k us t1)
  | .set t1 t2 => .set (opens_rec k us t1) (opens_rec k us t2)
  | .raise t1 => .raise (opens_rec k us t1)
  | .«catch» t1 t2 => .«catch» (opens_rec k us t1) (opens_rec k us t2)

/-- `t ^^ us`. -/
def opens (t : trm) (us : List trm) : trm := opens_rec 0 us t

/-- Term variables as terms. -/
def trm_fvars (xs : List Atom) : List trm := xs.map trm.fvar

/-- `t ^ xs`: opening with names. -/
instance : HPow trm (List Atom) trm := ⟨fun t xs => opens t (trm_fvars xs)⟩

@[simp] theorem hpow_trm_eq (t : trm) (xs : List Atom) : t ^ xs = opens t (trm_fvars xs) := rfl

/-- The Rocq predicate `term`: locally closed pre-terms, with cofinite rules for the binders. -/
inductive term : trm → Prop
  | var (x : Atom) : term (.fvar x)
  | abs {t1 : trm} (L : Finset Atom) : (∀ x ∉ L, term (t1 ^ [x])) → term (.abs t1)
  | fix {t1 : trm} (L : Finset Atom) :
      (∀ f x, fresh_names L 2 [x, f] → term (t1 ^ [x, f])) → term (.fix t1)
  | «let» {t1 t2 : trm} (L : Finset Atom) :
      term t1 → (∀ x ∉ L, term (t2 ^ [x])) → term (.«let» t1 t2)
  | «match» {t1 b t2 : trm} {p : pat} (L : Finset Atom) :
      term t1 → (∀ xs, fresh_names L (pat_arity p) xs → term (b ^ xs)) → term t2 →
      term (.«match» t1 p b t2)
  | app {t1 t2 : trm} : term t1 → term t2 → term (.app t1 t2)
  | unit : term .unit
  | nat (n : ℕ) : term (.nat n)
  | add : term .add
  | pair {t1 t2 : trm} : term t1 → term t2 → term (.pair t1 t2)
  | inj1 {t1 : trm} : term t1 → term (.inj1 t1)
  | inj2 {t1 : trm} : term t1 → term (.inj2 t1)
  | loc (l : loc) : term (.loc l)
  | ref {t1 : trm} : term t1 → term (.ref t1)
  | get {t1 : trm} : term t1 → term (.get t1)
  | set {t1 t2 : trm} : term t1 → term t2 → term (.set t1 t2)
  | raise {t1 : trm} : term t1 → term (.raise t1)
  | «catch» {t1 t2 : trm} : term t1 → term t2 → term (.«catch» t1 t2)

/-- The paper's name for the Rocq predicate `term` (locally closed, §3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.abs := term.abs
alias lc.fix := term.fix
alias lc.«let» := term.«let»
alias lc.«match» := term.«match»
alias lc.app := term.app
alias lc.unit := term.unit
alias lc.nat := term.nat
alias lc.add := term.add
alias lc.pair := term.pair
alias lc.inj1 := term.inj1
alias lc.inj2 := term.inj2
alias lc.loc := term.loc
alias lc.ref := term.ref
alias lc.get := term.get
alias lc.set := term.set
alias lc.raise := term.raise
alias lc.«catch» := term.«catch»

/-- `bodys n t`: `t ^ xs` is locally closed for every list `xs` of `n` fresh names. -/
def bodys (n : ℕ) (t : trm) : Prop :=
  ∃ L : Finset Atom, ∀ xs, fresh_names L n xs → lc (t ^ xs)

/-! ## Semantics -/

/-- Stores map locations to terms. -/
abbrev sto := env trm

/-- The Rocq `conf`: configurations, a term with a store. `red` takes the two components as
separate arguments (`red t mu t' mu'`), so `conf` appears only in this name. -/
abbrev conf := trm × sto

/-- Well-formed stores: every stored term is locally closed. -/
inductive sto_ok : sto → Prop
  | empty : sto_ok []
  | push {mu : sto} {l : loc} {t : trm} : sto_ok mu → lc t → sto_ok (mu & l ~ t)

/-- Values. -/
inductive value : trm → Prop
  | abs {t1 : trm} : lc (.abs t1) → value (.abs t1)
  | fix {t1 : trm} : lc (.fix t1) → value (.fix t1)
  | nat (n : ℕ) : value (.nat n)
  | add : value .add
  | add_1 (n : ℕ) : value (.app .add (.nat n))
  | pair {v1 v2 : trm} : value v1 → value v2 → value (.pair v1 v2)
  | inj1 {v1 : trm} : value v1 → value (.inj1 v1)
  | inj2 {v1 : trm} : value v1 → value (.inj2 v1)
  | unit : value .unit
  | loc (l : loc) : value (.loc l)

/-- `fails t e`: evaluating `t` raises the exception value `e`. -/
inductive fails : trm → trm → Prop
  | raise_val {t1 : trm} : value t1 → fails (.raise t1) t1
  | app_1 {t1 t2 e : trm} : lc t2 → fails t1 e → fails (.app t1 t2) e
  | app_2 {t1 t2 e : trm} : value t1 → fails t2 e → fails (.app t1 t2) e
  | let_1 {t1 t2 e : trm} : bodys 1 t2 → fails t1 e → fails (.«let» t1 t2) e
  | pair_1 {t1 t2 e : trm} : lc t2 → fails t1 e → fails (.pair t1 t2) e
  | pair_2 {t1 t2 e : trm} : value t1 → fails t2 e → fails (.pair t1 t2) e
  | inj_1 {t1 e : trm} : fails t1 e → fails (.inj1 t1) e
  | inj_2 {t1 e : trm} : fails t1 e → fails (.inj2 t1) e
  | mat_1 {t1 b t2 e : trm} {p : pat} :
      bodys (pat_arity p) b → lc t2 → fails t1 e → fails (.«match» t1 p b t2) e
  | ref_1 {t1 e : trm} : fails t1 e → fails (.ref t1) e
  | get_1 {t1 e : trm} : fails t1 e → fails (.get t1) e
  | set_1 {t1 t2 e : trm} : fails t1 e → lc t2 → fails (.set t1 t2) e
  | set_2 {t1 t2 e : trm} : value t1 → fails t2 e → fails (.set t1 t2) e
  | raise_1 {t1 e : trm} : fails t1 e → fails (.raise t1) e

/-- One step of reduction of configurations, the Rocq `(t, mu) --> (t', mu')`. -/
inductive red : trm → sto → trm → sto → Prop
  | beta {mu : sto} {t1 t2 : trm} :
      sto_ok mu → lc (.abs t1) → value t2 → red (.app (.abs t1) t2) mu (opens t1 [t2]) mu
  | fix {mu : sto} {t1 t2 : trm} :
      sto_ok mu → lc (.fix t1) → value t2 →
      red (.app (.fix t1) t2) mu (opens t1 [t2, .fix t1]) mu
  | «let» {mu : sto} {t1 t2 : trm} :
      sto_ok mu → lc (.«let» t1 t2) → value t1 → red (.«let» t1 t2) mu (opens t2 [t1]) mu
  | match_some {ts : List trm} {mu : sto} {t1 b t2 : trm} {p : pat} :
      sto_ok mu → value t1 → bodys (pat_arity p) b → lc t2 → pat_match p t1 = some ts →
      red (.«match» t1 p b t2) mu (opens b ts) mu
  | match_none {mu : sto} {t1 b t2 : trm} {p : pat} :
      sto_ok mu → value t1 → bodys (pat_arity p) b → lc t2 → pat_match p t1 = none →
      red (.«match» t1 p b t2) mu t2 mu
  | add {mu : sto} {n1 n2 : ℕ} :
      sto_ok mu → red (.app (.app .add (.nat n1)) (.nat n2)) mu (.nat (n1 + n2)) mu
  | ref {mu : sto} {t1 : trm} {l : loc} :
      sto_ok mu → value t1 → l ∉ dom mu → red (.ref t1) mu (.loc l) (mu & l ~ t1)
  | get {mu : sto} {l : loc} {t : trm} :
      sto_ok mu → binds l t mu → red (.get (.loc l)) mu t mu
  | set {mu : sto} {l : loc} {t2 : trm} :
      sto_ok mu → value t2 → red (.set (.loc l) t2) mu .unit (mu & l ~ t2)
  | catch_val {mu : sto} {t1 t2 : trm} :
      sto_ok mu → lc t1 → value t2 → red (.«catch» t1 t2) mu t2 mu
  | catch_exn {mu : sto} {t1 t2 e : trm} :
      sto_ok mu → lc t1 → fails t2 e → red (.«catch» t1 t2) mu (.app t1 e) mu
  | app_1 {mu mu' : sto} {t1 t1' t2 : trm} :
      lc t2 → red t1 mu t1' mu' → red (.app t1 t2) mu (.app t1' t2) mu'
  | app_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      value t1 → red t2 mu t2' mu' → red (.app t1 t2) mu (.app t1 t2') mu'
  | mat_1 {mu mu' : sto} {t1 t1' b t2 : trm} {p : pat} :
      lc t2 → bodys (pat_arity p) b → red t1 mu t1' mu' →
      red (.«match» t1 p b t2) mu (.«match» t1' p b t2) mu'
  | pair_1 {mu mu' : sto} {t1 t1' t2 : trm} :
      lc t2 → red t1 mu t1' mu' → red (.pair t1 t2) mu (.pair t1' t2) mu'
  | pair_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      value t1 → red t2 mu t2' mu' → red (.pair t1 t2) mu (.pair t1 t2') mu'
  | inj1_1 {mu mu' : sto} {t1 t1' : trm} :
      red t1 mu t1' mu' → red (.inj1 t1) mu (.inj1 t1') mu'
  | inj2_1 {mu mu' : sto} {t1 t1' : trm} :
      red t1 mu t1' mu' → red (.inj2 t1) mu (.inj2 t1') mu'
  | ref_1 {mu mu' : sto} {t1 t1' : trm} :
      red t1 mu t1' mu' → red (.ref t1) mu (.ref t1') mu'
  | get_1 {mu mu' : sto} {t1 t1' : trm} :
      red t1 mu t1' mu' → red (.get t1) mu (.get t1') mu'
  | set_1 {mu mu' : sto} {t1 t1' t2 : trm} :
      red t1 mu t1' mu' → lc t2 → red (.set t1 t2) mu (.set t1' t2) mu'
  | set_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      value t1 → red t2 mu t2' mu' → red (.set t1 t2) mu (.set t1 t2') mu'
  | catch_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      lc t1 → red t2 mu t2' mu' → red (.«catch» t1 t2) mu (.«catch» t1 t2') mu'
  | raise_1 {mu mu' : sto} {t1 t1' : trm} :
      red t1 mu t1' mu' → red (.raise t1) mu (.raise t1') mu'

/-! ## Typing -/

/-- Store typings map locations to types. -/
abbrev phi := env typ

/-- Well-formed store typings: every type is locally closed. -/
inductive phi_ok : phi → Prop
  | empty : phi_ok []
  | push {P : phi} {l : loc} {T : typ} : phi_ok P → type T → phi_ok (P & l ~ T)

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

section
variable (typ_exn : typ)

/-- `E ! P |= t ~: T`, for the exception type `typ_exn` (gap 3). -/
inductive typing : env sch → phi → trm → typ → Prop
  | var {E : env sch} {P : phi} {x : Atom} {M : sch} {Us : List typ} :
      ok E → phi_ok P → binds x M E → types M.arity Us → scheme M →
      typing E P (.fvar x) (sch_open M Us)
  | abs {E : env sch} {P : phi} {U T : typ} {t1 : trm} (L : Finset Atom) :
      type U → (∀ x ∉ L, typing (E & x ~ ⟨0, U⟩) P (t1 ^ [x]) T) →
      typing E P (.abs t1) (.arrow U T)
  | fix {E : env sch} {P : phi} {U T : typ} {t1 : trm} (L : Finset Atom) :
      type U →
      (∀ f x, fresh_names L 2 [x, f] →
        typing (E & f ~ ⟨0, .arrow U T⟩ & x ~ ⟨0, U⟩) P (t1 ^ [x, f]) T) →
      typing E P (.fix t1) (.arrow U T)
  | «let» {M : sch} {E : env sch} {P : phi} {T2 : typ} {t1 t2 : trm} (L1 L2 : Finset Atom) :
      value t1 → scheme M →
      (∀ Xs, fresh_names L1 M.arity Xs → typing E P t1 (M ^ Xs)) →
      (∀ x ∉ L2, typing (E & x ~ M) P (t2 ^ [x]) T2) →
      typing E P (.«let» t1 t2) T2
  | «match» {T : typ} {Us : List typ} {E : env sch} {P : phi} {R : typ} {t1 b t2 : trm}
      {p : pat} (L : Finset Atom) :
      typing E P t1 T → pat_typing Us p T →
      (∀ xs, fresh_names L (pat_arity p) xs →
        typing (E & singles xs (Us.map (sch.mk 0))) P (b ^ xs) R) →
      typing E P t2 R →
      typing E P (.«match» t1 p b t2) R
  | app {E : env sch} {P : phi} {S T : typ} {t1 t2 : trm} :
      typing E P t1 (.arrow S T) → typing E P t2 S → typing E P (.app t1 t2) T
  | unit {E : env sch} {P : phi} : ok E → phi_ok P → typing E P .unit .unit
  | nat {E : env sch} {P : phi} {n : ℕ} : ok E → phi_ok P → typing E P (.nat n) .nat
  | add {E : env sch} {P : phi} :
      ok E → phi_ok P → typing E P .add (.arrow .nat (.arrow .nat .nat))
  | pair {E : env sch} {P : phi} {t1 t2 : trm} {T1 T2 : typ} :
      typing E P t1 T1 → typing E P t2 T2 → typing E P (.pair t1 t2) (.prod T1 T2)
  | inj1 {T2 : typ} {E : env sch} {P : phi} {t1 : trm} {T1 : typ} :
      type T2 → typing E P t1 T1 → typing E P (.inj1 t1) (.sum T1 T2)
  | inj2 {T1 : typ} {E : env sch} {P : phi} {t1 : trm} {T2 : typ} :
      type T1 → typing E P t1 T2 → typing E P (.inj2 t1) (.sum T1 T2)
  | loc {E : env sch} {P : phi} {l : loc} {T : typ} :
      ok E → phi_ok P → binds l T P → typing E P (.loc l) (.ref T)
  | ref {E : env sch} {P : phi} {t1 : trm} {T : typ} :
      typing E P t1 T → typing E P (.ref t1) (.ref T)
  | get {E : env sch} {P : phi} {t1 : trm} {T : typ} :
      typing E P t1 (.ref T) → typing E P (.get t1) T
  | set {E : env sch} {P : phi} {t1 t2 : trm} {T : typ} :
      typing E P t1 (.ref T) → typing E P t2 T → typing E P (.set t1 t2) .unit
  | raise {E : env sch} {P : phi} {t1 : trm} {T : typ} :
      type T → typing E P t1 typ_exn → typing E P (.raise t1) T
  | «catch» {E : env sch} {P : phi} {t1 t2 : trm} {T : typ} :
      typing E P t1 (.arrow typ_exn T) → typing E P t2 T → typing E P (.«catch» t1 t2) T

/-- `P |== mu`: the store typing `P` types the store `mu`. -/
def sto_typing (P : phi) (mu : sto) : Prop :=
  phi_ok P ∧ sto_ok mu ∧ (∀ l, l ∉ dom mu → l ∉ dom P) ∧
    (∀ l T, binds l T P → ∃ t, binds l t mu ∧ typing typ_exn [] P t T)

/-! ## The statements to prove -/

/-- Preservation: a step of a closed well-typed configuration preserves its type under an
extended store typing that types the new store. -/
def preservation : Prop :=
  ∀ (P : phi) (t t' : trm) (mu mu' : sto) (T : typ),
    typing typ_exn [] P t T → red t mu t' mu' → sto_typing typ_exn P mu →
    ∃ P', «extends» P P' ∧ typing typ_exn [] P' t' T ∧ sto_typing typ_exn P' mu'

/-- Progress: a closed well-typed term under a typed store is a value, raises an exception,
or reduces. -/
def progress : Prop :=
  ∀ (P : phi) (t : trm) (mu : sto) (T : typ),
    typing typ_exn [] P t T → sto_typing typ_exn P mu →
    value t ∨ (∃ e, fails t e) ∨ (∃ t' mu', red t mu t' mu')

end

end LN.ML
