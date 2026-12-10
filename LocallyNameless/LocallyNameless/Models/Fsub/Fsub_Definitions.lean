/-
Type soundness for System F with subtyping (F<:): the definitions the statements of the main
results mention. The counterpart in Charguéraud's Rocq development is `ln/Fsub_Definitions.v`
(Dec 2023; the proofs are by Aydemir and Charguéraud, March 2007).

| #  | Rocq                                      | Lean                                          |
| -- | ----------------------------------------- | --------------------------------------------- |
| 1  | `typ` (`typ_top` … `typ_all`)             | `typ` (`.top`, `.bvar`, `.fvar`, `.arrow`, `.all`) |
| 2  | `trm` (`trm_bvar` … `trm_tapp`)           | `trm` (`.bvar`, `.fvar`, `.abs`, `.app`, `.tabs`, `.tapp`) |
| 3  | `open_tt_rec K U T`                       | `open_tt_rec K U T`                           |
| 4  | `open_tt T U`                             | `open_tt T U`                                 |
| 5  | `open_te_rec K U e`                       | `open_te_rec K U e`                           |
| 6  | `open_te t U`                             | `open_te t U`                                 |
| 7  | `open_ee_rec k f e`                       | `open_ee_rec k f e`                           |
| 8  | `open_ee t u`                             | `open_ee t u`                                 |
| 9  | `T open_tt_var X`                         | `open_tt T (typ.fvar X)`                      |
| 10 | `t open_te_var X`                         | `open_te t (typ.fvar X)`                      |
| 11 | `t open_ee_var x`                         | `open_ee t (trm.fvar x)`                      |
| 12 | `type`                                    | `type` (`.top`, `.var`, `.arrow`, `.all`)     |
| 13 | `term`                                    | `term` (`.var`, `.abs`, `.app`, `.tabs`, `.tapp`) |
| 14 | `bind` (`bind_sub`, `bind_typ`)           | `bind` (`.sub`, `.typ`)                       |
| 15 | `X ~<: T`, `x ~: T`                       | `X ~<: T`, `x ~: T` (scoped notations)        |
| 16 | `env := LibEnv.env bind`                  | `env bind` of `LibEnv.lean`                   |
| 17 | `wft`                                     | `wft`                                         |
| 18 | `okt`                                     | `okt` (`.empty`, `.sub`, `.typ`)              |
| 19 | `sub`                                     | `sub` (`.top`, `.refl_tvar`, `.trans_tvar`, `.arrow`, `.all`) |
| 20 | `typing`                                  | `typing` (`.var`, `.abs`, `.app`, `.tabs`, `.tapp`, `.sub`) |
| 21 | `value`                                   | `value` (`.abs`, `.tabs`)                     |
| 22 | `red`                                     | `red` (`.app_1`, `.app_2`, `.tapp`, `.abs`, `.tabs`) |
| 23 | `preservation`                            | `preservation`                                |
| 24 | `progress`                                | `progress`                                    |

The three openings are kept as the three named Rocq functions, not as `^` (`HPow`) instances:
`open_te` and `open_ee` both open a term, so a `t ^ u` notation would be resolved only by the
type of `u`, and the Rocq development's own notations (`open_tt_var`, `open_te_var`, `open_ee_var`) are
named, not infix.

Everything is in `namespace LN.Fsub`. The Rocq rule names become constructor names:
`sub_trans_tvar` is `sub.trans_tvar`, `typing_tabs` is `typing.tabs`, `red_abs` is
`red.abs`, and so on. The binding constructors `bind_sub`, `bind_typ` are `bind.sub`,
`bind.typ`. The Rocq `X # E` (TLC `notin X (dom E)`) is `X ∉ dom E`; the Rocq `empty` is `[]`.
-/
import LocallyNameless.LibEnv

namespace LN.Fsub

/-! ## Pre-types and pre-terms -/

/-- Pre-types: `⊤`, bound and free type variables, `T1 → T2`, `∀ X <: T1. T2`. -/
inductive typ : Type
  | top : typ
  | bvar : ℕ → typ
  | fvar : Atom → typ
  | arrow : typ → typ → typ
  | all : typ → typ → typ
  deriving DecidableEq, Repr

/-- Pre-terms: variables, `λ x : V. e`, application, `Λ X <: V. e`, type application. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | abs : typ → trm → trm
  | app : trm → trm → trm
  | tabs : typ → trm → trm
  | tapp : trm → typ → trm
  deriving DecidableEq, Repr

/-! ## Opening -/

/-- Opening up a type binder occurring in a type. -/
@[simp] def open_tt_rec (K : ℕ) (U : typ) : typ → typ
  | .top         => .top
  | .bvar J      => if K = J then U else .bvar J
  | .fvar X      => .fvar X
  | .arrow T1 T2 => .arrow (open_tt_rec K U T1) (open_tt_rec K U T2)
  | .all T1 T2   => .all (open_tt_rec K U T1) (open_tt_rec (K + 1) U T2)

/-- `open_tt T U ≡ {0 ~> U} T`. -/
def open_tt (T U : typ) : typ := open_tt_rec 0 U T

/-- Opening up a type binder occurring in a term. -/
@[simp] def open_te_rec (K : ℕ) (U : typ) : trm → trm
  | .bvar i      => .bvar i
  | .fvar x      => .fvar x
  | .abs V e1    => .abs (open_tt_rec K U V) (open_te_rec K U e1)
  | .app e1 e2   => .app (open_te_rec K U e1) (open_te_rec K U e2)
  | .tabs V e1   => .tabs (open_tt_rec K U V) (open_te_rec (K + 1) U e1)
  | .tapp e1 V   => .tapp (open_te_rec K U e1) (open_tt_rec K U V)

/-- `open_te t U ≡ {0 ~> U} t`. -/
def open_te (t : trm) (U : typ) : trm := open_te_rec 0 U t

/-- Opening up a term binder occurring in a term. -/
@[simp] def open_ee_rec (k : ℕ) (f : trm) : trm → trm
  | .bvar i      => if k = i then f else .bvar i
  | .fvar x      => .fvar x
  | .abs V e1    => .abs V (open_ee_rec (k + 1) f e1)
  | .app e1 e2   => .app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | .tabs V e1   => .tabs V (open_ee_rec k f e1)
  | .tapp e1 V   => .tapp (open_ee_rec k f e1) V

/-- `open_ee t u ≡ {0 ~> u} t`. -/
def open_ee (t u : trm) : trm := open_ee_rec 0 u t

/-! ## Local closure -/

/-- The Rocq predicate `type`: locally closed pre-types. -/
inductive type : typ → Prop
  | top : type .top
  | var (X : Atom) : type (.fvar X)
  | arrow {T1 T2 : typ} : type T1 → type T2 → type (.arrow T1 T2)
  | all {T1 T2 : typ} (L : Finset Atom) :
      type T1 → (∀ X ∉ L, type (open_tt T2 (.fvar X))) → type (.all T1 T2)

/-- The Rocq predicate `term`: locally closed pre-terms. -/
inductive term : trm → Prop
  | var (x : Atom) : term (.fvar x)
  | abs {V : typ} {e1 : trm} (L : Finset Atom) :
      type V → (∀ x ∉ L, term (open_ee e1 (.fvar x))) → term (.abs V e1)
  | app {e1 e2 : trm} : term e1 → term e2 → term (.app e1 e2)
  | tabs {V : typ} {e1 : trm} (L : Finset Atom) :
      type V → (∀ X ∉ L, term (open_te e1 (.fvar X))) → term (.tabs V e1)
  | tapp {e1 : trm} {V : typ} : term e1 → type V → term (.tapp e1 V)

/-! ## Environments -/

/-- A binding: `bind.sub T` is a subtyping assumption `X <: T`, `bind.typ T` a typing
assumption `x : T`. -/
inductive bind : Type
  | sub : typ → bind
  | typ : typ → bind

/-- `X ~<: T`: the environment binding the type variable `X` with upper bound `T`. -/
scoped notation:70 X:71 " ~<: " T:71 => single X (bind.sub T)
/-- `x ~: T`: the environment binding the term variable `x` to the type `T`. -/
scoped notation:70 x:71 " ~: " T:71 => single x (bind.typ T)

/-! ## Well-formedness -/

/-- `wft E T`: every type variable of `T` is bound by a subtyping assumption in `E`. -/
inductive wft : env bind → typ → Prop
  | top {E : env bind} : wft E .top
  | var {U : typ} {E : env bind} {X : Atom} : binds X (bind.sub U) E → wft E (.fvar X)
  | arrow {E : env bind} {T1 T2 : typ} : wft E T1 → wft E T2 → wft E (.arrow T1 T2)
  | all {E : env bind} {T1 T2 : typ} (L : Finset Atom) :
      wft E T1 → (∀ X ∉ L, wft (E & X ~<: T1) (open_tt T2 (.fvar X))) →
      wft E (.all T1 T2)

/-- `okt E`: no duplicate bindings, and every type is well formed in the environment it is
pushed onto. -/
inductive okt : env bind → Prop
  | empty : okt []
  | sub {E : env bind} {X : Atom} {T : typ} :
      okt E → wft E T → X ∉ dom E → okt (E & X ~<: T)
  | typ {E : env bind} {x : Atom} {T : typ} :
      okt E → wft E T → x ∉ dom E → okt (E & x ~: T)

/-! ## Subtyping and typing -/

/-- The subtyping relation `E ⊢ S <: T` (algorithmic form). -/
inductive sub : env bind → typ → typ → Prop
  | top {E : env bind} {S : typ} : okt E → wft E S → sub E S .top
  | refl_tvar {E : env bind} {X : Atom} :
      okt E → wft E (.fvar X) → sub E (.fvar X) (.fvar X)
  | trans_tvar {U : typ} {E : env bind} {T : typ} {X : Atom} :
      binds X (bind.sub U) E → sub E U T → sub E (.fvar X) T
  | arrow {E : env bind} {S1 S2 T1 T2 : typ} :
      sub E T1 S1 → sub E S2 T2 → sub E (.arrow S1 S2) (.arrow T1 T2)
  | all {E : env bind} {S1 S2 T1 T2 : typ} (L : Finset Atom) :
      sub E T1 S1 →
      (∀ X ∉ L, sub (E & X ~<: T1) (open_tt S2 (.fvar X)) (open_tt T2 (.fvar X))) →
      sub E (.all S1 S2) (.all T1 T2)

/-- The typing relation `E ⊢ e : T`. -/
inductive typing : env bind → trm → typ → Prop
  | var {E : env bind} {x : Atom} {T : typ} :
      okt E → binds x (bind.typ T) E → typing E (.fvar x) T
  | abs {E : env bind} {V : typ} {e1 : trm} {T1 : typ} (L : Finset Atom) :
      (∀ x ∉ L, typing (E & x ~: V) (open_ee e1 (.fvar x)) T1) →
      typing E (.abs V e1) (.arrow V T1)
  | app {T1 : typ} {E : env bind} {e1 e2 : trm} {T2 : typ} :
      typing E e1 (.arrow T1 T2) → typing E e2 T1 → typing E (.app e1 e2) T2
  | tabs {E : env bind} {V : typ} {e1 : trm} {T1 : typ} (L : Finset Atom) :
      (∀ X ∉ L, typing (E & X ~<: V) (open_te e1 (.fvar X)) (open_tt T1 (.fvar X))) →
      typing E (.tabs V e1) (.all V T1)
  | tapp {T1 : typ} {E : env bind} {e1 : trm} {T T2 : typ} :
      typing E e1 (.all T1 T2) → sub E T T1 → typing E (.tapp e1 T) (open_tt T2 T)
  | sub {S : typ} {E : env bind} {e : trm} {T : typ} :
      typing E e S → sub E S T → typing E e T

/-! ## Values and reduction -/

/-- Values: abstractions and type abstractions. -/
inductive value : trm → Prop
  | abs {V : typ} {e1 : trm} : term (.abs V e1) → value (.abs V e1)
  | tabs {V : typ} {e1 : trm} : term (.tabs V e1) → value (.tabs V e1)

/-- One step of call-by-value reduction. -/
inductive red : trm → trm → Prop
  | app_1 {e1 e1' e2 : trm} : term e2 → red e1 e1' → red (.app e1 e2) (.app e1' e2)
  | app_2 {e1 e2 e2' : trm} : value e1 → red e2 e2' → red (.app e1 e2) (.app e1 e2')
  | tapp {e1 e1' : trm} {V : typ} : type V → red e1 e1' → red (.tapp e1 V) (.tapp e1' V)
  | abs {V : typ} {e1 v2 : trm} :
      term (.abs V e1) → value v2 → red (.app (.abs V e1) v2) (open_ee e1 v2)
  | tabs {V1 : typ} {e1 : trm} {V2 : typ} :
      term (.tabs V1 e1) → type V2 → red (.tapp (.tabs V1 e1) V2) (open_te e1 V2)

/-! ## The statements to prove -/

/-- Typing is preserved by reduction. -/
def preservation : Prop :=
  ∀ (E : env bind) (e e' : trm) (T : typ), typing E e T → red e e' → typing E e' T

/-- A closed well-typed term is a value or reduces. -/
def progress : Prop :=
  ∀ (e : trm) (T : typ), typing ([] : env bind) e T → value e ∨ ∃ e', red e e'

end LN.Fsub
