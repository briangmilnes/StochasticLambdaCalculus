/-
Safety for the simply-typed λ-calculus with references: the definitions the statements of the
main results mention. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Ref_Definitions.v` (July 2007).

| #  | Rocq                                       | Lean                                        |
| -- | ------------------------------------------ | ------------------------------------------- |
| 1  | `typ` (`typ_var` … `typ_unit`)             | `typ` (`.var`, `.arrow`, `.ref`, `.int`, `.unit`) |
| 2  | `loc := var`                               | `loc := Atom`                               |
| 3  | `trm` (`trm_bvar` … `trm_rand`)            | `trm` (`.bvar` … `.rand`)                   |
| 4  | `open_rec k u t`, `{k ~> u} t`             | `open_rec k u t`                            |
| 5  | `open t u`, `t ^^ u`                       | `open_trm t u`, `t ^ u`                     |
| 6  | `t ^ x`                                    | `t ^ fvar x`                                |
| 7  | `term`                                     | `term` (paper's `lc` is an `abbrev`)        |
| 8  | `sto := LibEnv.env trm`                    | `sto := env trm` of `LibEnv.lean`           |
| 9  | `phi := LibEnv.env typ`                    | `phi := env typ` of `LibEnv.lean`           |
| 10 | `sto_ok`                                   | `sto_ok`                                    |
| 11 | `env := LibEnv.env typ`                    | `env typ` (the name `env` is `LibEnv`'s type constructor) |
| 12 | `typing`, `E ! Y |= t ~: T`                | `typing E Y t T`                            |
| 13 | `value`                                    | `value`                                     |
| 14 | `sto_typing`, `Y |== mu`                   | `sto_typing Y mu`                           |
| 15 | `conf := trm * sto`                        | `conf := trm × sto`                         |
| 16 | `red`, `c --> c'`                          | `red c c'`                                  |
| 17 | `reds`                                     | `reds`                                      |
| 18 | `terminal_conf`                            | `terminal_conf`                             |
| 19 | `reducible_conf`                           | `reducible_conf`                            |
| 20 | `safe_conf`                                | `safe_conf`                                 |
| 21 | `typed_conf`                               | `typed_conf`                                |
| 22 | `soundness`                                | `soundness`                                 |

Store representation. Stores `sto` and store typings `phi` are `LibEnv.lean`'s association
lists `env A = List (Atom × A)`, exactly the Rocq `LibEnv.env trm` and `LibEnv.env typ`.
Locations are atoms. `binds l t mu` reads the most recent binding of `l`, so `red_set`, which
pushes `l ~ t2` without removing the old binding, overwrites by shadowing, as in the Rocq
development; `sto_ok` therefore does not require distinct keys, only locally closed contents.
`l # mu` is `l ∉ dom mu`.

Everything is in `namespace LN.STLC_Ref`. The Rocq rule names become constructor names:
`red_beta` is `red.beta`, `term_loc` is `lc.loc`, and so on. The constructor `trm.get` has
the same short name as `LN.get` of `LibEnv.lean`, so it is always written `.get` or
`trm.get`. The Rocq side condition `0 <= m < max 1 n` of `red_rand` is `m < max 1 n` on `ℕ`.
-/
import LocallyNameless.LibEnv

namespace LN.STLC_Ref

/-! ## Types -/

/-- Types: `T := X | T1 → T2 | ref T | int | unit`. -/
inductive typ : Type
  | var : Atom → typ
  | arrow : typ → typ → typ
  | ref : typ → typ
  | int : typ
  | unit : typ
  deriving DecidableEq, Repr

/-! ## Pre-terms -/

/-- Locations are names. -/
abbrev loc := Atom

/-- Locally nameless pre-terms with unit, naturals, locations, `ref`, `get`, `set`, `rand`. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | abs : trm → trm
  | app : trm → trm → trm
  | unit : trm
  | int : ℕ → trm
  | loc : loc → trm
  | ref : trm → trm
  | get : trm → trm
  | set : trm → trm → trm
  | rand : trm → trm
  deriving DecidableEq, Repr

open trm

/-! ## Opening -/

/-- `{k ~> u} t`. -/
@[simp] def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i     => if i = k then u else bvar i
  | fvar y     => fvar y
  | .abs t     => abs (open_rec (k + 1) u t)
  | app t1 t2  => app (open_rec k u t1) (open_rec k u t2)
  | .unit      => .unit
  | .int n     => .int n
  | .loc l     => .loc l
  | .ref t     => .ref (open_rec k u t)
  | .get t     => .get (open_rec k u t)
  | .set t1 t2 => .set (open_rec k u t1) (open_rec k u t2)
  | .rand t    => .rand (open_rec k u t)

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
  | unit : term .unit
  | int (n : ℕ) : term (.int n)
  | loc (l : STLC_Ref.loc) : term (.loc l)
  | ref {t : trm} : term t → term (.ref t)
  | get {t : trm} : term t → term (.get t)
  | set {t1 t2 : trm} : term t1 → term t2 → term (.set t1 t2)
  | rand {t : trm} : term t → term (.rand t)

/-- The paper's name for the Rocq development's `term` (locally closed, §3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.abs := term.abs
alias lc.app := term.app
alias lc.unit := term.unit
alias lc.int := term.int
alias lc.loc := term.loc
alias lc.ref := term.ref
alias lc.get := term.get
alias lc.set := term.set
alias lc.rand := term.rand

/-! ## Stores and store typings -/

/-- A store maps locations to terms. -/
abbrev sto := env trm

/-- A store typing maps locations to types. -/
abbrev phi := env typ

/-- Every value in the store is locally closed. -/
inductive sto_ok : sto → Prop
  | empty : sto_ok []
  | push {mu : sto} {l : STLC_Ref.loc} {t : trm} : sto_ok mu → lc t → sto_ok (mu & l ~ t)

/-! ## Typing -/

/-- `E ! Y |= t ~: T`. -/
inductive typing : env typ → phi → trm → typ → Prop
  | var {E : env typ} {Y : phi} {x : Atom} {T : typ} :
      ok E → binds x T E → typing E Y (fvar x) T
  | abs {E : env typ} {Y : phi} {U T : typ} {t : trm} (L : Finset Atom) :
      (∀ x ∉ L, typing (E & x ~ U) Y (t ^ fvar x) T) → typing E Y (abs t) (typ.arrow U T)
  | app {E : env typ} {Y : phi} {T1 T2 : typ} {t1 t2 : trm} :
      typing E Y t1 (typ.arrow T1 T2) → typing E Y t2 T1 → typing E Y (app t1 t2) T2
  | unit {E : env typ} {Y : phi} : ok E → typing E Y .unit typ.unit
  | int {E : env typ} {Y : phi} {n : ℕ} : ok E → typing E Y (.int n) typ.int
  | loc {E : env typ} {Y : phi} {l : STLC_Ref.loc} {T : typ} :
      ok E → binds l T Y → typing E Y (.loc l) (typ.ref T)
  | ref {E : env typ} {Y : phi} {t : trm} {T : typ} :
      typing E Y t T → typing E Y (.ref t) (typ.ref T)
  | get {E : env typ} {Y : phi} {t : trm} {T : typ} :
      typing E Y t (typ.ref T) → typing E Y (.get t) T
  | set {E : env typ} {Y : phi} {t1 t2 : trm} {T : typ} :
      typing E Y t1 (typ.ref T) → typing E Y t2 T → typing E Y (.set t1 t2) typ.unit
  | rand {E : env typ} {Y : phi} {t : trm} :
      typing E Y t typ.int → typing E Y (.rand t) typ.int

/-! ## Values -/

/-- Abstractions, unit, naturals, and locations are values. -/
inductive value : trm → Prop
  | abs {t : trm} : lc (abs t) → value (abs t)
  | unit : value .unit
  | int (n : ℕ) : value (.int n)
  | loc (l : STLC_Ref.loc) : value (.loc l)

/-! ## Store typing -/

/-- `Y |== mu`: the store is well formed, every location free in `mu` is free in `Y`, and every
location typed by `Y` holds a closed value of that type. -/
def sto_typing (Y : phi) (mu : sto) : Prop :=
  sto_ok mu ∧
  (∀ l, l ∉ dom mu → l ∉ dom Y) ∧
  (∀ l T, binds l T Y → ∃ t, value t ∧ binds l t mu ∧ typing [] Y t T)

/-! ## Reduction -/

/-- A configuration: a term and a store. -/
abbrev conf := trm × sto

/-- One step of call-by-value reduction on configurations, `c --> c'`. -/
inductive red : conf → conf → Prop
  | beta {mu : sto} {t1 t2 : trm} :
      sto_ok mu → lc (abs t1) → value t2 → red (app (abs t1) t2, mu) (t1 ^ t2, mu)
  | ref {mu : sto} {t1 : trm} {l : STLC_Ref.loc} :
      sto_ok mu → value t1 → l ∉ dom mu → red (.ref t1, mu) (.loc l, mu & l ~ t1)
  | get {mu : sto} {l : STLC_Ref.loc} {t : trm} :
      sto_ok mu → binds l t mu → red (.get (.loc l), mu) (t, mu)
  | set {mu : sto} {l : STLC_Ref.loc} {t2 : trm} :
      sto_ok mu → value t2 → red (.set (.loc l) t2, mu) (.unit, mu & l ~ t2)
  | app_1 {mu mu' : sto} {t1 t1' t2 : trm} :
      lc t2 → red (t1, mu) (t1', mu') → red (app t1 t2, mu) (app t1' t2, mu')
  | app_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      value t1 → red (t2, mu) (t2', mu') → red (app t1 t2, mu) (app t1 t2', mu')
  | ref_1 {mu mu' : sto} {t1 t1' : trm} :
      red (t1, mu) (t1', mu') → red (.ref t1, mu) (.ref t1', mu')
  | get_1 {mu mu' : sto} {t1 t1' : trm} :
      red (t1, mu) (t1', mu') → red (.get t1, mu) (.get t1', mu')
  | set_1 {mu mu' : sto} {t1 t1' t2 : trm} :
      red (t1, mu) (t1', mu') → lc t2 → red (.set t1 t2, mu) (.set t1' t2, mu')
  | set_2 {mu mu' : sto} {t1 t2 t2' : trm} :
      value t1 → red (t2, mu) (t2', mu') → red (.set t1 t2, mu) (.set t1 t2', mu')
  | rand {mu : sto} {n m : ℕ} :
      sto_ok mu → m < max 1 n → red (.rand (.int n), mu) (.int m, mu)
  | rand_1 {mu mu' : sto} {t1 t1' : trm} :
      red (t1, mu) (t1', mu') → red (.rand t1, mu) (.rand t1', mu')

/-- `reds c c'`: the reflexive-transitive closure of `red`, on configurations with a locally
closed term. -/
inductive reds : conf → conf → Prop
  | here {c : conf} : lc c.1 → reds c c
  | step {c1 c2 c3 : conf} : red c1 c2 → reds c2 c3 → reds c1 c3

/-! ## The statement to prove -/

/-- A terminal configuration holds a value. -/
def terminal_conf (c : conf) : Prop := value c.1

/-- A reducible configuration takes a step. -/
def reducible_conf (c : conf) : Prop := ∃ c', red c c'

/-- Every configuration reachable from `c` is terminal or reducible. -/
def safe_conf (c : conf) : Prop :=
  ∀ c', reds c c' → terminal_conf c' ∨ reducible_conf c'

/-- A well-typed configuration: a closed term of some type under a store typing of its store. -/
def typed_conf (c : conf) : Prop :=
  ∃ (Y : phi) (T : typ), typing [] Y c.1 T ∧ sto_typing Y c.2

/-- Type soundness: every well-typed configuration is safe. -/
def soundness : Prop := ∀ c, typed_conf c → safe_conf c

end LN.STLC_Ref
