/-
Safety for STLC with references: definitions.

Lean port of `RocqDevelopments/formalmetacoq/ln/STLC_Ref_Definitions.v` (Arthur Charguéraud).

The Rocq file builds on TLC's `LibLN` (`LibVar`, `LibEnv`) and `LibNat`. This file uses CSLib's
locally nameless infrastructure instead: `HasFresh ℕ` for fresh names
(`Cslib/Foundations/Data/HasFresh.lean`) and CSLib's `Context` for environments
(`Cslib/Languages/LambdaCalculus/LocallyNameless/Context.lean`).

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | TLC `var := nat` | `var := ℕ` | fresh names from CSLib's `HasFresh ℕ` |
| 2 | TLC `vars` (finite sets `\{}`, `\{x}`, `\u`, `\notin`) | `Finset var` (`∅`, `{x}`, `∪`, `∉`) | |
| 3 | TLC `LibEnv.env A := list (var * A)` | CSLib `Context var A := List (Σ _ : var, A)` | |
| 4 | `empty` | `empty := []` | |
| 5 | `E & x ~ v` (`concat E (single x v)`, i.e. `(x,v) :: E`) | `push E x v := ⟨x, v⟩ :: E` | `~` is Mathlib's `List.Perm` notation, so there is no notation |
| 6 | `E & F` (`concat E F := F ++ E`) | `concat E F := F ++ E` | same order as TLC |
| 7 | `binds x v E` (`get x E = Some v`, most recent binding) | `binds x v E := E.dlookup x = some v` | `List.dlookup` returns the first, i.e. most recent, binding, as TLC's `get` |
| 8 | `ok E` (inductive, no duplicate keys) | `ok E := E.NodupKeys` | CSLib's well-formedness `Γ✓` of a `Context` is `NodupKeys` |
| 9 | `dom E`, `x # E` | `Context.dom E`, `x ∉ Context.dom E` | |
| 10 | `extends E F` | `extends E F`, the same definition | |
| 11 | `open` (a Rocq name) | `open'` | `open` is a Lean keyword |
| 12 | notations `{k ~> u} t`, `t ^^ u`, `t ^ x` | `open_rec k u t`, `open' t u`, `open' t (trm_fvar x)` | `^` is Lean's power notation and `^^` is Mathlib's `xor` |
| 13 | notations `E ! Y |= t ~: T`, `Y |== mu`, `c --> c'` | `typing E Y t T`, `sto_typing Y mu`, `red c c'` | |
| 14 | `If k = i then .. else ..` (classical) | `if k = i then .. else ..` | `ℕ` has decidable equality |
| 15 | `typed_conf` by `let '(t,mu) := c` | projections `c.1`, `c.2` | |
| 16 | `0 <= m < max 1 n` on `nat` | `m < max 1 n` | `0 ≤ m` holds for every `m : ℕ` |
-/
import Cslib.Foundations.Data.HasFresh
import Cslib.Languages.LambdaCalculus.LocallyNameless.Context

namespace Omni.Models.STLC_Ref

open Cslib LambdaCalculus.LocallyNameless

/-! ## Variables and environments (TLC `LibVar`, `LibEnv`) -/

/-- Variables (TLC: `var := nat`). -/
abbrev var : Type := ℕ

/-- Finite sets of variables. -/
abbrev vars : Type := Finset var

/-- Environments: CSLib contexts, lists of variable–value pairs, most recent first. -/
abbrev Env (A : Type) : Type := Context var A

/-- The empty environment. -/
abbrev empty {A : Type} : Env A := []

/-- `E & x ~ v`: extend `E` with a binding of `x` to `v`. -/
abbrev push {A : Type} (E : Env A) (x : var) (v : A) : Env A := ⟨x, v⟩ :: E

/-- `E & F`: the bindings of `F` added after those of `E`. -/
abbrev concat {A : Type} (E F : Env A) : Env A := F ++ E

/-- `binds x v E`: the most recent binding of `x` in `E` is `v`. -/
def binds {A : Type} (x : var) (v : A) (E : Env A) : Prop := E.dlookup x = some v

/-- `ok E`: `E` binds each variable at most once. -/
def ok {A : Type} (E : Env A) : Prop := E.NodupKeys

/-- `extends E F`: every binding of `E` is a binding of `F`. -/
def «extends» {A : Type} (E F : Env A) : Prop := ∀ x v, binds x v E → binds x v F

/-! ## Grammar -/

/-- Types. -/
inductive typ : Type
  | typ_var : var → typ
  | typ_arrow : typ → typ → typ
  | typ_ref : typ → typ
  | typ_int : typ
  | typ_unit : typ
  deriving DecidableEq

export typ (typ_var typ_arrow typ_ref typ_int typ_unit)

/-- Locations are variables. -/
abbrev loc : Type := var

/-- Pre-terms. For simplicity, integers are restricted to naturals. -/
inductive trm : Type
  | trm_bvar : ℕ → trm
  | trm_fvar : var → trm
  | trm_abs : trm → trm
  | trm_app : trm → trm → trm
  | trm_unit : trm
  | trm_int : ℕ → trm
  | trm_loc : loc → trm
  | trm_ref : trm → trm
  | trm_get : trm → trm
  | trm_set : trm → trm → trm
  | trm_rand : trm → trm

export trm (trm_bvar trm_fvar trm_abs trm_app trm_unit trm_int trm_loc trm_ref trm_get trm_set
  trm_rand)

/-- Opening up abstractions: replace the bound variable `k` by `u`. -/
def open_rec (k : ℕ) (u : trm) : trm → trm
  | trm_bvar i => if k = i then u else trm_bvar i
  | trm_fvar x => trm_fvar x
  | trm_abs t1 => trm_abs (open_rec (k + 1) u t1)
  | trm_app t1 t2 => trm_app (open_rec k u t1) (open_rec k u t2)
  | trm_unit => trm_unit
  | trm_int n => trm_int n
  | trm_loc l => trm_loc l
  | trm_ref t1 => trm_ref (open_rec k u t1)
  | trm_get t1 => trm_get (open_rec k u t1)
  | trm_set t1 t2 => trm_set (open_rec k u t1) (open_rec k u t2)
  | trm_rand t1 => trm_rand (open_rec k u t1)

/-- Rocq's `open t u`. -/
def open' (t u : trm) : trm := open_rec 0 u t

/-- Terms are locally closed pre-terms. -/
inductive term : trm → Prop
  | term_var (x : var) : term (trm_fvar x)
  | term_abs (L : vars) (t1 : trm) : (∀ x, x ∉ L → term (open' t1 (trm_fvar x))) → term (trm_abs t1)
  | term_app (t1 t2 : trm) : term t1 → term t2 → term (trm_app t1 t2)
  | term_trm_unit : term trm_unit
  | term_int (n : ℕ) : term (trm_int n)
  | term_loc (l : loc) : term (trm_loc l)
  | term_ref (t1 : trm) : term t1 → term (trm_ref t1)
  | term_get (t1 : trm) : term t1 → term (trm_get t1)
  | term_set (t1 t2 : trm) : term t1 → term t2 → term (trm_set t1 t2)
  | term_rand (t1 : trm) : term t1 → term (trm_rand t1)

/-- Stores map locations to values. -/
abbrev sto : Type := Env trm

/-- Store typings map locations to types. -/
abbrev phi : Type := Env typ

/-- A store is well formed when every stored term is locally closed. -/
inductive sto_ok : sto → Prop
  | sto_ok_empty : sto_ok empty
  | sto_ok_push (mu : sto) (l : loc) (t : trm) : sto_ok mu → term t → sto_ok (push mu l t)

/-- Environments map variables to types. -/
abbrev env : Type := Env typ

/-! ## Typing -/

/-- The typing relation `E ! Y |= t ~: T`. -/
inductive typing : env → phi → trm → typ → Prop
  | typing_var (E : env) (Y : phi) (x : var) (T : typ) :
      ok E → binds x T E → typing E Y (trm_fvar x) T
  | typing_abs (L : vars) (E : env) (Y : phi) (U T : typ) (t1 : trm) :
      (∀ x, x ∉ L → typing (push E x U) Y (open' t1 (trm_fvar x)) T) →
      typing E Y (trm_abs t1) (typ_arrow U T)
  | typing_app (T1 T2 : typ) (E : env) (Y : phi) (t1 t2 : trm) :
      typing E Y t1 (typ_arrow T1 T2) → typing E Y t2 T1 → typing E Y (trm_app t1 t2) T2
  | typing_unit (E : env) (Y : phi) : ok E → typing E Y trm_unit typ_unit
  | typing_int (E : env) (Y : phi) (n : ℕ) : ok E → typing E Y (trm_int n) typ_int
  | typing_loc (E : env) (Y : phi) (l : loc) (T : typ) :
      ok E → binds l T Y → typing E Y (trm_loc l) (typ_ref T)
  | typing_ref (E : env) (Y : phi) (t1 : trm) (T : typ) :
      typing E Y t1 T → typing E Y (trm_ref t1) (typ_ref T)
  | typing_get (E : env) (Y : phi) (t1 : trm) (T : typ) :
      typing E Y t1 (typ_ref T) → typing E Y (trm_get t1) T
  | typing_set (E : env) (Y : phi) (t1 t2 : trm) (T : typ) :
      typing E Y t1 (typ_ref T) → typing E Y t2 T → typing E Y (trm_set t1 t2) typ_unit
  | typing_rand (E : env) (Y : phi) (t1 : trm) :
      typing E Y t1 typ_int → typing E Y (trm_rand t1) typ_int

/-- Values. -/
inductive value : trm → Prop
  | value_abs (t1 : trm) : term (trm_abs t1) → value (trm_abs t1)
  | value_unit : value trm_unit
  | value_int (n : ℕ) : value (trm_int n)
  | value_loc (l : loc) : value (trm_loc l)

/-- Store typing `Y |== mu`. -/
def sto_typing (Y : phi) (mu : sto) : Prop :=
  sto_ok mu ∧
  (∀ l, l ∉ Context.dom mu → l ∉ Context.dom Y) ∧
  (∀ l T, binds l T Y → ∃ t, value t ∧ binds l t mu ∧ typing empty Y t T)

/-! ## Reduction: one call-by-value step -/

/-- Configurations: a term and a store. -/
abbrev conf : Type := trm × sto

/-- The one-step reduction `c --> c'`. -/
inductive red : conf → conf → Prop
  | red_beta (mu : sto) (t1 t2 : trm) :
      sto_ok mu → term (trm_abs t1) → value t2 →
      red (trm_app (trm_abs t1) t2, mu) (open' t1 t2, mu)
  | red_ref (mu : sto) (t1 : trm) (l : loc) :
      sto_ok mu → value t1 → l ∉ Context.dom mu →
      red (trm_ref t1, mu) (trm_loc l, push mu l t1)
  | red_get (mu : sto) (l : loc) (t : trm) :
      sto_ok mu → binds l t mu →
      red (trm_get (trm_loc l), mu) (t, mu)
  | red_set (mu : sto) (l : loc) (t2 : trm) :
      sto_ok mu → value t2 →
      red (trm_set (trm_loc l) t2, mu) (trm_unit, push mu l t2)
  | red_app_1 (mu mu' : sto) (t1 t1' t2 : trm) :
      term t2 → red (t1, mu) (t1', mu') →
      red (trm_app t1 t2, mu) (trm_app t1' t2, mu')
  | red_app_2 (mu mu' : sto) (t1 t2 t2' : trm) :
      value t1 → red (t2, mu) (t2', mu') →
      red (trm_app t1 t2, mu) (trm_app t1 t2', mu')
  | red_ref_1 (mu mu' : sto) (t1 t1' : trm) :
      red (t1, mu) (t1', mu') →
      red (trm_ref t1, mu) (trm_ref t1', mu')
  | red_get_1 (mu mu' : sto) (t1 t1' : trm) :
      red (t1, mu) (t1', mu') →
      red (trm_get t1, mu) (trm_get t1', mu')
  | red_set_1 (mu mu' : sto) (t1 t1' t2 : trm) :
      red (t1, mu) (t1', mu') → term t2 →
      red (trm_set t1 t2, mu) (trm_set t1' t2, mu')
  | red_set_2 (mu mu' : sto) (t1 t2 t2' : trm) :
      value t1 → red (t2, mu) (t2', mu') →
      red (trm_set t1 t2, mu) (trm_set t1 t2', mu')
  | red_rand (mu : sto) (n m : ℕ) :
      sto_ok mu → m < max 1 n →
      red (trm_rand (trm_int n), mu) (trm_int m, mu)
  | red_rand_1 (mu mu' : sto) (t1 t1' : trm) :
      red (t1, mu) (t1', mu') →
      red (trm_rand t1, mu) (trm_rand t1', mu')

/-- `reds c c'`: the reflexive-transitive closure of `red`. -/
inductive reds : conf → conf → Prop
  | reds_here (c : conf) : term c.1 → reds c c
  | reds_step (c1 c2 c3 : conf) : red c1 c2 → reds c2 c3 → reds c1 c3

/-- Terminal configuration. -/
def terminal_conf (c : conf) : Prop := value c.1

/-- Reducible configuration. -/
def reducible_conf (c : conf) : Prop := ∃ c', red c c'

/-- Safety of a configuration. -/
def safe_conf (c : conf) : Prop := ∀ c', reds c c' → terminal_conf c' ∨ reducible_conf c'

/-- Well-typed configuration. -/
def typed_conf (c : conf) : Prop :=
  ∃ Y T, typing empty Y c.1 T ∧ sto_typing Y c.2

/-- Type soundness: from a well-typed configuration, every accessible configuration is safe. -/
def soundness : Prop := ∀ c, typed_conf c → safe_conf c

end Omni.Models.STLC_Ref
