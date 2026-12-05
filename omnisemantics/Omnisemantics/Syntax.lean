/-
Imperative λ-calculus: syntax and substitution.

Lean port of `RocqDevelopments/formalmetacoq/omni/Syntax.v` (Arthur Charguéraud).

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Require Export LibSepVar LibSepFmap`, `Module Fmap := LibSepFmap` | `import Omnisemantics.LibSepVar`, `import Omnisemantics.LibSepFmap`; the finite-map operations are in namespace `Omni.Fmap` | |
| 2 | `prim`, `loc`, `null`, mutual `val`/`trm` | same names and constructors; constructors exported into `Omni` | |
| 3 | `Inhab_val` | `Inhabited val` (`val_unit`) | |
| 4 | `state := fmap loc val` | `state := Fmap.fmap loc val`, a Mathlib `Finmap` (see `LibSepFmap.lean`) | |
| 5 | notation `state_empty` | notation `state_empty` | |
| 6 | notation `h1 \u h2` (pretty-printing only) | none; `Fmap.union h1 h2` is `h1 ∪ h2` | |
| 7 | coercions `bool`, `Z`, `prim` `>-> val`; `val`, `var` `>-> trm` | `Coe` instances for the same pairs | |
| 8 | coercion `val_loc : loc >-> val` | none | `loc` is `ℕ`; a `Coe ℕ val` instance would apply to every natural-number literal |
| 9 | coercion `trm_app : trm >-> Funclass` | none | applications are written with `trm_app` |
| 10 | `subst`, tested with `var_eq x y` | `subst`, tested with `x = y` | `var_eq_spec : var_eq x y = decide (x = y)` |
| 11 | `Implicit Types`, TLC tactic patch (`false_invert_iter`, `constructors`) | none | Lean has no implicit-type declarations; the tactics are TLC-specific |
-/
import Omnisemantics.LibSepVar
import Omnisemantics.LibSepFmap

namespace Omni

/-! ## Syntax -/

/-- Primitive operations: the store operations, the nondeterministic `val_rand`, and the
partial `val_div`. -/
inductive prim : Type
  | val_ref : prim
  | val_get : prim
  | val_set : prim
  | val_free : prim
  | val_rand : prim
  | val_div : prim

export prim (val_ref val_get val_set val_free val_rand val_div)

/-- Locations are natural numbers. -/
abbrev loc : Type := ℕ

/-- The null location. -/
def null : loc := 0

mutual

/-- Values. -/
inductive val : Type
  | val_unit : val
  | val_bool : Bool → val
  | val_int : ℤ → val
  | val_loc : loc → val
  | val_prim : prim → val
  | val_fix : var → var → trm → val
  | val_error : val

/-- Terms. -/
inductive trm : Type
  | trm_val : val → trm
  | trm_var : var → trm
  | trm_fix : var → var → trm → trm
  | trm_app : trm → trm → trm
  | trm_let : var → trm → trm → trm
  | trm_if : trm → trm → trm → trm

end

export val (val_unit val_bool val_int val_loc val_prim val_fix val_error)
export trm (trm_val trm_var trm_fix trm_app trm_let trm_if)

/-- The type of values is inhabited. -/
instance : Inhabited val := ⟨val_unit⟩

/-! ## Mutable state -/

/-- A state is a finite map from locations to values. -/
abbrev state : Type := Fmap.fmap loc val

/-- The empty state. -/
notation "state_empty" => (Fmap.empty : state)

/-! ## Coercions -/

instance : Coe Bool val := ⟨val_bool⟩
instance : Coe ℤ val := ⟨val_int⟩
instance : Coe prim val := ⟨val_prim⟩
instance : Coe val trm := ⟨trm_val⟩
instance : Coe var trm := ⟨trm_var⟩

/-! ## Substitution -/

/-- Capture-avoiding substitution, standard definition. -/
def subst (y : var) (v' : val) : trm → trm
  | trm_val v => trm_val v
  | trm_var x => if x = y then trm_val v' else trm_var x
  | trm_fix f x t1 => trm_fix f x (if f = y then t1 else if x = y then t1 else subst y v' t1)
  | trm_app t1 t2 => trm_app (subst y v' t1) (subst y v' t2)
  | trm_let x t1 t2 => trm_let x (subst y v' t1) (if x = y then t2 else subst y v' t2)
  | trm_if t0 t1 t2 => trm_if (subst y v' t0) (subst y v' t1) (subst y v' t2)

end Omni
