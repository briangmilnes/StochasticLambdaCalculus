/-
Imperative λ-calculus: syntax and substitution.

Lean port of `formalmetacoq/omni/Syntax.v` (Arthur Charguéraud), together with the parts
of `LibSepVar.v` and `LibSepFmap.v` that the semantics files use.

* Variables are strings (`LibSepVar.var`).
* The mutable state is a Mathlib `Finmap` from locations to values. The `Fmap` namespace
  below gives it the operation names of `LibSepFmap` (`indom`, `update`, `read`, `remove`,
  `union`, `disjoint`), so the evaluation rules read as in the Rocq files.
* Fresh locations come from CSLib's `Cslib.HasFresh ℕ` (`Fmap.exists_fresh`).
* Constructor names are the Rocq names (`val_fix`, `trm_let`, …), exported into `Omni`.
* Rocq's coercion `trm_app >-> Funclass` has no counterpart: applications are written
  with `trm_app`. The coercions `val → trm`, `ℤ → val`, `Bool → val`, `loc → val`,
  `prim → val` are kept.
-/
import Mathlib
import Cslib.Foundations.Data.HasFresh

namespace Omni

/-! ## Variables (`LibSepVar.v`) -/

/-- Program variables are strings. -/
abbrev var : Type := String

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

instance : Inhabited val := ⟨val_unit⟩

/-! ## Coercions -/

instance : Coe val trm := ⟨trm_val⟩
instance : Coe ℤ val := ⟨val_int⟩
instance : Coe Bool val := ⟨val_bool⟩
instance : Coe prim val := ⟨val_prim⟩

/-! ## Mutable state (`LibSepFmap.v`) -/

/-- A state is a finite map from locations to values. -/
abbrev state : Type := Finmap (fun _ : loc => val)

namespace Fmap

/-- `indom s p`: location `p` is allocated in `s`. -/
abbrev indom (s : state) (p : loc) : Prop := p ∈ s

/-- `update s p v` binds `p` to `v`. -/
abbrev update (s : state) (p : loc) (v : val) : state := s.insert p v

/-- `read s p` is the value at `p`, or `val_unit` (Rocq's `arbitrary`) outside the domain. -/
def read (s : state) (p : loc) : val := (s.lookup p).getD default

/-- `remove s p` deallocates `p`. -/
abbrev remove (s : state) (p : loc) : state := s.erase p

/-- Union of two states; left-biased, as in `LibSepFmap`. -/
abbrev union (h1 h2 : state) : state := h1 ∪ h2

/-- Two states are disjoint when no location is in both domains. -/
abbrev disjoint (h1 h2 : state) : Prop := Finmap.Disjoint h1 h2

/-- `LibSepFmap.exists_fresh`: every state has an unallocated location. The witness comes
from CSLib's `HasFresh ℕ` instance. -/
theorem exists_fresh (s : state) : ∃ p, ¬ indom s p := by
  obtain ⟨p, hp⟩ := Cslib.HasFresh.fresh_exists s.keys
  exact ⟨p, by simpa [Finmap.mem_keys] using hp⟩

theorem indom_union_eq (h1 h2 : state) (p : loc) :
    indom (union h1 h2) p ↔ indom h1 p ∨ indom h2 p :=
  Finmap.mem_union

theorem read_union_l {h1 h2 : state} {p : loc} (hp : indom h1 p) :
    read (union h1 h2) p = read h1 p := by
  simp [read, Finmap.lookup_union_left hp]

theorem update_union (h1 h2 : state) (p : loc) (v : val) :
    update (union h1 h2) p v = union (update h1 p v) h2 :=
  Finmap.insert_union

theorem disjoint_update_l {h1 h2 : state} {p : loc} (v : val) (hd : disjoint h1 h2)
    (hp : ¬ indom h2 p) : disjoint (update h1 p v) h2 := by
  intro q hq
  rcases Finmap.mem_insert.1 hq with rfl | hq
  · exact hp
  · exact hd q hq

theorem remove_disjoint_union_l {h1 h2 : state} {p : loc} (hd : disjoint h1 h2)
    (hp : indom h1 p) : remove (union h1 h2) p = union (remove h1 p) h2 := by
  refine Finmap.ext_lookup fun q => ?_
  by_cases hq : q = p
  · subst hq
    have h2q : q ∉ h2 := hd q hp
    rw [Finmap.lookup_erase, Finmap.lookup_union_right (by simp), Finmap.lookup_eq_none.2 h2q]
  · rw [Finmap.lookup_erase_ne hq]
    by_cases h1q : q ∈ h1
    · rw [Finmap.lookup_union_left h1q,
        Finmap.lookup_union_left (Finmap.mem_erase.2 ⟨hq, h1q⟩), Finmap.lookup_erase_ne hq]
    · rw [Finmap.lookup_union_right h1q,
        Finmap.lookup_union_right (fun h => h1q (Finmap.mem_erase.1 h).2)]

theorem disjoint_remove_l {h1 h2 : state} (p : loc) (hd : disjoint h1 h2) :
    disjoint (remove h1 p) h2 :=
  fun q hq => hd q (Finmap.mem_erase.1 hq).2

end Fmap

/-! ## Substitution -/

/-- Capture-avoiding substitution of the closed value `v'` for `y`, standard definition. -/
def subst (y : var) (v' : val) : trm → trm
  | trm_val v => trm_val v
  | trm_var x => if x = y then trm_val v' else trm_var x
  | trm_fix f x t1 => trm_fix f x (if f = y then t1 else if x = y then t1 else subst y v' t1)
  | trm_app t1 t2 => trm_app (subst y v' t1) (subst y v' t2)
  | trm_let x t1 t2 => trm_let x (subst y v' t1) (if x = y then t2 else subst y v' t2)
  | trm_if t0 t1 t2 => trm_if (subst y v' t0) (subst y v' t1) (subst y v' t2)

end Omni
