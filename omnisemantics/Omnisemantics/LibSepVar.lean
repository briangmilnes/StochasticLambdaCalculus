/-
Representation of program variables as strings.

Lean port of `RocqDevelopments/formalmetacoq/omni/LibSepVar.v` (Arthur Charguéraud).

The Rocq file builds on TLC (`LibString`, `LibList`, `LibCore`). This file uses Lean's
`String`, `List` and `decide` instead.

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `var := string` | `var := String` | |
| 2 | `var_eq s1 s2 : bool` (by `String.string_dec`) | `var_eq s1 s2 : Bool := decide (s1 = s2)` | |
| 3 | `var_eq_spec : var_eq s1 s2 = isTrue (s1 = s2)` | `var_eq_spec : var_eq s1 s2 = decide (s1 = s2)` | TLC `isTrue` is `decide` |
| 4 | `Global Opaque var` | none | Lean `abbrev`s are unfolded by instance search; `var` stays an `abbrev` so `DecidableEq var` is found |
| 5 | tactic `case_var` | tactic `case_var` | `simp only [var_eq_spec]` then `split_ifs` |
| 6 | `vars := list var` | `vars := List var` | |
| 7 | `var_fresh y xs := ~ mem y xs` | `var_fresh y xs := y ∉ xs` | |
| 8 | `dummy_char := ascii_of_nat 0` | `dummy_char := Char.ofNat 0` | |
| 9 | `nat_to_var n` (`String c s` prepends) | `nat_to_var n` (`String.singleton c ++ s`) | |
| 10 | `injective nat_to_var` | `Function.Injective nat_to_var` | |
| 11 | `var_seq start nb` | `var_seq start nb` | |
| 12 | `LibList.noduplicates` | `List.Nodup` | |
| 13 | `length` | `List.length` | |
-/
import Mathlib

namespace Omni

/-! ## Representation of variables -/

/-- Variables are represented as strings. -/
abbrev var : Type := String

/-- The boolean function `var_eq s1 s2` compares two variables. -/
def var_eq (s1 s2 : var) : Bool := decide (s1 = s2)

/-- `var_eq s1 s2` returns `true` iff `s1 = s2`. -/
theorem var_eq_spec (s1 s2 : var) : var_eq s1 s2 = decide (s1 = s2) := rfl

/-- `case_var` performs case analysis on `if var_eq x y then .. else ..` in the goal and the
hypotheses. -/
macro "case_var" : tactic => `(tactic| (simp only [var_eq_spec] at *; split_ifs))

/-! ## Lists of variables -/

/-- `vars` is the type of a list of variables. -/
abbrev vars : Type := List var

/-- `var_fresh y xs`: `y` does not belong to the list `xs`. -/
def var_fresh (y : var) (xs : vars) : Prop := y ∉ xs

/-- If `x` is fresh for `xs` and `y` is in `xs`, then `x ≠ y`. -/
theorem var_fresh_mem_inv {y x : var} {xs : vars} (H : var_fresh x xs) (M : y ∈ xs) :
    x ≠ y := by
  rintro rfl
  exact H M

/-! ## Generation of `n` distinct variables -/

/-- The character used to build distinct variable names. -/
def dummy_char : Char := Char.ofNat 0

/-- `nat_to_var n` converts natural numbers into distinct variables. -/
def nat_to_var : ℕ → var
  | 0 => ""
  | n + 1 => String.singleton dummy_char ++ nat_to_var n

theorem length_nat_to_var (n : ℕ) : (nat_to_var n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nat_to_var, ih, Nat.add_comm]

theorem injective_nat_to_var : Function.Injective nat_to_var := by
  intro n m E
  have := congrArg String.length E
  rwa [length_nat_to_var, length_nat_to_var] at this

/-- `var_seq i n` generates the variables `x_i, …, x_(i+n-1)`. -/
def var_seq (start : ℕ) : ℕ → vars
  | 0 => []
  | nb + 1 => nat_to_var start :: var_seq (start + 1) nb

theorem var_fresh_var_seq_lt (x : ℕ) (start nb : ℕ) (N : x < start) :
    var_fresh (nat_to_var x) (var_seq start nb) := by
  induction nb generalizing start with
  | zero => simp [var_fresh, var_seq]
  | succ nb ih =>
    simp only [var_fresh, var_seq, List.mem_cons, not_or]
    refine ⟨fun E => ?_, ih (start + 1) (by omega)⟩
    have := injective_nat_to_var E
    omega

theorem var_fresh_var_seq_ge (x : ℕ) (start nb : ℕ) (N : x ≥ start + nb) :
    var_fresh (nat_to_var x) (var_seq start nb) := by
  induction nb generalizing start with
  | zero => simp [var_fresh, var_seq]
  | succ nb ih =>
    simp only [var_fresh, var_seq, List.mem_cons, not_or]
    refine ⟨fun E => ?_, ih (start + 1) (by omega)⟩
    have := injective_nat_to_var E
    omega

theorem noduplicates_var_seq (start nb : ℕ) : (var_seq start nb).Nodup := by
  induction nb generalizing start with
  | zero => simp [var_seq]
  | succ nb ih =>
    simp only [var_seq, List.nodup_cons]
    exact ⟨var_fresh_var_seq_lt start (start + 1) nb (by omega), ih (start + 1)⟩

theorem length_var_seq (start nb : ℕ) : (var_seq start nb).length = nb := by
  induction nb generalizing start with
  | zero => rfl
  | succ nb ih => simp [var_seq, ih]

end Omni
