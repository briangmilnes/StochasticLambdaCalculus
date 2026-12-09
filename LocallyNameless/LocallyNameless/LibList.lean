/-
TLC `LibList` facts the models use that Mathlib does not state in TLC's form. Moved from the
ML port at the wave-2 merge. TLC's `list_map_nth` is Mathlib's `List.getD_map` and is not
restated here.

| # | TLC (`LibList`)                | Lean                                         |
| - | ------------------------------ | -------------------------------------------- |
| 1 | `list_for_n P n L`             | `list_for_n P n L` (`n = L.length ∧ ∀ x ∈ L, P x`) |
| 2 | `list_for_n_concat`            | `list_for_n_concat`                          |
| 3 | `list_map_nth`                 | Mathlib `List.getD_map`                      |
-/
import Mathlib

namespace LN

/-! ## Lists of `n` elements satisfying a predicate (TLC `list_for_n`) -/

/-- TLC `list_for_n P n L`: `L` has length `n` and every element satisfies `P`. -/
def list_for_n {A : Type} (P : A → Prop) (n : ℕ) (L : List A) : Prop :=
  n = L.length ∧ ∀ x ∈ L, P x

/-- TLC `list_for_n_concat`. -/
theorem list_for_n_concat {A : Type} {P : A → Prop} {n1 n2 : ℕ} {L1 L2 : List A}
    (h1 : list_for_n P n1 L1) (h2 : list_for_n P n2 L2) :
    list_for_n P (n1 + n2) (L1 ++ L2) := by
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

end LN
