/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4: atoms and the fresh name generator. TLC's counterpart is `LibVar.v`.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | atoms (§2.4)                    | x, y, z                 | `Atom := ℕ`                   |
| 2  | fresh name generator (§2.4)     | fresh L                 | `fresh L`, `fresh_not_mem`    |
| 3  | lists of fresh atoms (§7.1)     | TLC `fresh L n xs`      | `fresh_names L n xs`, `fresh_list`, `exists_fresh_names` |
-/
import Mathlib

namespace LN

/-! ## Atoms (§2.4)

"Atoms can be implemented using any datatype that support a comparison function and a fresh
name generator. ... In practice, we usually implement atoms using natural numbers." -/

/-- Names of free variables. -/
abbrev Atom := ℕ

/-- A name not in the finite set `L`: one more than its maximum. -/
def fresh (L : Finset Atom) : Atom := L.sup id + 1

theorem fresh_not_mem (L : Finset Atom) : fresh L ∉ L := by
  intro h
  have h2 : fresh L ≤ L.sup id := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ h2

theorem exists_fresh (L : Finset Atom) : ∃ x, x ∉ L := ⟨fresh L, fresh_not_mem L⟩

/-! ## Lists of fresh atoms (§7.1)

TLC's `fresh L n xs` says `xs` is a list of `n` distinct atoms, none in `L`. Lean's name is
`fresh_names`, because `fresh` is already the single-atom generator above. -/

/-- `fresh L n xs`: `xs` has length `n`, no duplicates, and no element in `L`. -/
def fresh_names (L : Finset Atom) (n : ℕ) (xs : List Atom) : Prop :=
  xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ L

/-- `n` distinct atoms outside `L`, each one fresh for `L` and the atoms before it. -/
def fresh_list (L : Finset Atom) : ℕ → List Atom
  | 0     => []
  | n + 1 => fresh L :: fresh_list (insert (fresh L) L) n

theorem fresh_list_spec (L : Finset Atom) (n : ℕ) : fresh_names L n (fresh_list L n) := by
  induction n generalizing L with
  | zero => exact ⟨rfl, List.nodup_nil, by simp [fresh_list]⟩
  | succ n ih =>
    obtain ⟨hlen, hnd, hout⟩ := ih (insert (fresh L) L)
    refine ⟨by simp [fresh_list, hlen], ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun h => hout _ h (Finset.mem_insert_self _ _), hnd⟩
    · intro x hx
      simp only [fresh_list, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact fresh_not_mem L
      · exact fun h => hout x hx (Finset.mem_insert_of_mem h)

theorem exists_fresh_names (L : Finset Atom) (n : ℕ) : ∃ xs, fresh_names L n xs :=
  ⟨fresh_list L n, fresh_list_spec L n⟩

end LN
