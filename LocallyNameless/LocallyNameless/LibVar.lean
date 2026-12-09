/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4: atoms and the fresh name generator. TLC's counterpart is `LibVar.v`.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | atoms (§2.4)                    | x, y, z                 | `Atom := ℕ`                   |
| 2  | fresh name generator (§2.4)     | fresh L                 | `fresh L`, `fresh_not_mem`    |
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

end LN
