/-
Charguéraud, "The Locally Nameless Representation", J. Automated Reasoning 49(3), 2012,
§2.4: atoms and the fresh name generator. TLC's counterpart is `LibVar.v`.
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf

| #  | Paper (section)                 | Paper notation          | Lean                          |
| -- | ------------------------------- | ----------------------- | ----------------------------- |
| 1  | atoms (§2.4)                    | x, y, z                 | `Atom := ℕ`                   |
| 2  | fresh name generator (§2.4)     | fresh L                 | `fresh L`, `fresh_not_mem`    |
| 3  | lists of fresh atoms (§7.1)     | TLC `fresh L n xs`      | `fresh_names L n xs`, `fresh_list`, `exists_fresh_names` |
| 4  | lemmas on `fresh L n xs` (TLC)  | `fresh_length`, …       | `fresh_length`, `fresh_union_r1`, `fresh_union_r2`, `fresh_single_notin`, `fresh_cons_inv`, `fresh_names_one`, `fresh_names_two`, `exists_fresh_names_two`, … |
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

/-! ## Lemmas on `fresh_names`

Moved from the STLC_Data and ML ports at the wave-2 merge; TLC's names where TLC has one
(`fresh_length`, `fresh_union_r1`, `fresh_union_r2`, `fresh_single_notin`). -/

/-- TLC `fresh_length`. -/
theorem fresh_length {L : Finset Atom} {n : ℕ} {xs : List Atom} (h : fresh_names L n xs) :
    n = xs.length :=
  h.1.symm

theorem fresh_names_mono {L M : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names L n xs) (hML : M ⊆ L) : fresh_names M n xs :=
  ⟨h.1, h.2.1, fun x hx hM => h.2.2 x hx (hML hM)⟩

/-- TLC `fresh_union_r1`. -/
theorem fresh_union_r1 {L1 L2 : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names (L1 ∪ L2) n xs) : fresh_names L1 n xs :=
  fresh_names_mono h Finset.subset_union_left

/-- TLC `fresh_union_r2`. -/
theorem fresh_union_r2 {L1 L2 : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names (L1 ∪ L2) n xs) : fresh_names L2 n xs :=
  fresh_names_mono h Finset.subset_union_right

/-- TLC `fresh_single_notin`. -/
theorem fresh_single_notin {x : Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names {x} n xs) : x ∉ xs :=
  fun hx => h.2.2 x hx (Finset.mem_singleton_self x)

/-- TLC unfolds `fresh L (S n) (x :: xs)` to `x ∉ L` and `fresh (L ∪ {x}) n xs`; this form
takes any length `n`. -/
theorem fresh_cons_inv {L : Finset Atom} {n : ℕ} {x : Atom} {xs : List Atom}
    (h : fresh_names L n (x :: xs)) : x ∉ L ∧ x ∉ xs ∧ fresh_names L xs.length xs := by
  obtain ⟨_, hnd, hout⟩ := h
  rw [List.nodup_cons] at hnd
  exact ⟨hout x List.mem_cons_self, hnd.1, rfl, hnd.2,
    fun y hy => hout y (List.mem_cons_of_mem _ hy)⟩

/-- `fresh_cons_inv` with the length written `n + 1`. -/
theorem fresh_names_cons {L : Finset Atom} {n : ℕ} {x : Atom} {xs : List Atom}
    (h : fresh_names L (n + 1) (x :: xs)) : x ∉ L ∧ x ∉ xs ∧ fresh_names L n xs := by
  have hl : xs.length = n := by simpa using h.1
  obtain ⟨hx, hxs, h'⟩ := fresh_cons_inv h
  exact ⟨hx, hxs, hl ▸ h'⟩

/-- TLC's `fresh L 1 (x :: nil)` is `x ∉ L`. -/
theorem fresh_names_one {L : Finset Atom} {x : Atom} : fresh_names L 1 [x] ↔ x ∉ L := by
  simp [fresh_names]

theorem fresh_one_inv {L : Finset Atom} {xs : List Atom} (h : fresh_names L 1 xs) :
    ∃ x, xs = [x] ∧ x ∉ L := by
  obtain ⟨hl, _, hout⟩ := h
  match xs, hl with
  | [x], _ => exact ⟨x, rfl, hout x List.mem_cons_self⟩

theorem fresh_names_two {L : Finset Atom} {x f : Atom} :
    fresh_names L 2 [x, f] ↔ x ∉ L ∧ f ∉ L ∧ x ≠ f := by
  simp [fresh_names]
  tauto

theorem fresh_two_inv {L : Finset Atom} {xs : List Atom} (h : fresh_names L 2 xs) :
    ∃ x f, xs = [x, f] := by
  obtain ⟨hl, _, _⟩ := h
  match xs, hl with
  | [x, f], _ => exact ⟨x, f, rfl⟩

/-- TLC `pick_freshes` with `n = 2`. -/
theorem exists_fresh_names_two (L : Finset Atom) : ∃ x f, fresh_names L 2 [x, f] := by
  obtain ⟨xs, hxs⟩ := exists_fresh_names L 2
  obtain ⟨x, f, rfl⟩ := fresh_two_inv hxs
  exact ⟨x, f, hxs⟩

end LN
