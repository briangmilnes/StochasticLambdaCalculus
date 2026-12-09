/-
Charguéraud 2012, §5.3: typing environments as association lists.

"Environments are implemented using association lists, of type list (atom ∗ T). So, ∅ is
represented as nil and 'E, x : T' is represented as '(x, T) :: E'." The paper's environment
library is language independent; this file is generic in the type `β` of bound values.

| # | Paper (section)                 | Paper notation   | Lean                                       |
| - | ------------------------------- | ---------------- | ------------------------------------------ |
| 1 | environment (§5.3)              | E                | `env β := List (Atom × β)`                 |
| 2 | empty environment (§5.3)        | ∅                | `[]`                                       |
| 3 | singleton (TLC `LibEnv`)        | x : T            | `x ~ T := single x T`, the list `[(x, T)]` |
| 4 | concatenation (§6.1)            | E, F             | `E & F := concat E F`, the list `F ++ E`   |
| 5 | extension (§5.3)                | E, x : T         | `E & x ~ T`, the list `(x, T) :: E`        |
| 6 | domain (§5.3)                   | dom(E)           | `dom E : Finset Atom`                      |
| 7 | binding (§5.3)                  | (x : T) ∈ E      | `get x E = some T`                         |
| 8 | well-formed environment (§5.3)  | ok E             | `ok E`                                     |

Rows 3–5 follow TLC's `LibEnv` (`single`, `concat`, `x ~ a`, `E & F`). The list head is the
newest binding, so `E & F` is the list `F ++ E`; `&` is left-associative, so the paper's
`E, F, G` is `E & F & G = (E & F) & G`, the list `G ++ F ++ E`. `~` binds tighter than `&`.
Both notations are `scoped` in `LN`: core Lean's `List.Perm` notation `l₁ ~ l₂` is scoped in
`List`, and neither `~` nor `&` has a global term notation, so the TLC tokens are kept.
`get` returns the most recent binding; under `ok` a name has at most one binding, so this is
the paper's membership.

The lemmas below are the ones §6.1 and §6.2 use; they are stated here, not in the paper.
-/
import LocallyNameless.Syntax

namespace LN

/-- `list (atom ∗ β)`. -/
abbrev env (β : Type) := List (Atom × β)

variable {β : Type}

/-- `x ~ v`: the environment binding only `x`, to `v`. -/
def single (x : Atom) (v : β) : env β := [(x, v)]

/-- `E & F`: `E` followed by `F`; the bindings of `F` are the more recent. -/
def concat (E F : env β) : env β := F ++ E

@[inherit_doc] scoped infixl:65 " & " => concat
@[inherit_doc] scoped infix:70 " ~ " => single

/-- `dom(E)`: the names bound by `E`. -/
def dom : env β → Finset Atom
  | []          => ∅
  | (x, _) :: E => insert x (dom E)

/-- The value bound to `x`, most recent first. -/
def get (x : Atom) : env β → Option β
  | []          => none
  | (y, T) :: E => if x = y then some T else get x E

/-- `ok E`: no name is bound twice (rules ok-nil and ok-cons). -/
inductive ok : env β → Prop
  | nil : ok []
  | cons {E : env β} {x : Atom} {T : β} : ok E → x ∉ dom E → ok ((x, T) :: E)

@[simp] theorem concat_single (E : env β) (x : Atom) (v : β) : E & x ~ v = (x, v) :: E := rfl
@[simp] theorem concat_nil (E : env β) : E & [] = E := rfl
@[simp] theorem concat_cons (E F : env β) (x : Atom) (v : β) :
    E & ((x, v) :: F) = (x, v) :: (E & F) := rfl

theorem concat_assoc (E F G : env β) : E & (F & G) = E & F & G := List.append_assoc G F E

@[simp] theorem dom_nil : dom ([] : env β) = ∅ := rfl
@[simp] theorem dom_cons (x : Atom) (T : β) (E : env β) :
    dom ((x, T) :: E) = insert x (dom E) := rfl
@[simp] theorem dom_single (x : Atom) (v : β) : dom (x ~ v) = {x} := rfl

@[simp] theorem dom_concat (E F : env β) : dom (E & F) = dom E ∪ dom F := by
  induction F with
  | nil => simp
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    simp only [concat_cons, dom_cons, ih]
    rw [Finset.union_insert]

@[simp] theorem get_nil (x : Atom) : get x ([] : env β) = none := rfl
@[simp] theorem get_cons (x y : Atom) (T : β) (E : env β) :
    get x ((y, T) :: E) = if x = y then some T else get x E := rfl

theorem get_eq_none_iff {x : Atom} {E : env β} : get x E = none ↔ x ∉ dom E := by
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨y, T⟩ := p
    by_cases h : x = y <;> simp [h, ih]

theorem mem_dom_of_get {x : Atom} {T : β} {E : env β} (h : get x E = some T) : x ∈ dom E := by
  by_contra hx
  rw [get_eq_none_iff.2 hx] at h
  cases h

theorem get_concat_of_not_mem {x : Atom} {E F : env β} (h : x ∉ dom F) :
    get x (E & F) = get x E := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    simp only [dom_cons, Finset.mem_insert, not_or] at h
    simp [h.1, ih h.2]

theorem get_concat_of_get {x : Atom} {T : β} {E F : env β} (h : get x F = some T) :
    get x (E & F) = some T := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨y, U⟩ := p
    by_cases hx : x = y
    · simpa [hx] using h
    · simp only [get_cons, hx, ↓reduceIte] at h
      simp [hx, ih h]

theorem ok_cons_inv {x : Atom} {T : β} {E : env β} (h : ok ((x, T) :: E)) :
    ok E ∧ x ∉ dom E := by
  cases h with
  | cons hE hx => exact ⟨hE, hx⟩

theorem ok_concat_left {E F : env β} (h : ok (E & F)) : ok E := by
  induction F with
  | nil => exact h
  | cons p F ih => obtain ⟨y, T⟩ := p; exact ih (ok_cons_inv h).1

theorem ok_disjoint {x : Atom} {E F : env β} (h : ok (E & F)) (hx : x ∈ dom E) :
    x ∉ dom F := by
  induction F with
  | nil => simp
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    obtain ⟨hFE, hy⟩ : ok (E & F) ∧ y ∉ dom (E & F) := ok_cons_inv h
    simp only [dom_concat, Finset.mem_union, not_or] at hy
    simp only [dom_cons, Finset.mem_insert, not_or]
    exact ⟨fun hxy => hy.1 (hxy ▸ hx), ih hFE⟩

/-- A binding in `E, G` survives the insertion of `F`: `E, G` to `E, F, G` (§6.1). -/
theorem get_weaken {x : Atom} {T : β} {E F G : env β} (h : get x (E & G) = some T)
    (hok : ok (E & F & G)) : get x (E & F & G) = some T := by
  cases hg : get x G with
  | some U =>
    rw [get_concat_of_get hg] at h ⊢
    exact h
  | none =>
    have hxG := get_eq_none_iff.1 hg
    rw [get_concat_of_not_mem hxG] at h ⊢
    have hxF : x ∉ dom F := ok_disjoint (ok_concat_left hok) (mem_dom_of_get h)
    rw [get_concat_of_not_mem hxF, h]

/-- Removing the middle binding of `E, z : U, F` keeps the environment well formed. -/
theorem ok_remove {z : Atom} {U : β} {E F : env β} (h : ok (E & z ~ U & F)) :
    ok (E & F) := by
  induction F with
  | nil => exact (ok_cons_inv h).1
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    obtain ⟨hFE, hy⟩ : ok (E & z ~ U & F) ∧ y ∉ dom (E & z ~ U & F) := ok_cons_inv h
    refine ok.cons (ih hFE) ?_
    show y ∉ dom (E & F)
    simp only [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩

/-- In `E, z : U, F`, the name `z` is bound to `U`. -/
theorem get_mid {z : Atom} {U : β} {E F : env β} (h : ok (E & z ~ U & F)) :
    get z (E & z ~ U & F) = some U := by
  have hz : z ∉ dom F := ok_disjoint h (by simp)
  rw [get_concat_of_not_mem hz]
  simp

/-- A name other than `z` has the same binding in `E, z : U, F` and in `E, F`. -/
theorem get_remove {x z : Atom} {U : β} {E F : env β} (hxz : x ≠ z) :
    get x (E & z ~ U & F) = get x (E & F) := by
  induction F with
  | nil => simp [hxz]
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    by_cases hx : x = y
    · simp [hx]
    · simp only [concat_cons, get_cons, hx, ↓reduceIte, ih]

end LN
