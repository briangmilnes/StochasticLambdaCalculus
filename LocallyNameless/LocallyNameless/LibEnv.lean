/-
Charguéraud 2012, §5.3: typing environments as association lists.

"Environments are implemented using association lists, of type list (atom ∗ T). So, ∅ is
represented as nil and 'E, x : T' is represented as '(x, T) :: E'." The paper's environment
library is language independent; this file is generic in the type `A` of bound values.

| # | Paper (section)                 | Paper notation   | Lean                                       |
| - | ------------------------------- | ---------------- | ------------------------------------------ |
| 1 | environment (§5.3)              | E                | `env A := List (Atom × A)`                 |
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

The first group of lemmas below is the one §6.1 and §6.2 use; they are stated here, not in
the paper. The second group adds TLC's `binds`, `map`, `env_ind` and the `binds`/`ok`
inversion lemmas the larger models use (`binds_push_inv`, `binds_concat_inv`,
`binds_functional`, `ok_concat_inv`, `binds_map`, `ok_map`, …), under TLC's names.
-/
import LocallyNameless.LibVar

namespace LN

/-- `list (atom ∗ A)`. -/
abbrev env (A : Type) := List (Atom × A)

variable {A : Type}

/-- `x ~ v`: the environment binding only `x`, to `v`. -/
def single (x : Atom) (v : A) : env A := [(x, v)]

/-- `E & F`: `E` followed by `F`; the bindings of `F` are the more recent. -/
def concat (E F : env A) : env A := F ++ E

@[inherit_doc] scoped infixl:65 " & " => concat
@[inherit_doc] scoped infix:70 " ~ " => single

/-- `dom(E)`: the names bound by `E`. -/
def dom : env A → Finset Atom
  | []          => ∅
  | (x, _) :: E => insert x (dom E)

/-- The value bound to `x`, most recent first. -/
def get (x : Atom) : env A → Option A
  | []          => none
  | (y, T) :: E => if x = y then some T else get x E

/-- `ok E`: no name is bound twice (rules ok-nil and ok-cons). -/
inductive ok : env A → Prop
  | nil : ok []
  | cons {E : env A} {x : Atom} {T : A} : ok E → x ∉ dom E → ok ((x, T) :: E)

@[simp] theorem concat_single (E : env A) (x : Atom) (v : A) : E & x ~ v = (x, v) :: E := rfl
@[simp] theorem concat_nil (E : env A) : E & [] = E := rfl
@[simp] theorem concat_cons (E F : env A) (x : Atom) (v : A) :
    E & ((x, v) :: F) = (x, v) :: (E & F) := rfl

theorem concat_assoc (E F G : env A) : E & (F & G) = E & F & G := List.append_assoc G F E

@[simp] theorem dom_nil : dom ([] : env A) = ∅ := rfl
@[simp] theorem dom_cons (x : Atom) (T : A) (E : env A) :
    dom ((x, T) :: E) = insert x (dom E) := rfl
@[simp] theorem dom_single (x : Atom) (v : A) : dom (x ~ v) = {x} := rfl

@[simp] theorem dom_concat (E F : env A) : dom (E & F) = dom E ∪ dom F := by
  induction F with
  | nil => simp
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    simp only [concat_cons, dom_cons, ih]
    rw [Finset.union_insert]

@[simp] theorem get_nil (x : Atom) : get x ([] : env A) = none := rfl
@[simp] theorem get_cons (x y : Atom) (T : A) (E : env A) :
    get x ((y, T) :: E) = if x = y then some T else get x E := rfl

theorem get_eq_none_iff {x : Atom} {E : env A} : get x E = none ↔ x ∉ dom E := by
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨y, T⟩ := p
    by_cases h : x = y <;> simp [h, ih]

theorem mem_dom_of_get {x : Atom} {T : A} {E : env A} (h : get x E = some T) : x ∈ dom E := by
  by_contra hx
  rw [get_eq_none_iff.2 hx] at h
  cases h

theorem get_concat_of_not_mem {x : Atom} {E F : env A} (h : x ∉ dom F) :
    get x (E & F) = get x E := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    simp only [dom_cons, Finset.mem_insert, not_or] at h
    simp [h.1, ih h.2]

theorem get_concat_of_get {x : Atom} {T : A} {E F : env A} (h : get x F = some T) :
    get x (E & F) = some T := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨y, U⟩ := p
    by_cases hx : x = y
    · simpa [hx] using h
    · simp only [get_cons, hx, ↓reduceIte] at h
      simp [hx, ih h]

theorem ok_cons_inv {x : Atom} {T : A} {E : env A} (h : ok ((x, T) :: E)) :
    ok E ∧ x ∉ dom E := by
  cases h with
  | cons hE hx => exact ⟨hE, hx⟩

theorem ok_concat_left {E F : env A} (h : ok (E & F)) : ok E := by
  induction F with
  | nil => exact h
  | cons p F ih => obtain ⟨y, T⟩ := p; exact ih (ok_cons_inv h).1

theorem ok_disjoint {x : Atom} {E F : env A} (h : ok (E & F)) (hx : x ∈ dom E) :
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
theorem get_weaken {x : Atom} {T : A} {E F G : env A} (h : get x (E & G) = some T)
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
theorem ok_remove {z : Atom} {U : A} {E F : env A} (h : ok (E & z ~ U & F)) :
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
theorem get_mid {z : Atom} {U : A} {E F : env A} (h : ok (E & z ~ U & F)) :
    get z (E & z ~ U & F) = some U := by
  have hz : z ∉ dom F := ok_disjoint h (by simp)
  rw [get_concat_of_not_mem hz]
  simp

/-- A name other than `z` has the same binding in `E, z : U, F` and in `E, F`. -/
theorem get_remove {x z : Atom} {U : A} {E F : env A} (hxz : x ≠ z) :
    get x (E & z ~ U & F) = get x (E & F) := by
  induction F with
  | nil => simp [hxz]
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    by_cases hx : x = y
    · simp [hx]
    · simp only [concat_cons, get_cons, hx, ↓reduceIte, ih]

/-! ## TLC `LibEnv` operations and lemmas used by the larger models

Added for the Fsub, CoC, ML, STLC_Data, STLC_Exn and STLC_Ref ports; names are TLC's.
Use counts are `grep` occurrences across those families' Rocq files. -/

/-- TLC `binds x v E`: `x` is bound to `v` in `E`. -/
def binds (x : Atom) (v : A) (E : env A) : Prop := get x E = some v

/-- TLC `map f E`: apply `f` to every bound value. -/
def map {B : Type} (f : A → B) (E : env A) : env B := E.map fun p => (p.1, f p.2)

/-- TLC `env_ind`: induction on environments built by `E & x ~ v`. -/
theorem env_ind {P : env A → Prop} (h0 : P [])
    (h1 : ∀ E x v, P E → P (E & x ~ v)) : ∀ E, P E := by
  intro E
  induction E with
  | nil => exact h0
  | cons p E ih => obtain ⟨x, v⟩ := p; exact h1 E x v ih

@[simp] theorem concat_empty_l (E : env A) : ([] : env A) & E = E := List.append_nil E

theorem empty_push_inv {E : env A} {x : Atom} {v : A} : E & x ~ v ≠ [] := by
  simp

theorem binds_empty_inv {x : Atom} {v : A} : ¬ binds x v ([] : env A) := by
  simp [binds]

theorem binds_push_eq_inv {x : Atom} {v w : A} {E : env A} (h : binds x v (E & x ~ w)) :
    v = w := by
  simp only [binds, concat_single, get_cons, ↓reduceIte, Option.some.injEq] at h
  exact h.symm

theorem binds_push_inv {x y : Atom} {v w : A} {E : env A} (h : binds x v (E & y ~ w)) :
    (x = y ∧ v = w) ∨ (x ≠ y ∧ binds x v E) := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inl ⟨rfl, binds_push_eq_inv h⟩
  · refine Or.inr ⟨hxy, ?_⟩
    simpa [binds, hxy] using h

theorem binds_push_eq (x : Atom) (v : A) (E : env A) : binds x v (E & x ~ v) := by
  simp [binds]

theorem binds_push_neq {x y : Atom} {v w : A} {E : env A} (h : binds x v E) (hxy : x ≠ y) :
    binds x v (E & y ~ w) := by
  simpa [binds, hxy] using h

theorem binds_functional {x : Atom} {v w : A} {E : env A} (h1 : binds x v E)
    (h2 : binds x w E) : v = w := by
  unfold binds at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem binds_concat_right {x : Atom} {v : A} (E : env A) {F : env A} (h : binds x v F) :
    binds x v (E & F) :=
  get_concat_of_get h

theorem binds_concat_left {x : Atom} {v : A} {E : env A} (F : env A) (h : binds x v E)
    (hx : x ∉ dom F) : binds x v (E & F) := by
  unfold binds at h ⊢
  rw [get_concat_of_not_mem hx, h]

theorem binds_concat_inv {x : Atom} {v : A} {E F : env A} (h : binds x v (E & F)) :
    binds x v F ∨ (x ∉ dom F ∧ binds x v E) := by
  cases hg : get x F with
  | some w =>
    left
    unfold binds at h ⊢
    rw [get_concat_of_get hg] at h
    rw [hg, h]
  | none =>
    have hx := get_eq_none_iff.1 hg
    right
    refine ⟨hx, ?_⟩
    unfold binds at h ⊢
    rwa [get_concat_of_not_mem hx] at h

theorem binds_dom {x : Atom} {v : A} {E : env A} (h : binds x v E) : x ∈ dom E :=
  mem_dom_of_get h

/-- TLC `binds_weaken`, the `binds` form of `get_weaken`. -/
theorem binds_weaken {x : Atom} {v : A} {E F G : env A} (h : binds x v (E & G))
    (hok : ok (E & F & G)) : binds x v (E & F & G) :=
  get_weaken h hok

/-- TLC `binds_mid`, the `binds` form of `get_mid`. -/
theorem binds_mid {z : Atom} {U : A} {E F : env A} (h : ok (E & z ~ U & F)) :
    binds z U (E & z ~ U & F) :=
  get_mid h

theorem ok_push {E : env A} {x : Atom} {v : A} (h : ok E) (hx : x ∉ dom E) :
    ok (E & x ~ v) :=
  ok.cons h hx

theorem ok_push_inv {E : env A} {x : Atom} {v : A} (h : ok (E & x ~ v)) :
    ok E ∧ x ∉ dom E :=
  ok_cons_inv h

theorem ok_concat_inv {E F : env A} (h : ok (E & F)) : ok E ∧ ok F := by
  refine ⟨ok_concat_left h, ?_⟩
  induction F with
  | nil => exact ok.nil
  | cons p F ih =>
    obtain ⟨y, T⟩ := p
    obtain ⟨hFE, hy⟩ : ok (E & F) ∧ y ∉ dom (E & F) := ok_cons_inv h
    refine ok.cons (ih hFE) ?_
    simp only [dom_concat, Finset.mem_union, not_or] at hy
    exact hy.2

@[simp] theorem map_nil {B : Type} (f : A → B) : map f ([] : env A) = [] := rfl
@[simp] theorem map_single {B : Type} (f : A → B) (x : Atom) (v : A) :
    map f (x ~ v) = x ~ f v := rfl
@[simp] theorem map_concat {B : Type} (f : A → B) (E F : env A) :
    map f (E & F) = map f E & map f F := by
  simp [map, concat]

@[simp] theorem dom_map {B : Type} (f : A → B) (E : env A) : dom (map f E) = dom E := by
  induction E with
  | nil => rfl
  | cons p E ih => obtain ⟨x, v⟩ := p; simp [map] at ih ⊢; rw [ih]

theorem binds_map {B : Type} (f : A → B) {x : Atom} {v : A} {E : env A} (h : binds x v E) :
    binds x (f v) (map f E) := by
  induction E with
  | nil => exact absurd h binds_empty_inv
  | cons p E ih =>
    obtain ⟨y, w⟩ := p
    unfold binds at h ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [get_cons, ↓reduceIte, Option.some.injEq] at h
      simp [map, h]
    · simp only [get_cons, hxy, ↓reduceIte] at h
      have := ih h
      unfold binds at this
      simpa [map, hxy] using this

theorem ok_map {B : Type} (f : A → B) {E : env A} (h : ok E) : ok (map f E) := by
  induction h with
  | nil => exact ok.nil
  | @cons E x v _ hx ih =>
    have hdom : dom (map f E) = dom E := dom_map f E
    have hx' : x ∉ dom (map f E) := by rw [hdom]; exact hx
    exact ok.cons ih hx'

/-! ## Extension (TLC `extends`; moved from STLC_Ref at the wave-2 merge) -/

/-- TLC `extends E F`: every binding of `E` is a binding of `F`. `extends` is a Lean keyword. -/
def «extends» (E F : env A) : Prop := ∀ x v, binds x v E → binds x v F

/-- TLC `extends_refl`. -/
theorem extends_refl (E : env A) : «extends» E E := fun _ _ h => h

/-- TLC `extends_push`: pushing a fresh name extends an environment. -/
theorem extends_push {E : env A} {x : Atom} (v : A) (hx : x ∉ dom E) :
    «extends» E (E & x ~ v) :=
  fun _ _ h => binds_push_neq h fun e => hx (e ▸ binds_dom h)

end LN
