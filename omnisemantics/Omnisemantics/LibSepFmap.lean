/-
Finite maps.

Lean port of `RocqDevelopments/formalmetacoq/omni/LibSepFmap.v` (Arthur Charguéraud).

The Rocq file defines its own finite maps: a record `fmap A B` packing a partial function
`A -> option B` with a proof that its domain is finite. This file uses Mathlib's finite
maps instead: `fmap A B` is `Finmap (fun _ : A => B)` (`Mathlib/Data/Finmap.lean`). Each
Rocq operation is defined from the corresponding Mathlib operation where Mathlib has one,
and from the Rocq construction (`make` of a finite partial function) where it does not.
The function `fmap_data`, Rocq's coercion `fmap >-> map`, is `Finmap.lookup`; the lemmas
`fmap_data_*` show that every operation computes the same partial function as in Rocq, and
the proofs below go through them as the Rocq proofs go through `make_eq`.

The partial-function layer (`map`, `map_union`, …) is ported unchanged.

The Rocq file is classical (TLC). Here the key type carries `[DecidableEq A]`, which
Mathlib's `Finmap` operations need; `filter` and `map_filter` decide their `Prop`-valued
predicate classically.

Operations:

| # | Rocq | Lean definition | Mathlib operation used |
| - | ---- | --------------- | ---------------------- |
| 1 | `fmap A B` (record `make`, `fmap_data`, `fmap_finite`) | `fmap A B := Finmap (fun _ : A => B)` | `Finmap` |
| 2 | coercion `fmap_data : fmap A B -> map A B` | `fmap_data h x := h.lookup x` | `Finmap.lookup` |
| 3 | `make f F` | `make f F`: the `Finmap` of the entries `(x, y)` with `f x = some y`, `x` in the list `F` provides | `List.toFinmap` |
| 4 | `indom h x` (`h x <> None`) | `indom h x := x ∈ h` | `Membership` on `Finmap` |
| 5 | `empty` | `empty := ∅` | `EmptyCollection` on `Finmap` |
| 6 | `single x v` | `single x v := Finmap.singleton x v` | `Finmap.singleton` |
| 7 | `union h1 h2`, notation `h1 \+ h2` (left-biased) | `union h1 h2 := h1 ∪ h2`; written `∪` | `Finmap.union` (left-biased) |
| 8 | `update h x v := union (single x v) h` | `update h x v := h.insert x v`; `update_eq_union_single` proves the Rocq definition | `Finmap.insert` |
| 9 | `read h x` (`arbitrary` outside the domain, `Inhab B`) | `read h x` (`default` outside the domain, `Inhabited B`) | `Finmap.lookup` |
| 10 | `remove h x` | `remove h x := h.erase x` | `Finmap.erase` |
| 11 | `filter F h` | `filter F h := make (map_filter F (fmap_data h)) _` | none |
| 12 | `map_ F h` | `map_ F h := make (map_map F (fmap_data h)) _` | none |
| 13 | `Inhab_fmap` | `Inhabited (Finmap _)` | Mathlib instance |
| 14 | `agree h1 h2` | `agree h1 h2 := map_agree (fmap_data h1) (fmap_data h2)` | none |
| 15 | `disjoint h1 h2`, notation `\# h1 h2` | `disjoint h1 h2 := Finmap.Disjoint h1 h2`; no notation | `Finmap.Disjoint` |
| 16 | `disjoint_3 h1 h2 h3`, notation `\# h1 h2 h3` | `disjoint_3 h1 h2 h3`; no notation | none |
| 17 | `conseq vs l` | `conseq vs l` | built from `single` and `∪` |
| 18 | `loc_fresh_gen L` | `loc_fresh_gen L` | none |
| 19 | `fresh null h l`, `smallest_fresh null h l` | same names | none |

Tactics:

| # | Rocq | Lean |
| - | ---- | ---- |
| 1 | `rew_disjoint` (autorewrite `disjoint_union_eq_l`, `disjoint_union_eq_r`, `disjoint_3_unfold`) | `rew_disjoint` (`simp only` with the same lemmas) |
| 2 | `fmap_disjoint` | `fmap_disjoint` |
| 3 | `rew_fmap` (autorewrite `union_assoc`, `union_empty_l`, `union_empty_r`) | `rew_fmap` (`simp only` with the same lemmas) |
| 4 | `fmap_eq_step`, `fmap_eq` | `fmap_eq_step`, `fmap_eq` |
| 5 | hints `disjoint_sym`, `disjoint_empty_l`, `disjoint_empty_r` | used explicitly by `fmap_disjoint` |
-/
import Mathlib

namespace Omni.Fmap

/-! ## Potentially infinite maps as partial functions -/

/-- Partial functions from `A` to `B`. -/
abbrev map (A B : Type) : Type := A → Option B

section MapDefs
variable {A B : Type}

/-- Union of two partial functions, reading the first argument first. -/
def map_union (f1 f2 : map A B) : map A B :=
  fun x => match f1 x with
    | some y => some y
    | none => f2 x

/-- Removal from a partial function. -/
def map_remove [DecidableEq A] (f : map A B) (k : A) : map A B :=
  fun x => if x = k then none else f x

/-- Finite domain of a partial function. -/
def map_finite (f : map A B) : Prop :=
  ∃ L : List A, ∀ x, f x ≠ none → x ∈ L

/-- Disjointness of the domains of two partial functions. -/
def map_disjoint (f1 f2 : map A B) : Prop :=
  ∀ x, f1 x = none ∨ f2 x = none

/-- Two partial functions agree on the intersection of their domains. -/
def map_agree (f1 f2 : map A B) : Prop :=
  ∀ x v1 v2, f1 x = some v1 → f2 x = some v2 → v1 = v2

/-- Domain of a partial function, as a predicate. -/
def map_indom (f1 : map A B) : A → Prop :=
  fun x => f1 x ≠ none

open Classical in
/-- Keep the bindings that satisfy `F`. -/
noncomputable def map_filter (F : A → B → Prop) (f : map A B) : map A B :=
  fun x => match f x with
    | none => none
    | some y => if F x y then some y else none

/-- Apply a function to the values of a partial function. -/
def map_map {B1 B2 : Type} (F : A → B1 → B2) (f : map A B1) : map A B2 :=
  fun x => match f x with
    | none => none
    | some y => some (F x y)

end MapDefs

section MapOps
variable {A B : Type}

theorem map_disjoint_eq (f1 f2 : map A B) :
    map_disjoint f1 f2 = (∀ x, map_indom f1 x → map_indom f2 x → False) := by
  apply propext
  unfold map_disjoint map_indom
  constructor
  · intro M x h1 h2
    rcases M x with h | h <;> contradiction
  · intro M x
    by_contra N
    rw [not_or] at N
    exact M x N.1 N.2

theorem map_disjoint_sym : ∀ f1 f2 : map A B, map_disjoint f1 f2 → map_disjoint f2 f1 :=
  fun _ _ H z => (H z).symm

theorem map_union_comm (f1 f2 : map A B) (H : map_disjoint f1 f2) :
    map_union f1 f2 = map_union f2 f1 := by
  funext x
  unfold map_union
  rcases H x with h | h <;> cases h1 : f1 x <;> cases h2 : f2 x <;> simp_all

theorem map_union_finite (f1 f2 : map A B) (F1 : map_finite f1) (F2 : map_finite f2) :
    map_finite (map_union f1 f2) := by
  obtain ⟨L1, F1⟩ := F1
  obtain ⟨L2, F2⟩ := F2
  refine ⟨L1 ++ L2, fun x M => List.mem_append.2 ?_⟩
  unfold map_union at M
  cases h : f1 x with
  | some y => exact Or.inl (F1 x (by simp [h]))
  | none => rw [h] at M; exact Or.inr (F2 x M)

theorem map_remove_finite [DecidableEq A] (x : A) (f : map A B) (F : map_finite f) :
    map_finite (map_remove f x) := by
  obtain ⟨L, F⟩ := F
  refine ⟨L, fun x' M => F x' ?_⟩
  unfold map_remove at M
  split_ifs at M
  · exact absurd rfl M
  · exact M

theorem map_filter_finite (F : A → B → Prop) (f : map A B) (Hf : map_finite f) :
    map_finite (map_filter F f) := by
  obtain ⟨L, N⟩ := Hf
  refine ⟨L, fun x' M => N x' ?_⟩
  unfold map_filter at M
  intro h
  rw [h] at M
  exact M rfl

theorem map_map_finite {C : Type} (F : A → B → C) (f : map A B) (Hf : map_finite f) :
    map_finite (map_map F f) := by
  obtain ⟨L, N⟩ := Hf
  refine ⟨L, fun x' M => N x' ?_⟩
  unfold map_map at M
  intro h
  rw [h] at M
  exact M rfl

end MapOps

/-! ## Finite maps -/

/-- Finite maps from `A` to `B`: Mathlib's `Finmap` with a constant value type. -/
abbrev fmap (A B : Type) : Type := Finmap (fun _ : A => B)

section FmapDefs
variable {A B : Type} [DecidableEq A]

/-- The partial function of a finite map (Rocq's coercion `fmap_data`). -/
def fmap_data (h : fmap A B) : map A B := fun x => h.lookup x

/-- Every finite map has a finite domain (Rocq's field `fmap_finite`). -/
theorem fmap_finite (h : fmap A B) : map_finite (fmap_data h) :=
  ⟨h.keys.toList, fun x hx => by
    rw [Finset.mem_toList, Finmap.mem_keys, ← Finmap.lookup_isSome]
    exact Option.isSome_iff_ne_none.2 hx⟩

/-- The entries `(x, y)` with `f x = some y`, for `x` in `L`. -/
def make_entries (f : map A B) (L : List A) : List (Σ _ : A, B) :=
  L.filterMap fun x => (f x).map fun y => ⟨x, y⟩

theorem dlookup_make_entries (f : map A B) (x : A) :
    ∀ L : List A, (make_entries f L).dlookup x = if x ∈ L then f x else none
  | [] => by simp [make_entries]
  | a :: L => by
    have ih := dlookup_make_entries f x L
    unfold make_entries at ih ⊢
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none =>
      simp only [Option.map_none, ih, List.mem_cons]
      by_cases hx : x = a
      · subst hx; simp [hfa]
      · simp [hx]
    | some y =>
      simp only [Option.map_some]
      by_cases hx : x = a
      · subst hx; simp [hfa, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ (by intro e; apply hx; simp_all), ih]; simp [hx]

/-- Build a finite map from a partial function with a finite domain. -/
noncomputable def make (f : map A B) (F : map_finite f) : fmap A B :=
  (make_entries f (Classical.choose F)).toFinmap

theorem fmap_data_make (f : map A B) (F : map_finite f) (x : A) :
    fmap_data (make f F) x = f x := by
  unfold fmap_data make
  rw [Finmap.dlookup_list_toFinmap, dlookup_make_entries]
  split_ifs with hx
  · rfl
  · by_contra N
    exact hx (Classical.choose_spec F x (Ne.symm N))

/-- Domain of a finite map, as a predicate. -/
abbrev indom (h : fmap A B) (x : A) : Prop := x ∈ h

/-- The empty finite map. -/
abbrev empty : fmap A B := ∅

/-- The finite map binding only `x`, to `v`. -/
abbrev single (x : A) (v : B) : fmap A B := Finmap.singleton x v

/-- Union of finite maps; the first argument is read first. -/
abbrev union (h1 h2 : fmap A B) : fmap A B := h1 ∪ h2

/-- Update of a finite map. -/
abbrev update (h : fmap A B) (x : A) (v : B) : fmap A B := h.insert x v

/-- Read in a finite map; `default` outside the domain (Rocq: `arbitrary`). -/
def read [Inhabited B] (h : fmap A B) (x : A) : B :=
  match fmap_data h x with
  | some y => y
  | none => default

/-- Removal from a finite map. -/
abbrev remove (h : fmap A B) (x : A) : fmap A B := h.erase x

/-- Keep the bindings of `h` that satisfy `F`. -/
noncomputable def filter (F : A → B → Prop) (h : fmap A B) : fmap A B :=
  make (map_filter F (fmap_data h)) (map_filter_finite F _ (fmap_finite h))

/-- Apply `F` to the values of `h`. -/
noncomputable def map_ {B1 B2 : Type} (F : A → B1 → B2) (h : fmap A B1) : fmap A B2 :=
  make (map_map F (fmap_data h)) (map_map_finite F _ (fmap_finite h))

/-! ## Predicates on finite maps -/

/-- Two finite maps agree on the intersection of their domains. -/
def agree (h1 h2 : fmap A B) : Prop := map_agree (fmap_data h1) (fmap_data h2)

/-- Disjoint finite maps. -/
abbrev disjoint (h1 h2 : fmap A B) : Prop := Finmap.Disjoint h1 h2

/-- Three pairwise disjoint finite maps. -/
def disjoint_3 (h1 h2 h3 : fmap A B) : Prop :=
  disjoint h1 h2 ∧ disjoint h2 h3 ∧ disjoint h1 h3

end FmapDefs

/-! ## The operations compute the Rocq partial functions -/

section FmapData
variable {A B : Type} [DecidableEq A]

theorem indom_eq_map_indom (h : fmap A B) (x : A) : indom h x = map_indom (fmap_data h) x := by
  apply propext
  simp only [indom, map_indom, fmap_data, ne_eq, ← Option.isSome_iff_ne_none,
    Finmap.lookup_isSome]

theorem fmap_data_empty (x : A) : fmap_data (empty : fmap A B) x = none :=
  Finmap.lookup_empty x

theorem fmap_data_single (x : A) (v : B) (y : A) :
    fmap_data (single x v) y = if x = y then some v else none := by
  unfold fmap_data
  split_ifs with h
  · subst h; exact Finmap.lookup_singleton_eq
  · exact Finmap.lookup_eq_none.2 fun m => h ((Finmap.mem_singleton _ _ _).1 m).symm

theorem fmap_data_union (h1 h2 : fmap A B) (x : A) :
    fmap_data (union h1 h2) x = map_union (fmap_data h1) (fmap_data h2) x := by
  unfold fmap_data map_union
  dsimp only
  by_cases hx : x ∈ h1
  · obtain ⟨y, hy⟩ := Finmap.mem_iff.1 hx
    rw [Finmap.lookup_union_left hx, hy]
  · rw [Finmap.lookup_union_right hx, Finmap.lookup_eq_none.2 hx]

theorem fmap_data_remove (h : fmap A B) (x : A) (y : A) :
    fmap_data (remove h x) y = map_remove (fmap_data h) x y := by
  unfold fmap_data map_remove
  split_ifs with hy
  · subst hy; exact Finmap.lookup_erase _ _
  · exact Finmap.lookup_erase_ne hy

theorem fmap_data_update (h : fmap A B) (x : A) (v : B) (y : A) :
    fmap_data (update h x v) y = if x = y then some v else fmap_data h y := by
  unfold fmap_data
  split_ifs with hy
  · subst hy; exact Finmap.lookup_insert _
  · exact Finmap.lookup_insert_of_ne _ (Ne.symm hy)

theorem disjoint_eq_map_disjoint (h1 h2 : fmap A B) :
    disjoint h1 h2 = map_disjoint (fmap_data h1) (fmap_data h2) := by
  apply propext
  rw [map_disjoint_eq]
  simp only [← indom_eq_map_indom]
  exact ⟨fun D x m1 m2 => D x m1 m2, fun D x m1 m2 => D x m1 m2⟩

end FmapData

/-! ## Properties of operations on finite maps -/

section FmapProp
variable {A B : Type} [DecidableEq A]

/-! ### Equality -/

theorem make_eq (f1 f2 : map A B) (F1 : map_finite f1) (F2 : map_finite f2)
    (H : ∀ x, f1 x = f2 x) : make f1 F1 = make f2 F2 := by
  have : f1 = f2 := funext H
  subst this
  rfl

theorem eq_inv_fmap_data_eq {h1 h2 : fmap A B} (E : h1 = h2) (x : A) :
    fmap_data h1 x = fmap_data h2 x := by
  rw [E]

theorem fmap_extens {h1 h2 : fmap A B} (M : ∀ x, fmap_data h1 x = fmap_data h2 x) :
    h1 = h2 :=
  Finmap.ext_lookup M

/-! ### Domain -/

omit [DecidableEq A] in
theorem indom_empty_eq (x : A) : indom (empty : fmap A B) x = False :=
  propext ⟨fun h => Finmap.notMem_empty h, False.elim⟩

omit [DecidableEq A] in
theorem indom_single_eq (x y : A) (v : B) : indom (single x v) y = (x = y) :=
  propext ((Finmap.mem_singleton _ _ _).trans eq_comm)

omit [DecidableEq A] in
theorem indom_single (x : A) (v : B) : indom (single x v) x := by
  rw [indom_single_eq]

theorem indom_union_eq (h1 h2 : fmap A B) (x : A) :
    indom (union h1 h2) x = (indom h1 x ∨ indom h2 x) :=
  propext Finmap.mem_union

theorem indom_union_l {h1 : fmap A B} (h2 : fmap A B) {x : A} (M : indom h1 x) :
    indom (union h1 h2) x := by
  rw [indom_union_eq]; exact Or.inl M

theorem indom_union_r (h1 : fmap A B) {h2 : fmap A B} {x : A} (M : indom h2 x) :
    indom (union h1 h2) x := by
  rw [indom_union_eq]; exact Or.inr M

theorem indom_update_eq (h : fmap A B) (x : A) (v : B) (y : A) :
    indom (update h x v) y = (x = y ∨ indom h y) := by
  apply propext
  rw [indom, Finmap.mem_insert, eq_comm]

theorem indom_remove_eq (h : fmap A B) (x y : A) :
    indom (remove h x) y = (x ≠ y ∧ indom h y) := by
  apply propext
  rw [indom, Finmap.mem_erase, ne_comm]

/-! ### Disjointness and domain -/

omit [DecidableEq A] in
theorem disjoint_eq (h1 h2 : fmap A B) :
    disjoint h1 h2 = (∀ x, indom h1 x → indom h2 x → False) :=
  rfl

theorem disjoint_eq' (h1 h2 : fmap A B) :
    disjoint h1 h2 = (∀ x, indom h1 x → indom h2 x → False) := by
  rw [disjoint_eq_map_disjoint, map_disjoint_eq]
  simp only [indom_eq_map_indom]

omit [DecidableEq A] in
theorem disjoint_of_not_indom_both {h1 h2 : fmap A B}
    (M : ∀ x, indom h1 x → indom h2 x → False) : disjoint h1 h2 := by
  rw [disjoint_eq]; exact M

omit [DecidableEq A] in
theorem disjoint_inv_not_indom_both {h1 h2 : fmap A B} {x : A} (D : disjoint h1 h2)
    (M1 : indom h1 x) (M2 : indom h2 x) : False := by
  rw [disjoint_eq] at D; exact D x M1 M2

omit [DecidableEq A] in
theorem disjoint_single_of_not_indom {h : fmap A B} {x : A} (v : B) (N : ¬ indom h x) :
    disjoint (single x v) h := by
  intro y hy
  rw [Finmap.mem_singleton] at hy
  subst hy
  exact N

/-! ### Disjointness -/

omit [DecidableEq A] in
theorem disjoint_sym {h1 h2 : fmap A B} (D : disjoint h1 h2) : disjoint h2 h1 :=
  Finmap.Disjoint.symm _ _ D

omit [DecidableEq A] in
theorem disjoint_comm (h1 h2 : fmap A B) : disjoint h1 h2 = disjoint h2 h1 :=
  propext ⟨disjoint_sym, disjoint_sym⟩

omit [DecidableEq A] in
theorem disjoint_empty_l (h : fmap A B) : disjoint empty h :=
  Finmap.disjoint_empty h

omit [DecidableEq A] in
theorem disjoint_empty_r (h : fmap A B) : disjoint h empty :=
  disjoint_sym (disjoint_empty_l h)

theorem disjoint_union_eq_r (h1 h2 h3 : fmap A B) :
    disjoint h1 (union h2 h3) = (disjoint h1 h2 ∧ disjoint h1 h3) :=
  propext (Finmap.disjoint_union_right h1 h2 h3)

theorem disjoint_union_eq_l (h1 h2 h3 : fmap A B) :
    disjoint (union h2 h3) h1 = (disjoint h1 h2 ∧ disjoint h1 h3) := by
  rw [disjoint_comm]
  exact disjoint_union_eq_r h1 h2 h3

omit [DecidableEq A] in
theorem disjoint_single_single {x1 x2 : A} (v1 v2 : B) (N : x1 ≠ x2) :
    disjoint (single x1 v1) (single x2 v2) := by
  intro x m1 m2
  rw [Finmap.mem_singleton] at m1 m2
  exact N (m1.symm.trans m2)

omit [DecidableEq A] in
theorem disjoint_single_single_same_inv (x : A) (v1 v2 : B)
    (D : disjoint (single x v1) (single x v2)) : False :=
  D x (indom_single x v1) (indom_single x v2)

omit [DecidableEq A] in
theorem disjoint_3_unfold (h1 h2 h3 : fmap A B) :
    disjoint_3 h1 h2 h3 = (disjoint h1 h2 ∧ disjoint h2 h3 ∧ disjoint h1 h3) :=
  rfl

omit [DecidableEq A] in
theorem disjoint_single_set {h : fmap A B} {l : A} {v1 : B} (v2 : B)
    (M : disjoint (single l v1) h) : disjoint (single l v2) h := by
  intro x hx
  rw [Finmap.mem_singleton] at hx
  subst hx
  exact M x (indom_single x v1)

theorem disjoint_update_l {h1 h2 : fmap A B} {x : A} (v : B) (HD : disjoint h1 h2)
    (Hx : indom h1 x) : disjoint (update h1 x v) h2 := by
  rw [disjoint_eq] at *
  intro y Hy1 Hy2
  rw [indom_update_eq] at Hy1
  rcases Hy1 with rfl | Hy1
  · exact HD _ Hx Hy2
  · exact HD y Hy1 Hy2

theorem disjoint_update_not_r {h1 h2 : fmap A B} {x : A} (v : B) (HD : disjoint h1 h2)
    (Hx : ¬ indom h2 x) : disjoint (update h1 x v) h2 := by
  rw [disjoint_eq] at *
  intro y Hy1 Hy2
  rw [indom_update_eq] at Hy1
  rcases Hy1 with rfl | Hy1
  · exact Hx Hy2
  · exact HD y Hy1 Hy2

theorem disjoint_remove_l {h1 h2 : fmap A B} (x : A) (M : disjoint h1 h2) :
    disjoint (remove h1 x) h2 := by
  rw [disjoint_eq] at *
  intro y Hy1 Hy2
  rw [indom_remove_eq] at Hy1
  exact M y Hy1.2 Hy2

/-! ### Union -/

theorem union_self (h : fmap A B) : union h h = h := by
  apply fmap_extens; intro x
  rw [fmap_data_union]; unfold map_union
  cases fmap_data h x <;> rfl

theorem union_empty_l (h : fmap A B) : union empty h = h :=
  Finmap.empty_union

theorem union_empty_r (h : fmap A B) : union h empty = h :=
  Finmap.union_empty

theorem union_eq_empty_inv_l {h1 h2 : fmap A B} (M : union h1 h2 = empty) : h1 = empty := by
  apply fmap_extens; intro l
  have := eq_inv_fmap_data_eq M l
  rw [fmap_data_union, fmap_data_empty] at this
  rw [fmap_data_empty]
  unfold map_union at this
  cases h : fmap_data h1 l <;> simp_all

theorem union_eq_empty_inv_r {h1 h2 : fmap A B} (M : union h1 h2 = empty) : h2 = empty := by
  apply fmap_extens; intro l
  have := eq_inv_fmap_data_eq M l
  rw [fmap_data_union, fmap_data_empty] at this
  rw [fmap_data_empty]
  unfold map_union at this
  cases h : fmap_data h1 l <;> simp_all

theorem union_comm_of_disjoint (h1 h2 : fmap A B) (H : disjoint h1 h2) :
    union h1 h2 = union h2 h1 :=
  Finmap.union_comm_of_disjoint H

theorem union_comm_of_agree (h1 h2 : fmap A B) (H : agree h1 h2) :
    union h1 h2 = union h2 h1 := by
  apply fmap_extens; intro l
  rw [fmap_data_union, fmap_data_union]; unfold map_union
  cases e1 : fmap_data h1 l <;> cases e2 : fmap_data h2 l <;> simp
  exact H l _ _ e1 e2

theorem union_assoc (h1 h2 h3 : fmap A B) :
    union (union h1 h2) h3 = union h1 (union h2 h3) :=
  Finmap.union_assoc

theorem union_eq_inv_of_disjoint {h2 h1 h1' : fmap A B} (D : disjoint h1 h2)
    (D' : disjoint h1' h2) (E : union h1 h2 = union h1' h2) : h1 = h1' := by
  apply fmap_extens; intro x
  have E' := eq_inv_fmap_data_eq E x
  rw [fmap_data_union, fmap_data_union] at E'
  rw [disjoint_eq_map_disjoint] at D D'
  unfold map_union at E'
  rcases D x with d | d <;> rcases D' x with d' | d' <;>
    cases e1 : fmap_data h1 x <;> cases e1' : fmap_data h1' x <;> simp_all

/-! ### Compatibility -/

theorem agree_refl (h : fmap A B) : agree h h := by
  intro x v1 v2 M1 M2
  rw [M1] at M2
  exact Option.some.inj M2

theorem agree_sym {f1 f2 : fmap A B} (M : agree f1 f2) : agree f2 f1 :=
  fun l _ _ E1 E2 => (M l _ _ E2 E1).symm

theorem agree_of_disjoint {h1 h2 : fmap A B} (HD : disjoint h1 h2) : agree h1 h2 := by
  rw [disjoint_eq_map_disjoint] at HD
  intro l v1 v2 M1 M2
  rcases HD l with h | h <;> simp_all

theorem agree_empty_l (h : fmap A B) : agree empty h := by
  intro l v1 v2 E1 _
  rw [fmap_data_empty] at E1
  cases E1

theorem agree_empty_r (h : fmap A B) : agree h empty :=
  agree_sym (agree_empty_l h)

theorem agree_union_l {f1 f2 f3 : fmap A B} (M1 : agree f1 f3) (M2 : agree f2 f3) :
    agree (union f1 f2) f3 := by
  intro l v1 v2 E1 E2
  rw [fmap_data_union] at E1
  unfold map_union at E1
  cases e : fmap_data f1 l with
  | some y => rw [e] at E1; cases E1; exact M1 l _ _ e E2
  | none => rw [e] at E1; exact M2 l _ _ E1 E2

theorem agree_union_r {f1 f2 f3 : fmap A B} (M1 : agree f1 f2) (M2 : agree f1 f3) :
    agree f1 (union f2 f3) :=
  agree_sym (agree_union_l (agree_sym M1) (agree_sym M2))

theorem agree_union_lr {f1 g1 f2 g2 : fmap A B} (M1 : agree g1 g2)
    (M2 : disjoint_3 f1 f2 (union g1 g2)) : agree (union f1 g1) (union f2 g2) := by
  obtain ⟨M2a, M2b, M2c⟩ := M2
  rw [disjoint_union_eq_r] at M2b M2c
  refine agree_union_l (agree_union_r (agree_of_disjoint M2a) (agree_of_disjoint M2c.2))
    (agree_union_r (agree_of_disjoint (disjoint_sym M2b.1)) M1)

theorem agree_union_ll_inv {f1 f2 f3 : fmap A B} (M : agree (union f1 f2) f3) :
    agree f1 f3 := by
  intro l v1 v2 E1 E2
  apply M l _ _ _ E2
  rw [fmap_data_union]; unfold map_union; rw [E1]

theorem agree_union_rl_inv {f1 f2 f3 : fmap A B} (M : agree f1 (union f2 f3)) :
    agree f1 f2 :=
  agree_sym (agree_union_ll_inv (agree_sym M))

theorem agree_union_lr_inv_agree_agree {f1 f2 f3 : fmap A B} (M : agree (union f1 f2) f3)
    (D : agree f1 f2) : agree f2 f3 := by
  rw [union_comm_of_agree f1 f2 D] at M
  exact agree_union_ll_inv M

theorem agree_union_rr_inv_agree {f1 f2 f3 : fmap A B} (M : agree f1 (union f2 f3))
    (D : agree f2 f3) : agree f1 f3 :=
  agree_sym (agree_union_lr_inv_agree_agree (agree_sym M) D)

theorem agree_union_l_inv {f1 f2 f3 : fmap A B} (M1 : agree (union f1 f2) f3)
    (M2 : agree f1 f2) : agree f1 f3 ∧ agree f2 f3 :=
  ⟨agree_union_ll_inv M1, agree_union_lr_inv_agree_agree M1 M2⟩

theorem agree_union_r_inv {f1 f2 f3 : fmap A B} (M1 : agree f1 (union f2 f3))
    (M2 : agree f2 f3) : agree f1 f2 ∧ agree f1 f3 := by
  obtain ⟨N1, N2⟩ := agree_union_l_inv (agree_sym M1) M2
  exact ⟨agree_sym N1, agree_sym N2⟩

/-! ### Read -/

theorem read_single [Inhabited B] (x : A) (v : B) : read (single x v) x = v := by
  unfold read; rw [fmap_data_single, ite_eq_left_iff.2 (fun h => absurd rfl h)]

theorem read_union_l [Inhabited B] {h1 : fmap A B} (h2 : fmap A B) {x : A}
    (M : indom h1 x) : read (union h1 h2) x = read h1 x := by
  unfold read
  rw [fmap_data_union]; unfold map_union
  rw [indom_eq_map_indom] at M
  cases e : fmap_data h1 x with
  | some y => rfl
  | none => exact absurd e M

theorem read_union_r [Inhabited B] (h1 : fmap A B) {h2 : fmap A B} {x : A}
    (M : ¬ indom h1 x) : read (union h1 h2) x = read h2 x := by
  unfold read
  rw [fmap_data_union]; unfold map_union
  rw [indom_eq_map_indom, map_indom, not_not] at M
  rw [M]

/-! ### Update -/

theorem update_eq_union_single (h : fmap A B) (x : A) (v : B) :
    update h x v = union (single x v) h := by
  apply fmap_extens; intro y
  rw [fmap_data_update, fmap_data_union]; unfold map_union
  rw [fmap_data_single]
  split_ifs <;> rfl

theorem update_empty (x : A) (v : B) : update empty x v = single x v := by
  rw [update_eq_union_single, union_empty_r]

theorem update_single (x : A) (v w : B) : update (single x v) x w = single x w :=
  Finmap.insert_singleton_eq

theorem update_union_l {h1 : fmap A B} (h2 : fmap A B) {x : A} (v : B) (_M : indom h1 x) :
    update (union h1 h2) x v = union (update h1 x v) h2 :=
  Finmap.insert_union

theorem update_union_r (h1 : fmap A B) {h2 : fmap A B} {x : A} (v : B) (M : ¬ indom h1 x) :
    update (union h1 h2) x v = union h1 (update h2 x v) := by
  apply fmap_extens; intro y
  rw [fmap_data_update, fmap_data_union, fmap_data_union]; unfold map_union
  rw [fmap_data_update]
  rw [indom_eq_map_indom, map_indom, not_not] at M
  split_ifs with hy
  · subst hy; rw [M]
  · rfl

theorem update_union_not_r (h1 : fmap A B) {h2 : fmap A B} {x : A} (v : B)
    (_M : ¬ indom h2 x) : update (union h1 h2) x v = union (update h1 x v) h2 :=
  Finmap.insert_union

theorem update_union_not_l (h1 : fmap A B) {h2 : fmap A B} {x : A} (v : B)
    (M : ¬ indom h1 x) : update (union h1 h2) x v = union h1 (update h2 x v) :=
  update_union_r h1 v M

/-! ### Removal -/

theorem remove_single (x : A) (v : B) : remove (single x v) x = empty := by
  apply fmap_extens; intro y
  rw [fmap_data_remove, fmap_data_empty]; unfold map_remove
  rw [fmap_data_single]
  split_ifs <;> simp_all

theorem remove_disjoint_union_l {h1 h2 : fmap A B} {x : A} (M : indom h1 x)
    (D : disjoint h1 h2) : remove (union h1 h2) x = union (remove h1 x) h2 := by
  apply fmap_extens; intro y
  have D' : ¬ indom h2 x := D x M
  rw [indom_eq_map_indom, map_indom, not_not] at D'
  rw [fmap_data_remove, fmap_data_union]
  unfold map_remove map_union
  rw [fmap_data_union, fmap_data_remove]
  unfold map_remove map_union
  split_ifs with hy
  · subst hy; rw [D']
  · rfl

theorem remove_union_single_l {h : fmap A B} {x : A} (v : B) (M : ¬ indom h x) :
    remove (union (single x v) h) x = h := by
  apply fmap_extens; intro y
  rw [indom_eq_map_indom, map_indom, not_not] at M
  rw [fmap_data_remove]
  unfold map_remove
  rw [fmap_data_union]
  unfold map_union
  rw [fmap_data_single]
  split_ifs with h1 h2 <;> simp_all

end FmapProp

/-! ## Tactics for finite maps -/

/-- `rew_disjoint` expands disjointness of unions and of three maps into binary
disjointness, in the goal and the hypotheses. -/
macro "rew_disjoint" : tactic =>
  `(tactic| simp only [disjoint_union_eq_l, disjoint_union_eq_r, disjoint_3_unfold] at *)

/-- `fmap_disjoint` proves goals `disjoint h1 h2` and `disjoint_3 h1 h2 h3` from the
hypotheses, by symmetry and disjointness from `empty`. -/
macro "fmap_disjoint" : tactic =>
  `(tactic| (subst_vars
             simp only [disjoint_union_eq_l, disjoint_union_eq_r, disjoint_3_unfold] at *
             casesm* _ ∧ _
             repeat' constructor
             all_goals first
               | assumption
               | exact disjoint_sym ‹_›
               | exact disjoint_empty_l _
               | exact disjoint_empty_r _))

theorem disjoint_demo {A B : Type} [DecidableEq A] (h1 h2 h3 h4 h5 : fmap A B)
    (_ : h1 = union h2 h3) (_ : disjoint h2 h3) (_ : disjoint_3 h1 h4 h5) :
    disjoint_3 h3 h2 h5 ∧ disjoint h4 h5 := by
  fmap_disjoint

/-- `rew_fmap` normalizes unions: reassociates to the right and removes `empty`. -/
macro "rew_fmap" : tactic =>
  `(tactic| simp only [union_assoc, union_empty_l, union_empty_r] at *)

section StateEq
variable {A B : Type} [DecidableEq A]

theorem union_eq_cancel_1 (h1 : fmap A B) {h2 h2' : fmap A B} (E : h2 = h2') :
    union h1 h2 = union h1 h2' := by
  rw [E]

omit [DecidableEq A] in
theorem union_eq_cancel_1' (h1 : fmap A B) : h1 = h1 := rfl

theorem union_eq_cancel_2 {h1 h1' h2 h2' : fmap A B} (D : disjoint h1 h1')
    (E : h2 = union h1' h2') : union h1 h2 = union h1' (union h1 h2') := by
  subst E
  rw [← union_assoc, union_comm_of_disjoint h1 h1' D, union_assoc]

theorem union_eq_cancel_2' {h1 h1' h2 : fmap A B} (D : disjoint h1 h1') (E : h2 = h1') :
    union h1 h2 = union h1' h1 := by
  subst E
  exact union_comm_of_disjoint _ _ D

theorem union_eq_cancel_3 {h1 h1' h2 h2' h3' : fmap A B} (D : disjoint h1 (union h1' h2'))
    (E : h2 = union h1' (union h2' h3')) :
    union h1 h2 = union h1' (union h2' (union h1 h3')) := by
  subst E
  rw [← union_assoc h1' h2' h3', ← union_assoc h1' h2' (union h1 h3')]
  exact union_eq_cancel_2 D rfl

theorem union_eq_cancel_3' {h1 h1' h2 h2' : fmap A B} (D : disjoint h1 (union h1' h2'))
    (E : h2 = union h1' h2') : union h1 h2 = union h1' (union h2' h1) := by
  subst E
  rw [← union_assoc h1' h2' h1]
  exact union_eq_cancel_2' D rfl

theorem union_eq_cancel_4 {h1 h1' h2 h2' h3' h4' : fmap A B}
    (D : disjoint h1 (union (union h1' h2') h3'))
    (E : h2 = union h1' (union h2' (union h3' h4'))) :
    union h1 h2 = union h1' (union h2' (union h3' (union h1 h4'))) := by
  subst E
  rw [← union_assoc h1' h2' (union h3' h4'), ← union_assoc h1' h2' (union h3' (union h1 h4'))]
  exact union_eq_cancel_3 D rfl

theorem union_eq_cancel_4' {h1 h1' h2 h2' h3' : fmap A B}
    (D : disjoint h1 (union h1' (union h2' h3'))) (E : h2 = union h1' (union h2' h3')) :
    union h1 h2 = union h1' (union h2' (union h3' h1)) := by
  subst E
  rw [← union_assoc h2' h3' h1]
  exact union_eq_cancel_3' D rfl

end StateEq

/-- One step of `fmap_eq`: cancel the head of the left-hand union against a component of the
right-hand union, at depth up to 4. -/
macro "fmap_eq_step" : tactic =>
  `(tactic| first
     | exact union_eq_cancel_1' _
     | apply union_eq_cancel_1
     | apply union_eq_cancel_2'
     | apply union_eq_cancel_2
     | apply union_eq_cancel_3'
     | apply union_eq_cancel_3
     | apply union_eq_cancel_4'
     | apply union_eq_cancel_4)

/-- `fmap_eq` proves equalities between unions of finite maps, of the form
`h1 ∪ h2 ∪ h3 ∪ h4 = h1' ∪ h2' ∪ h3' ∪ h4'`, and tries to discharge the disjointness side
conditions. It cancels at depth up to 4. -/
macro "fmap_eq" : tactic =>
  `(tactic| (subst_vars
             simp only [union_assoc, union_empty_l, union_empty_r]
             repeat (any_goals fmap_eq_step)
             all_goals try fmap_disjoint))

theorem fmap_eq_demo {A B : Type} [DecidableEq A] (h1 h2 h3 h4 h5 : fmap A B)
    (_ : disjoint_3 h1 h2 h3) (_ : disjoint_3 (union h1 (union h2 h3)) h4 h5)
    (_ : h1 = union h2 h3) :
    union h4 (union h1 h5) = union h2 (union h5 (union h4 h3)) := by
  fmap_eq

/-! ## Existence of fresh locations -/

/-! ### Consecutive locations -/

/-- `conseq vs l` binds the locations `l, l+1, …` to the values `vs`. -/
def conseq {B : Type} : List B → ℕ → fmap ℕ B
  | [], _ => empty
  | v :: vs', l => union (single l v) (conseq vs' (l + 1))

theorem conseq_nil {B : Type} (l : ℕ) : conseq ([] : List B) l = empty := rfl

theorem conseq_cons {B : Type} (l : ℕ) (v : B) (vs : List B) :
    conseq (v :: vs) l = union (single l v) (conseq vs (l + 1)) := rfl

theorem conseq_cons' {B : Type} (l : ℕ) (v : B) (vs : List B) :
    conseq (v :: vs) l = union (single l v) (conseq vs (l + 1)) := rfl

/-! ### Existence of fresh locations -/

/-- A location larger than every location of `L`. -/
def loc_fresh_gen (L : List ℕ) : ℕ := 1 + L.foldr (· + ·) 0

theorem loc_fresh_ind {l : ℕ} {L : List ℕ} (M : l ∈ L) : l < loc_fresh_gen L := by
  unfold loc_fresh_gen
  induction L with
  | nil => cases M
  | cons a L ih =>
    rcases List.mem_cons.1 M with rfl | M
    · simp only [List.foldr_cons]; omega
    · have := ih M; simp only [List.foldr_cons]; omega

theorem loc_fresh_nat_ge (L : List ℕ) : ∃ l : ℕ, ∀ i : ℕ, l + i ∉ L :=
  ⟨loc_fresh_gen L, fun i M => by have := loc_fresh_ind M; omega⟩

/-- For any finite list of locations there is a location not in it. -/
theorem loc_fresh_nat (L : List ℕ) : ∃ l : ℕ, l ∉ L := by
  obtain ⟨l, P⟩ := loc_fresh_nat_ge L
  exact ⟨l, by simpa using P 0⟩

section FmapFresh
variable {B : Type}

theorem not_indom_of_not_mem_keys {h : fmap ℕ B} {l : ℕ} (F : l ∉ h.keys.toList) :
    ¬ indom h l := by
  rwa [Finset.mem_toList, Finmap.mem_keys] at F

/-- For any heap there is a non-null location outside its domain. -/
theorem exists_fresh (null : ℕ) (h : fmap ℕ B) : ∃ l, ¬ indom h l ∧ l ≠ null := by
  obtain ⟨l, F⟩ := loc_fresh_nat (null :: h.keys.toList)
  rw [List.mem_cons, not_or] at F
  exact ⟨l, not_indom_of_not_mem_keys F.2, F.1⟩

/-- For any heap `h` there is a non-null location `l` with `single l v` disjoint from `h`. -/
theorem single_fresh (null : ℕ) (h : fmap ℕ B) (v : B) :
    ∃ l, disjoint (single l v) h ∧ l ≠ null := by
  obtain ⟨l, F, N⟩ := exists_fresh null h
  exact ⟨l, disjoint_single_of_not_indom v F, N⟩

theorem indom_conseq {vs : List B} {l l' : ℕ} (M : indom (conseq vs l) l') :
    l ≤ l' ∧ l' < l + vs.length := by
  induction vs generalizing l with
  | nil => exact absurd M (Finmap.notMem_empty)
  | cons v vs ih =>
    rw [conseq_cons, indom_union_eq, indom_single_eq] at M
    rcases M with rfl | M
    · simp
    · have := ih M; simp only [List.length_cons]; omega

theorem conseq_fresh (null : ℕ) (h : fmap ℕ B) (vs : List B) :
    ∃ l, disjoint (conseq vs l) h ∧ l ≠ null := by
  obtain ⟨l, F⟩ := loc_fresh_nat_ge (null :: h.keys.toList)
  refine ⟨l, fun l' M1 M2 => ?_, fun E => F 0 (by simp [E])⟩
  obtain ⟨i, rfl⟩ : ∃ i, l' = l + i := ⟨l' - l, by have := (indom_conseq M1).1; omega⟩
  exact F i (List.mem_cons_of_mem _ (by rwa [Finset.mem_toList, Finmap.mem_keys]))

theorem disjoint_single_conseq {l l' : ℕ} {L : List B} (v : B)
    (N : l < l' ∨ l ≥ l' + L.length) : disjoint (single l v) (conseq L l') := by
  intro x m1 m2
  rw [Finmap.mem_singleton] at m1
  subst m1
  have := indom_conseq m2
  omega

/-! ### Existence of a smallest fresh location -/

/-- `l` is fresh for `h` and non-null. -/
def fresh (null : ℕ) (h : fmap ℕ B) (l : ℕ) : Prop := ¬ indom h l ∧ l ≠ null

/-- `l` is the smallest fresh location for `h`. -/
def smallest_fresh (null : ℕ) (h : fmap ℕ B) (l : ℕ) : Prop :=
  fresh null h l ∧ ∀ l', l' < l → ¬ fresh null h l'

theorem exists_smallest_fresh (null : ℕ) (h : fmap ℕ B) : ∃ l, smallest_fresh null h l := by
  classical
  have ex : ∃ l, fresh null h l := exists_fresh null h
  exact ⟨Nat.find ex, Nat.find_spec ex, fun l' hl' => Nat.find_min ex hl'⟩

/-! ### Existence of nonempty heaps -/

theorem exists_not_empty [Inhabited B] : ∃ h : fmap ℕ B, h ≠ empty := by
  refine ⟨single 0 default, fun N => ?_⟩
  have M1 : indom (single 0 (default : B)) 0 := indom_single 0 default
  rw [N] at M1
  exact Finmap.notMem_empty M1

end FmapFresh

end Omni.Fmap
