/-
Preservation and progress for mini-ML: free variables, substitution for term and type
variables, the properties of opening and substitution, and the regularity lemmas. Arthur's
counterpart is `ln/ML_Infrastructure.v` (Charguéraud, July 2007).

Definitions:

| #  | Arthur (Rocq)                     | Lean                        |
| -- | --------------------------------- | --------------------------- |
| 1  | `typ_fv_list`                     | `typ_fv_list`               |
| 2  | `sch_fv`                          | `sch_fv`                    |
| 3  | `trm_fv`                          | `trm_fv`                    |
| 4  | `env_fv`, `phi_fv` (TLC `fv_in_values`) | `env_fv`, `phi_fv`; `fv_in_values` (HOIST: to `LibEnv`) |
| 5  | `typ_subst`, `typ_substs`         | `typ_subst`, `typ_substs`   |
| 6  | `sch_subst`, `sch_substs`         | `sch_subst`, `sch_substs`   |
| 7  | `trm_fv_list`                     | `trm_fv_list`               |
| 8  | `trm_subst`, `[z ~> u] t`         | `trm_subst z u t`           |
| 9  | `substs`                          | `substs`                    |
| 10 | `terms` (`list_for_n term`)       | `terms`                     |
| 11 | `typings`                         | `typings typ_exn`           |
| 12 | `gather_vars`, `pick_fresh`, `pick_freshes`, `apply_fresh`, `Hint`s, `split4` | not needed: Lean proofs name the cofinite set explicitly (no custom tactics, user decision) |

Lemmas (65):

| #  | Arthur (Rocq)                 | Lean                          | Note |
| -- | ----------------------------- | ----------------------------- | ---- |
| 1  | `trm_def_fresh`               | `trm_def_fresh`               | |
| 2  | `typ_def_fresh`               | `typ_def_fresh`               | |
| 3  | `typ_fv_list_nil`             | `typ_fv_list_nil`             | |
| 4  | `typ_fv_list_cons`            | `typ_fv_list_cons`            | |
| 5  | `typ_fv_list_app`             | `typ_fv_list_app`             | |
| 6  | `trm_fv_list_nil`             | `trm_fv_list_nil`             | |
| 7  | `trm_fv_list_cons`            | `trm_fv_list_cons`            | |
| 8  | `trm_fv_list_app`             | `trm_fv_list_app`             | |
| 9  | `typ_fvars_nil`               | `typ_fvars_nil`               | |
| 10 | `typ_fvars_cons`              | `typ_fvars_cons`              | |
| 11 | `trm_fvars_nil`               | `trm_fvars_nil`               | |
| 12 | `trm_fvars_cons`              | `trm_fvars_cons`              | |
| 13 | `typings_concat`              | `typings_concat`              | |
| 14 | `open_rec_term_core`          | `open_rec_term_core`          | |
| 15 | `open_rec_term`               | `open_rec_term`               | |
| 16 | `subst_fresh`                 | `subst_fresh`                 | |
| 17 | `subst_fresh_list`            | `subst_fresh_list`            | |
| 18 | `subst_fresh_trm_fvars`       | `subst_fresh_trm_fvars`       | hypothesis `fresh \{z} (length xs) xs` weakened to `z ∉ xs` |
| 19 | `substs_fresh`                | `substs_fresh`                | |
| 20 | `subst_open`                  | `subst_open`                  | via the level-`k` form `subst_opens_rec` |
| 21 | `subst_open_vars`             | `subst_open_vars`             | hypothesis `fresh \{x} (length ys) ys` weakened to `x ∉ ys` |
| 22 | `substs_intro_ind`            | `substs_intro_ind`            | hypothesis `terms (length vs) vs` dropped: not needed |
| 23 | `substs_intro`                | `substs_intro`                | |
| 24 | `subst_term`                  | `subst_term`                  | |
| 25 | `substs_terms`                | `substs_terms`                | |
| 26 | `subst_bodys`                 | `subst_bodys`                 | |
| 27 | `term_abs_to_body`            | `term_abs_to_body`            | |
| 28 | `body_to_term_abs`            | `body_to_term_abs`            | |
| 29 | `term_fix_to_body`            | `term_fix_to_body`            | |
| 30 | `body_to_term_fix`            | `body_to_term_fix`            | |
| 31 | `term_let_to_body`            | `term_let_to_body`            | |
| 32 | `body_to_term_let`            | `body_to_term_let`            | |
| 33 | `term_match_to_body`          | `term_match_to_body`          | |
| 34 | `body_to_term_match`          | `body_to_term_match`          | |
| 35 | `open_terms`                  | `open_terms`                  | |
| 36 | `pat_match_terms`             | `pat_match_terms`             | |
| 37 | `typ_open_type`               | `typ_open_type`               | |
| 38 | `typ_subst_fresh`             | `typ_subst_fresh`             | |
| 39 | `typ_subst_fresh_list`        | `typ_subst_fresh_list`        | |
| 40 | `typ_subst_fresh_trm_fvars`   | `typ_subst_fresh_trm_fvars`   | hypothesis weakened to `z ∉ xs`, as row 18 |
| 41 | `typ_substs_fresh`            | `typ_substs_fresh`            | |
| 42 | `typ_subst_open`              | `typ_subst_open`              | |
| 43 | `typ_subst_open_vars`         | `typ_subst_open_vars`         | hypothesis weakened to `X ∉ Ys`, as row 21 |
| 44 | `typ_substs_intro_ind`        | `typ_substs_intro_ind`        | hypothesis `types (length Vs) Vs` dropped, as row 22 |
| 45 | `typ_substs_intro`            | `typ_substs_intro`            | |
| 46 | `typ_subst_type`              | `typ_subst_type`              | |
| 47 | `typ_substs_types`            | `typ_substs_types`            | |
| 48 | `typ_subst_type_list`         | `typ_subst_type_list`         | |
| 49 | `typ_open_types`              | `typ_open_types`              | |
| 50 | `sch_subst_fresh`             | `sch_subst_fresh`             | |
| 51 | `sch_subst_fold`              | `sch_subst_fold`              | |
| 52 | `sch_subst_open`              | `sch_subst_open`              | |
| 53 | `sch_subst_open_vars`         | `sch_subst_open_vars`         | hypothesis weakened to `Z ∉ Xs`, as row 21 |
| 54 | `sch_subst_type`              | `sch_subst_type`              | |
| 55 | `sch_subst_arity`             | `sch_subst_arity`             | |
| 56 | `sch_open_types`              | `sch_open_types`              | |
| 57 | `factorize_map`               | `factorize_map`               | |
| 58 | `phi_ok_binds`                | `phi_ok_binds`                | |
| 59 | `sto_ok_binds`                | `sto_ok_binds`                | |
| 60 | `value_regular`               | `value_regular`               | |
| 61 | `typing_regular`              | `typing_regular`              | |
| 62 | `fails_regular`               | `fails_regular`               | |
| 63 | `red_regular`                 | `red_regular`                 | `lc t ∧ lc t' ∧ sto_ok mu ∧ sto_ok mu'` for Arthur's `(term ∧ term) ∧ (sto_ok ∧ sto_ok)` |
| 64 | `pat_typing_arity`            | `pat_typing_arity`            | |
| 65 | `pat_typing_arity_elim`       | `pat_typing_arity_elim`       | |

All 65 are proved; none is "not needed". The `HOIST` section proves the TLC `LibVar`,
`LibList`, and `LibEnv` facts Arthur's proofs use that `LibVar.lean` and `LibEnv.lean` lack,
under TLC's names where TLC has one.
-/
import LocallyNameless.Models.ML.ML_Definitions

namespace LN.ML

/-! ## HOIST: TLC library facts -/

-- HOIST: to LibVar (TLC `fresh_length`)
theorem fresh_length {L : Finset Atom} {n : ℕ} {xs : List Atom} (h : fresh_names L n xs) :
    n = xs.length :=
  h.1.symm

-- HOIST: to LibVar (TLC `fresh_union_r1`)
theorem fresh_union_r1 {L1 L2 : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names (L1 ∪ L2) n xs) : fresh_names L1 n xs :=
  ⟨h.1, h.2.1, fun x hx hL => h.2.2 x hx (Finset.mem_union_left _ hL)⟩

-- HOIST: to LibVar (TLC `fresh_union_r2`)
theorem fresh_union_r2 {L1 L2 : Finset Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names (L1 ∪ L2) n xs) : fresh_names L2 n xs :=
  ⟨h.1, h.2.1, fun x hx hL => h.2.2 x hx (Finset.mem_union_right _ hL)⟩

-- HOIST: to LibVar (TLC `fresh_single_notin`)
theorem fresh_single_notin {x : Atom} {n : ℕ} {xs : List Atom}
    (h : fresh_names {x} n xs) : x ∉ xs :=
  fun hx => h.2.2 x hx (Finset.mem_singleton_self x)

-- HOIST: to LibVar (TLC unfolds `fresh L (S n) (x::xs)` to `x \notin L /\ fresh ...`)
theorem fresh_cons_inv {L : Finset Atom} {n : ℕ} {x : Atom} {xs : List Atom}
    (h : fresh_names L n (x :: xs)) : x ∉ L ∧ x ∉ xs ∧ fresh_names L xs.length xs := by
  obtain ⟨_, hnd, hout⟩ := h
  rw [List.nodup_cons] at hnd
  exact ⟨hout x List.mem_cons_self, hnd.1, rfl, hnd.2,
    fun y hy => hout y (List.mem_cons_of_mem _ hy)⟩

-- HOIST: to LibVar (TLC `fresh L 1 (x::nil)`)
theorem fresh_one {L : Finset Atom} {x : Atom} (h : x ∉ L) : fresh_names L 1 [x] :=
  ⟨rfl, List.nodup_singleton x, by simpa using h⟩

-- HOIST: to LibVar
theorem fresh_one_inv {L : Finset Atom} {xs : List Atom} (h : fresh_names L 1 xs) :
    ∃ x, xs = [x] ∧ x ∉ L := by
  obtain ⟨hl, _, hout⟩ := h
  match xs, hl with
  | [x], _ => exact ⟨x, rfl, hout x List.mem_cons_self⟩

-- HOIST: to LibVar
theorem fresh_two_inv {L : Finset Atom} {xs : List Atom} (h : fresh_names L 2 xs) :
    ∃ x f, xs = [x, f] := by
  obtain ⟨hl, _, _⟩ := h
  match xs, hl with
  | [x, f], _ => exact ⟨x, f, rfl⟩

-- HOIST: to LibVar (TLC `pick_freshes` with `n = 2`)
theorem exists_fresh_two (L : Finset Atom) : ∃ x f, fresh_names L 2 [x, f] := by
  obtain ⟨xs, hxs⟩ := exists_fresh_names L 2
  obtain ⟨x, f, rfl⟩ := fresh_two_inv hxs
  exact ⟨x, f, hxs⟩

-- HOIST: to a LibList file (TLC `list_for_n_concat`)
theorem list_for_n_concat {A : Type} {P : A → Prop} {n1 n2 : ℕ} {L1 L2 : List A}
    (h1 : list_for_n P n1 L1) (h2 : list_for_n P n2 L2) :
    list_for_n P (n1 + n2) (L1 ++ L2) := by
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

-- HOIST: to a LibList file (TLC `list_map_nth`)
theorem list_map_nth {A : Type} (f : A → A) {d : A} (hd : f d = d) :
    ∀ (l : List A) (n : ℕ), (l.map f).getD n d = f (l.getD n d)
  | [], _ => by simp [hd]
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simpa using list_map_nth f hd l n

-- HOIST: to LibEnv (TLC `singles_nil`)
@[simp] theorem singles_nil {A : Type} (vs : List A) : singles ([] : List Atom) vs = [] := rfl

-- HOIST: to LibEnv (TLC `singles_cons`)
@[simp] theorem singles_cons {A : Type} (x : Atom) (xs : List Atom) (v : A) (vs : List A) :
    singles (x :: xs) (v :: vs) = singles xs vs & x ~ v := rfl

-- HOIST: to LibEnv
theorem mem_dom_singles {A : Type} {y : Atom} :
    ∀ {xs : List Atom} {vs : List A}, y ∈ dom (singles xs vs) → y ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => absurd h (by simp [singles])
  | x :: xs, v :: vs, h => by
    simp only [singles_cons, concat_single, dom_cons, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dom_singles h)

-- HOIST: to LibEnv (TLC `ok_singles`)
theorem ok_singles {A : Type} {E : env A} {n : ℕ} :
    ∀ {xs : List Atom} {vs : List A}, ok E → fresh_names (dom E) n xs →
      xs.length = vs.length → ok (E & singles xs vs)
  | [], _, hE, _, _ => hE
  | _ :: _, [], _, _, hl => by simp at hl
  | x :: xs, v :: vs, hE, hf, hl => by
    obtain ⟨hxE, hxs, hf'⟩ := fresh_cons_inv hf
    refine ok.cons (ok_singles hE hf' (by simpa using hl)) ?_
    show x ∉ dom (E & singles xs vs)
    simp only [dom_concat, Finset.mem_union, not_or]
    exact ⟨hxE, fun h => hxs (mem_dom_singles h)⟩

-- HOIST: to LibEnv (TLC `ok_concat_map`)
theorem ok_concat_map {A : Type} (f : A → A) {E : env A} :
    ∀ {F : env A}, ok (E & F) → ok (E & map f F)
  | [], h => h
  | (y, T) :: F, h => by
    obtain ⟨hFE, hy⟩ : ok (E & F) ∧ y ∉ dom (E & F) := ok_cons_inv h
    refine ok.cons (ok_concat_map f hFE) ?_
    show y ∉ dom (E & map f F)
    simpa only [dom_concat, dom_map] using hy

-- HOIST: to LibEnv (TLC `fv_in_values`)
/-- TLC `fv_in_values f E`: the union of `f v` over the values `v` bound in `E`. -/
def fv_in_values {A : Type} (f : A → Finset Atom) (E : env A) : Finset Atom :=
  E.foldr (fun p acc => f p.2 ∪ acc) ∅

-- HOIST: to LibEnv (TLC `fv_in_values_binds`)
theorem fv_in_values_binds {A : Type} (f : A → Finset Atom) {x y : Atom} {v : A} :
    ∀ {E : env A}, binds x v E → y ∉ fv_in_values f E → y ∉ f v
  | [], h, _ => absurd h binds_empty_inv
  | (z, w) :: E, h, hy => by
    simp only [fv_in_values, List.foldr_cons, Finset.mem_union, not_or] at hy
    rcases binds_push_inv (E := E) h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact hy.1
    · exact fv_in_values_binds f h hy.2

/-! ## Free type variables -/

/-- Free variables of a list of types. -/
def typ_fv_list (Ts : List typ) : Finset Atom := Ts.foldr (fun T acc => typ_fv T ∪ acc) ∅

/-- Free variables of a type scheme. -/
def sch_fv (M : sch) : Finset Atom := typ_fv M.type

/-! ## Free term variables -/

/-- Free variables of a term. -/
@[simp] def trm_fv : trm → Finset Atom
  | .bvar _ _ => ∅
  | .fvar x => {x}
  | .abs t1 => trm_fv t1
  | .fix t1 => trm_fv t1
  | .«let» t1 t2 => trm_fv t1 ∪ trm_fv t2
  | .«match» t1 _ b t2 => trm_fv t1 ∪ trm_fv b ∪ trm_fv t2
  | .app t1 t2 => trm_fv t1 ∪ trm_fv t2
  | .unit => ∅
  | .nat _ => ∅
  | .add => ∅
  | .pair t1 t2 => trm_fv t1 ∪ trm_fv t2
  | .inj1 t1 => trm_fv t1
  | .inj2 t1 => trm_fv t1
  | .loc _ => ∅
  | .ref t1 => trm_fv t1
  | .get t1 => trm_fv t1
  | .set t1 t2 => trm_fv t1 ∪ trm_fv t2
  | .raise t1 => trm_fv t1
  | .«catch» t1 t2 => trm_fv t1 ∪ trm_fv t2

/-! ## Free variables in environments -/

/-- Free type variables of the schemes of a typing environment. -/
def env_fv (E : env sch) : Finset Atom := fv_in_values sch_fv E

/-- Free type variables of the types of a store typing. -/
def phi_fv (P : phi) : Finset Atom := fv_in_values typ_fv P

/-! ## Type substitution for free names -/

/-- Substitution of `U` for the type variable `Z`. -/
@[simp] def typ_subst (Z : Atom) (U : typ) : typ → typ
  | .bvar i => .bvar i
  | .fvar X => if X = Z then U else .fvar X
  | .arrow T1 T2 => .arrow (typ_subst Z U T1) (typ_subst Z U T2)
  | .unit => .unit
  | .nat => .nat
  | .prod T1 T2 => .prod (typ_subst Z U T1) (typ_subst Z U T2)
  | .sum T1 T2 => .sum (typ_subst Z U T1) (typ_subst Z U T2)
  | .ref T1 => .ref (typ_subst Z U T1)

/-- Iterated type substitution, first name first; stops at the shorter list. -/
@[simp] def typ_substs : List Atom → List typ → typ → typ
  | [], _, T => T
  | _ :: _, [], T => T
  | Z :: Zs, U :: Us, T => typ_substs Zs Us (typ_subst Z U T)

/-- Substitution in a type scheme. -/
def sch_subst (Z : Atom) (U : typ) (M : sch) : sch := ⟨M.arity, typ_subst Z U M.type⟩

/-- Iterated substitution in a type scheme. -/
def sch_substs (Zs : List Atom) (Us : List typ) (M : sch) : sch :=
  ⟨M.arity, typ_substs Zs Us M.type⟩

/-! ## Term substitution for free names -/

/-- Free variables of a list of terms. -/
def trm_fv_list (ts : List trm) : Finset Atom := ts.foldr (fun t acc => trm_fv t ∪ acc) ∅

/-- `[z ~> u] t`. -/
@[simp] def trm_subst (z : Atom) (u : trm) : trm → trm
  | .bvar i j => .bvar i j
  | .fvar x => if x = z then u else .fvar x
  | .abs t1 => .abs (trm_subst z u t1)
  | .fix t1 => .fix (trm_subst z u t1)
  | .«let» t1 t2 => .«let» (trm_subst z u t1) (trm_subst z u t2)
  | .«match» t1 p1 e t2 =>
    .«match» (trm_subst z u t1) p1 (trm_subst z u e) (trm_subst z u t2)
  | .app t1 t2 => .app (trm_subst z u t1) (trm_subst z u t2)
  | .unit => .unit
  | .nat n => .nat n
  | .add => .add
  | .pair t1 t2 => .pair (trm_subst z u t1) (trm_subst z u t2)
  | .inj1 t1 => .inj1 (trm_subst z u t1)
  | .inj2 t1 => .inj2 (trm_subst z u t1)
  | .loc l => .loc l
  | .ref t1 => .ref (trm_subst z u t1)
  | .get t1 => .get (trm_subst z u t1)
  | .set t1 t2 => .set (trm_subst z u t1) (trm_subst z u t2)
  | .raise t1 => .raise (trm_subst z u t1)
  | .«catch» t1 t2 => .«catch» (trm_subst z u t1) (trm_subst z u t2)

/-- Iterated substitution, first name first; stops at the shorter list. -/
@[simp] def substs : List Atom → List trm → trm → trm
  | [], _, t => t
  | _ :: _, [], t => t
  | z :: zs, u :: us, t => substs zs us (trm_subst z u t)

/-- A list of `n` locally closed terms. -/
def terms : ℕ → List trm → Prop := list_for_n lc

/-! ## Iterated typing -/

section
variable (typ_exn : typ)

/-- `typings E P ts Us`: each term of `ts` has the type at the same position of `Us`. -/
inductive typings (E : env sch) (P : phi) : List trm → List typ → Prop
  | nil : typings E P [] []
  | cons {ts : List trm} {Us : List typ} {t : trm} {U : typ} :
      typings E P ts Us → typing typ_exn E P t U → typings E P (t :: ts) (U :: Us)

end

/-! ## Properties of the iterated operators -/

theorem trm_def_fresh : trm_fv trm_def = ∅ := rfl

theorem typ_def_fresh : typ_fv typ_def = ∅ := rfl

@[simp] theorem typ_fv_list_nil : typ_fv_list [] = ∅ := rfl

@[simp] theorem typ_fv_list_cons (t : typ) (ts : List typ) :
    typ_fv_list (t :: ts) = typ_fv t ∪ typ_fv_list ts := rfl

theorem typ_fv_list_app (ts1 ts2 : List typ) :
    typ_fv_list (ts1 ++ ts2) = typ_fv_list ts1 ∪ typ_fv_list ts2 := by
  induction ts1 with
  | nil => simp
  | cons t ts ih => simp [ih, Finset.union_assoc]

@[simp] theorem trm_fv_list_nil : trm_fv_list [] = ∅ := rfl

@[simp] theorem trm_fv_list_cons (t : trm) (ts : List trm) :
    trm_fv_list (t :: ts) = trm_fv t ∪ trm_fv_list ts := rfl

theorem trm_fv_list_app (ts1 ts2 : List trm) :
    trm_fv_list (ts1 ++ ts2) = trm_fv_list ts1 ∪ trm_fv_list ts2 := by
  induction ts1 with
  | nil => simp
  | cons t ts ih => simp [ih, Finset.union_assoc]

@[simp] theorem typ_fvars_nil : typ_fvars [] = [] := rfl

@[simp] theorem typ_fvars_cons (t : Atom) (ts : List Atom) :
    typ_fvars (t :: ts) = typ.fvar t :: typ_fvars ts := rfl

@[simp] theorem trm_fvars_nil : trm_fvars [] = [] := rfl

@[simp] theorem trm_fvars_cons (t : Atom) (ts : List Atom) :
    trm_fvars (t :: ts) = trm.fvar t :: trm_fvars ts := rfl

theorem typings_concat {typ_exn : typ} {E : env sch} {P : phi} {ts1 ts2 : List trm}
    {Us1 Us2 : List typ} (h1 : typings typ_exn E P ts1 Us1) (h2 : typings typ_exn E P ts2 Us2) :
    typings typ_exn E P (ts1 ++ ts2) (Us1 ++ Us2) := by
  induction h1 with
  | nil => exact h2
  | cons _ ht ih => exact typings.cons ih ht

/-! ## Properties of substitution -/

/-- Opening at `i` is the identity on a term that opening at `j ≠ i` made invariant. -/
theorem open_rec_term_core (t : trm) {j : ℕ} {v : List trm} {i : ℕ} {u : List trm}
    (hij : i ≠ j) (h : opens_rec j v t = opens_rec i u (opens_rec j v t)) :
    t = opens_rec i u t := by
  induction t generalizing i j with
  | bvar n m =>
    by_cases hn : j = n
    · subst hn; simp [hij]
    · simpa [hn] using h
  | fvar x => rfl
  | abs t1 ih =>
    simp only [opens_rec, trm.abs.injEq] at h ⊢
    exact ih (by omega) h
  | fix t1 ih =>
    simp only [opens_rec, trm.fix.injEq] at h ⊢
    exact ih (by omega) h
  | «let» t1 t2 ih1 ih2 =>
    simp only [opens_rec, trm.let.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 (by omega) h.2⟩
  | «match» t1 p b t2 ih1 ihb ih2 =>
    simp only [opens_rec, trm.match.injEq, true_and] at h ⊢
    exact ⟨ih1 hij h.1, ihb (by omega) h.2.1, ih2 (by omega) h.2.2⟩
  | app t1 t2 ih1 ih2 =>
    simp only [opens_rec, trm.app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | unit => rfl
  | nat n => rfl
  | add => rfl
  | pair t1 t2 ih1 ih2 =>
    simp only [opens_rec, trm.pair.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | inj1 t1 ih =>
    simp only [opens_rec, trm.inj1.injEq] at h ⊢
    exact ih hij h
  | inj2 t1 ih =>
    simp only [opens_rec, trm.inj2.injEq] at h ⊢
    exact ih hij h
  | loc l => rfl
  | ref t1 ih =>
    simp only [opens_rec, trm.ref.injEq] at h ⊢
    exact ih hij h
  | get t1 ih =>
    simp only [opens_rec, trm.get.injEq] at h ⊢
    exact ih hij h
  | set t1 t2 ih1 ih2 =>
    simp only [opens_rec, trm.set.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | raise t1 ih =>
    simp only [opens_rec, trm.raise.injEq] at h ⊢
    exact ih hij h
  | «catch» t1 t2 ih1 ih2 =>
    simp only [opens_rec, trm.catch.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩

/-- Opening is the identity on a locally closed term. -/
theorem open_rec_term {t : trm} (u : List trm) (h : lc t) : ∀ k, t = opens_rec k u t := by
  induction h with
  | var x => intro k; rfl
  | @abs t1 L _ ih =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [opens_rec, trm.abs.injEq]
    exact open_rec_term_core t1 (j := 0) (v := trm_fvars [x]) (by omega) (ih x hx (k + 1))
  | @fix t1 L _ ih =>
    intro k
    obtain ⟨x, f, hxf⟩ := exists_fresh_two L
    simp only [opens_rec, trm.fix.injEq]
    exact open_rec_term_core t1 (j := 0) (v := trm_fvars [x, f]) (by omega) (ih f x hxf (k + 1))
  | @«let» t1 t2 L _ _ ih1 ih2 =>
    intro k
    obtain ⟨x, hx⟩ := exists_fresh L
    simp only [opens_rec, trm.let.injEq]
    exact ⟨ih1 k,
      open_rec_term_core t2 (j := 0) (v := trm_fvars [x]) (by omega) (ih2 x hx (k + 1))⟩
  | @«match» t1 b t2 p L _ _ _ ih1 ihb ih2 =>
    intro k
    obtain ⟨xs, hxs⟩ := exists_fresh_names L (pat_arity p)
    simp only [opens_rec, trm.match.injEq, true_and]
    exact ⟨ih1 k,
      open_rec_term_core b (j := 0) (v := trm_fvars xs) (by omega) (ihb xs hxs (k + 1)),
      ih2 (k + 1)⟩
  | app _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]
  | unit => intro k; rfl
  | nat n => intro k; rfl
  | add => intro k; rfl
  | pair _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]
  | inj1 _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | inj2 _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | loc l => intro k; rfl
  | ref _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | get _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | set _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]
  | raise _ ih => intro k; simp only [opens_rec]; rw [← ih k]
  | «catch» _ _ ih1 ih2 => intro k; simp only [opens_rec]; rw [← ih1 k, ← ih2 k]

/-- Substitution for a fresh name is the identity. -/
theorem subst_fresh {x : Atom} {t : trm} (u : trm) (h : x ∉ trm_fv t) : trm_subst x u t = t := by
  induction t with
  | fvar y =>
    have : y ≠ x := fun e => h (by simp [e])
    simp [this]
  | _ => simp_all

theorem subst_fresh_list {z : Atom} (u : trm) :
    ∀ {ts : List trm}, z ∉ trm_fv_list ts → ts = ts.map (trm_subst z u)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [trm_fv_list_cons, Finset.mem_union, not_or] at h
    simp only [List.map_cons, subst_fresh u h.1]
    rw [← subst_fresh_list u h.2]

theorem subst_fresh_trm_fvars {z : Atom} (u : trm) {xs : List Atom} (h : z ∉ xs) :
    trm_fvars xs = (trm_fvars xs).map (trm_subst z u) := by
  apply subst_fresh_list
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [trm_fvars_cons, trm_fv_list_cons, trm_fv, Finset.mem_union, Finset.mem_singleton,
      not_or]
    exact ⟨h.1, ih h.2⟩

theorem substs_fresh : ∀ {xs : List Atom} (us : List trm) {t : trm},
    fresh_names (trm_fv t) xs.length xs → substs xs us t = t
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, u :: us, t, h => by
    obtain ⟨hx, _, h'⟩ := fresh_cons_inv h
    simp only [substs, subst_fresh u hx]
    exact substs_fresh us h'

/-- Substitution distributes over opening, at every level. -/
theorem subst_opens_rec (k : ℕ) {x : Atom} {u : trm} (hu : lc u) (vs : List trm) (t : trm) :
    trm_subst x u (opens_rec k vs t) =
      opens_rec k (vs.map (trm_subst x u)) (trm_subst x u t) := by
  induction t generalizing k with
  | bvar i j =>
    by_cases hi : k = i
    · subst hi
      simp only [opens_rec, trm_subst, ↓reduceIte, trm_nth]
      rw [list_map_nth (trm_subst x u) (d := trm_def) rfl]
    · simp [hi]
  | fvar y => by_cases hy : y = x <;> simp [hy, ← open_rec_term _ hu]
  | _ => simp_all

/-- `[x ~> u](t1 ^^ t2) = ([x ~> u] t1) ^^ (map ([x ~> u]) t2)`. -/
theorem subst_open {x : Atom} {u : trm} (hu : lc u) (t1 : trm) (t2 : List trm) :
    trm_subst x u (opens t1 t2) = opens (trm_subst x u t1) (t2.map (trm_subst x u)) :=
  subst_opens_rec 0 hu t2 t1

/-- Substitution and opening with names distinct from `x` commute. -/
theorem subst_open_vars {x : Atom} {ys : List Atom} {u : trm} (t : trm) (hx : x ∉ ys)
    (hu : lc u) : trm_subst x u t ^ ys = trm_subst x u (t ^ ys) := by
  simp only [hpow_trm_eq]
  rw [subst_open hu, ← subst_fresh_trm_fvars u hx]

/-- Opening with `vs ++ us` is opening with `vs ++ xs` followed by substituting `us` for the
fresh names `xs`. -/
theorem substs_intro_ind (t : trm) :
    ∀ (xs : List Atom) (us vs : List trm),
      fresh_names (trm_fv t ∪ trm_fv_list vs ∪ trm_fv_list us) xs.length xs →
      terms xs.length us →
      opens t (vs ++ us) = substs xs us (opens t (vs ++ trm_fvars xs))
  | [], us, vs, _, hu => by
    obtain ⟨hl, _⟩ := hu
    match us, hl with
    | [], _ => rfl
  | a :: xs, us, vs, hf, hu => by
    obtain ⟨hl, hlc⟩ := hu
    match us, hl, hlc with
    | u :: us, hl, hlc =>
      obtain ⟨ha, haxs, hf'⟩ := fresh_cons_inv hf
      simp only [Finset.mem_union, trm_fv_list_cons, not_or] at ha
      have hu : lc u := hlc u List.mem_cons_self
      have key : trm_subst a u (opens t (vs ++ trm_fvars (a :: xs))) =
          opens t ((vs ++ [u]) ++ trm_fvars xs) := by
        rw [subst_open hu, subst_fresh u ha.1.1, List.map_append, ← subst_fresh_list u ha.1.2,
          trm_fvars_cons, List.map_cons, ← subst_fresh_trm_fvars u haxs]
        simp
      simp only [substs, key]
      rw [← substs_intro_ind t xs us (vs ++ [u])]
      · simp
      · refine ⟨rfl, hf'.2.1, fun y hy => ?_⟩
        have hy' := hf'.2.2 y hy
        simp only [Finset.mem_union, trm_fv_list_cons, not_or] at hy'
        simp only [trm_fv_list_app, trm_fv_list_cons, trm_fv_list_nil, Finset.union_empty,
          Finset.mem_union, not_or]
        exact ⟨⟨hy'.1.1, hy'.1.2, hy'.2.1⟩, hy'.2.2⟩
      · exact ⟨by simpa using hl, fun t ht => hlc t (List.mem_cons_of_mem _ ht)⟩

/-- `t ^^ us = substs xs us (t ^ xs)` for fresh names `xs`. -/
theorem substs_intro {xs : List Atom} {t : trm} {us : List trm}
    (hf : fresh_names (trm_fv t ∪ trm_fv_list us) xs.length xs) (hu : terms xs.length us) :
    opens t us = substs xs us (t ^ xs) := by
  have := substs_intro_ind t xs us [] (by simpa using hf) hu
  simpa using this

/-! ## Terms are stable through substitutions -/

theorem subst_term {t : trm} {z : Atom} {u : trm} (hu : lc u) (ht : lc t) :
    lc (trm_subst z u t) := by
  induction ht with
  | var y => by_cases hy : y = z <;> simp [hy, hu, lc.var]
  | @abs t1 L _ ih =>
    refine lc.abs (L ∪ {z}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_vars t1 (by simpa [eq_comm] using hy.2) hu]
    exact ih y hy.1
  | @fix t1 L _ ih =>
    refine lc.fix (L ∪ {z}) fun f y hfy => ?_
    rw [subst_open_vars t1 (fresh_single_notin (fresh_union_r2 hfy)) hu]
    exact ih f y (fresh_union_r1 hfy)
  | @«let» t1 t2 L _ _ ih1 ih2 =>
    refine lc.let (L ∪ {z}) ih1 fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_vars t2 (by simpa [eq_comm] using hy.2) hu]
    exact ih2 y hy.1
  | @«match» t1 b t2 p L _ _ _ ih1 ihb ih2 =>
    refine lc.match (L ∪ {z}) ih1 (fun ys hys => ?_) ih2
    rw [subst_open_vars b (fresh_single_notin (fresh_union_r2 hys)) hu]
    exact ihb ys (fresh_union_r1 hys)
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | unit => exact lc.unit
  | nat n => exact lc.nat n
  | add => exact lc.add
  | pair _ _ ih1 ih2 => exact lc.pair ih1 ih2
  | inj1 _ ih => exact lc.inj1 ih
  | inj2 _ ih => exact lc.inj2 ih
  | loc l => exact lc.loc l
  | ref _ ih => exact lc.ref ih
  | get _ ih => exact lc.get ih
  | set _ _ ih1 ih2 => exact lc.set ih1 ih2
  | raise _ ih => exact lc.raise ih
  | «catch» _ _ ih1 ih2 => exact lc.catch ih1 ih2

theorem substs_terms : ∀ {xs : List Atom} {us : List trm} {t : trm},
    terms xs.length us → lc t → lc (substs xs us t)
  | [], _, _, _, ht => ht
  | _ :: _, [], _, _, ht => ht
  | _ :: _, u :: us, _, hu, ht =>
    substs_terms (us := us) ⟨by simpa using hu.1, fun v hv => hu.2 v (List.mem_cons_of_mem _ hv)⟩
      (subst_term (hu.2 u List.mem_cons_self) ht)

theorem subst_bodys {z : Atom} {u : trm} {n : ℕ} {t : trm} (hu : lc u) (ht : bodys n t) :
    bodys n (trm_subst z u t) := by
  obtain ⟨L, h⟩ := ht
  refine ⟨L ∪ {z}, fun xs hxs => ?_⟩
  rw [subst_open_vars t (fresh_single_notin (fresh_union_r2 hxs)) hu]
  exact subst_term hu (h xs (fresh_union_r1 hxs))

/-! ## Terms are stable through open -/

theorem term_abs_to_body {t1 : trm} (h : lc (.abs t1)) : bodys 1 t1 := by
  cases h with
  | abs L h =>
    refine ⟨L, fun xs hxs => ?_⟩
    obtain ⟨x, rfl, hx⟩ := fresh_one_inv hxs
    exact h x hx

theorem body_to_term_abs {t1 : trm} (h : bodys 1 t1) : lc (.abs t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.abs L fun x hx => h [x] (fresh_one hx)

theorem term_fix_to_body {t1 : trm} (h : lc (.fix t1)) : bodys 2 t1 := by
  cases h with
  | fix L h =>
    refine ⟨L, fun xs hxs => ?_⟩
    obtain ⟨x, f, rfl⟩ := fresh_two_inv hxs
    exact h f x hxs

theorem body_to_term_fix {t1 : trm} (h : bodys 2 t1) : lc (.fix t1) := by
  obtain ⟨L, h⟩ := h
  exact lc.fix L fun f x hxf => h [x, f] hxf

theorem term_let_to_body {t1 t2 : trm} (h : lc (.«let» t1 t2)) : bodys 1 t2 := by
  cases h with
  | «let» L _ h =>
    refine ⟨L, fun xs hxs => ?_⟩
    obtain ⟨x, rfl, hx⟩ := fresh_one_inv hxs
    exact h x hx

theorem body_to_term_let {t1 t2 : trm} (h1 : lc t1) (h2 : bodys 1 t2) : lc (.«let» t1 t2) := by
  obtain ⟨L, h⟩ := h2
  exact lc.let L h1 fun x hx => h [x] (fresh_one hx)

theorem term_match_to_body {t1 t2 b : trm} {p : pat} (h : lc (.«match» t1 p b t2)) :
    bodys (pat_arity p) b := by
  cases h with
  | «match» L _ h _ => exact ⟨L, h⟩

theorem body_to_term_match {t1 t2 b : trm} {p : pat} (h1 : lc t1) (h2 : lc t2)
    (hb : bodys (pat_arity p) b) : lc (.«match» t1 p b t2) := by
  obtain ⟨L, h⟩ := hb
  exact lc.match L h1 h h2

/-- Opening a body with a list of terms of the right length gives a term. -/
theorem open_terms {t : trm} {us : List trm} (ht : bodys us.length t)
    (hu : terms us.length us) : lc (opens t us) := by
  obtain ⟨L, h⟩ := ht
  obtain ⟨xs, hxs⟩ := exists_fresh_names (L ∪ (trm_fv t ∪ trm_fv_list us)) us.length
  have hlen : us.length = xs.length := fresh_length hxs
  rw [hlen] at hu
  rw [substs_intro (by rw [← hlen]; exact fresh_union_r2 hxs) hu]
  exact substs_terms hu (h xs (fresh_union_r1 hxs))

/-- Pattern matching returns a list of terms of the pattern's arity. -/
theorem pat_match_terms : ∀ {p : pat} {t : trm} {ts : List trm},
    pat_match p t = some ts → lc t → terms (pat_arity p) ts
  | .bvar, t, ts, h, ht => by
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simpa using ht⟩
  | .wild, _, ts, h, _ => by
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | .unit, t, ts, h, _ => by
    cases t <;> simp only [pat_match, Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | .pair p1 p2, t, ts, h, ht => by
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    rename_i t1 t2
    cases ht with
    | pair ht1 ht2 =>
      cases h1 : pat_match p1 t1 <;> cases h2 : pat_match p2 t2 <;>
        simp only [h1, h2, reduceCtorEq, Option.some.injEq] at h
      subst h
      exact list_for_n_concat (pat_match_terms h1 ht1) (pat_match_terms h2 ht2)
  | .inj1 p1, t, ts, h, ht => by
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj1 ht1 => exact pat_match_terms (p := p1) h ht1
  | .inj2 p1, t, ts, h, ht => by
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj2 ht1 => exact pat_match_terms (p := p1) h ht1

/-! ## Properties of types -/

/-- Opening is the identity on a locally closed type. -/
theorem typ_open_type {T : typ} (Us : List typ) (h : type T) : T = typ_open T Us := by
  induction h with
  | fvar X => rfl
  | arrow _ _ ih1 ih2 => simp only [typ_open]; rw [← ih1, ← ih2]
  | unit => rfl
  | nat => rfl
  | prod _ _ ih1 ih2 => simp only [typ_open]; rw [← ih1, ← ih2]
  | sum _ _ ih1 ih2 => simp only [typ_open]; rw [← ih1, ← ih2]
  | ref _ ih => simp only [typ_open]; rw [← ih]

/-- Type substitution for a fresh name is the identity. -/
theorem typ_subst_fresh {X : Atom} (U : typ) {T : typ} (h : X ∉ typ_fv T) :
    typ_subst X U T = T := by
  induction T with
  | fvar Y =>
    have : Y ≠ X := fun e => h (by simp [e])
    simp [this]
  | _ => simp_all

theorem typ_subst_fresh_list {z : Atom} (u : typ) :
    ∀ {ts : List typ}, z ∉ typ_fv_list ts → ts = ts.map (typ_subst z u)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [typ_fv_list_cons, Finset.mem_union, not_or] at h
    simp only [List.map_cons, typ_subst_fresh u h.1]
    rw [← typ_subst_fresh_list u h.2]

theorem typ_subst_fresh_trm_fvars {z : Atom} (u : typ) {xs : List Atom} (h : z ∉ xs) :
    typ_fvars xs = (typ_fvars xs).map (typ_subst z u) := by
  apply typ_subst_fresh_list
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [typ_fvars_cons, typ_fv_list_cons, typ_fv, Finset.mem_union, Finset.mem_singleton,
      not_or]
    exact ⟨h.1, ih h.2⟩

theorem typ_substs_fresh : ∀ {xs : List Atom} (us : List typ) {t : typ},
    fresh_names (typ_fv t) xs.length xs → typ_substs xs us t = t
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, u :: us, t, h => by
    obtain ⟨hx, _, h'⟩ := fresh_cons_inv h
    simp only [typ_substs, typ_subst_fresh u hx]
    exact typ_substs_fresh us h'

/-- Type substitution distributes over opening. -/
theorem typ_subst_open {X : Atom} {U : typ} (hU : type U) (T1 : typ) (T2 : List typ) :
    typ_subst X U (typ_open T1 T2) = typ_open (typ_subst X U T1) (T2.map (typ_subst X U)) := by
  induction T1 with
  | bvar i =>
    simp only [typ_open, typ_subst]
    rw [list_map_nth (typ_subst X U) (d := typ_def) rfl]
  | fvar Y => by_cases hY : Y = X <;> simp [hY, ← typ_open_type _ hU]
  | _ => simp_all

/-- Type substitution and opening with names distinct from `X` commute. -/
theorem typ_subst_open_vars {X : Atom} {Ys : List Atom} {U : typ} (T : typ) (hX : X ∉ Ys)
    (hU : type U) : typ_open_vars (typ_subst X U T) Ys = typ_subst X U (typ_open_vars T Ys) := by
  simp only [typ_open_vars]
  rw [typ_subst_open hU, ← typ_subst_fresh_trm_fvars U hX]

/-- Opening with `Vs ++ Us` is opening with `Vs ++ Xs` followed by substituting `Us` for the
fresh names `Xs`. -/
theorem typ_substs_intro_ind (T : typ) :
    ∀ (Xs : List Atom) (Us Vs : List typ),
      fresh_names (typ_fv T ∪ typ_fv_list Vs ∪ typ_fv_list Us) Xs.length Xs →
      types Xs.length Us →
      typ_open T (Vs ++ Us) = typ_substs Xs Us (typ_open T (Vs ++ typ_fvars Xs))
  | [], Us, Vs, _, hU => by
    obtain ⟨hl, _⟩ := hU
    match Us, hl with
    | [], _ => rfl
  | a :: Xs, Us, Vs, hf, hU => by
    obtain ⟨hl, htp⟩ := hU
    match Us, hl, htp with
    | U :: Us, hl, htp =>
      obtain ⟨ha, haXs, hf'⟩ := fresh_cons_inv hf
      simp only [Finset.mem_union, typ_fv_list_cons, not_or] at ha
      have hU : type U := htp U List.mem_cons_self
      have key : typ_subst a U (typ_open T (Vs ++ typ_fvars (a :: Xs))) =
          typ_open T ((Vs ++ [U]) ++ typ_fvars Xs) := by
        rw [typ_subst_open hU, typ_subst_fresh U ha.1.1, List.map_append,
          ← typ_subst_fresh_list U ha.1.2, typ_fvars_cons, List.map_cons,
          ← typ_subst_fresh_trm_fvars U haXs]
        simp
      simp only [typ_substs, key]
      rw [← typ_substs_intro_ind T Xs Us (Vs ++ [U])]
      · simp
      · refine ⟨rfl, hf'.2.1, fun y hy => ?_⟩
        have hy' := hf'.2.2 y hy
        simp only [Finset.mem_union, typ_fv_list_cons, not_or] at hy'
        simp only [typ_fv_list_app, typ_fv_list_cons, typ_fv_list_nil, Finset.union_empty,
          Finset.mem_union, not_or]
        exact ⟨⟨hy'.1.1, hy'.1.2, hy'.2.1⟩, hy'.2.2⟩
      · exact ⟨by simpa using hl, fun t ht => htp t (List.mem_cons_of_mem _ ht)⟩

/-- `typ_open T Us = typ_substs Xs Us (typ_open_vars T Xs)` for fresh names `Xs`. -/
theorem typ_substs_intro {Xs : List Atom} {Us : List typ} {T : typ}
    (hf : fresh_names (typ_fv T ∪ typ_fv_list Us) Xs.length Xs) (hU : types Xs.length Us) :
    typ_open T Us = typ_substs Xs Us (typ_open_vars T Xs) := by
  have := typ_substs_intro_ind T Xs Us [] (by simpa using hf) hU
  simpa [typ_open_vars] using this

/-- Types are stable by type substitution. -/
theorem typ_subst_type {T : typ} {Z : Atom} {U : typ} (hU : type U) (hT : type T) :
    type (typ_subst Z U T) := by
  induction hT with
  | fvar X => by_cases hX : X = Z <;> simp [hX, hU, type.fvar]
  | arrow _ _ ih1 ih2 => exact type.arrow ih1 ih2
  | unit => exact type.unit
  | nat => exact type.nat
  | prod _ _ ih1 ih2 => exact type.prod ih1 ih2
  | sum _ _ ih1 ih2 => exact type.sum ih1 ih2
  | ref _ ih => exact type.ref ih

/-- Types are stable by iterated type substitution. -/
theorem typ_substs_types : ∀ {Xs : List Atom} {Us : List typ} {T : typ},
    types Xs.length Us → type T → type (typ_substs Xs Us T)
  | [], _, _, _, hT => hT
  | _ :: _, [], _, _, hT => hT
  | _ :: _, U :: Us, _, hU, hT =>
    typ_substs_types (Us := Us) ⟨by simpa using hU.1, fun V hV => hU.2 V (List.mem_cons_of_mem _ hV)⟩
      (typ_subst_type (hU.2 U List.mem_cons_self) hT)

/-- Lists of types are stable by type substitution. -/
theorem typ_subst_type_list {Z : Atom} {U : typ} {Ts : List typ} {n : ℕ} (hU : type U)
    (h : types n Ts) : types n (Ts.map (typ_subst Z U)) := by
  obtain ⟨hl, hT⟩ := h
  refine ⟨by simp [hl], fun T hT' => ?_⟩
  obtain ⟨T', hT'', rfl⟩ := List.mem_map.1 hT'
  exact typ_subst_type hU (hT T' hT'')

/-- Opening a type body with a list of types of the right length gives a type. -/
theorem typ_open_types {T : typ} {Us : List typ} (hT : typ_body Us.length T)
    (hU : types Us.length Us) : type (typ_open T Us) := by
  obtain ⟨L, h⟩ := hT
  obtain ⟨Xs, hXs⟩ := exists_fresh_names (L ∪ (typ_fv T ∪ typ_fv_list Us)) Us.length
  have hlen : Us.length = Xs.length := fresh_length hXs
  rw [hlen] at hU
  rw [typ_substs_intro (by rw [← hlen]; exact fresh_union_r2 hXs) hU]
  exact typ_substs_types hU (h Xs (fresh_union_r1 hXs))

/-! ## Properties of schemes -/

theorem sch_subst_fresh {X : Atom} (U : typ) {M : sch} (h : X ∉ sch_fv M) :
    sch_subst X U M = M := by
  obtain ⟨n, T⟩ := M
  simp only [sch_subst, typ_subst_fresh U (show X ∉ typ_fv T from h)]

theorem sch_subst_fold (Z : Atom) (U T : typ) (n : ℕ) :
    sch.mk n (typ_subst Z U T) = sch_subst Z U ⟨n, T⟩ := rfl

/-- Type substitution distributes over the instantiation of a scheme. -/
theorem sch_subst_open {Z : Atom} {U : typ} (M : sch) (Us : List typ) (hU : type U) :
    typ_subst Z U (sch_open M Us) = sch_open (sch_subst Z U M) (Us.map (typ_subst Z U)) :=
  typ_subst_open hU M.type Us

/-- Type substitution distributes over the instantiation of a scheme with names. -/
theorem sch_subst_open_vars {Z : Atom} {U : typ} (M : sch) {Xs : List Atom} (hZ : Z ∉ Xs)
    (hU : type U) : typ_subst Z U (sch_open_vars M Xs) = sch_open_vars (sch_subst Z U M) Xs :=
  (typ_subst_open_vars M.type hZ hU).symm

/-- Schemes are stable by type substitution. -/
theorem sch_subst_type {Z : Atom} {U : typ} {M : sch} (hU : type U) (hM : scheme M) :
    scheme (sch_subst Z U M) := by
  obtain ⟨L, h⟩ := hM
  refine ⟨L ∪ {Z}, fun Xs hXs => ?_⟩
  simp only [sch_subst]
  rw [typ_subst_open_vars _ (fresh_single_notin (fresh_union_r2 hXs)) hU]
  exact typ_subst_type hU (h Xs (fresh_union_r1 hXs))

theorem sch_subst_arity (X : Atom) (U : typ) (M : sch) : (sch_subst X U M).arity = M.arity :=
  rfl

/-- Instantiating a scheme with a list of types of its arity gives a type. -/
theorem sch_open_types {M : sch} {Us : List typ} (hM : scheme M) (hU : types M.arity Us) :
    type (sch_open M Us) := by
  have hl : M.arity = Us.length := hU.1
  unfold scheme at hM
  rw [hl] at hM hU
  exact typ_open_types hM hU

/-! ## Helper lemma -/

theorem factorize_map (Z : Atom) (U : typ) :
    ∀ {xs : List Atom} {Us : List typ}, xs.length = Us.length →
      singles xs ((Us.map (typ_subst Z U)).map (sch.mk 0)) =
        map (sch_subst Z U) (singles xs (Us.map (sch.mk 0)))
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, U' :: Us, h => by
    simp only [List.map_cons, singles_cons, map_concat, map_single]
    rw [factorize_map Z U (by simpa using h)]
    rfl

/-! ## Properties of stores -/

theorem phi_ok_binds {P : phi} {l : loc} {T : typ} (hP : phi_ok P) (h : binds l T P) :
    type T := by
  induction hP with
  | empty => exact absurd h binds_empty_inv
  | push _ hT ih =>
    rcases binds_push_inv h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact hT
    · exact ih h

theorem sto_ok_binds {mu : sto} {l : loc} {t : trm} (hmu : sto_ok mu) (h : binds l t mu) :
    lc t := by
  induction hmu with
  | empty => exact absurd h binds_empty_inv
  | push _ ht ih =>
    rcases binds_push_inv h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact ht
    · exact ih h

/-! ## Regularity of relations -/

/-- Values are locally closed. -/
theorem value_regular {t : trm} (h : value t) : lc t := by
  induction h with
  | abs h => exact h
  | fix h => exact h
  | nat n => exact lc.nat n
  | add => exact lc.add
  | add_1 n => exact lc.app lc.add (lc.nat n)
  | pair _ _ ih1 ih2 => exact lc.pair ih1 ih2
  | inj1 _ ih => exact lc.inj1 ih
  | inj2 _ ih => exact lc.inj2 ih
  | unit => exact lc.unit
  | loc l => exact lc.loc l

/-- A typing judgment holds only for well-formed environments, terms, and types. -/
theorem typing_regular {typ_exn : typ} {E : env sch} {P : phi} {t : trm} {T : typ}
    (h : typing typ_exn E P t T) : ok E ∧ phi_ok P ∧ lc t ∧ type T := by
  induction h with
  | var hok hP _ hUs hM => exact ⟨hok, hP, lc.var _, sch_open_types hM hUs⟩
  | abs L hU _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh L
    obtain ⟨hok, hP, _, hT⟩ := ih x hx
    exact ⟨(ok_push_inv hok).1, hP, lc.abs L fun y hy => (ih y hy).2.2.1, type.arrow hU hT⟩
  | fix L hU _ ih =>
    obtain ⟨x, f, hxf⟩ := exists_fresh_two L
    obtain ⟨hok, hP, _, hT⟩ := ih f x hxf
    exact ⟨(ok_push_inv (ok_push_inv hok).1).1, hP,
      lc.fix L fun g y hgy => (ih g y hgy).2.2.1, type.arrow hU hT⟩
  | «let» L1 L2 hv _ _ _ _ ih2 =>
    obtain ⟨x, hx⟩ := exists_fresh L2
    obtain ⟨hok, hP, _, hT⟩ := ih2 x hx
    exact ⟨(ok_push_inv hok).1, hP,
      lc.let L2 (value_regular hv) fun y hy => (ih2 y hy).2.2.1, hT⟩
  | «match» L _ _ _ _ ih1 ihb ih2 =>
    exact ⟨ih1.1, ih1.2.1, lc.match L ih1.2.2.1 (fun xs hxs => (ihb xs hxs).2.2.1) ih2.2.2.1,
      ih2.2.2.2⟩
  | app _ _ ih1 ih2 =>
    obtain ⟨hok, hP, h1, hT⟩ := ih1
    cases hT with
    | arrow _ hT => exact ⟨hok, hP, lc.app h1 ih2.2.2.1, hT⟩
  | unit hok hP => exact ⟨hok, hP, lc.unit, type.unit⟩
  | nat hok hP => exact ⟨hok, hP, lc.nat _, type.nat⟩
  | add hok hP => exact ⟨hok, hP, lc.add, type.arrow type.nat (type.arrow type.nat type.nat)⟩
  | pair _ _ ih1 ih2 =>
    exact ⟨ih1.1, ih1.2.1, lc.pair ih1.2.2.1 ih2.2.2.1, type.prod ih1.2.2.2 ih2.2.2.2⟩
  | inj1 hT2 _ ih => exact ⟨ih.1, ih.2.1, lc.inj1 ih.2.2.1, type.sum ih.2.2.2 hT2⟩
  | inj2 hT1 _ ih => exact ⟨ih.1, ih.2.1, lc.inj2 ih.2.2.1, type.sum hT1 ih.2.2.2⟩
  | loc hok hP hb => exact ⟨hok, hP, lc.loc _, type.ref (phi_ok_binds hP hb)⟩
  | ref _ ih => exact ⟨ih.1, ih.2.1, lc.ref ih.2.2.1, type.ref ih.2.2.2⟩
  | get _ ih =>
    obtain ⟨hok, hP, h1, hT⟩ := ih
    cases hT with
    | ref hT => exact ⟨hok, hP, lc.get h1, hT⟩
  | set _ _ ih1 ih2 => exact ⟨ih1.1, ih1.2.1, lc.set ih1.2.2.1 ih2.2.2.1, type.unit⟩
  | raise hT _ ih => exact ⟨ih.1, ih.2.1, lc.raise ih.2.2.1, hT⟩
  | «catch» _ _ ih1 ih2 =>
    exact ⟨ih1.1, ih1.2.1, lc.catch ih1.2.2.1 ih2.2.2.1, ih2.2.2.2⟩

/-- `fails t e` holds only for locally closed `t` and `e`. -/
theorem fails_regular {t e : trm} (h : fails t e) : lc t ∧ lc e := by
  induction h with
  | raise_val hv => exact ⟨lc.raise (value_regular hv), value_regular hv⟩
  | app_1 h2 _ ih => exact ⟨lc.app ih.1 h2, ih.2⟩
  | app_2 hv _ ih => exact ⟨lc.app (value_regular hv) ih.1, ih.2⟩
  | let_1 hb _ ih => exact ⟨body_to_term_let ih.1 hb, ih.2⟩
  | pair_1 h2 _ ih => exact ⟨lc.pair ih.1 h2, ih.2⟩
  | pair_2 hv _ ih => exact ⟨lc.pair (value_regular hv) ih.1, ih.2⟩
  | inj_1 _ ih => exact ⟨lc.inj1 ih.1, ih.2⟩
  | inj_2 _ ih => exact ⟨lc.inj2 ih.1, ih.2⟩
  | mat_1 hb h2 _ ih => exact ⟨body_to_term_match ih.1 h2 hb, ih.2⟩
  | ref_1 _ ih => exact ⟨lc.ref ih.1, ih.2⟩
  | get_1 _ ih => exact ⟨lc.get ih.1, ih.2⟩
  | set_1 _ h2 ih => exact ⟨lc.set ih.1 h2, ih.2⟩
  | set_2 hv _ ih => exact ⟨lc.set (value_regular hv) ih.1, ih.2⟩
  | raise_1 _ ih => exact ⟨lc.raise ih.1, ih.2⟩

/-- A reduction step relates locally closed terms and well-formed stores. -/
theorem red_regular {t t' : trm} {mu mu' : sto} (h : red t mu t' mu') :
    lc t ∧ lc t' ∧ sto_ok mu ∧ sto_ok mu' := by
  induction h with
  | beta hmu h1 hv =>
    exact ⟨lc.app h1 (value_regular hv),
      open_terms (term_abs_to_body h1) ⟨rfl, by simpa using value_regular hv⟩, hmu, hmu⟩
  | fix hmu h1 hv =>
    exact ⟨lc.app h1 (value_regular hv),
      open_terms (term_fix_to_body h1) ⟨rfl, by simp [value_regular hv, h1]⟩, hmu, hmu⟩
  | «let» hmu h hv =>
    exact ⟨h, open_terms (term_let_to_body h) ⟨rfl, by simpa using value_regular hv⟩, hmu, hmu⟩
  | match_some hmu hv hb h2 hm =>
    obtain ⟨hl, hts⟩ := pat_match_terms hm (value_regular hv)
    refine ⟨body_to_term_match (value_regular hv) h2 hb, ?_, hmu, hmu⟩
    rw [hl] at hb
    exact open_terms hb ⟨rfl, hts⟩
  | match_none hmu hv hb h2 _ => exact ⟨body_to_term_match (value_regular hv) h2 hb, h2, hmu, hmu⟩
  | add hmu => exact ⟨lc.app (lc.app lc.add (lc.nat _)) (lc.nat _), lc.nat _, hmu, hmu⟩
  | ref hmu hv _ =>
    exact ⟨lc.ref (value_regular hv), lc.loc _, hmu, sto_ok.push hmu (value_regular hv)⟩
  | get hmu hb => exact ⟨lc.get (lc.loc _), sto_ok_binds hmu hb, hmu, hmu⟩
  | set hmu hv =>
    exact ⟨lc.set (lc.loc _) (value_regular hv), lc.unit, hmu, sto_ok.push hmu (value_regular hv)⟩
  | catch_val hmu h1 hv => exact ⟨lc.catch h1 (value_regular hv), value_regular hv, hmu, hmu⟩
  | catch_exn hmu h1 hf =>
    exact ⟨lc.catch h1 (fails_regular hf).1, lc.app h1 (fails_regular hf).2, hmu, hmu⟩
  | app_1 h2 _ ih => exact ⟨lc.app ih.1 h2, lc.app ih.2.1 h2, ih.2.2⟩
  | app_2 hv _ ih => exact ⟨lc.app (value_regular hv) ih.1, lc.app (value_regular hv) ih.2.1, ih.2.2⟩
  | mat_1 h2 hb _ ih =>
    exact ⟨body_to_term_match ih.1 h2 hb, body_to_term_match ih.2.1 h2 hb, ih.2.2⟩
  | pair_1 h2 _ ih => exact ⟨lc.pair ih.1 h2, lc.pair ih.2.1 h2, ih.2.2⟩
  | pair_2 hv _ ih =>
    exact ⟨lc.pair (value_regular hv) ih.1, lc.pair (value_regular hv) ih.2.1, ih.2.2⟩
  | inj1_1 _ ih => exact ⟨lc.inj1 ih.1, lc.inj1 ih.2.1, ih.2.2⟩
  | inj2_1 _ ih => exact ⟨lc.inj2 ih.1, lc.inj2 ih.2.1, ih.2.2⟩
  | ref_1 _ ih => exact ⟨lc.ref ih.1, lc.ref ih.2.1, ih.2.2⟩
  | get_1 _ ih => exact ⟨lc.get ih.1, lc.get ih.2.1, ih.2.2⟩
  | set_1 _ h2 ih => exact ⟨lc.set ih.1 h2, lc.set ih.2.1 h2, ih.2.2⟩
  | set_2 hv _ ih =>
    exact ⟨lc.set (value_regular hv) ih.1, lc.set (value_regular hv) ih.2.1, ih.2.2⟩
  | catch_2 h1 _ ih => exact ⟨lc.catch h1 ih.1, lc.catch h1 ih.2.1, ih.2.2⟩
  | raise_1 _ ih => exact ⟨lc.raise ih.1, lc.raise ih.2.1, ih.2.2⟩

/-- A pattern typing binds as many types as the pattern's arity. -/
theorem pat_typing_arity {Us : List typ} {p : pat} {T : typ} (h : pat_typing Us p T) :
    Us.length = pat_arity p := by
  induction h with
  | pair _ _ ih1 ih2 => simp [ih1, ih2]
  | _ => simp_all

theorem pat_typing_arity_elim {xs : List Atom} {Us : List typ} {p : pat} {T : typ}
    {L : Finset Atom} (h : pat_typing Us p T) (hf : fresh_names L (pat_arity p) xs) :
    xs.length = Us.length := by
  rw [pat_typing_arity h]
  exact (fresh_length hf).symm

end LN.ML
