/-
Safety for STLC with references: common parts of the type soundness proofs.

Lean port of `RocqDevelopments/formalmetacoq/ln/STLC_Ref_Soundness_Common.v` (Arthur Charguéraud).

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | TLC environment lemmas used in the proofs (`binds_weaken`, `binds_get`, `binds_cases`, `binds_functional`, `simpl_dom`, `ok` inversions) | added lemmas `binds_mem`, `mem_binds`, `binds_weaken`, `binds_middle_eq`, `binds_middle_ne`, `binds_functional`, `binds_push_eq`, `binds_push_ne`, `binds_push_self`, `binds_dom`, `ok_middle`, `ok_push`, `ok_empty`, `extends_refl`, `extends_push` | stated on `List.dlookup` and `List.NodupKeys`, proved from Mathlib's `List.Sigma` lemmas |
| 1a | the store-typing argument of the `set` case, inline in both `STLC_Ref_Soundness_OmniBig.v` and `STLC_Ref_Soundness_OmniSmall.v` | added lemma `sto_typing_set` | one copy, used by both omni files |
| 2 | `gen_eq H: (E & G)` then `induction Typ` | `generalize` of the environment, then `induction` | |
| 3 | `apply_fresh* typing_abs as y`, `apply_ih_bind*` | `typing_abs` with an explicit avoided set, then the induction hypothesis at `push G y U` | `push (concat E G) y U` is `concat E (push G y U)` by definition |
| 4 | `binds_get`, `binds_cases` in `typing_subst` | `binds_middle_eq`, `binds_middle_ne` | |
| 5 | `apply_empty* typing_weaken` | `typing_weaken` with `G := empty` | `concat E empty` is `E` by definition |
| 6 | `Hint Constructors typing`, `Hint Resolve typing_stability`, `autos*` | none | the constructors and lemmas are applied explicitly |
-/
import Omnisemantics.Models.STLC.STLC_Ref_Infrastructure

namespace Omni.Models.STLC_Ref

open Cslib LambdaCalculus.LocallyNameless

/-! ## Environment lemmas (TLC `LibEnv`) -/

section EnvLemmas
variable {A : Type}

theorem binds_mem {x : var} {v : A} {E : Env A} (B : binds x v E) : (⟨x, v⟩ : Σ _ : var, A) ∈ E :=
  List.of_mem_dlookup (Option.mem_def.2 B)

theorem mem_binds {x : var} {v : A} {E : Env A} (Ok : ok E) (M : (⟨x, v⟩ : Σ _ : var, A) ∈ E) :
    binds x v E :=
  Option.mem_def.1 (List.mem_dlookup Ok M)

theorem binds_weaken {x : var} {v : A} {E F G : Env A} (B : binds x v (concat E G))
    (Ok : ok (concat (concat E F) G)) : binds x v (concat (concat E F) G) := by
  refine mem_binds Ok ?_
  have M := binds_mem B
  simp only [concat, List.mem_append] at M ⊢
  rcases M with M | M
  · exact Or.inl M
  · exact Or.inr (Or.inr M)

theorem binds_functional {x : var} {v w : A} {E : Env A} (B1 : binds x v E) (B2 : binds x w E) :
    v = w := by
  unfold binds at B1 B2
  rw [B1] at B2
  exact Option.some.inj B2

theorem binds_push_eq {x : var} {v w : A} {E : Env A} (B : binds x v (push E x w)) : v = w := by
  unfold binds at B
  rw [List.dlookup_cons_eq] at B
  exact (Option.some.inj B).symm

theorem binds_push_ne {x y : var} {v w : A} {E : Env A} (N : x ≠ y) :
    binds x v (push E y w) ↔ binds x v E := by
  unfold binds
  rw [List.dlookup_cons_ne _ _ N]

theorem binds_push_self (E : Env A) (x : var) (v : A) : binds x v (push E x v) := by
  unfold binds
  exact List.dlookup_cons_eq _ _ _

theorem binds_dom {x : var} {v : A} {E : Env A} (B : binds x v E) : x ∈ Context.dom E := by
  simp only [Context.dom, List.mem_toFinset]
  exact List.mem_keys_of_mem (binds_mem B)

theorem ok_push {E : Env A} {x : var} {v : A} (Ok : ok E) (Fr : x ∉ Context.dom E) :
    ok (push E x v) := by
  unfold ok
  simp only [Context.dom, List.mem_toFinset] at Fr
  exact List.nodupKeys_cons.2 ⟨Fr, Ok⟩

theorem ok_middle {E F : Env A} {z : var} {U : A} (Ok : ok (concat (push E z U) F)) :
    ok (concat E F) := by
  unfold ok at Ok ⊢
  simp only [concat, push] at Ok ⊢
  exact (List.nodupKeys_cons.1 (List.nodupKeys_middle.1 Ok)).2

theorem binds_middle_eq {E F : Env A} {z : var} {U T : A} (Ok : ok (concat (push E z U) F))
    (B : binds z T (concat (push E z U) F)) : T = U := by
  have Ok' := Ok
  unfold ok at Ok'
  simp only [concat, push] at Ok'
  have M : (⟨z, U⟩ : Σ _ : var, A) ∈ concat (push E z U) F := by simp [concat, push]
  exact binds_functional B (mem_binds Ok M)

theorem binds_middle_ne {E F : Env A} {x z : var} {U T : A} (N : x ≠ z)
    (Ok : ok (concat (push E z U) F)) (B : binds x T (concat (push E z U) F)) :
    binds x T (concat E F) := by
  refine mem_binds (ok_middle Ok) ?_
  have M := binds_mem B
  simp only [concat, push, List.mem_append, List.mem_cons] at M ⊢
  rcases M with M | M | M
  · exact Or.inl M
  · exact absurd (congrArg Sigma.fst M) N
  · exact Or.inr M

theorem extends_refl (Y : Env A) : «extends» Y Y := fun _ _ B => B

theorem ok_empty : ok (empty : Env A) := List.nodupKeys_nil

theorem extends_push {Y : Env A} {l : var} {T : A} (Fr : l ∉ Context.dom Y) :
    «extends» Y (push Y l T) := by
  intro x v B
  have N : x ≠ l := fun e => Fr (e ▸ binds_dom B)
  exact (binds_push_ne N).2 B

end EnvLemmas

/-! ## Weakening -/

/-- Typing is preserved by weakening. -/
theorem typing_weaken (G E F : env) (Y : phi) (t : trm) (T : typ)
    (Typ : typing (concat E G) Y t T) (Ok : ok (concat (concat E F) G)) :
    typing (concat (concat E F) G) Y t T := by
  generalize hH : concat E G = H at Typ
  induction Typ generalizing G with
  | typing_var _ _ x _ _ hb =>
    subst hH
    exact .typing_var _ _ x _ Ok (binds_weaken hb Ok)
  | typing_abs L _ _ U _ t1 _ ih =>
    subst hH
    refine .typing_abs (L ∪ Context.dom (concat (concat E F) G)) _ _ U _ t1 fun y hy => ?_
    simp only [Finset.mem_union, not_or] at hy
    exact ih y hy.1 (push G y U) (ok_push Ok hy.2) rfl
  | typing_app _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact .typing_app _ _ _ _ _ _ (ih1 G Ok hH) (ih2 G Ok hH)
  | typing_unit => exact .typing_unit _ _ Ok
  | typing_int _ _ n => exact .typing_int _ _ n Ok
  | typing_loc _ _ l _ _ hb => exact .typing_loc _ _ l _ Ok hb
  | typing_ref _ _ _ _ _ ih => exact .typing_ref _ _ _ _ (ih G Ok hH)
  | typing_get _ _ _ _ _ ih => exact .typing_get _ _ _ _ (ih G Ok hH)
  | typing_set _ _ _ _ _ _ _ ih1 ih2 => exact .typing_set _ _ _ _ _ (ih1 G Ok hH) (ih2 G Ok hH)
  | typing_rand _ _ _ _ ih => exact .typing_rand _ _ _ (ih G Ok hH)

/-! ## Substitution -/

/-- Typing is preserved by substitution. -/
theorem typing_subst (F E : env) (Y : phi) (t : trm) (T : typ) (z : var) (u : trm) (U : typ)
    (Typt : typing (concat (push E z U) F) Y t T) (Typu : typing E Y u U) :
    typing (concat E F) Y (subst z u t) T := by
  have Wu : term u := (typing_regular _ _ _ _ Typu).2
  generalize hG : concat (push E z U) F = G at Typt
  generalize hY : Y = Y0 at Typt
  induction Typt generalizing F with
  | typing_var _ _ x _ hok hb =>
    subst hG hY
    simp only [subst]
    split_ifs with hx
    · subst hx
      rw [binds_middle_eq hok hb]
      have Typu' : typing (concat E empty) Y u U := Typu
      have hok' : ok (concat E F) := ok_middle hok
      exact typing_weaken empty E F Y u U Typu' hok'
    · exact .typing_var _ _ x _ (ok_middle hok) (binds_middle_ne hx hok hb)
  | typing_abs L _ _ U' _ t1 Ht ih =>
    subst hG
    refine .typing_abs (L ∪ {z} ∪ Context.dom (concat E F)) _ _ U' _ _ fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var z y u t1 hy.1.2 Wu]
    exact ih y hy.1.1 (push F y U') rfl hY
  | typing_app _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact .typing_app _ _ _ _ _ _ (ih1 F hG hY) (ih2 F hG hY)
  | typing_unit _ _ hok => subst hG; exact .typing_unit _ _ (ok_middle hok)
  | typing_int _ _ n hok => subst hG; exact .typing_int _ _ n (ok_middle hok)
  | typing_loc _ _ l _ hok hb => subst hG; exact .typing_loc _ _ l _ (ok_middle hok) hb
  | typing_ref _ _ _ _ _ ih => exact .typing_ref _ _ _ _ (ih F hG hY)
  | typing_get _ _ _ _ _ ih => exact .typing_get _ _ _ _ (ih F hG hY)
  | typing_set _ _ _ _ _ _ _ ih1 ih2 =>
    exact .typing_set _ _ _ _ _ (ih1 F hG hY) (ih2 F hG hY)
  | typing_rand _ _ _ _ ih => exact .typing_rand _ _ _ (ih F hG hY)

/-! ## Store typing -/

/-- Typing is preserved by an extension of the store typing. -/
theorem typing_stability (Y : phi) (E : env) (Y' : phi) (t : trm) (T : typ)
    (Typ : typing E Y t T) (Ext : «extends» Y Y') : typing E Y' t T := by
  induction Typ with
  | typing_var _ _ x _ hok hb => exact .typing_var _ _ x _ hok hb
  | typing_abs L _ _ U _ t1 _ ih => exact .typing_abs L _ _ U _ t1 fun x hx => ih x hx Ext
  | typing_app _ _ _ _ _ _ _ _ ih1 ih2 => exact .typing_app _ _ _ _ _ _ (ih1 Ext) (ih2 Ext)
  | typing_unit _ _ hok => exact .typing_unit _ _ hok
  | typing_int _ _ n hok => exact .typing_int _ _ n hok
  | typing_loc _ _ l _ hok hb => exact .typing_loc _ _ l _ hok (Ext _ _ hb)
  | typing_ref _ _ _ _ _ ih => exact .typing_ref _ _ _ _ (ih Ext)
  | typing_get _ _ _ _ _ ih => exact .typing_get _ _ _ _ (ih Ext)
  | typing_set _ _ _ _ _ _ _ ih1 ih2 => exact .typing_set _ _ _ _ _ (ih1 Ext) (ih2 Ext)
  | typing_rand _ _ _ _ ih => exact .typing_rand _ _ _ (ih Ext)

/-- Store typing is preserved by allocating a well-typed value. -/
theorem sto_typing_push (Y : phi) (mu : sto) (l : loc) (t : trm) (T : typ)
    (HS : sto_typing Y mu) (Hv : value t) (Ht : typing empty Y t T)
    (Fr1 : l ∉ Context.dom mu) (Fr2 : l ∉ Context.dom Y) :
    sto_typing (push Y l T) (push mu l t) := by
  obtain ⟨StoOk, Dom, Ext⟩ := HS
  refine ⟨.sto_ok_push _ _ _ StoOk (value_regular _ Hv), fun l0 Fr => ?_, fun l' T' Has => ?_⟩
  · simp only [Context.dom, push, List.keys_cons, List.toFinset_cons, Finset.mem_insert,
      not_or] at Fr ⊢
    exact ⟨Fr.1, by simpa [Context.dom] using Dom l0 (by simpa [Context.dom] using Fr.2)⟩
  · by_cases h : l' = l
    · subst h
      cases binds_push_eq Has
      exact ⟨t, Hv, binds_push_self _ _ _,
        typing_stability _ _ _ _ _ Ht (extends_push Fr2)⟩
    · obtain ⟨t', Val, Has', Typ⟩ := Ext l' T' ((binds_push_ne h).1 Has)
      exact ⟨t', Val, (binds_push_ne h).2 Has',
        typing_stability _ _ _ _ _ Typ (extends_push Fr2)⟩

/-- Store typing is preserved by overwriting an allocated location with a value of its type
(the store-typing part of the `set` cases of both omni soundness proofs, inline in Rocq). -/
theorem sto_typing_set {Y : phi} {mu : sto} {l0 : loc} {t2 : trm} {T : typ}
    (HS : sto_typing Y mu) (HB : binds l0 T Y) (Hv : value t2) (Ht : typing empty Y t2 T) :
    sto_typing Y (push mu l0 t2) := by
  obtain ⟨StoOk, Dom, Map⟩ := HS
  refine ⟨.sto_ok_push _ _ _ StoOk (value_regular _ Hv), fun l Fr => ?_, fun l T' HB' => ?_⟩
  · simp only [Context.dom, push, List.keys_cons, List.toFinset_cons, Finset.mem_insert,
      not_or] at Fr
    exact Dom l (by simpa [Context.dom] using Fr.2)
  · by_cases h : l = l0
    · subst h
      cases binds_functional HB' HB
      exact ⟨t2, Hv, binds_push_self _ _ _, Ht⟩
    · obtain ⟨t', Val, Has, Typ⟩ := Map l T' HB'
      exact ⟨t', Val, (binds_push_ne h).2 Has, Typ⟩

end Omni.Models.STLC_Ref
