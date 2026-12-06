/-
Type safety of System F<: by the omni-small-step technique.

Lean port of
`/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln/Fsub_Soundness_OmniSmall.v`
(Arthur Charguéraud, Dec 2023), onto CSLib's System F<:
(`Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/`, Chris Henson, adapted from the same
POPL'08 tutorial as Arthur's `Fsub_Definitions.v`).

Arthur's file builds on his own `Fsub_Definitions.v`, `Fsub_Infrastructure.v` and
`Fsub_Soundness.v`. Those are not ported: CSLib's `Fsub` modules take their place. CSLib's
language is larger than Arthur's (it adds `let'`, `inl`, `inr`, `case`), so `omnismall` has
Arthur's 5 rules plus 7 rules for the extra reductions, and the soundness proof has 4 extra
cases.

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Require Import Fsub_Definitions Fsub_Infrastructure Fsub_Soundness`; `From TLC Require Import LibLN` | `import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Safety` | CSLib's F<: replaces Arthur's three files and TLC's `LibLN` |
| 2 | `var` (TLC `LibLN`, an infinite type of names) | a type `Var` with `[HasFresh Var] [DecidableEq Var]` | CSLib's `HasFresh` |
| 3 | `trm` with `trm_bvar`, `trm_fvar`, `trm_abs`, `trm_app`, `trm_tabs`, `trm_tapp` | `Term Var` with `bvar`, `fvar`, `abs`, `app`, `tabs`, `tapp`, plus `let'`, `inl`, `inr`, `case` | CSLib's language adds let-bindings and sums |
| 4 | `typ` | `Ty Var` (CSLib adds `sum`) | |
| 5 | `env` (TLC `LibEnv`), `empty`, `binds` | `Env Var := Context Var (Binding Var)` (a list), `[]`, `Binding.ty σ ∈ Γ.dlookup x` | |
| 6 | `typing E e T` | `Typing Γ e T` | |
| 7 | `value e` | `Term.Value e` | CSLib also has values `inl v`, `inr v` |
| 8 | `term e`, `type T` | `Term.LC e`, `Ty.LC T` | |
| 9 | `red e e'` with `red_app_1`, `red_app_2`, `red_tapp`, `red_abs`, `red_tabs` | `Red e e'` (`e ⭢βᵛ e'`) with `appₗ`, `appᵣ`, `tapp`, `abs`, `tabs`, plus `let_bind`, `let_body`, `inl`, `inr`, `case`, `case_inl`, `case_inr` | `omnismall` has one rule per reduction rule |
| 10 | `open_ee e1 v2`, `open_te e1 V2` | `e1 ^ᵗᵗ v2`, `e1 ^ᵗᵞ V2` | |
| 11 | `CoInductive omnismall`, 5 constructors | `coinductive omnismall`, Arthur's 5 constructors under his names, plus `omnismall_let_1`, `omnismall_let`, `omnismall_inl`, `omnismall_inr`, `omnismall_case_1`, `omnismall_case_inl`, `omnismall_case_inr` | the added rules carry the side conditions of the matching `Red` rule (`Value`, `body`) |
| 12 | `omnismall_abs` premises `term (trm_abs V e1)`, `value v2`; `omnismall_tabs` premises `term (trm_tabs V1 e1)`, `type V2` | `LC (abs σ t₁)`, `Value v₂`; `LC (tabs σ t₁)`, `Ty.LC σ'` | same premises as the matching `Red` rules |
| 13 | `omnismall_app_1` has no `term e2` premise, although `red_app_1` has one | the same: no `LC t₂` premise | kept as Arthur wrote it; CSLib's `appₗ` has `LC t₂` |
| 14 | `Hint Constructors omnismall`; `Hint Extern` that `hnf`s a β-redex hypothesis `(fun _ => _) _` | none | Lean β-reduces the continuation hypotheses when the lambda is applied |
| 15 | `canonical_form_abs`, `canonical_form_tabs` (`Fsub_Soundness.v`) | `Typing.canonical_form_abs`, `Typing.canonical_form_tabs` | CSLib; CSLib also has `Typing.canonical_form_sum`, used in the `case` case |
| 16 | `typing_inv_abs`, `typing_inv_tabs` | `Typing.abs_inv`, `Typing.tabs_inv` | CSLib |
| 17 | `sub_reflexivity` | `Sub.refl` | CSLib |
| 18 | `sub_weakening` (with `apply_empty*`) | `Sub.weaken` | CSLib |
| 19 | `subst_ee_intro`, `subst_te_intro`, `subst_tt_intro` | `openTm_substTm_intro`, `openTy_substTy_intro`, `Ty.open_subst_intro` | CSLib |
| 20 | `typing_through_subst_ee`, `typing_through_subst_te` | `Typing.subst_tm`, `Typing.subst_ty` | CSLib |
| 21 | `typing_sub` | `Typing.sub` | CSLib |
| 22 | `pick_fresh X` | `fresh_exists (L ∪ t.fvTm)` (resp. `L ∪ t.fvTy ∪ τ.fv`) | CSLib's `HasFresh.fresh_exists`; the avoided names are listed explicitly, where `pick_fresh` gathers them |
| 23 | `gen_eq E: (@empty bind)`; `binds_empty_inv` | `generalize eq : [] = Γ`; `simp` on `dlookup` of `[]` | |
| 24 | `introv`, `forwards*`, `lets`, `applys*`, `applys_eq`, `rewrite* (@subst_ee_intro X)`, `inverts*` | Lean `intro`, `obtain`, `refine`, `exact`, `rw [openTm_substTm_intro ...]`, `cases` | no `grind` |
| 25 | the inversion-and-substitution steps inline in the `app` and `tapp` cases | lemmas `typing_abs_reduct`, `typing_tabs_reduct`, and `typing_body_reduct` (for `let'` and `case`) | added; same steps as Arthur's: inversion, fresh variable, `subst_*_intro`, `typing_through_subst_*` |
| 26 | `Typing.sub` of the substituted typing with `apply_empty* sub_weakening` | `Typing.sub` with the `Sub` from `Typing.abs_inv`, at the empty context | at `Γ = []`, CSLib needs no weakening |
| 27 | none | `omnismall.coind`: the coinduction principle in functor form | as in `Small.lean` and `OmniBig.lean` |
| 28 | none | `omnismall_of_red` (every `Red` step has a matching `omnismall` rule) and `omnismall_soundness_result'`, the same statement proved from CSLib's `Typing.progress` and `Typing.preservation` | added, as a cross-check; `omnismall_soundness_result` follows Arthur's proof route |
-/
import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Safety

namespace Omni.Models.Fsub

open Cslib Cslib.LambdaCalculus.LocallyNameless.Fsub
open Term Ty

variable {Var : Type} [HasFresh Var] [DecidableEq Var]

/-! ## Definition of the omni-small-step semantics -/

/-- `omnismall e P`: `e` is not stuck, and every step from `e` reaches a term satisfying the
postcondition `P`. -/
coinductive omnismall : Term Var → (Term Var → Prop) → Prop
  | omnismall_app_1 {e1 e2 : Term Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      (∀ e1', P1 e1' → P (app e1' e2)) →
      omnismall (app e1 e2) P
  | omnismall_app_2 {e1 e2 : Term Var} {P1 P : Term Var → Prop} :
      e1.Value →
      omnismall e2 P1 →
      (∀ e2', P1 e2' → P (app e1 e2')) →
      omnismall (app e1 e2) P
  | omnismall_tapp {e1 : Term Var} {V : Ty Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      (∀ e1', P1 e1' → P (tapp e1' V)) →
      omnismall (tapp e1 V) P
  | omnismall_abs {V : Ty Var} {e1 v2 : Term Var} {P : Term Var → Prop} :
      (abs V e1).LC →
      v2.Value →
      P (e1 ^ᵗᵗ v2) →
      omnismall (app (abs V e1) v2) P
  | omnismall_tabs {V1 V2 : Ty Var} {e1 : Term Var} {P : Term Var → Prop} :
      (tabs V1 e1).LC →
      V2.LC →
      P (e1 ^ᵗᵞ V2) →
      omnismall (tapp (tabs V1 e1) V2) P
  | omnismall_let_1 {e1 e2 : Term Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      e2.body →
      (∀ e1', P1 e1' → P (let' e1' e2)) →
      omnismall (let' e1 e2) P
  | omnismall_let {v1 e2 : Term Var} {P : Term Var → Prop} :
      v1.Value →
      e2.body →
      P (e2 ^ᵗᵗ v1) →
      omnismall (let' v1 e2) P
  | omnismall_inl {e1 : Term Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      (∀ e1', P1 e1' → P (inl e1')) →
      omnismall (inl e1) P
  | omnismall_inr {e1 : Term Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      (∀ e1', P1 e1' → P (inr e1')) →
      omnismall (inr e1) P
  | omnismall_case_1 {e1 e2 e3 : Term Var} {P1 P : Term Var → Prop} :
      omnismall e1 P1 →
      e2.body →
      e3.body →
      (∀ e1', P1 e1' → P (case e1' e2 e3)) →
      omnismall (case e1 e2 e3) P
  | omnismall_case_inl {v1 e2 e3 : Term Var} {P : Term Var → Prop} :
      v1.Value →
      e2.body →
      e3.body →
      P (e2 ^ᵗᵗ v1) →
      omnismall (case (inl v1) e2 e3) P
  | omnismall_case_inr {v1 e2 e3 : Term Var} {P : Term Var → Prop} :
      v1.Value →
      e2.body →
      e3.body →
      P (e3 ^ᵗᵗ v1) →
      omnismall (case (inr v1) e2 e3) P

export omnismall (omnismall_app_1 omnismall_app_2 omnismall_tapp omnismall_abs omnismall_tabs
  omnismall_let_1 omnismall_let omnismall_inl omnismall_inr omnismall_case_1 omnismall_case_inl
  omnismall_case_inr)

omit [HasFresh Var] [DecidableEq Var] in
/-- The coinduction principle of `omnismall`, in functor form. -/
theorem omnismall.coind (pred : Term Var → (Term Var → Prop) → Prop)
    (h : ∀ e P, pred e P → omnismall._functor pred e P) :
    ∀ e P, pred e P → omnismall e P :=
  omnismall.coinduct pred fun e P hp => (omnismall._functor.existential_equiv pred e P).1 (h e P hp)

omit [HasFresh Var] [DecidableEq Var] in
/-- `omnismall e P` is covariant in the postcondition `P`. -/
theorem omnismall_conseq {e : Term Var} {P1 P2 : Term Var → Prop} (HW : ∀ e', P1 e' → P2 e')
    (M : omnismall e P1) : omnismall e P2 := by
  cases M with
  | omnismall_app_1 M1 K => exact omnismall_app_1 M1 fun e' h => HW _ (K e' h)
  | omnismall_app_2 V M2 K => exact omnismall_app_2 V M2 fun e' h => HW _ (K e' h)
  | omnismall_tapp M1 K => exact omnismall_tapp M1 fun e' h => HW _ (K e' h)
  | omnismall_abs L V K => exact omnismall_abs L V (HW _ K)
  | omnismall_tabs L L2 K => exact omnismall_tabs L L2 (HW _ K)
  | omnismall_let_1 M1 B K => exact omnismall_let_1 M1 B fun e' h => HW _ (K e' h)
  | omnismall_let V B K => exact omnismall_let V B (HW _ K)
  | omnismall_inl M1 K => exact omnismall_inl M1 fun e' h => HW _ (K e' h)
  | omnismall_inr M1 K => exact omnismall_inr M1 fun e' h => HW _ (K e' h)
  | omnismall_case_1 M1 B2 B3 K => exact omnismall_case_1 M1 B2 B3 fun e' h => HW _ (K e' h)
  | omnismall_case_inl V B2 B3 K => exact omnismall_case_inl V B2 B3 (HW _ K)
  | omnismall_case_inr V B2 B3 K => exact omnismall_case_inr V B2 B3 (HW _ K)

/-! ## Soundness proof -/

/-- The reduct of a β-redex `app (abs σ t₁) v₂` keeps the type of the redex: typing inversion
(`Typing.abs_inv`), then substitution of `v₂` for a fresh variable (`openTm_substTm_intro`,
`Typing.subst_tm`). This is the `omnismall_abs` step of Arthur's proof. -/
theorem typing_abs_reduct {σ' σ τ : Ty Var} {t₁ t₂ : Term Var}
    (der : Typing [] (abs σ' t₁) (arrow σ τ)) (der₂ : Typing [] t₂ σ) :
    Typing [] (t₁ ^ᵗᵗ t₂) τ := by
  have sub : Sub [] (σ.arrow τ) (σ.arrow τ) := Sub.refl der.wf.1 der.wf.2.2
  obtain ⟨S1, δ', L, H⟩ := der.abs_inv sub
  obtain ⟨x, hx⟩ := fresh_exists (L ∪ t₁.fvTm)
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨Tx, Sx⟩ := H x hx.1
  rw [openTm_substTm_intro t₁ t₂ hx.2]
  exact Typing.sub (Typing.subst_tm (Γ := []) (Δ := []) Tx (Typing.sub der₂ S1)) Sx

/-- The reduct of a type application `tapp (tabs σ t₁) σ'` keeps the type of the redex: typing
inversion (`Typing.tabs_inv`), then substitution of `σ'` for a fresh type variable
(`openTy_substTy_intro`, `Ty.open_subst_intro`, `Typing.subst_ty`). This is the
`omnismall_tabs` step of Arthur's proof. -/
theorem typing_tabs_reduct {σ0 σ τ σ' : Ty Var} {t₁ : Term Var}
    (der : Typing [] (tabs σ0 t₁) (all σ τ)) (sub' : Sub [] σ' σ) :
    Typing [] (t₁ ^ᵗᵞ σ') (τ ^ᵞ σ') := by
  have sub : Sub [] (σ.all τ) (σ.all τ) := Sub.refl der.wf.1 der.wf.2.2
  obtain ⟨_, δ', L, H⟩ := der.tabs_inv sub
  obtain ⟨X, hX⟩ := fresh_exists (L ∪ t₁.fvTy ∪ τ.fv)
  simp only [Finset.mem_union, not_or] at hX
  obtain ⟨TX, SX⟩ := H X hX.1.1
  rw [openTy_substTy_intro t₁ σ' hX.1.2, Ty.open_subst_intro σ' hX.2]
  exact Typing.subst_ty (Γ := []) (Δ := []) (Typing.sub TX SX) sub'

/-- The reduct of `let' v₁ t₂`, or of a `case` on `inl v₁`/`inr v₁`, keeps the type: the body
typed under a fresh variable of type `σ`, and substitution of the value for it. -/
theorem typing_body_reduct {σ τ : Ty Var} {t₁ t₂ : Term Var} (L : Finset Var)
    (der₁ : Typing [] t₁ σ) (der₂ : ∀ x ∉ L, Typing (⟨x, Binding.ty σ⟩ :: []) (t₂ ^ᵗᵗ fvar x) τ) :
    Typing [] (t₂ ^ᵗᵗ t₁) τ := by
  obtain ⟨x, hx⟩ := fresh_exists (L ∪ t₂.fvTm)
  simp only [Finset.mem_union, not_or] at hx
  rw [openTm_substTm_intro t₂ t₁ hx.2]
  exact Typing.subst_tm (Γ := []) (Δ := []) (der₂ x hx.1) der₁

/-- Well-typed closed terms are values, or take a step, and every step reaches a term of the
same type. -/
theorem omnismall_soundness_result {e : Term Var} {T : Ty Var} (Typ : Typing [] e T) :
    e.Value ∨ omnismall e (fun e' => Typing [] e' T) := by
  generalize eq : ([] : Env Var) = E at Typ
  have Typ' := Typ
  induction Typ <;> subst eq
  case var mem => simp at mem
  case abs => exact Or.inl (Value.abs Typ'.wf.2.1)
  case tabs => exact Or.inl (Value.tabs Typ'.wf.2.1)
  case app t₁ σ τ t₂ Typ1 Typ2 IH1 IH2 =>
    right
    rcases IH1 rfl Typ1 with Val1 | HR1
    · obtain ⟨S, e3, rfl⟩ := Typ1.canonical_form_abs Val1
      rcases IH2 rfl Typ2 with Val2 | HR2
      · exact omnismall_abs Typ1.wf.2.1 Val2 (typing_abs_reduct Typ1 Typ2)
      · exact omnismall_app_2 Val1 HR2 fun e2' h => Typing.app Typ1 h
    · exact omnismall_app_1 HR1 fun e1' h => Typing.app h Typ2
  case tapp t₁ σ τ σ' Typ1 Sub1 IH1 =>
    right
    rcases IH1 rfl Typ1 with Val1 | HR1
    · obtain ⟨S, e3, rfl⟩ := Typ1.canonical_form_tabs Val1
      exact omnismall_tabs Typ1.wf.2.1 (Sub.wf _ _ _ Sub1).2.1.lc (typing_tabs_reduct Typ1 Sub1)
    · exact omnismall_tapp HR1 fun e1' h => Typing.tapp h Sub1
  case sub t τ τ' Typ1 Sub1 IH1 =>
    rcases IH1 rfl Typ1 with Val1 | HR1
    · exact Or.inl Val1
    · exact Or.inr (omnismall_conseq (fun e' h => Typing.sub h Sub1) HR1)
  case let' t₁ σ t₂ τ L Typ1 Typ2 IH1 _ =>
    right
    have B2 : t₂.body := (body_let.1 Typ'.wf.2.1).2
    rcases IH1 rfl Typ1 with Val1 | HR1
    · exact omnismall_let Val1 B2 (typing_body_reduct L Typ1 Typ2)
    · exact omnismall_let_1 HR1 B2 fun e1' h => Typing.let' L h Typ2
  case inl t₁ σ τ Typ1 Wf1 IH1 =>
    rcases IH1 rfl Typ1 with Val1 | HR1
    · exact Or.inl (Value.inl Val1)
    · exact Or.inr (omnismall_inl HR1 fun e1' h => Typing.inl h Wf1)
  case inr t₁ τ σ Typ1 Wf1 IH1 =>
    rcases IH1 rfl Typ1 with Val1 | HR1
    · exact Or.inl (Value.inr Val1)
    · exact Or.inr (omnismall_inr HR1 fun e1' h => Typing.inr h Wf1)
  case case t₁ σ τ t₂ δ t₃ L Typ1 Typ2 Typ3 IH1 _ _ =>
    right
    have B := body_case.1 Typ'.wf.2.1
    rcases IH1 rfl Typ1 with Val1 | HR1
    · obtain ⟨v, rfl | rfl⟩ := Typ1.canonical_form_sum Val1
      · have sub : Sub [] (σ.sum τ) (σ.sum τ) := Sub.refl Typ1.wf.1 Typ1.wf.2.2
        obtain ⟨γ', Tv, Sv⟩ := Typ1.inl_inv sub
        cases Val1 with
        | inl Vv => exact omnismall_case_inl Vv B.2.1 B.2.2 (typing_body_reduct L (Typing.sub Tv Sv) Typ2)
      · have sub : Sub [] (σ.sum τ) (σ.sum τ) := Sub.refl Typ1.wf.1 Typ1.wf.2.2
        obtain ⟨δ', Tv, Sv⟩ := Typ1.inr_inv sub
        cases Val1 with
        | inr Vv => exact omnismall_case_inr Vv B.2.1 B.2.2 (typing_body_reduct L (Typing.sub Tv Sv) Typ3)
    · exact omnismall_case_1 HR1 B.2.1 B.2.2 fun e1' h => Typing.case L h Typ2 Typ3

omit [HasFresh Var] [DecidableEq Var] in
/-- Every reduction rule of `Red` has a matching `omnismall` rule: if `e` can step and every
step satisfies `P`, then `omnismall e P`. Used for `omnismall_soundness_result'`. -/
theorem omnismall_of_red {e : Term Var} {P : Term Var → Prop} (R : ∃ e', e ⭢βᵛ e')
    (H : ∀ e', (e ⭢βᵛ e') → P e') : omnismall e P := by
  obtain ⟨e', R⟩ := R
  induction R generalizing P with
  | appₗ _ _ ih =>
    exact omnismall_app_1 (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h)
      fun _ h => H _ (Red.appₗ (by grind) h)
  | appᵣ V _ ih =>
    exact omnismall_app_2 V (ih (P := fun e2' => _ ⭢βᵛ e2') fun _ h => h)
      fun _ h => H _ (Red.appᵣ V h)
  | tapp L _ ih =>
    exact omnismall_tapp (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h)
      fun _ h => H _ (Red.tapp L h)
  | abs L V => exact omnismall_abs L V (H _ (Red.abs L V))
  | tabs L L2 => exact omnismall_tabs L L2 (H _ (Red.tabs L L2))
  | let_bind _ B ih =>
    exact omnismall_let_1 (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h) B
      fun _ h => H _ (Red.let_bind h B)
  | let_body V B => exact omnismall_let V B (H _ (Red.let_body V B))
  | inl _ ih =>
    exact omnismall_inl (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h) fun _ h => H _ (Red.inl h)
  | inr _ ih =>
    exact omnismall_inr (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h) fun _ h => H _ (Red.inr h)
  | case _ B2 B3 ih =>
    exact omnismall_case_1 (ih (P := fun e1' => _ ⭢βᵛ e1') fun _ h => h) B2 B3
      fun _ h => H _ (Red.case h B2 B3)
  | case_inl V B2 B3 => exact omnismall_case_inl V B2 B3 (H _ (Red.case_inl V B2 B3))
  | case_inr V B2 B3 => exact omnismall_case_inr V B2 B3 (H _ (Red.case_inr V B2 B3))

/-- `omnismall_soundness_result` again, from CSLib's progress and preservation theorems
through `omnismall_of_red`. -/
theorem omnismall_soundness_result' {e : Term Var} {T : Ty Var} (Typ : Typing [] e T) :
    e.Value ∨ omnismall e (fun e' => Typing [] e' T) := by
  rcases Typ.progress with V | R
  · exact Or.inl V
  · exact Or.inr (omnismall_of_red R fun _ h => Typ.preservation h)

end Omni.Models.Fsub
