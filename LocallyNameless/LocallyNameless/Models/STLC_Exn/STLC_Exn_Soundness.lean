/-
Safety for the simply-typed λ-calculus with exceptions: weakening, substitution, and the
type-soundness results. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Exn_Soundness.v` (July 2007).

| # | Rocq                   | Lean                   | Statement |
| - | ---------------------- | ---------------------- | --------- |
| 1 | `typing_weaken`        | `typing_weaken`        | E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T |
| 2 | `typing_subst`         | `typing_subst`         | E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z ~> u] t : T |
| 3 | `fails_to_exception`   | `fails_to_exception`   | fails t e ∧ E ⊢ t : T ⇒ E ⊢ e : exn |
| 4 | `preservation_result`  | `preservation_result`  | `preservation atm` |
| 5 | `progress_result`      | `progress_result`      | `progress atm` |

Every result holds for an arbitrary type `atm` of exception atoms (gap 4).
-/
import LocallyNameless.Models.STLC_Exn.STLC_Exn_Infrastructure

namespace LN.STLC_Exn

open trm

variable {atm : Type}

/-- Typing is preserved by weakening. -/
theorem typing_weaken {E F G : env (typ atm)} {t : trm} {T : typ atm}
    (h : typing (E & G) t T) (hok : ok (E & F & G)) : typing (E & F & G) t T := by
  generalize hE' : E & G = E' at h
  induction h generalizing G with
  | var _ hb =>
    subst hE'
    exact typing.var hok (binds_weaken hb hok)
  | @abs E' U T t L _ ih =>
    subst hE'
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (G := G & x ~ U) (ok_push hok hx.2) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hok rfl) (ih2 hok rfl)
  | raise _ ih =>
    subst hE'
    exact typing.raise (ih hok rfl)
  | «catch» _ _ ih1 ih2 =>
    subst hE'
    exact typing.catch (ih1 hok rfl) (ih2 hok rfl)

/-- Typing is preserved by substitution. -/
theorem typing_subst {E F : env (typ atm)} {t : trm} {T : typ atm} {z : Atom} {u : trm}
    {U : typ atm} (h : typing (E & z ~ U & F) t T) (hu : typing E u U) :
    typing (E & F) (subst z u t) T := by
  generalize hE' : E & z ~ U & F = E' at h
  induction h generalizing F with
  | @var E' x T hok hb =>
    subst hE'
    by_cases hx : x = z
    · subst hx
      cases binds_functional hb (binds_mid hok)
      simp only [subst, ↓reduceIte]
      exact typing_weaken (E := E) (F := F) (G := []) hu (ok_remove (E := E) (F := F) hok)
    · simp only [subst, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) (by unfold binds; rw [← get_remove hx]; exact hb)
  | @abs E' U' T t L _ ih =>
    subst hE'
    simp only [subst]
    refine typing.abs (L ∪ {z}) fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [subst_open_var t hx.2 (typing_regular hu).2]
    exact ih x hx.1 (F := F & x ~ U') rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 rfl) (ih2 rfl)
  | raise _ ih =>
    subst hE'
    exact typing.raise (ih rfl)
  | «catch» _ _ ih1 ih2 =>
    subst hE'
    exact typing.catch (ih1 rfl) (ih2 rfl)

/-- `fails` always returns a term of type `exn`. -/
theorem fails_to_exception {E : env (typ atm)} {t : trm} {T : typ atm} {e : trm}
    (hf : fails t e) (h : typing E t T) : typing E e typ.exn := by
  induction h generalizing e with
  | var _ _ => cases hf
  | abs _ _ _ => cases hf
  | app _ _ ih1 ih2 =>
    cases hf with
    | app_1 _ hf1 => exact ih1 hf1
    | app_2 _ hf2 => exact ih2 hf2
  | raise h1 ih =>
    cases hf with
    | raise_val _ => exact h1
    | raise_1 hf1 => exact ih hf1
  | «catch» _ _ _ _ => cases hf

/-- Preservation: typing is preserved by reduction. -/
theorem preservation_result : preservation atm := by
  intro E t t' T h hs
  induction h generalizing t' with
  | var _ _ => cases hs
  | abs _ _ _ => cases hs
  | @app E S T t1 t2 h1 h2 ih1 ih2 =>
    cases hs with
    | @beta t3 _ _ _ =>
      cases h1 with
      | abs L hL =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t3)
        simp only [Finset.mem_union, not_or] at hx
        rw [subst_intro t2 hx.2]
        exact typing_subst (F := []) (hL x hx.1) h2
    | app_1 _ hs1 => exact typing.app (ih1 _ hs1) h2
    | app_2 _ hs2 => exact typing.app h1 (ih2 _ hs2)
  | raise h1 ih =>
    cases hs with
    | raise_1 hs1 => exact typing.raise (ih _ hs1)
  | «catch» h1 h2 ih1 ih2 =>
    cases hs with
    | catch_2 _ hs2 => exact typing.catch h1 (ih2 _ hs2)
    | catch_val _ _ => exact h2
    | catch_exn _ hf => exact typing.app h1 (fails_to_exception hf h2)

/-- Progress: a closed well-typed term is a value, raises an exception, or reduces. -/
theorem progress_result : progress atm := by
  intro t T h
  generalize hE : ([] : env (typ atm)) = E at h
  induction h with
  | var _ hb =>
    subst hE
    exact absurd hb binds_empty_inv
  | abs L hL _ =>
    exact Or.inl (value.abs (typing_regular (typing.abs L hL)).2)
  | app h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 rfl with hv1 | ⟨e, hf1⟩ | ⟨t1', hs1⟩
    · rcases ih2 rfl with hv2 | ⟨e, hf2⟩ | ⟨t2', hs2⟩
      · cases hv1 with
        | abs hl => exact Or.inr (Or.inr ⟨_, red.beta hl hv2⟩)
      · exact Or.inr (Or.inl ⟨e, fails.app_2 hv1 hf2⟩)
      · exact Or.inr (Or.inr ⟨_, red.app_2 hv1 hs2⟩)
    · exact Or.inr (Or.inl ⟨e, fails.app_1 (typing_regular h2).2 hf1⟩)
    · exact Or.inr (Or.inr ⟨_, red.app_1 (typing_regular h2).2 hs1⟩)
  | raise _ ih =>
    subst hE
    rcases ih rfl with hv | ⟨e, hf⟩ | ⟨t1', hs⟩
    · exact Or.inr (Or.inl ⟨_, fails.raise_val hv⟩)
    · exact Or.inr (Or.inl ⟨e, fails.raise_1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, red.raise_1 hs⟩)
  | «catch» h1 _ _ ih2 =>
    subst hE
    have hl1 := (typing_regular h1).2
    rcases ih2 rfl with hv | ⟨e, hf⟩ | ⟨t2', hs⟩
    · exact Or.inr (Or.inr ⟨_, red.catch_val hl1 hv⟩)
    · exact Or.inr (Or.inr ⟨_, red.catch_exn hl1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, red.catch_2 hl1 hs⟩)

end LN.STLC_Exn
