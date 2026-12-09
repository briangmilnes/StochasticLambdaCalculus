/-
Safety for the simply-typed λ-calculus with references: the lemmas shared by Arthur's
small-step and omni-semantics soundness proofs. Arthur's counterpart is
`ln/STLC_Ref_Soundness_Common.v` (Charguéraud, Dec 2023).

| # | Arthur (Rocq)          | Lean                   | Statement |
| - | ---------------------- | ---------------------- | --------- |
| 1 | `typing_weaken`        | `typing_weaken`        | E, G ! Y ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ! Y ⊢ t : T |
| 2 | `typing_subst`         | `typing_subst`         | E, z : U, F ! Y ⊢ t : T ∧ E ! Y ⊢ u : U ⇒ E, F ! Y ⊢ [z ~> u] t : T |
| 3 | `typing_stability`     | `typing_stability`     | E ! Y ⊢ t : T ∧ extends Y Y' ⇒ E ! Y' ⊢ t : T |
| 4 | `sto_typing_push`      | `sto_typing_push`      | Y ⊨ mu ∧ value t ∧ ∅ ! Y ⊢ t : T ∧ l # mu ∧ l # Y ⇒ Y, l : T ⊨ mu, l ↦ t |

TLC's `extends` (`LibEnv.v`) is not yet in `LibEnv.lean`; the `HOIST` section below defines it
and the two facts used here. `extends` is a Lean keyword, so the definition is `«extends»`.
-/
import LocallyNameless.Models.STLC_Ref.STLC_Ref_Infrastructure

/-! ## HOIST: to LibEnv.lean -/

namespace LN

variable {A : Type}

/-- TLC `extends E F`: every binding of `E` is a binding of `F`. -/
def «extends» (E F : env A) : Prop := ∀ x v, binds x v E → binds x v F

/-- TLC `extends_refl`. -/
theorem extends_refl (E : env A) : «extends» E E := fun _ _ h => h

/-- TLC `extends_push`: pushing a fresh name extends an environment. -/
theorem extends_push {E : env A} {x : Atom} (v : A) (hx : x ∉ dom E) :
    «extends» E (E & x ~ v) :=
  fun _ _ h => binds_push_neq h fun e => hx (e ▸ binds_dom h)

end LN

namespace LN.STLC_Ref

open trm

/-- Typing is preserved by weakening. -/
theorem typing_weaken {E F G : env typ} {Y : phi} {t : trm} {T : typ}
    (h : typing (E & G) Y t T) (hok : ok (E & F & G)) : typing (E & F & G) Y t T := by
  generalize hE' : E & G = E' at h
  induction h generalizing G with
  | var _ hb =>
    subst hE'
    exact typing.var hok (binds_weaken hb hok)
  | @abs E' Y U T t L _ ih =>
    subst hE'
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (G := G & x ~ U) (ok_push hok hx.2) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hok rfl) (ih2 hok rfl)
  | unit _ =>
    subst hE'
    exact typing.unit hok
  | int _ =>
    subst hE'
    exact typing.int hok
  | loc _ hb =>
    subst hE'
    exact typing.loc hok hb
  | ref _ ih =>
    subst hE'
    exact typing.ref (ih hok rfl)
  | get _ ih =>
    subst hE'
    exact typing.get (ih hok rfl)
  | set _ _ ih1 ih2 =>
    subst hE'
    exact typing.set (ih1 hok rfl) (ih2 hok rfl)
  | rand _ ih =>
    subst hE'
    exact typing.rand (ih hok rfl)

/-- Typing is preserved by substitution. -/
theorem typing_subst {E F : env typ} {Y : phi} {t : trm} {T : typ} {z : Atom} {u : trm}
    {U : typ} (h : typing (E & z ~ U & F) Y t T) (hu : typing E Y u U) :
    typing (E & F) Y (subst z u t) T := by
  generalize hE' : E & z ~ U & F = E' at h
  induction h generalizing F with
  | @var E' Y x T hok hb =>
    subst hE'
    by_cases hx : x = z
    · subst hx
      cases binds_functional hb (binds_mid hok)
      simp only [subst, ↓reduceIte]
      exact typing_weaken (E := E) (F := F) (G := []) hu (ok_remove (E := E) (F := F) hok)
    · simp only [subst, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) (by unfold binds; rw [← get_remove hx]; exact hb)
  | @abs E' Y U' T t L _ ih =>
    subst hE'
    simp only [subst]
    refine typing.abs (L ∪ {z}) fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [subst_open_var t hx.2 (typing_regular hu).2]
    exact ih x hx.1 (F := F & x ~ U') hu rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hu rfl) (ih2 hu rfl)
  | unit hok =>
    subst hE'
    exact typing.unit (ok_remove hok)
  | int hok =>
    subst hE'
    exact typing.int (ok_remove hok)
  | loc hok hb =>
    subst hE'
    exact typing.loc (ok_remove hok) hb
  | ref _ ih =>
    subst hE'
    exact typing.ref (ih hu rfl)
  | get _ ih =>
    subst hE'
    exact typing.get (ih hu rfl)
  | set _ _ ih1 ih2 =>
    subst hE'
    exact typing.set (ih1 hu rfl) (ih2 hu rfl)
  | rand _ ih =>
    subst hE'
    exact typing.rand (ih hu rfl)

/-- Typing is preserved by an extension of the store typing. -/
theorem typing_stability {E : env typ} {Y Y' : phi} {t : trm} {T : typ}
    (h : typing E Y t T) (hext : «extends» Y Y') : typing E Y' t T := by
  induction h with
  | var hok hb => exact typing.var hok hb
  | abs L _ ih => exact typing.abs L fun x hx => ih x hx hext
  | app _ _ ih1 ih2 => exact typing.app (ih1 hext) (ih2 hext)
  | unit hok => exact typing.unit hok
  | int hok => exact typing.int hok
  | loc hok hb => exact typing.loc hok (hext _ _ hb)
  | ref _ ih => exact typing.ref (ih hext)
  | get _ ih => exact typing.get (ih hext)
  | set _ _ ih1 ih2 => exact typing.set (ih1 hext) (ih2 hext)
  | rand _ ih => exact typing.rand (ih hext)

/-- Store typing is preserved by the allocation of a well-typed value at a fresh location. -/
theorem sto_typing_push {Y : phi} {mu : sto} {l : loc} {t : trm} {T : typ}
    (hs : sto_typing Y mu) (hv : value t) (ht : typing [] Y t T)
    (hlmu : l ∉ dom mu) (hlY : l ∉ dom Y) : sto_typing (Y & l ~ T) (mu & l ~ t) := by
  obtain ⟨hok, hdom, hmap⟩ := hs
  have hext := extends_push T hlY
  refine ⟨sto_ok.push hok (value_regular hv), fun l0 h0 => ?_, fun l' T' hb => ?_⟩
  · simp only [concat_single, dom_cons, Finset.mem_insert, not_or] at h0 ⊢
    exact ⟨h0.1, hdom l0 h0.2⟩
  · rcases binds_push_inv hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · exact ⟨t, hv, binds_push_eq _ _ _, typing_stability ht hext⟩
    · obtain ⟨t', hv', hb', ht'⟩ := hmap l' T' hb
      exact ⟨t', hv', binds_push_neq hb' hne, typing_stability ht' hext⟩

end LN.STLC_Ref
