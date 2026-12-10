/-
Charguéraud 2012, §5.3 and §6.1–§6.2: regularity, weakening, and substitution for the typing
judgment of λ→. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Core_Infrastructure.v`.

| # | Paper (section)              | Paper statement                                        | Lean                   |
| - | ---------------------------- | ------------------------------------------------------ | ---------------------- |
| 1 | typing regular (§5.3)        | E ⊢ t : T ⇒ ok E ∧ lc t                                | `typing_regular`       |
| 2 | typing weaken' (§6.1)        | E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T          | `typing_weaken_mid`    |
| 3 | typing weaken (§6.1)         | E ⊢ t : T ∧ ok (E, F) ⇒ E, F ⊢ t : T                   | `typing_weaken`        |
| 4 | typing subst' (§6.2)         | E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z → u] t : T | `typing_subst_mid`     |
| 5 | typing subst (§6.2)          | E, z : U ⊢ t : T ∧ E ⊢ u : U ⇒ E ⊢ [z → u] t : T       | `typing_subst`         |

The proofs follow the paper's: weakening and substitution are generalized with a middle
environment and proved by induction on the typing derivation; the abstraction case picks
the cofinite set `L ∪ dom (E, F, G)` (§6.1) or `L ∪ {z}` (§6.2).
-/
import LocallyNameless.Models.STLC_Core.STLC_Core_Definitions
import LocallyNameless.Models.Lambda.Lambda_Infrastructure

namespace LN.STLC_Core

open trm

/-- Typing regular (§5.3): `E ⊢ t : T ⇒ ok E ∧ lc t`. -/
theorem typing_regular {E : env typ} {t : trm} {T : typ} (h : typing E t T) : ok E ∧ lc t := by
  induction h with
  | var hok _ => exact ⟨hok, lc.var _⟩
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh L
    exact ⟨(ok_cons_inv (ih x hx).1).1, lc.abs L fun y hy => (ih y hy).2⟩
  | app _ _ ih1 ih2 => exact ⟨ih1.1, lc.app ih1.2 ih2.2⟩

/-- Typing weaken' (§6.1): `E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T`. -/
theorem typing_weaken_mid {E F G : env typ} {t : trm} {T : typ} (h : typing (E & G) t T)
    (hok : ok (E & F & G)) : typing (E & F & G) t T := by
  generalize hE' : E & G = E' at h
  induction h generalizing G with
  | var _ hb =>
    subst hE'
    exact typing.var hok (get_weaken hb hok)
  | @abs E' t T1 T2 L _ ih =>
    subst hE'
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (G := G & x ~ T1) (ok.cons hok hx.2) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hok rfl) (ih2 hok rfl)

/-- Typing weaken (§6.1): `E ⊢ t : T ∧ ok (E, F) ⇒ E, F ⊢ t : T`. -/
theorem typing_weaken {E F : env typ} {t : trm} {T : typ} (h : typing E t T)
    (hok : ok (E & F)) : typing (E & F) t T :=
  typing_weaken_mid (G := []) h hok

/-- Typing subst' (§6.2): `E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z → u] t : T`. -/
theorem typing_subst_mid {E F : env typ} {z : Atom} {U T : typ} {t u : trm}
    (h : typing (E & z ~ U & F) t T) (hu : typing E u U) :
    typing (E & F) (subst z u t) T := by
  generalize hE' : E & z ~ U & F = E' at h
  induction h generalizing F with
  | @var E' x T hok hb =>
    subst hE'
    by_cases hx : x = z
    · subst hx
      rw [get_mid hok] at hb
      cases hb
      simp only [subst, ↓reduceIte]
      exact typing_weaken hu (ok_remove hok)
    · simp only [subst, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) (by rw [← get_remove hx]; exact hb)
  | @abs E' t T1 T2 L _ ih =>
    subst hE'
    simp only [subst]
    refine typing.abs (L ∪ {z}) fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← subst_open_var t (Ne.symm hx.2) (typing_regular hu).2]
    exact ih x hx.1 (F := F & x ~ T1) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 rfl) (ih2 rfl)

/-- Typing subst (§6.2): `E, z : U ⊢ t : T ∧ E ⊢ u : U ⇒ E ⊢ [z → u] t : T`. -/
theorem typing_subst {E : env typ} {z : Atom} {U T : typ} {t u : trm}
    (h : typing (E & z ~ U) t T) (hu : typing E u U) : typing E (subst z u t) T :=
  typing_subst_mid (F := []) h hu

/-- The Rocq lemma `red_regular` (`STLC_Core_Infrastructure.v`): call-by-value reduction relates
locally closed terms. -/
theorem red_regular {e e' : trm} (h : red e e') : term e ∧ term e' :=
  cbv_regular h

end LN.STLC_Core
