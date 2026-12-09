/-
Charguéraud 2012, §6.3–§6.4: type soundness of λ→ for call-by-value reduction.
Arthur's counterpart is `ln/STLC_Core_Soundness.v`.

| # | Paper (section)              | Paper statement                                        | Lean                   |
| - | ---------------------------- | ------------------------------------------------------ | ---------------------- |
| 1 | preservation (§6.3)          | E ⊢ t : T ∧ t −→cbv t' ⇒ E ⊢ t' : T                    | `preservation`         |
| 2 | progress (§6.4)              | ∅ ⊢ t : T ⇒ value t ∨ ∃ t', t −→cbv t'                 | `progress`             |

Preservation rewrites `t3^v2` to `[x → v2](t3^x)` with `subst_intro` for a fresh `x` (§6.3).
-/
import LocallyNameless.Models.STLC_Core.STLC_Core_Infrastructure

namespace LN

open trm

/-- Preservation (§6.3): `E ⊢ t : T ∧ t −→cbv t' ⇒ E ⊢ t' : T`. -/
theorem preservation {E : env typ} {t t' : trm} {T : typ} (h : typing E t T) (hs : cbv t t') :
    typing E t' T := by
  induction h generalizing t' with
  | var _ _ => cases hs
  | abs _ _ _ => cases hs
  | @app E t1 t2 T1 T2 h1 h2 ih1 ih2 =>
    cases hs with
    | @reduce t3 _ _ _ =>
      cases h1 with
      | abs L hL =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t3)
        simp only [Finset.mem_union, not_or] at hx
        rw [subst_intro t2 hx.2]
        exact typing_subst (hL x hx.1) h2
    | app_1 hs1 _ => exact typing.app (ih1 hs1) h2
    | app_2 _ hs2 => exact typing.app h1 (ih2 hs2)

/-- Progress (§6.4): `∅ ⊢ t : T ⇒ value t ∨ ∃ t', t −→cbv t'`. -/
theorem progress {t : trm} {T : typ} (h : typing [] t T) : value t ∨ ∃ t', cbv t t' := by
  generalize hE : ([] : env typ) = E at h
  induction h with
  | var _ hb =>
    subst hE
    cases hb
  | abs L hL _ =>
    exact Or.inl (value.abs ((lc_abs_iff_body _).1 (typing_regular (typing.abs L hL)).2))
  | app h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 rfl with hv1 | ⟨t1', hs1⟩
    · rcases ih2 rfl with hv2 | ⟨t2', hs2⟩
      · cases hv1 with
        | abs hb => exact Or.inr ⟨_, cbv.reduce hb hv2⟩
      · exact Or.inr ⟨_, cbv.app_2 hv1 hs2⟩
    · exact Or.inr ⟨_, cbv.app_1 hs1 (typing_regular h2).2⟩

end LN
