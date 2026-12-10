/-
Type preservation of λ→ for full β-reduction, including reduction under binders.
The counterpart in Charguéraud's Rocq development is `ln/STLC_Core_FullBeta.v` (Aydemir and Charguéraud, July 2007).

| # | Rocq                                | Lean                                | Note                              |
| - | ----------------------------------- | ----------------------------------- | --------------------------------- |
| 1 | `fullred` (inductive)               | `beta` (`Lambda_Definitions`)       | same four rules; not redefined    |
| 2 | `fullred_regular`                   | `beta_regular` (`Lambda_Infrastructure`) | already proved; not restated |
| 3 | `preservation_for_full_reduction`   | `preservation_for_full_reduction`   |                                   |

The Rocq `fullred` is rule for rule the paper's full β-reduction (§4.5), which
`Lambda_Definitions.lean` already defines as `beta`; this file uses `beta`.
The abstraction case uses `apply_fresh typing.abs`, whose gathered set contains `L` and `L'`, the
typing rule's and the reduction rule's sets; the β case rewrites `t^u` to `[x → u](t^x)` with `subst_intro`, as in
`preservation` (§6.3).
-/
import LocallyNameless.Models.STLC_Core.STLC_Core_Infrastructure

namespace LN.STLC_Core

open trm

/-- Preservation for full β: `E ⊢ t : T ∧ t −→β t' ⇒ E ⊢ t' : T`. -/
theorem preservation_for_full_reduction {E : env typ} {t t' : trm} {T : typ}
    (h : typing E t T) (hs : beta t t') : typing E t' T := by
  induction h generalizing t' with
  | var _ _ => cases hs
  | abs L _ ih =>
    cases hs with
    | abs L' hL' =>
      apply_fresh typing.abs as x
      exact ih x (by notin_solve) (hL' x (by notin_solve))
  | @app E t1 t2 T1 T2 h1 h2 ih1 ih2 =>
    cases hs with
    | @reduce t3 _ _ _ =>
      cases h1 with
      | abs L hL =>
        pick_fresh x
        rw [subst_intro (x := x) t2 (by notin_solve)]
        exact typing_subst (hL x (by notin_solve)) h2
    | app_1 hs1 _ => exact typing.app (ih1 hs1) h2
    | app_2 _ hs2 => exact typing.app h1 (ih2 hs2)

end LN.STLC_Core
