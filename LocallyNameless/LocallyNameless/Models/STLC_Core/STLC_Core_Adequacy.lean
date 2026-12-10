/-
Adequacy of the cofinite quantification: local closure, values, call-by-value reduction, and
typing of λ→ defined with the exists-fresh quantification are equivalent to the cofinite
definitions of `Lambda_Definitions.lean` and `STLC_Core_Definitions.lean` (paper §3.3, §6.7).
The counterpart in Charguéraud's Rocq development is `ln/STLC_Core_Adequacy.v` (Aydemir and Charguéraud, July 2007).

| #  | Rocq                   | Lean                     | Note                                       |
| -- | ---------------------- | ------------------------ | ------------------------------------------ |
| 1  | `eterm` (inductive)    | `eterm`                  |                                            |
| 2  | `etyping` (inductive)  | `etyping`                |                                            |
| 3  | `evalue` (inductive)   | `evalue`                 |                                            |
| 4  | `ered` (inductive)     | `ered`                   |                                            |
| 5  | `epreservation` (def)  | `epreservation`          | the Rocq file states it only; proved here as `epreservation_holds` |
| 6  | `eprogress` (def)      | `eprogress`              | the Rocq file states it only; proved here as `eprogress_holds` |
| 7  | `term_rename`          | `term_rename`            |                                            |
| 8  | `typing_rename`        | `typing_rename`          |                                            |
| 9  | `term_to_eterm`        | `term_to_eterm`          |                                            |
| 10 | `eterm_to_term`        | `eterm_to_term`          |                                            |
| 11 | `value_to_evalue`      | `value_to_evalue`        |                                            |
| 12 | `evalue_to_value`      | `evalue_to_value`        |                                            |
| 13 | `red_to_ered`          | `red_to_ered`            | the Rocq `red` is `cbv`                    |
| 14 | `ered_to_red`          | `ered_to_red`            |                                            |
| 15 | `typing_to_etyping`    | `typing_to_etyping`      |                                            |
| 16 | `etyping_to_typing`    | `etyping_to_typing`      |                                            |

The Rocq `term` and `red` are `term` and `red` (`abbrev`s of the paper's `lc` and `cbv`), and the Rocq `t ^^ u` and `t ^ x` are `t ^ u` and
`t ^ fvar x`. The direction cofinite ⇒ exists-fresh picks one atom outside the cofinite set;
the converse uses a renaming lemma (`term_rename`, `typing_rename`): a derivation for one fresh
name `x` gives one for every fresh `y`, by `subst_intro` and the substitution lemma (§6.7).
-/
import LocallyNameless.Models.STLC_Core.STLC_Core_Soundness

namespace LN.STLC_Core

open trm

/-! ## Definitions with the exists-fresh quantification -/

/-- Local closure with the exists-fresh rule for abstractions. -/
inductive eterm : trm → Prop
  | var (x : Atom) : eterm (fvar x)
  | abs {t1 : trm} (x : Atom) : x ∉ fv t1 → eterm (t1 ^ fvar x) → eterm (abs t1)
  | app {t1 t2 : trm} : eterm t1 → eterm t2 → eterm (app t1 t2)

/-- `E ⊢ t : T` with the exists-fresh rule for abstractions. -/
inductive etyping : env typ → trm → typ → Prop
  | var {E : env typ} {x : Atom} {T : typ} : ok E → binds x T E → etyping E (fvar x) T
  | abs {E : env typ} {t1 : trm} {U T : typ} (x : Atom) :
      x ∉ dom E ∪ fv t1 → etyping (E & x ~ U) (t1 ^ fvar x) T → etyping E (abs t1) (typ.arrow U T)
  | app {E : env typ} {t1 t2 : trm} {S T : typ} :
      etyping E t1 (typ.arrow S T) → etyping E t2 S → etyping E (app t1 t2) T

/-- Values (abstractions) over `eterm`. -/
inductive evalue : trm → Prop
  | abs {t1 : trm} : eterm (abs t1) → evalue (abs t1)

/-- One call-by-value step over `eterm` and `evalue`. -/
inductive ered : trm → trm → Prop
  | beta {t1 t2 : trm} : eterm (abs t1) → evalue t2 → ered (app (abs t1) t2) (t1 ^ t2)
  | app_1 {t1 t1' t2 : trm} : eterm t2 → ered t1 t1' → ered (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : evalue t1 → ered t2 t2' → ered (app t1 t2) (app t1 t2')

/-- Preservation stated over `etyping` and `ered`. -/
def epreservation : Prop :=
  ∀ E t t' T, etyping E t T → ered t t' → etyping E t' T

/-- Progress stated over `etyping`, `evalue` and `ered`. -/
def eprogress : Prop :=
  ∀ t T, etyping [] t T → evalue t ∨ ∃ t', ered t t'

/-! ## Renaming lemmas -/

/-- `lc (t^x) ∧ x # t ∧ y # t ⇒ lc (t^y)`. -/
theorem term_rename {x y : Atom} {t : trm} (h : lc (t ^ fvar x)) (hx : x ∉ fv t)
    (_hy : y ∉ fv t) : lc (t ^ fvar y) := by
  rw [subst_intro (fvar y) hx]
  exact subst_lc h (lc.var y)

/-- `E, x : U ⊢ t^x : T ∧ x # (E, t) ∧ y # (E, t) ⇒ E, y : U ⊢ t^y : T`. -/
theorem typing_rename {x y : Atom} {E : env typ} {t : trm} {U T : typ}
    (h : typing (E & x ~ U) (t ^ fvar x) T) (hx : x ∉ dom E ∪ fv t) (hy : y ∉ dom E ∪ fv t) :
    typing (E & y ~ U) (t ^ fvar y) T := by
  by_cases hxy : x = y
  · subst hxy
    exact h
  simp only [Finset.mem_union, not_or] at hx hy
  have hE : ok E := (ok_cons_inv (typing_regular h).1).1
  have hok : ok (E & y ~ U & x ~ U) :=
    ok_push (ok_push hE hy.1) (by simp [hxy, hx.1])
  have hw : typing (E & y ~ U & x ~ U) (t ^ fvar x) T :=
    typing_weaken_mid (F := y ~ U) (G := x ~ U) h hok
  rw [subst_intro (fvar y) hx.2]
  exact typing_subst hw (typing.var (ok.cons hE hy.1) (by simp))

/-! ## Equivalence of `lc` and `eterm` -/

theorem term_to_eterm {t : trm} (h : lc t) : eterm t := by
  induction h with
  | var x => exact eterm.var x
  | app _ _ ih1 ih2 => exact eterm.app ih1 ih2
  | @abs t L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t)
    simp only [Finset.mem_union, not_or] at hx
    exact eterm.abs x hx.2 (ih x hx.1)

theorem eterm_to_term {t : trm} (h : eterm t) : lc t := by
  induction h with
  | var x => exact lc.var x
  | app _ _ ih1 ih2 => exact lc.app ih1 ih2
  | @abs t1 x hx _ ih => exact lc.abs (fv t1) fun y hy => term_rename ih hx hy

/-! ## Equivalence of `value` and `evalue` -/

theorem value_to_evalue {t : trm} (h : value t) : evalue t := by
  cases h with
  | abs hb => exact evalue.abs (term_to_eterm ((lc_abs_iff_body _).2 hb))

theorem evalue_to_value {t : trm} (h : evalue t) : value t := by
  cases h with
  | abs he => exact value.abs ((lc_abs_iff_body _).1 (eterm_to_term he))

/-! ## Equivalence of `cbv` and `ered` -/

theorem red_to_ered {t t' : trm} (h : cbv t t') : ered t t' := by
  induction h with
  | reduce hb hv => exact ered.beta (term_to_eterm ((lc_abs_iff_body _).2 hb)) (value_to_evalue hv)
  | app_1 _ h2 ih => exact ered.app_1 (term_to_eterm h2) ih
  | app_2 hv _ ih => exact ered.app_2 (value_to_evalue hv) ih

theorem ered_to_red {t t' : trm} (h : ered t t') : cbv t t' := by
  induction h with
  | beta he hv => exact cbv.reduce ((lc_abs_iff_body _).1 (eterm_to_term he)) (evalue_to_value hv)
  | app_1 h2 _ ih => exact cbv.app_1 ih (eterm_to_term h2)
  | app_2 hv _ ih => exact cbv.app_2 (evalue_to_value hv) ih

/-! ## Equivalence of `typing` and `etyping` -/

theorem typing_to_etyping {E : env typ} {t : trm} {T : typ} (h : typing E t T) :
    etyping E t T := by
  induction h with
  | var hok hb => exact etyping.var hok hb
  | app _ _ ih1 ih2 => exact etyping.app ih1 ih2
  | @abs E t T1 T2 L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh (L ∪ (dom E ∪ fv t))
    simp only [Finset.mem_union, not_or] at hx
    exact etyping.abs x (by simp only [Finset.mem_union, not_or]; exact hx.2) (ih x hx.1)

theorem etyping_to_typing {E : env typ} {t : trm} {T : typ} (h : etyping E t T) :
    typing E t T := by
  induction h with
  | var hok hb => exact typing.var hok hb
  | app _ _ ih1 ih2 => exact typing.app ih1 ih2
  | @abs E t1 U T x hx _ ih =>
    exact typing.abs (dom E ∪ fv t1) fun y hy => typing_rename ih hx hy

/-! ## The exists-fresh statements hold -/

theorem epreservation_holds : epreservation := fun _ _ _ _ ht hs =>
  typing_to_etyping (preservation_result _ _ _ _ (etyping_to_typing ht) (ered_to_red hs))

theorem eprogress_holds : eprogress := fun _ _ ht =>
  (progress_result _ _ (etyping_to_typing ht)).imp value_to_evalue
    fun ⟨t', hs⟩ => ⟨t', red_to_ered hs⟩

end LN.STLC_Core
