/-
Charguéraud 2012, §4.5, §5.1, §5.2: reduction relations on λ-terms in locally nameless style,
with cofinite quantification and local-closure premises, and their regularity lemmas.

| #  | Paper (section)                  | Paper notation | Lean           | Regularity lemma      |
| -- | -------------------------------- | -------------- | -------------- | --------------------- |
| 1  | full β-reduction (§4.5)          | t −→ t'        | `beta`         | `beta_regular`        |
| 2  | values (§5.1)                    | value t        | `value`        | `value_regular`       |
| 3  | call-by-value reduction (§5.1)   | t −→cbv t'     | `cbv`          | `cbv_regular`         |
| 4  | parallel reduction (§5.1)        | t ⇉ t'         | `para`         | `para_regular`        |
| 5  | reflexive-transitive β (§5.2)    | t −→∗ t'       | `beta_star`    | `beta_star_regular`   |
| 6  | big-step reduction (§5.2)        | t ⇓ v          | `bigstep`      | `bigstep_regular`     |

The constructor names are the paper's rule names: beta-reduce is `beta.reduce`, cbv-app-1 is
`cbv.app_1`, and so on. The paper states only `beta regular` (§4.5); rows 2–6 are the
analogous statements, and §5.1 says parallel reduction needs no local-closure premise.
-/
import LocallyNameless.Properties

namespace LN

open trm

/-! ## Full β-reduction (§4.5) -/

inductive beta : trm → trm → Prop
  | reduce {t u : trm} : body t → lc u → beta (app (abs t) u) (t ^ u)
  | app_1 {t1 t1' t2 : trm} : beta t1 t1' → lc t2 → beta (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : lc t1 → beta t2 t2' → beta (app t1 t2) (app t1 t2')
  | abs {t t' : trm} (L : Finset Atom) :
      (∀ x ∉ L, beta (t ^ fvar x) (t' ^ fvar x)) → beta (abs t) (abs t')

/-- Beta regular (§4.5): `t −→ t' ⇒ lc t ∧ lc t'`. -/
theorem beta_regular {t t' : trm} (h : beta t t') : lc t ∧ lc t' := by
  induction h with
  | reduce hb hu => exact ⟨lc.app ((lc_abs_iff_body _).2 hb) hu, open_lc hb hu⟩
  | app_1 _ h2 ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 h1 _ ih => exact ⟨lc.app h1 ih.1, lc.app h1 ih.2⟩
  | abs L _ ih => exact ⟨lc.abs L fun x hx => (ih x hx).1, lc.abs L fun x hx => (ih x hx).2⟩

/-! ## Call-by-value reduction (§5.1) -/

inductive value : trm → Prop
  | abs {t : trm} : body t → value (abs t)

theorem value_regular {t : trm} (h : value t) : lc t := by
  cases h with
  | abs hb => exact (lc_abs_iff_body _).2 hb

inductive cbv : trm → trm → Prop
  | reduce {t u : trm} : body t → value u → cbv (app (abs t) u) (t ^ u)
  | app_1 {t1 t1' t2 : trm} : cbv t1 t1' → lc t2 → cbv (app t1 t2) (app t1' t2)
  | app_2 {t1 t2 t2' : trm} : value t1 → cbv t2 t2' → cbv (app t1 t2) (app t1 t2')

theorem cbv_regular {t t' : trm} (h : cbv t t') : lc t ∧ lc t' := by
  induction h with
  | reduce hb hu =>
    exact ⟨lc.app ((lc_abs_iff_body _).2 hb) (value_regular hu), open_lc hb (value_regular hu)⟩
  | app_1 _ h2 ih => exact ⟨lc.app ih.1 h2, lc.app ih.2 h2⟩
  | app_2 h1 _ ih => exact ⟨lc.app (value_regular h1) ih.1, lc.app (value_regular h1) ih.2⟩

/-! ## Parallel reduction (§5.1) -/

inductive para : trm → trm → Prop
  | var (x : Atom) : para (fvar x) (fvar x)
  | reduce {t1 t1' t2 t2' : trm} (L : Finset Atom) :
      (∀ x ∉ L, para (t1 ^ fvar x) (t1' ^ fvar x)) → para t2 t2' →
      para (app (abs t1) t2) (t1' ^ t2')
  | abs {t t' : trm} (L : Finset Atom) :
      (∀ x ∉ L, para (t ^ fvar x) (t' ^ fvar x)) → para (abs t) (abs t')
  | app {t1 t1' t2 t2' : trm} : para t1 t1' → para t2 t2' → para (app t1 t2) (app t1' t2')

theorem para_regular {t t' : trm} (h : para t t') : lc t ∧ lc t' := by
  induction h with
  | var x => exact ⟨lc.var x, lc.var x⟩
  | reduce L _ _ ih1 ih2 =>
    exact ⟨lc.app (lc.abs L fun x hx => (ih1 x hx).1) ih2.1,
      open_lc ⟨L, fun x hx => (ih1 x hx).2⟩ ih2.2⟩
  | abs L _ ih => exact ⟨lc.abs L fun x hx => (ih x hx).1, lc.abs L fun x hx => (ih x hx).2⟩
  | app _ _ ih1 ih2 => exact ⟨lc.app ih1.1 ih2.1, lc.app ih1.2 ih2.2⟩

/-! ## Multiple-step reductions (§5.2) -/

inductive beta_star : trm → trm → Prop
  | refl {t : trm} : lc t → beta_star t t
  | head {t t' t'' : trm} : beta t t' → beta_star t' t'' → beta_star t t''

theorem beta_star_regular {t t' : trm} (h : beta_star t t') : lc t ∧ lc t' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | head h1 _ ih => exact ⟨(beta_regular h1).1, ih.2⟩

inductive bigstep : trm → trm → Prop
  | val {v : trm} : value v → bigstep v v
  | app {t1 t2 t3 v2 v3 : trm} :
      bigstep t1 (abs t3) → bigstep t2 v2 → bigstep (t3 ^ v2) v3 → bigstep (app t1 t2) v3

theorem bigstep_regular {t v : trm} (h : bigstep t v) : lc t ∧ value v := by
  induction h with
  | val hv => exact ⟨value_regular hv, hv⟩
  | app _ _ _ ih1 ih2 ih3 => exact ⟨lc.app ih1.1 ih2.1, ih3.2⟩

end LN
