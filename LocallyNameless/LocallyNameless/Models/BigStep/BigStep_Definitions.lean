/-
Charguéraud 2012, §5.2: big-step reduction on λ-terms in locally nameless style, and its
regularity lemma. Arthur's counterpart is `ln/BigStep_Definitions.v`.

| #  | Paper (section)                  | Paper notation | Lean           | Regularity lemma      |
| -- | -------------------------------- | -------------- | -------------- | --------------------- |
| 1  | big-step reduction (§5.2)        | t ⇓ v          | `bigstep`      | `bigstep_regular`     |

The paper states only `beta regular` (§4.5); row 1 is the analogous statement.
-/
import LocallyNameless.Models.Lambda.Lambda_Infrastructure

namespace LN

open trm

inductive bigstep : trm → trm → Prop
  | val {v : trm} : value v → bigstep v v
  | app {t1 t2 t3 v2 v3 : trm} :
      bigstep t1 (abs t3) → bigstep t2 v2 → bigstep (t3 ^ v2) v3 → bigstep (app t1 t2) v3

theorem bigstep_regular {t v : trm} (h : bigstep t v) : lc t ∧ value v := by
  induction h with
  | val hv => exact ⟨value_regular hv, hv⟩
  | app _ _ _ ih1 ih2 ih3 => exact ⟨lc.app ih1.1 ih2.1, ih3.2⟩

end LN
