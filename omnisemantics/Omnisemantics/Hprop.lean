/-
Imperative λ-calculus: heap predicates and entailment.

Lean port of `RocqDevelopments/formalmetacoq/omni/Hprop.v`.

`Empty` collides with Lean's empty type `_root_.Empty`, so the empty postcondition is
written `Omni.Empty` wherever the bare name would be ambiguous.
-/
import Omnisemantics.Syntax

namespace Omni

/-! ## Heap predicates -/

/-- A heap is a state. -/
abbrev heap : Type := state

/-- Heap predicates. -/
abbrev hprop : Type := state → Prop

/-! ## Entailment -/

/-- Heap entailment `H1 ==> H2`. -/
def himpl (H1 H2 : hprop) : Prop := ∀ h, H1 h → H2 h

@[inherit_doc] scoped infix:55 " ==> " => himpl

theorem himpl_refl (H : hprop) : H ==> H := fun _ h => h

theorem himpl_trans {H1 H2 H3 : hprop} (M1 : H1 ==> H2) (M2 : H2 ==> H3) : H1 ==> H3 :=
  fun h M => M2 h (M1 h M)

theorem himpl_antisym {H1 H2 : hprop} (M1 : H1 ==> H2) (M2 : H2 ==> H1) : H1 = H2 :=
  funext fun h => propext ⟨M1 h, M2 h⟩

/-! ## Entailment on postconditions -/

/-- Entailment on postconditions `Q1 ===> Q2`. -/
def qimpl {A : Type} (Q1 Q2 : A → hprop) : Prop := ∀ x, Q1 x ==> Q2 x

@[inherit_doc] scoped infix:55 " ===> " => qimpl

theorem qimpl_refl {A : Type} (Q : A → hprop) : Q ===> Q := fun _ => himpl_refl _

theorem qimpl_trans {A : Type} {Q1 Q2 Q3 : A → hprop} (M1 : Q1 ===> Q2) (M2 : Q2 ===> Q3) :
    Q1 ===> Q3 :=
  fun v => himpl_trans (M1 v) (M2 v)

/-! ## The always-true and always-false postconditions -/

/-- `Any` accepts every result. -/
def Any : val → state → Prop := fun _ _ => True

/-- `Empty` rejects every result. -/
def Empty : val → state → Prop := fun _ _ => False

end Omni
