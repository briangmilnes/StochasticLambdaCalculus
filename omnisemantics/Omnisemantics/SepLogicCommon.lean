/-
Imperative λ-calculus: separation-logic heap predicates.

Lean port of `RocqDevelopments/formalmetacoq/omni/SepLogicCommon.v` (Arthur Charguéraud).

Correspondence with the Rocq file:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `hempty`, `hsingle`, `hstar`, `hexists`, `hforall`, `hpure`, `hwand`, `qwand` | same names | `hexists` and `hforall` quantify over `Sort u`, so `hpure P` can quantify over a proof of `P : Prop`, as in Rocq |
| 2 | notations `\[]`, `\[P]`, `p ~~> v`, `H1 \* H2`, `Q \*+ H`, `\exists x, H`, `\forall x, H`, `H1 \-* H2`, `Q1 \--* Q2` (scope `hprop_scope`) | the same notations, scoped in `Omni.SepLogic` (`open SepLogic`) | Lean precedences: `~~>` 70, `\*` 65 (right), `\*+` 64, `\-*` and `\--*` 62 (right), `==>` 55; they give the Rocq parses |
| 3 | `Hint Rewrite union_assoc union_empty_l union_empty_r : fmap`, `Hint Extern` for heap equalities | none | the proofs use `Fmap.union_assoc` etc. explicitly; `LibSepFmap.lean` has `rew_fmap` and `fmap_eq` |
| 4 | `Hint Resolve`, `Hint Rewrite`, `Hint Extern` for disjointness (`jauto_set`) | none | `LibSepFmap.lean` has `rew_disjoint` and `fmap_disjoint` |
| 5 | TLC `neutral_r_of_comm_neutral_l` in `hstar_hempty_r` | direct proof from `hstar_comm` and `hstar_hempty_l` | |
| 6 | `Hint Rewrite hstar_assoc hstar_hempty_l hstar_hempty_r : hstar` | the `simp only` set of `xsimpl` | |
| 7 | tactics `xsimpl`, `xchange` | tactics `xsimpl`, `xchange`, and the step tactics `xsimpl_intro`, `xsimpl_step` | same strategy: normalize with `hstar_assoc`, `hstar_hempty_l`, `hstar_hempty_r`, then cancel components that are syntactically equal, as Rocq's `match goal` does; `xchange M` applies `xchange_lemma M` and runs `xsimpl` on the premise `H ==> H1 \* H2` |
| 8a | `rewrite hstar_comm; apply himpl_frame_r` (resp. `_l`) inside `xsimpl` | lemmas `xsimpl_comm_frame_r`, `xsimpl_comm_frame_l` | added; the two rewrite-then-frame steps as lemmas |
| 8 | `Arguments hwand_cancel : clear implicits` | `hwand_cancel (H1 H2 : hprop)` with explicit arguments | |
| 9 | `prop_ext` | `propext` | |
-/
import Omnisemantics.Hprop

namespace Omni

open Fmap

universe u

/-! ## Core heap predicates -/

/-- The empty heap predicate. -/
def hempty : hprop := fun h => h = Fmap.empty

/-- The singleton heap predicate `p ~~> v`. -/
def hsingle (p : loc) (v : val) : hprop := fun h => h = Fmap.single p v

/-- Separating conjunction. -/
def hstar (H1 H2 : hprop) : hprop :=
  fun h => ∃ h1 h2, H1 h1 ∧ H2 h2 ∧ Fmap.disjoint h1 h2 ∧ h = Fmap.union h1 h2

/-- Existential quantification on heap predicates. -/
def hexists {A : Sort u} (J : A → hprop) : hprop := fun h => ∃ x, J x h

/-- Universal quantification on heap predicates. -/
def hforall {A : Sort u} (J : A → hprop) : hprop := fun h => ∀ x, J x h

/-- A pure fact, encoded as `\exists (p : P), \[]`. -/
def hpure (P : Prop) : hprop := hexists fun (_ : P) => hempty

namespace SepLogic

@[inherit_doc] scoped notation "\\[]" => hempty
@[inherit_doc] scoped notation "\\[" P "]" => hpure P
@[inherit_doc] scoped infix:70 " ~~> " => hsingle
@[inherit_doc] scoped infixr:65 " \\* " => hstar
/-- `Q \*+ H` extends the postcondition `Q` with `H`. -/
scoped notation:64 Q:64 " \\*+ " H:65 => fun x => hstar (Q x) H
/-- `\exists x, H` -/
scoped notation3 "\\exists "(...)", "r:(scoped J => hexists J) => r
/-- `\forall x, H` -/
scoped notation3 "\\forall "(...)", "r:(scoped J => hforall J) => r

end SepLogic

open SepLogic

/-- Magic wand. -/
def hwand (H1 H2 : hprop) : hprop := \exists H0, H0 \* \[H1 \* H0 ==> H2]

namespace SepLogic
@[inherit_doc] scoped infixr:62 " \\-* " => hwand
end SepLogic

/-- Magic wand on postconditions. -/
def qwand (Q1 Q2 : val → hprop) : hprop := \forall v, Q1 v \-* Q2 v

namespace SepLogic
@[inherit_doc] scoped infixr:62 " \\--* " => qwand
end SepLogic

/-! ## Properties of `hstar` -/

theorem hstar_intro {H1 H2 : hprop} {h1 h2 : heap} (M1 : H1 h1) (M2 : H2 h2)
    (D : Fmap.disjoint h1 h2) : (H1 \* H2) (Fmap.union h1 h2) :=
  ⟨h1, h2, M1, M2, D, rfl⟩

theorem hstar_comm (H1 H2 : hprop) : H1 \* H2 = H2 \* H1 := by
  apply himpl_antisym
  · rintro h ⟨h1, h2, M1, M2, D, U⟩
    rw [union_comm_of_disjoint _ _ D] at U
    exact ⟨h2, h1, M2, M1, disjoint_sym D, U⟩
  · rintro h ⟨h1, h2, M1, M2, D, U⟩
    rw [union_comm_of_disjoint _ _ D] at U
    exact ⟨h2, h1, M2, M1, disjoint_sym D, U⟩

theorem hstar_assoc (H1 H2 H3 : hprop) : (H1 \* H2) \* H3 = H1 \* (H2 \* H3) := by
  apply himpl_antisym
  · rintro h ⟨h', h3, ⟨h1, h2, M3, M4, D', rfl⟩, M2, D, rfl⟩
    rw [disjoint_union_eq_l] at D
    refine ⟨h1, union h2 h3, M3, hstar_intro M4 M2 (disjoint_sym D.2), ?_,
      union_assoc h1 h2 h3⟩
    rw [disjoint_union_eq_r]
    exact ⟨D', disjoint_sym D.1⟩
  · rintro h ⟨h1, h', M1, ⟨h2, h3, M3, M4, D', rfl⟩, D, rfl⟩
    rw [disjoint_union_eq_r] at D
    refine ⟨union h1 h2, h3, hstar_intro M1 M3 D.1, M4, ?_, (union_assoc h1 h2 h3).symm⟩
    rw [disjoint_union_eq_l]
    exact ⟨disjoint_sym D.2, disjoint_sym D'⟩

theorem hstar_hempty_l (H : hprop) : \[] \* H = H := by
  apply himpl_antisym
  · rintro h ⟨h1, h2, M1, M2, _, rfl⟩
    rw [show h1 = Fmap.empty from M1, union_empty_l]
    exact M2
  · intro h M
    exact ⟨Fmap.empty, h, rfl, M, disjoint_empty_l h, (union_empty_l h).symm⟩

theorem hstar_hexists {A : Sort u} (J : A → hprop) (H : hprop) :
    hexists J \* H = hexists fun x => J x \* H := by
  apply himpl_antisym
  · rintro h ⟨h1, h2, ⟨x, M1⟩, M2, D, U⟩
    exact ⟨x, h1, h2, M1, M2, D, U⟩
  · rintro h ⟨x, h1, h2, M1, M2, D, U⟩
    exact ⟨h1, h2, ⟨x, M1⟩, M2, D, U⟩

theorem hstar_hforall (H : hprop) {A : Sort u} (J : A → hprop) :
    hforall J \* H ==> hforall (J \*+ H) := by
  rintro h ⟨h1, h2, M1, M2, D, U⟩ x
  exact ⟨h1, h2, M1 x, M2, D, U⟩

theorem himpl_frame_l (H2 : hprop) {H1 H1' : hprop} (W : H1 ==> H1') :
    H1 \* H2 ==> H1' \* H2 := by
  rintro h ⟨h1, h2, M1, M2, D, U⟩
  exact ⟨h1, h2, W h1 M1, M2, D, U⟩

/-! Additional, symmetric results, useful for tactics. -/

theorem hstar_hempty_r (H : hprop) : H \* \[] = H := by
  rw [hstar_comm, hstar_hempty_l]

theorem himpl_frame_r (H1 : hprop) {H2 H2' : hprop} (M : H2 ==> H2') :
    H1 \* H2 ==> H1 \* H2' := by
  rw [hstar_comm H1 H2, hstar_comm H1 H2']
  exact himpl_frame_l H1 M

/-! ## Properties of `hpure` -/

theorem hstar_hpure_l (P : Prop) (H : hprop) (h : heap) : (\[P] \* H) h = (P ∧ H h) := by
  unfold hpure
  rw [hstar_hexists]
  simp only [hstar_hempty_l]
  exact propext ⟨fun ⟨p, M⟩ => ⟨p, M⟩, fun ⟨p, M⟩ => ⟨p, M⟩⟩

theorem himpl_hstar_hpure_r {P : Prop} {H H' : hprop} (HP : P) (W : H ==> H') :
    H ==> \[P] \* H' := by
  intro h K
  rw [hstar_hpure_l]
  exact ⟨HP, W h K⟩

theorem himpl_hstar_hpure_l {P : Prop} {H H' : hprop} (W : P → H ==> H') :
    \[P] \* H ==> H' := by
  intro h Hh
  rw [hstar_hpure_l] at Hh
  exact W Hh.1 h Hh.2

/-! ## Properties of `hexists` -/

theorem himpl_hexists_l {A : Sort u} {H : hprop} {J : A → hprop} (W : ∀ x, J x ==> H) :
    hexists J ==> H := by
  rintro h ⟨x, Hh⟩
  exact W x h Hh

theorem himpl_hexists_r {A : Sort u} (x : A) {H : hprop} {J : A → hprop} (W : H ==> J x) :
    H ==> hexists J :=
  fun h Hh => ⟨x, W h Hh⟩

theorem himpl_hexists {A : Type} {J1 J2 : A → hprop} (W : J1 ===> J2) :
    hexists J1 ==> hexists J2 :=
  himpl_hexists_l fun x => himpl_hexists_r x (W x)

/-! ## Properties of `hforall` -/

theorem himpl_hforall_r {A : Sort u} {J : A → hprop} {H : hprop} (M : ∀ x, H ==> J x) :
    H ==> hforall J :=
  fun h Hh x => M x h Hh

theorem himpl_hforall_l {A : Sort u} (x : A) {J : A → hprop} {H : hprop} (M : J x ==> H) :
    hforall J ==> H :=
  fun h Hh => M h (Hh x)

theorem himpl_hforall {A : Type} {J1 J2 : A → hprop} (W : J1 ===> J2) :
    hforall J1 ==> hforall J2 :=
  himpl_hforall_r fun x => himpl_hforall_l x (W x)

/-! ## Basic tactics for simplifying entailments -/

open Lean Meta Elab Tactic in
/-- Introduce the result value when the goal is an entailment on postconditions
`Q1 ===> Q2`, and do nothing otherwise (Rocq: `match goal with |- _ ===> _ => intros ?`). -/
elab "xsimpl_intro" : tactic => do
  let target ← whnfR (← getMainTarget)
  if target.isAppOf ``qimpl then
    evalTactic (← `(tactic| intro _))

/-- `rewrite hstar_comm; apply himpl_frame_r`, for the shape `_ \* H ==> H \* _`. -/
theorem xsimpl_comm_frame_r {H1 H2 H2' : hprop} (M : H2 ==> H2') : H2 \* H1 ==> H1 \* H2' := by
  rw [hstar_comm]; exact himpl_frame_r H1 M

/-- `rewrite hstar_comm; apply himpl_frame_l`, for the shape `H \* _ ==> _ \* H`. -/
theorem xsimpl_comm_frame_l {H1 H1' H2 : hprop} (M : H1 ==> H1') : H2 \* H1 ==> H1' \* H2 := by
  rw [hstar_comm]; exact himpl_frame_l H2 M

open Lean Meta Elab Tactic in
/-- One cancellation step of `xsimpl`. As Rocq's `match goal`, it compares the components
syntactically and never instantiates a metavariable to make two components equal:
`H \* _ ==> H \* _` (`himpl_frame_r`), `_ \* H ==> _ \* H` (`himpl_frame_l`),
`_ \* H ==> H \* _`, `H \* _ ==> _ \* H` (`hstar_comm`, then frame), `H ==> H`, and
`H ==> ?H'` with `?H'` a metavariable (`himpl_refl`). -/
elab "xsimpl_step" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let some (lhs, rhs) := (do
      guard (target.isAppOfArity ``himpl 2)
      pure (target.getArg! 0, target.getArg! 1)) | throwError "xsimpl_step: not an entailment"
  let split (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``hstar 2 then some (e.getArg! 0, e.getArg! 1) else none
  match split lhs, split rhs with
  | some (a, b), some (c, d) =>
    if a == c then evalTactic (← `(tactic| refine himpl_frame_r _ ?_))
    else if b == d then evalTactic (← `(tactic| refine himpl_frame_l _ ?_))
    else if b == c then evalTactic (← `(tactic| refine xsimpl_comm_frame_r ?_))
    else if a == d then evalTactic (← `(tactic| refine xsimpl_comm_frame_l ?_))
    else if lhs == rhs || rhs.isMVar then evalTactic (← `(tactic| exact himpl_refl _))
    else throwError "xsimpl_step: no rule applies"
  | _, _ =>
    if lhs == rhs || rhs.isMVar then evalTactic (← `(tactic| exact himpl_refl _))
    else throwError "xsimpl_step: no rule applies"

/-- `xsimpl` performs immediate simplifications on entailments: it normalizes `\*` with
`hstar_assoc`, `hstar_hempty_l`, `hstar_hempty_r`, then cancels equal components with
`xsimpl_step`. -/
macro "xsimpl" : tactic =>
  `(tactic| (try exact qimpl_refl _
             xsimpl_intro
             try simp only [hstar_assoc, hstar_hempty_l, hstar_hempty_r]
             repeat xsimpl_step))

theorem xchange_lemma {H1 H1' : hprop} (M1 : H1 ==> H1') {H H' H2 : hprop}
    (M2 : H ==> H1 \* H2) (M3 : H1' \* H2 ==> H') : H ==> H' :=
  himpl_trans M2 (himpl_trans (himpl_frame_l H2 M1) M3)

/-- `xchange M` rewrites with the entailment `M`: it applies `xchange_lemma M` and runs
`xsimpl` on the premise `H ==> H1 \* H2`. -/
macro "xchange " M:term : tactic =>
  `(tactic| (refine xchange_lemma (H2 := ?_) $M ?_ ?_; rotate_left; xsimpl))

/-! ## Properties of `hwand` -/

theorem hwand_equiv (H0 H1 H2 : hprop) : (H0 ==> H1 \-* H2) ↔ (H1 \* H0 ==> H2) := by
  unfold hwand
  constructor
  · intro M
    rw [hstar_comm]
    refine himpl_trans (himpl_frame_l H1 M) ?_
    rw [hstar_hexists]
    apply himpl_hexists_l
    intro H
    rw [hstar_comm H, hstar_assoc]
    apply himpl_hstar_hpure_l
    intro N
    rw [hstar_comm]
    exact N
  · intro M
    apply himpl_hexists_r H0
    rw [hstar_comm]
    exact himpl_hstar_hpure_r M (himpl_refl _)

theorem hwand_cancel (H1 H2 : hprop) : H1 \* (H1 \-* H2) ==> H2 :=
  (hwand_equiv _ H1 H2).1 (himpl_refl _)

/-! ## Properties of `qwand` -/

theorem qwand_specialize (v : val) (Q1 Q2 : val → hprop) : (Q1 \--* Q2) ==> (Q1 v \-* Q2 v) := by
  unfold qwand
  refine himpl_hforall_l v ?_
  xsimpl

theorem qwand_equiv (H : hprop) (Q1 Q2 : val → hprop) :
    H ==> (Q1 \--* Q2) ↔ (Q1 \*+ H) ===> Q2 := by
  constructor
  · intro M x
    show Q1 x \* H ==> Q2 x
    xchange M
    xchange (qwand_specialize x Q1 Q2)
    rw [hstar_comm]
    exact hwand_cancel (Q1 x) (Q2 x)
  · intro M
    apply himpl_hforall_r
    intro x
    rw [hwand_equiv]
    exact M x

/-! ## Properties of `hsingle` -/

theorem hstar_hsingle_same_loc (p : loc) (v1 v2 : val) :
    (p ~~> v1) \* (p ~~> v2) ==> \[False] := by
  rintro h ⟨h1, h2, E1, E2, D, _⟩
  rw [show h1 = _ from E1, show h2 = _ from E2] at D
  exact (disjoint_single_single_same_inv p v1 v2 D).elim

end Omni
