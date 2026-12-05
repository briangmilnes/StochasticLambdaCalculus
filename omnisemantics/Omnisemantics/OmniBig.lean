/-
Imperative λ-calculus: omni-big-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/OmniBig.v`.

The Rocq section `CompilerCorrectnessTerminating` declares `compile` and its preservation
property with `Parameter`, which adds axioms. Here they are section `variable`s, so
`compile_correct` takes them as hypotheses and the file adds no axioms.
-/
import Omnisemantics.Big

namespace Omni

open Fmap

/-! # Definitions -/

/-! ## Inductive omni-big-step -/

/-- `omnibig s t Q`: every execution from `(s,t)` reaches a final configuration satisfying
`Q`. -/
inductive omnibig : state → trm → (val → state → Prop) → Prop
  | omnibig_val {s} {v : val} {Q} :
      Q v s →
      omnibig s (trm_val v) Q
  | omnibig_fix {s f x t1 Q} :
      Q (val_fix f x t1) s →
      omnibig s (trm_fix f x t1) Q
  | omnibig_app_fix {s} {v1 v2 : val} {f x t1 Q} :
      v1 = val_fix f x t1 →
      omnibig s (subst x v2 (subst f v1 t1)) Q →
      omnibig s (trm_app v1 v2) Q
  | omnibig_let (Q1 : val → state → Prop) {s x t1 t2 Q} :
      omnibig s t1 Q1 →
      (∀ v1 s2, Q1 v1 s2 → omnibig s2 (subst x v1 t2) Q) →
      omnibig s (trm_let x t1 t2) Q
  | omnibig_if {s} {b : Bool} {t1 t2 Q} :
      omnibig s (if b then t1 else t2) Q →
      omnibig s (trm_if (val_bool b) t1 t2) Q
  | omnibig_div {s} {n1 n2 : ℤ} {Q} :
      n2 ≠ 0 →
      Q (val_int (Int.tdiv n1 n2)) s →
      omnibig s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q
  | omnibig_rand {s} {n : ℤ} {Q} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Q (val_int n1) s) →
      omnibig s (trm_app (val_prim val_rand) (val_int n)) Q
  | omnibig_ref {s} {v : val} {Q} :
      (∀ p, ¬ indom s p → Q (val_loc p) (update s p v)) →
      omnibig s (trm_app (val_prim val_ref) v) Q
  | omnibig_get {s p Q} :
      indom s p →
      Q (read s p) s →
      omnibig s (trm_app (val_prim val_get) (val_loc p)) Q
  | omnibig_set {s p} {v : val} {Q} :
      indom s p →
      Q val_unit (update s p v) →
      omnibig s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q
  | omnibig_free {s p Q} :
      indom s p →
      Q val_unit (remove s p) →
      omnibig s (trm_app (val_prim val_free) (val_loc p)) Q

export omnibig (omnibig_val omnibig_fix omnibig_app_fix omnibig_let omnibig_if omnibig_div
  omnibig_rand omnibig_ref omnibig_get omnibig_set omnibig_free)

/-! ## Coinductive omni-big-step -/

/-- `coomnibig s t Q`: the rules of `omnibig`, read coinductively. Infinite derivations
admit diverging executions; stuck executions are still excluded. -/
coinductive coomnibig : state → trm → (val → state → Prop) → Prop
  | coomnibig_val {s} {v : val} {Q} :
      Q v s →
      coomnibig s (trm_val v) Q
  | coomnibig_fix {s f x t1 Q} :
      Q (val_fix f x t1) s →
      coomnibig s (trm_fix f x t1) Q
  | coomnibig_app_fix {s1} {v1 v2 : val} {f x t1 Q} :
      v1 = val_fix f x t1 →
      coomnibig s1 (subst x v2 (subst f v1 t1)) Q →
      coomnibig s1 (trm_app v1 v2) Q
  | coomnibig_let (Q1 : val → state → Prop) {s1 x t1 t2 Q} :
      coomnibig s1 t1 Q1 →
      (∀ v1 s2, Q1 v1 s2 → coomnibig s2 (subst x v1 t2) Q) →
      coomnibig s1 (trm_let x t1 t2) Q
  | coomnibig_if {s1} {b : Bool} {t1 t2 Q} :
      coomnibig s1 (if b then t1 else t2) Q →
      coomnibig s1 (trm_if (val_bool b) t1 t2) Q
  | coomnibig_div {s} {n1 n2 : ℤ} {Q} :
      n2 ≠ 0 →
      Q (val_int (Int.tdiv n1 n2)) s →
      coomnibig s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q
  | coomnibig_rand {s} {n : ℤ} {Q} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Q (val_int n1) s) →
      coomnibig s (trm_app (val_prim val_rand) (val_int n)) Q
  | coomnibig_ref {s} {v : val} {Q} :
      (∀ p, ¬ indom s p → Q (val_loc p) (update s p v)) →
      coomnibig s (trm_app (val_prim val_ref) v) Q
  | coomnibig_get {s p Q} :
      indom s p →
      Q (read s p) s →
      coomnibig s (trm_app (val_prim val_get) (val_loc p)) Q
  | coomnibig_set {s p} {v : val} {Q} :
      indom s p →
      Q val_unit (update s p v) →
      coomnibig s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q
  | coomnibig_free {s p Q} :
      indom s p →
      Q val_unit (remove s p) →
      coomnibig s (trm_app (val_prim val_free) (val_loc p)) Q

export coomnibig (coomnibig_val coomnibig_fix coomnibig_app_fix coomnibig_let coomnibig_if
  coomnibig_div coomnibig_rand coomnibig_ref coomnibig_get coomnibig_set coomnibig_free)

theorem coomnibig.coind (pred : state → trm → (val → state → Prop) → Prop)
    (h : ∀ s t Q, pred s t Q → coomnibig._functor pred s t Q) :
    ∀ s t Q, pred s t Q → coomnibig s t Q :=
  coomnibig.coinduct pred fun s t Q hp =>
    (coomnibig._functor.existential_equiv pred s t Q).1 (h s t Q hp)

/-! The functor constructors are internal to this module; other modules introduce
`coomnibig._functor` with the following lemmas, one per rule. -/

section CoomnibigFunctor

variable {pred : state → trm → (val → state → Prop) → Prop} {s : state} {Q : val → state → Prop}

theorem coomnibig.functor_val {v : val} (h : Q v s) : coomnibig._functor pred s v Q :=
  .coomnibig_val _ h

theorem coomnibig.functor_fix {f x : var} {t1 : trm} (h : Q (val_fix f x t1) s) :
    coomnibig._functor pred s (trm_fix f x t1) Q :=
  .coomnibig_fix _ h

theorem coomnibig.functor_app_fix {v1 v2 : val} {f x : var} {t1 : trm} (E : v1 = val_fix f x t1)
    (h : pred s (subst x v2 (subst f v1 t1)) Q) : coomnibig._functor pred s (trm_app v1 v2) Q :=
  .coomnibig_app_fix _ E h

theorem coomnibig.functor_let (Q1 : val → state → Prop) {x : var} {t1 t2 : trm}
    (h1 : pred s t1 Q1) (h2 : ∀ v1 s2, Q1 v1 s2 → pred s2 (subst x v1 t2) Q) :
    coomnibig._functor pred s (trm_let x t1 t2) Q :=
  .coomnibig_let _ Q1 h1 h2

theorem coomnibig.functor_if {b : Bool} {t1 t2 : trm} (h : pred s (if b then t1 else t2) Q) :
    coomnibig._functor pred s (trm_if (val_bool b) t1 t2) Q :=
  .coomnibig_if _ h

theorem coomnibig.functor_div {n1 n2 : ℤ} (hn : n2 ≠ 0) (h : Q (val_int (Int.tdiv n1 n2)) s) :
    coomnibig._functor pred s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q :=
  .coomnibig_div _ hn h

theorem coomnibig.functor_rand {n : ℤ} (hn : n > 0)
    (h : ∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Q (val_int n1) s) :
    coomnibig._functor pred s (trm_app (val_prim val_rand) (val_int n)) Q :=
  .coomnibig_rand _ hn h

theorem coomnibig.functor_ref {v : val} (h : ∀ p, ¬ indom s p → Q (val_loc p) (update s p v)) :
    coomnibig._functor pred s (trm_app (val_prim val_ref) v) Q :=
  .coomnibig_ref _ h

theorem coomnibig.functor_get {p : loc} (hp : indom s p) (h : Q (read s p) s) :
    coomnibig._functor pred s (trm_app (val_prim val_get) (val_loc p)) Q :=
  .coomnibig_get _ hp h

theorem coomnibig.functor_set {p : loc} {v : val} (hp : indom s p)
    (h : Q val_unit (update s p v)) :
    coomnibig._functor pred s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q :=
  .coomnibig_set _ hp h

theorem coomnibig.functor_free {p : loc} (hp : indom s p) (h : Q val_unit (remove s p)) :
    coomnibig._functor pred s (trm_app (val_prim val_free) (val_loc p)) Q :=
  .coomnibig_free _ hp h

end CoomnibigFunctor

/-! ## Termination, defined in omni-big-step style -/

/-- `bigterminates s t`: every execution of `(s,t)` terminates; none diverges or gets
stuck. It is `omnibig` with the postcondition removed; the let rule quantifies over the
outputs of `t1` with `big`. -/
inductive bigterminates : state → trm → Prop
  | bigterminates_val {s} {v : val} :
      bigterminates s (trm_val v)
  | bigterminates_fix {s f x t1} :
      bigterminates s (trm_fix f x t1)
  | bigterminates_app_fix {s} {v1 v2 : val} {f x t1} :
      v1 = val_fix f x t1 →
      bigterminates s (subst x v2 (subst f v1 t1)) →
      bigterminates s (trm_app v1 v2)
  | bigterminates_let {s x t1 t2} :
      bigterminates s t1 →
      (∀ v1 s2, big s t1 s2 v1 → bigterminates s2 (subst x v1 t2)) →
      bigterminates s (trm_let x t1 t2)
  | bigterminates_if {s} {b : Bool} {t1 t2} :
      bigterminates s (if b then t1 else t2) →
      bigterminates s (trm_if (val_bool b) t1 t2)
  | bigterminatess_div {s} {n1 n2 : ℤ} :
      n2 ≠ 0 →
      bigterminates s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
  | bigterminates_rand {s} {n : ℤ} :
      n > 0 →
      bigterminates s (trm_app (val_prim val_rand) (val_int n))
  | bigterminates_ref {s} {v : val} :
      bigterminates s (trm_app (val_prim val_ref) v)
  | bigterminates_get {s p} :
      indom s p →
      bigterminates s (trm_app (val_prim val_get) (val_loc p))
  | bigterminates_set {s p} {v : val} :
      indom s p →
      bigterminates s (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
  | bigterminates_free {s p} :
      indom s p →
      bigterminates s (trm_app (val_prim val_free) (val_loc p))

export bigterminates (bigterminates_val bigterminates_fix bigterminates_app_fix
  bigterminates_let bigterminates_if bigterminatess_div bigterminates_rand bigterminates_ref
  bigterminates_get bigterminates_set bigterminates_free)

/-! ## Safety, defined coinductively in omni-big-step style -/

/-- `bigsafe s t`: no execution of `(s,t)` gets stuck. It is `coomnibig` with the
postcondition removed. -/
coinductive bigsafe : state → trm → Prop
  | bigsafe_val {s} {v : val} :
      bigsafe s (trm_val v)
  | bigsafe_fix {s f x t1} :
      bigsafe s (trm_fix f x t1)
  | bigsafe_app_fix {s} {v1 v2 : val} {f x t1} :
      v1 = val_fix f x t1 →
      bigsafe s (subst x v2 (subst f v1 t1)) →
      bigsafe s (trm_app v1 v2)
  | bigsafe_let {s x t1 t2} :
      bigsafe s t1 →
      (∀ v1 s2, big s t1 s2 v1 → bigsafe s2 (subst x v1 t2)) →
      bigsafe s (trm_let x t1 t2)
  | bigsafe_if {s} {b : Bool} {t1 t2} :
      bigsafe s (if b then t1 else t2) →
      bigsafe s (trm_if (val_bool b) t1 t2)
  | bigsafes_div {s} {n1 n2 : ℤ} :
      n2 ≠ 0 →
      bigsafe s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
  | bigsafe_rand {s} {n : ℤ} :
      n > 0 →
      bigsafe s (trm_app (val_prim val_rand) (val_int n))
  | bigsafe_ref {s} {v : val} :
      bigsafe s (trm_app (val_prim val_ref) v)
  | bigsafe_get {s p} :
      indom s p →
      bigsafe s (trm_app (val_prim val_get) (val_loc p))
  | bigsafe_set {s p} {v : val} :
      indom s p →
      bigsafe s (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
  | bigsafe_free {s p} :
      indom s p →
      bigsafe s (trm_app (val_prim val_free) (val_loc p))

export bigsafe (bigsafe_val bigsafe_fix bigsafe_app_fix bigsafe_let bigsafe_if bigsafes_div
  bigsafe_rand bigsafe_ref bigsafe_get bigsafe_set bigsafe_free)

theorem bigsafe.coind (pred : state → trm → Prop)
    (h : ∀ s t, pred s t → bigsafe._functor pred s t) :
    ∀ s t, pred s t → bigsafe s t :=
  bigsafe.coinduct pred fun s t hp => (bigsafe._functor.existential_equiv pred s t).1 (h s t hp)

/-! ## Omni-big-step divergence -/

/-- `coomnidiv s t`: every execution of `(s,t)` diverges. -/
def coomnidiv (s : state) (t : trm) : Prop := coomnibig s t Omni.Empty

/-! ## `strongestpost` and `exactly` -/

/-- The strongest postcondition of `(s,t)`: `fun v s' => big s t s' v`. -/
def strongestpost (s : state) (t : trm) : val → hprop :=
  fun v s' => big s t s' v

/-- `exactly v s'`: the singleton postcondition `{(v, s')}`. -/
def exactly (v : val) (s' : state) : val → hprop :=
  fun v0 s0 => v0 = v ∧ s0 = s'

/-! # Properties -/

/-! ## Properties of `exactly` -/

theorem exactly_intro (v : val) (s' : state) : exactly v s' v s' := ⟨rfl, rfl⟩

/-! ## Properties of `omnibig` -/

/-- `omnibig` is covariant in the postcondition (omni-big-consequence). -/
theorem omnibig_conseq {s : state} {t : trm} {Q1 Q2 : val → hprop} (M : omnibig s t Q1)
    (W : Q1 ===> Q2) : omnibig s t Q2 := by
  induction M generalizing Q2 with
  | omnibig_val h => exact omnibig_val (W _ _ h)
  | omnibig_fix h => exact omnibig_fix (W _ _ h)
  | omnibig_app_fix E _ IH => exact omnibig_app_fix E (IH W)
  | omnibig_let Q1' M1 _ _ IH2 => exact omnibig_let Q1' M1 fun v1 s2 h => IH2 v1 s2 h W
  | omnibig_if _ IH => exact omnibig_if (IH W)
  | omnibig_div hn h => exact omnibig_div hn (W _ _ h)
  | omnibig_rand hn h => exact omnibig_rand hn fun n1 h1 => W _ _ (h n1 h1)
  | omnibig_ref h => exact omnibig_ref fun p hp => W _ _ (h p hp)
  | omnibig_get hp h => exact omnibig_get hp (W _ _ h)
  | omnibig_set hp h => exact omnibig_set hp (W _ _ h)
  | omnibig_free hp h => exact omnibig_free hp (W _ _ h)

/-- If `omnibig s t Q`, then `Q` holds of every output that `big` assigns to `(s,t)`. -/
theorem omnibig_and_big_inv {s s' : state} {t : trm} {v : val} {Q : val → hprop}
    (M : omnibig s t Q) (R : big s t s' v) : Q v s' := by
  induction M generalizing v s' with
  | omnibig_val h =>
    cases R
    exact h
  | omnibig_fix h =>
    cases R
    exact h
  | omnibig_app_fix E _ IH =>
    subst E
    cases R with
    | big_app_fix E' R' =>
      cases E'
      exact IH R'
  | omnibig_let Q1 _ _ IH1 IH2 =>
    cases R with
    | big_let R1 R2 => exact IH2 _ _ (IH1 R1) R2
  | omnibig_if _ IH =>
    cases R with
    | big_if R' => exact IH R'
  | omnibig_div _ h =>
    cases R
    exact h
  | omnibig_rand _ h =>
    cases R with
    | big_app_fix E _ => cases E
    | big_rand h1 => exact h _ h1
  | omnibig_ref h =>
    cases R with
    | big_app_fix E _ => cases E
    | big_ref hp => exact h _ hp
  | omnibig_get _ h =>
    cases R with
    | big_app_fix E _ => cases E
    | big_get _ => exact h
  | omnibig_set _ h =>
    cases R
    exact h
  | omnibig_free _ h =>
    cases R with
    | big_app_fix E _ => cases E
    | big_free _ => exact h

/-- If `omnibig s t Q`, then `(s,t)` has at least one `big` output, and it satisfies `Q`. -/
theorem omnibig_to_one_big {s : state} {t : trm} {Q : val → hprop} (M : omnibig s t Q) :
    ∃ s' v, big s t s' v ∧ Q v s' := by
  suffices h : ∃ s' v, big s t s' v by
    obtain ⟨s', v, R⟩ := h
    exact ⟨s', v, R, omnibig_and_big_inv M R⟩
  induction M with
  | omnibig_val _ => exact ⟨_, _, big_val⟩
  | omnibig_fix _ => exact ⟨_, _, big_fix⟩
  | omnibig_app_fix E _ IH =>
    obtain ⟨_, _, R⟩ := IH
    exact ⟨_, _, big_app_fix E R⟩
  | omnibig_let Q1 M1 _ IH1 IH2 =>
    obtain ⟨_, _, R1⟩ := IH1
    obtain ⟨_, _, R2⟩ := IH2 _ _ (omnibig_and_big_inv M1 R1)
    exact ⟨_, _, big_let R1 R2⟩
  | omnibig_if _ IH =>
    obtain ⟨_, _, R⟩ := IH
    exact ⟨_, _, big_if R⟩
  | omnibig_div hn _ => exact ⟨_, _, big_div hn⟩
  | omnibig_rand hn _ => exact ⟨_, _, big_rand (n1 := 0) ⟨le_refl 0, hn⟩⟩
  | @omnibig_ref s _ _ _ =>
    obtain ⟨p, hp, -⟩ := exists_fresh null s
    exact ⟨_, _, big_ref hp⟩
  | omnibig_get hp _ => exact ⟨_, _, big_get hp⟩
  | omnibig_set hp _ => exact ⟨_, _, big_set hp⟩
  | omnibig_free hp _ => exact ⟨_, _, big_free hp⟩

/-- If `omnibig s t Q` for some `Q`, then `omnibig s t (strongestpost s t)`. -/
theorem omnibig_strongestpost_of_omnibig {s : state} {t : trm} {Q : val → hprop}
    (M : omnibig s t Q) : omnibig s t (strongestpost s t) := by
  induction M with
  | omnibig_val _ => exact omnibig_val big_val
  | omnibig_fix _ => exact omnibig_fix big_fix
  | omnibig_app_fix E _ IH => exact omnibig_app_fix E (omnibig_conseq IH fun _ _ R => big_app_fix E R)
  | @omnibig_let Q1 s x t1 t2 Q M1 _ IH1 IH2 =>
    refine omnibig_let (fun v1 s' => big s t1 s' v1 ∧ Q1 v1 s')
      (omnibig_conseq IH1 fun v1 s' R => ⟨R, omnibig_and_big_inv M1 R⟩) ?_
    rintro v1 s2 ⟨R1, K⟩
    exact omnibig_conseq (IH2 _ _ K) fun _ _ R2 => big_let R1 R2
  | omnibig_if _ IH => exact omnibig_if (omnibig_conseq IH fun _ _ R => big_if R)
  | omnibig_div hn _ => exact omnibig_div hn (big_div hn)
  | omnibig_rand hn _ => exact omnibig_rand hn fun _ h1 => big_rand h1
  | omnibig_ref _ => exact omnibig_ref fun _ hp => big_ref hp
  | omnibig_get hp _ => exact omnibig_get hp (big_get hp)
  | omnibig_set hp _ => exact omnibig_set hp (big_set hp)
  | omnibig_free hp _ => exact omnibig_free hp (big_free hp)

/-- The strongest postcondition is the least postcondition (strongest-post-minimal). -/
theorem omnibig_inv_strongestpost_qimpl {s : state} {t : trm} {Q : val → hprop}
    (M : omnibig s t Q) : strongestpost s t ===> Q :=
  fun _ _ K => omnibig_and_big_inv M K

/-- `omnibig s t Q` iff `(s,t)` terminates and every `big` output satisfies `Q`
(omni-big-step-iff-bigterminates-and-correct). -/
theorem omnibig_iff_bigterminates_and_post {s : state} {t : trm} {Q : val → hprop} :
    omnibig s t Q ↔ (bigterminates s t ∧ ∀ v s', big s t s' v → Q v s') := by
  constructor
  · intro M
    refine ⟨?_, fun _ _ R => omnibig_and_big_inv M R⟩
    induction M with
    | omnibig_val _ => exact bigterminates_val
    | omnibig_fix _ => exact bigterminates_fix
    | omnibig_app_fix E _ IH => exact bigterminates_app_fix E IH
    | omnibig_let Q1 M1 _ IH1 IH2 =>
      exact bigterminates_let IH1 fun _ _ R => IH2 _ _ (omnibig_and_big_inv M1 R)
    | omnibig_if _ IH => exact bigterminates_if IH
    | omnibig_div hn _ => exact bigterminatess_div hn
    | omnibig_rand hn _ => exact bigterminates_rand hn
    | omnibig_ref _ => exact bigterminates_ref
    | omnibig_get hp _ => exact bigterminates_get hp
    | omnibig_set hp _ => exact bigterminates_set hp
    | omnibig_free hp _ => exact bigterminates_free hp
  · rintro ⟨HS, HQ⟩
    induction HS generalizing Q with
    | bigterminates_val => exact omnibig_val (HQ _ _ big_val)
    | bigterminates_fix => exact omnibig_fix (HQ _ _ big_fix)
    | bigterminates_app_fix E _ IH => exact omnibig_app_fix E (IH fun _ _ R => HQ _ _ (big_app_fix E R))
    | @bigterminates_let s x t1 t2 _ _ IH1 IH2 =>
      exact omnibig_let (fun v1 s2 => big s t1 s2 v1) (IH1 fun _ _ R => R)
        fun _ _ R1 => IH2 _ _ R1 fun _ _ R2 => HQ _ _ (big_let R1 R2)
    | bigterminates_if _ IH => exact omnibig_if (IH fun _ _ R => HQ _ _ (big_if R))
    | bigterminatess_div hn => exact omnibig_div hn (HQ _ _ (big_div hn))
    | bigterminates_rand hn => exact omnibig_rand hn fun _ h1 => HQ _ _ (big_rand h1)
    | bigterminates_ref => exact omnibig_ref fun _ hp => HQ _ _ (big_ref hp)
    | bigterminates_get hp => exact omnibig_get hp (HQ _ _ (big_get hp))
    | bigterminates_set hp => exact omnibig_set hp (HQ _ _ (big_set hp))
    | bigterminates_free hp => exact omnibig_free hp (HQ _ _ (big_free hp))

theorem bigterminates_iff_omnibig_any {s : state} {t : trm} :
    bigterminates s t ↔ omnibig s t Any := by
  rw [omnibig_iff_bigterminates_and_post]
  exact ⟨fun h => ⟨h, fun _ _ _ => trivial⟩, fun h => h.1⟩

/-- If `omnibig s t Q` for some `Q`, then `bigterminates s t`. -/
theorem bigterminates_of_omnibig {s : state} {t : trm} {Q : val → hprop} (M : omnibig s t Q) :
    bigterminates s t :=
  bigterminates_iff_omnibig_any.2 (omnibig_conseq M fun _ _ _ => trivial)

/-- strongest-post-correct. -/
theorem omnibig_strongestpost_of_bigterminates {s : state} {t : trm} (M : bigterminates s t) :
    omnibig s t (strongestpost s t) :=
  omnibig_strongestpost_of_omnibig (bigterminates_iff_omnibig_any.1 M)

/-! ## Omni-big-step for single-output executions -/

/-- If `omnibig` holds for a singleton postcondition, `big` reaches that output. -/
theorem big_of_omnibig_exactly {s s' : state} {t : trm} {v : val}
    (M : omnibig s t (exactly v s')) : big s t s' v := by
  obtain ⟨_, _, R, rfl, rfl⟩ := omnibig_to_one_big M
  exact R

theorem evalntb_exactly_iff_big_exactly {s s' : state} {t : trm} {v : val}
    (M : omnibig s t (exactly v s')) (s2 : state) (v2 : val) :
    big s t s2 v2 ↔ (v2 = v ∧ s2 = s') := by
  constructor
  · exact omnibig_and_big_inv M
  · rintro ⟨rfl, rfl⟩
    exact big_of_omnibig_exactly M

/-! ## Total correctness entails partial correctness -/

theorem coomnibig_of_omnibig {s : state} {t : trm} {Q : val → hprop} (M : omnibig s t Q) :
    coomnibig s t Q := by
  induction M with
  | omnibig_val h => exact coomnibig_val h
  | omnibig_fix h => exact coomnibig_fix h
  | omnibig_app_fix E _ IH => exact coomnibig_app_fix E IH
  | omnibig_let Q1 _ _ IH1 IH2 => exact coomnibig_let Q1 IH1 IH2
  | omnibig_if _ IH => exact coomnibig_if IH
  | omnibig_div hn h => exact coomnibig_div hn h
  | omnibig_rand hn h => exact coomnibig_rand hn h
  | omnibig_ref h => exact coomnibig_ref h
  | omnibig_get hp h => exact coomnibig_get hp h
  | omnibig_set hp h => exact coomnibig_set hp h
  | omnibig_free hp h => exact coomnibig_free hp h

/-! ## Properties of coinductive omni-big-step -/

/-- `coomnibig` is covariant. -/
theorem coomnibig_conseq {s : state} {t : trm} {Q1 Q2 : val → hprop} (M : coomnibig s t Q1)
    (W : Q1 ===> Q2) : coomnibig s t Q2 := by
  refine coomnibig.coind (fun s t Q2 => ∃ Q1, coomnibig s t Q1 ∧ Q1 ===> Q2) ?_ s t Q2
    ⟨Q1, M, W⟩
  rintro s t Q2 ⟨Q1, M, W⟩
  cases M with
  | coomnibig_val h => exact .coomnibig_val _ (W _ _ h)
  | coomnibig_fix h => exact .coomnibig_fix _ (W _ _ h)
  | coomnibig_app_fix E M' => exact .coomnibig_app_fix _ E ⟨Q1, M', W⟩
  | coomnibig_let Q1' M1 M2 =>
    exact .coomnibig_let _ Q1' ⟨Q1', M1, qimpl_refl _⟩ fun v1 s2 h => ⟨Q1, M2 v1 s2 h, W⟩
  | coomnibig_if M' => exact .coomnibig_if _ ⟨Q1, M', W⟩
  | coomnibig_div hn h => exact .coomnibig_div _ hn (W _ _ h)
  | coomnibig_rand hn h => exact .coomnibig_rand _ hn fun n1 h1 => W _ _ (h n1 h1)
  | coomnibig_ref h => exact .coomnibig_ref _ fun p hp => W _ _ (h p hp)
  | coomnibig_get hp h => exact .coomnibig_get _ hp (W _ _ h)
  | coomnibig_set hp h => exact .coomnibig_set _ hp (W _ _ h)
  | coomnibig_free hp h => exact .coomnibig_free _ hp (W _ _ h)

/-- If `coomnibig s t Q`, then `Q` holds of every output that `big` assigns to `(s,t)`. -/
theorem coomnibig_inv_eval {s s' : state} {t : trm} {v : val} {Q : val → hprop}
    (M : coomnibig s t Q) (R : big s t s' v) : Q v s' := by
  induction R generalizing Q with
  | big_val =>
    cases M with
    | coomnibig_val h => exact h
  | big_fix =>
    cases M with
    | coomnibig_fix h => exact h
  | big_app_fix E _ IH =>
    subst E
    cases M with
    | coomnibig_app_fix E' M' =>
      cases E'
      exact IH M'
  | big_let _ _ IH1 IH2 =>
    cases M with
    | coomnibig_let Q1 M1 M2 => exact IH2 (M2 _ _ (IH1 M1))
  | big_if _ IH =>
    cases M with
    | coomnibig_if M' => exact IH M'
  | big_div _ =>
    cases M with
    | coomnibig_div _ h => exact h
  | big_rand h1 =>
    cases M with
    | coomnibig_app_fix E _ => cases E
    | coomnibig_rand _ h => exact h _ h1
  | big_ref hp =>
    cases M with
    | coomnibig_app_fix E _ => cases E
    | coomnibig_ref h => exact h _ hp
  | big_get _ =>
    cases M with
    | coomnibig_app_fix E _ => cases E
    | coomnibig_get _ h => exact h
  | big_set _ =>
    cases M with
    | coomnibig_set _ h => exact h
  | big_free _ =>
    cases M with
    | coomnibig_app_fix E _ => cases E
    | coomnibig_free _ h => exact h

/-! ## Coinductive omni-big-step characterizes safety and correctness -/

/-- `coomnibig s t Q` iff `(s,t)` is safe and every `big` output satisfies `Q`
(omni-cobig-iff-bigsafe-and-correct). -/
theorem coomnibig_iff_bigsafe_and_post {s : state} {t : trm} {Q : val → hprop} :
    coomnibig s t Q ↔ (bigsafe s t ∧ ∀ v s', big s t s' v → Q v s') := by
  constructor
  · intro M
    refine ⟨?_, fun _ _ R => coomnibig_inv_eval M R⟩
    refine bigsafe.coind (fun s t => ∃ Q, coomnibig s t Q) ?_ s t ⟨Q, M⟩
    rintro s t ⟨Q, M⟩
    cases M with
    | coomnibig_val _ => exact .bigsafe_val _
    | coomnibig_fix _ => exact .bigsafe_fix _
    | coomnibig_app_fix E M' => exact .bigsafe_app_fix _ E ⟨Q, M'⟩
    | coomnibig_let Q1 M1 M2 =>
      exact .bigsafe_let _ ⟨Q1, M1⟩ fun _ _ R => ⟨Q, M2 _ _ (coomnibig_inv_eval M1 R)⟩
    | coomnibig_if M' => exact .bigsafe_if _ ⟨Q, M'⟩
    | coomnibig_div hn _ => exact .bigsafes_div _ hn
    | coomnibig_rand hn _ => exact .bigsafe_rand _ hn
    | coomnibig_ref _ => exact .bigsafe_ref _
    | coomnibig_get hp _ => exact .bigsafe_get _ hp
    | coomnibig_set hp _ => exact .bigsafe_set _ hp
    | coomnibig_free hp _ => exact .bigsafe_free _ hp
  · rintro ⟨HS, HQ⟩
    refine coomnibig.coind (fun s t Q => bigsafe s t ∧ ∀ v s', big s t s' v → Q v s') ?_ s t Q
      ⟨HS, HQ⟩
    rintro s t Q ⟨HS, HQ⟩
    cases HS with
    | bigsafe_val => exact .coomnibig_val _ (HQ _ _ big_val)
    | bigsafe_fix => exact .coomnibig_fix _ (HQ _ _ big_fix)
    | bigsafe_app_fix E HS' =>
      exact .coomnibig_app_fix _ E ⟨HS', fun _ _ R => HQ _ _ (big_app_fix E R)⟩
    | @bigsafe_let _ _ t1 _ M1 M2 =>
      exact .coomnibig_let _ (fun v1 s2 => big s t1 s2 v1) ⟨M1, fun _ _ R => R⟩
        fun _ _ R1 => ⟨M2 _ _ R1, fun _ _ R2 => HQ _ _ (big_let R1 R2)⟩
    | bigsafe_if HS' => exact .coomnibig_if _ ⟨HS', fun _ _ R => HQ _ _ (big_if R)⟩
    | bigsafes_div hn => exact .coomnibig_div _ hn (HQ _ _ (big_div hn))
    | bigsafe_rand hn => exact .coomnibig_rand _ hn fun _ h1 => HQ _ _ (big_rand h1)
    | bigsafe_ref => exact .coomnibig_ref _ fun _ hp => HQ _ _ (big_ref hp)
    | bigsafe_get hp => exact .coomnibig_get _ hp (HQ _ _ (big_get hp))
    | bigsafe_set hp => exact .coomnibig_set _ hp (HQ _ _ (big_set hp))
    | bigsafe_free hp => exact .coomnibig_free _ hp (HQ _ _ (big_free hp))

theorem bigsafe_iff_coomnibig_any {s : state} {t : trm} : coomnibig s t Any ↔ bigsafe s t := by
  rw [coomnibig_iff_bigsafe_and_post]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩

/-! # Remarks -/

/-! ## Omni-big-step judgment with the bind rule -/

namespace Bind

/-- Evaluation contexts. -/
inductive ctx : Type
  | ctx_hole : ctx
  | ctx_let_1 : var → ctx → trm → ctx
  | ctx_app_1 : ctx → trm → ctx
  | ctx_app_2 : val → ctx → ctx
  | ctx_if_1 : ctx → trm → trm → ctx

export ctx (ctx_hole ctx_let_1 ctx_app_1 ctx_app_2 ctx_if_1)

/-- Plug `u` into the hole of `E`. -/
def ctx_app : ctx → trm → trm
  | ctx_hole, u => u
  | ctx_let_1 x E1 t2, u => trm_let x (ctx_app E1 u) t2
  | ctx_app_1 E1 t2, u => trm_app (ctx_app E1 u) t2
  | ctx_app_2 v1 E2, u => trm_app (trm_val v1) (ctx_app E2 u)
  | ctx_if_1 E0 t1 t2, u => trm_if (ctx_app E0 u) t1 t2

/-- `t` is a value. -/
def isvalue : trm → Prop
  | trm_val _ => True
  | _ => False

/-- Omni-big-step with a bind rule for evaluation contexts in place of the let rule. -/
inductive omnibig : state → trm → (val → state → Prop) → Prop
  | omnibig_bind (Q1 : val → state → Prop) {s t1 E Q} :
      ¬ isvalue t1 →
      omnibig s t1 Q1 →
      (∀ v1 s2, Q1 v1 s2 → omnibig s2 (ctx_app E (trm_val v1)) Q) →
      omnibig s (ctx_app E t1) Q
  | omnibig_val {s} {v : val} {Q} :
      Q v s →
      omnibig s (trm_val v) Q
  | omnibig_fix {s f x t1 Q} :
      Q (val_fix f x t1) s →
      omnibig s (trm_fix f x t1) Q
  | omnibig_app_fix {s} {v1 v2 : val} {f x t1 Q} :
      v1 = val_fix f x t1 →
      omnibig s (subst x v2 (subst f v1 t1)) Q →
      omnibig s (trm_app v1 v2) Q
  | omnibig_let {s x} {v1 : val} {t2 Q} :
      omnibig s (subst x v1 t2) Q →
      omnibig s (trm_let x v1 t2) Q
  | omnibig_if {s} {b : Bool} {t1 t2 Q} :
      omnibig s (if b then t1 else t2) Q →
      omnibig s (trm_if (val_bool b) t1 t2) Q
  | omnibig_div {s} {n1 n2 : ℤ} {Q} :
      n2 ≠ 0 →
      Q (val_int (Int.tdiv n1 n2)) s →
      omnibig s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q
  | omnibig_rand {s} {n : ℤ} {Q} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Q (val_int n1) s) →
      omnibig s (trm_app (val_prim val_rand) (val_int n)) Q
  | omnibig_ref {s} {v : val} {Q} :
      (∀ p, ¬ indom s p → Q (val_loc p) (update s p v)) →
      omnibig s (trm_app (val_prim val_ref) v) Q
  | omnibig_get {s p Q} :
      indom s p →
      Q (read s p) s →
      omnibig s (trm_app (val_prim val_get) (val_loc p)) Q
  | omnibig_set {s p} {v : val} {Q} :
      indom s p →
      Q val_unit (update s p v) →
      omnibig s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q
  | omnibig_free {s p Q} :
      indom s p →
      Q val_unit (remove s p) →
      omnibig s (trm_app (val_prim val_free) (val_loc p)) Q

theorem omnibig_conseq {s : state} {t : trm} {Q1 Q2 : val → hprop} (M : omnibig s t Q1)
    (W : Q1 ===> Q2) : omnibig s t Q2 := by
  induction M generalizing Q2 with
  | omnibig_bind Q1' NV M1 _ _ IH2 => exact .omnibig_bind Q1' NV M1 fun v1 s2 h => IH2 v1 s2 h W
  | omnibig_val h => exact .omnibig_val (W _ _ h)
  | omnibig_fix h => exact .omnibig_fix (W _ _ h)
  | omnibig_app_fix E _ IH => exact .omnibig_app_fix E (IH W)
  | omnibig_let _ IH => exact .omnibig_let (IH W)
  | omnibig_if _ IH => exact .omnibig_if (IH W)
  | omnibig_div hn h => exact .omnibig_div hn (W _ _ h)
  | omnibig_rand hn h => exact .omnibig_rand hn fun n1 h1 => W _ _ (h n1 h1)
  | omnibig_ref h => exact .omnibig_ref fun p hp => W _ _ (h p hp)
  | omnibig_get hp h => exact .omnibig_get hp (W _ _ h)
  | omnibig_set hp h => exact .omnibig_set hp (W _ _ h)
  | omnibig_free hp h => exact .omnibig_free hp (W _ _ h)

/-- Separating conjunction. -/
def hstar (H1 H2 : hprop) : hprop :=
  fun h => ∃ h1 h2, H1 h1 ∧ H2 h2 ∧ disjoint h1 h2 ∧ h = union h1 h2

@[inherit_doc] scoped infixr:41 " \\* " => hstar

theorem hstar_intro {H1 H2 : hprop} {h1 h2 : state} (M1 : H1 h1) (M2 : H2 h2)
    (D : disjoint h1 h2) : (H1 \* H2) (union h1 h2) :=
  ⟨h1, h2, M1, M2, D, rfl⟩

theorem hstar_inv {H1 H2 : hprop} {h : state} (M : (H1 \* H2) h) :
    ∃ h1 h2, H1 h1 ∧ H2 h2 ∧ disjoint h1 h2 ∧ h = union h1 h2 :=
  M

/-- Frame property for `omnibig s t Q`, stated with the separating conjunction. -/
theorem omnibig_frame {h1 h2 : state} {t : trm} {Q : val → hprop} (M : omnibig h1 t Q)
    (HD : disjoint h1 h2) : omnibig (union h1 h2) t (fun r => Q r \* (· = h2)) := by
  induction M generalizing h2 with
  | omnibig_bind Q1 NV1 _ _ IH1 IH2 =>
    refine .omnibig_bind _ NV1 (IH1 HD) fun v1 s2 HK => ?_
    obtain ⟨h1', h2', K1', rfl, KD, rfl⟩ := hstar_inv HK
    exact IH2 _ _ K1' KD
  | omnibig_val h => exact .omnibig_val (hstar_intro h rfl HD)
  | omnibig_fix h => exact .omnibig_fix (hstar_intro h rfl HD)
  | omnibig_app_fix E _ IH => exact .omnibig_app_fix E (IH HD)
  | omnibig_let _ IH => exact .omnibig_let (IH HD)
  | omnibig_if _ IH => exact .omnibig_if (IH HD)
  | omnibig_div hn h => exact .omnibig_div hn (hstar_intro h rfl HD)
  | omnibig_rand hn h => exact .omnibig_rand hn fun n1 h1 => hstar_intro (h n1 h1) rfl HD
  | omnibig_ref M =>
    refine .omnibig_ref fun p Hp => ?_
    rw [indom_union_eq, not_or] at Hp
    rw [update_union_not_r _ _ Hp.2]
    exact hstar_intro (M p Hp.1) rfl (disjoint_update_not_r _ HD Hp.2)
  | omnibig_get hp h =>
    refine .omnibig_get (indom_union_l _ hp) ?_
    rw [read_union_l _ hp]
    exact hstar_intro h rfl HD
  | omnibig_set hp h =>
    refine .omnibig_set (indom_union_l _ hp) ?_
    rw [update_union_l _ _ hp]
    exact hstar_intro h rfl (disjoint_update_l _ HD hp)
  | omnibig_free hp h =>
    refine .omnibig_free (indom_union_l _ hp) ?_
    rw [remove_disjoint_union_l hp HD]
    exact hstar_intro h rfl (disjoint_remove_l _ HD)

end Bind

/-! ## Precise omni-semantics -/

/-- `pomnibig s t Q`: every execution of `(s,t)` is safe and terminates, and `Q` is exactly
the set of final configurations. -/
inductive pomnibig : state → trm → (val → state → Prop) → Prop
  | pomnibig_val {s} {v : val} {Q} :
      Q = exactly v s →
      pomnibig s (trm_val v) Q
  | pomnibig_fix {s f x t1 Q} :
      Q = exactly (val_fix f x t1) s →
      pomnibig s (trm_fix f x t1) Q
  | pomnibig_app_fix {s} {v1 v2 : val} {f x t1 Q} :
      v1 = val_fix f x t1 →
      pomnibig s (subst x v2 (subst f v1 t1)) Q →
      pomnibig s (trm_app v1 v2) Q
  | pomnibig_let (Q1 : val → state → Prop) (Qof : val → state → val → hprop) {s x t1 t2 Q} :
      pomnibig s t1 Q1 →
      (∀ v1 s2, Q1 v1 s2 → pomnibig s2 (subst x v1 t2) (Qof v1 s2)) →
      Q = (fun v0 s0 => ∃ s1 v1, Q1 v1 s1 ∧ Qof v1 s1 v0 s0) →
      pomnibig s (trm_let x t1 t2) Q
  | pomnibig_if {s} {b : Bool} {t1 t2 Q} :
      pomnibig s (if b then t1 else t2) Q →
      pomnibig s (trm_if (val_bool b) t1 t2) Q
  | pomnibig_div {s} {n1 n2 : ℤ} {Q} :
      n2 ≠ 0 →
      Q = exactly (val_int (Int.tdiv n1 n2)) s →
      pomnibig s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q
  | pomnibig_rand (Qof : ℤ → val → hprop) {s} {n : ℤ} {Q} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Qof n1 = exactly (val_int n1) s) →
      Q = (fun v0 s0 => ∃ n1 : ℤ, (0 ≤ n1 ∧ n1 < n) ∧ Qof n1 v0 s0) →
      pomnibig s (trm_app (val_prim val_rand) (val_int n)) Q
  | pomnibig_ref (Qof : loc → val → hprop) {s} {v : val} {Q} :
      (∀ p, ¬ indom s p → Qof p = exactly (val_loc p) (update s p v)) →
      Q = (fun v0 s0 => ∃ p, ¬ indom s p ∧ Qof p v0 s0) →
      pomnibig s (trm_app (val_prim val_ref) v) Q
  | pomnibig_get {s p Q} :
      indom s p →
      Q = exactly (read s p) s →
      pomnibig s (trm_app (val_prim val_get) (val_loc p)) Q
  | pomnibig_set {s p} {v : val} {Q} :
      indom s p →
      Q = exactly val_unit (update s p v) →
      pomnibig s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q
  | pomnibig_free {s p Q} :
      indom s p →
      Q = exactly val_unit (remove s p) →
      pomnibig s (trm_app (val_prim val_free) (val_loc p)) Q

export pomnibig (pomnibig_val pomnibig_fix pomnibig_app_fix pomnibig_let pomnibig_if
  pomnibig_div pomnibig_rand pomnibig_ref pomnibig_get pomnibig_set pomnibig_free)

/-- A configuration with a single possible `big` output `(v, s')` has strongest
postcondition `exactly v s'`. The Rocq `strongestpost_one` is the case `s' = s`. -/
theorem strongestpost_eq_exactly {s s' : state} {t : trm} {v : val}
    (M : ∀ v' s'', big s t s'' v' ↔ (v' = v ∧ s'' = s')) : strongestpost s t = exactly v s' := by
  funext v' s''
  exact propext (M v' s'')

theorem strongestpost_one {s : state} {t : trm} {v : val}
    (M : ∀ v' s', big s t s' v' ↔ (v' = v ∧ s' = s)) : strongestpost s t = exactly v s :=
  strongestpost_eq_exactly M

/-- `pomnibig s t Q` determines `Q`: it is the strongest postcondition of `(s,t)`. -/
theorem pomnibig_characterizes_strongestpost {s : state} {t : trm} {Q : val → hprop}
    (M : pomnibig s t Q) : Q = strongestpost s t := by
  induction M with
  | pomnibig_val E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_val
  | pomnibig_fix E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_fix
  | pomnibig_app_fix E _ IH =>
    subst IH E
    funext v' s'
    refine propext ⟨fun R => big_app_fix rfl R, fun R => ?_⟩
    cases R with
    | big_app_fix E R' =>
      cases E
      exact R'
  | pomnibig_let Q1 Qof _ _ E IH1 IH2 =>
    subst E IH1
    funext v' s'
    refine propext ⟨?_, fun R => ?_⟩
    · rintro ⟨s1, v1, R1, M1⟩
      rw [IH2 _ _ R1] at M1
      exact big_let R1 M1
    · cases R with
      | big_let R1 R2 => exact ⟨_, _, R1, by rw [IH2 _ _ R1]; exact R2⟩
  | pomnibig_if _ IH =>
    subst IH
    funext v' s'
    refine propext ⟨fun R => big_if R, fun R => ?_⟩
    cases R with
    | big_if R' => exact R'
  | pomnibig_div hn E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_div hn
  | pomnibig_rand Qof _ K E =>
    subst E
    funext v' s'
    refine propext ⟨?_, fun R => ?_⟩
    · rintro ⟨n1, h1, R1⟩
      rw [K _ h1] at R1
      obtain ⟨rfl, rfl⟩ := R1
      exact big_rand h1
    · cases R with
      | big_app_fix E _ => cases E
      | big_rand h1 => exact ⟨_, h1, by rw [K _ h1]; exact exactly_intro _ _⟩
  | pomnibig_ref Qof K E =>
    subst E
    funext v' s'
    refine propext ⟨?_, fun R => ?_⟩
    · rintro ⟨p, hp, R1⟩
      rw [K _ hp] at R1
      obtain ⟨rfl, rfl⟩ := R1
      exact big_ref hp
    · cases R with
      | big_app_fix E _ => cases E
      | big_ref hp => exact ⟨_, hp, by rw [K _ hp]; exact exactly_intro _ _⟩
  | pomnibig_get hp E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R with
      | big_app_fix E _ => cases E
      | big_get _ => exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_get hp
  | pomnibig_set hp E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_set hp
  | pomnibig_free hp E =>
    subst E
    refine (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩).symm
    · cases R with
      | big_app_fix E _ => cases E
      | big_free _ => exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_free hp

/-- If `pomnibig s t Q`, then `Q` holds of every `big` output of `(s,t)`. -/
theorem pomnibig_and_big_inv {s s' : state} {t : trm} {v : val} {Q : val → hprop}
    (M : pomnibig s t Q) (R : big s t s' v) : Q v s' := by
  rw [pomnibig_characterizes_strongestpost M]
  exact R

/-- If `pomnibig s t Q`, then `(s,t)` has at least one `big` output, and it satisfies `Q`. -/
theorem pomnibig_to_one_big {s : state} {t : trm} {Q : val → hprop} (M : pomnibig s t Q) :
    ∃ s' v, big s t s' v ∧ Q v s' := by
  suffices h : ∃ s' v, big s t s' v by
    obtain ⟨s', v, R⟩ := h
    exact ⟨s', v, R, pomnibig_and_big_inv M R⟩
  induction M with
  | pomnibig_val _ => exact ⟨_, _, big_val⟩
  | pomnibig_fix _ => exact ⟨_, _, big_fix⟩
  | pomnibig_app_fix E _ IH =>
    obtain ⟨_, _, R⟩ := IH
    exact ⟨_, _, big_app_fix E R⟩
  | pomnibig_let Q1 Qof M1 _ _ IH1 IH2 =>
    obtain ⟨_, _, R1⟩ := IH1
    obtain ⟨_, _, R2⟩ := IH2 _ _ (pomnibig_and_big_inv M1 R1)
    exact ⟨_, _, big_let R1 R2⟩
  | pomnibig_if _ IH =>
    obtain ⟨_, _, R⟩ := IH
    exact ⟨_, _, big_if R⟩
  | pomnibig_div hn _ => exact ⟨_, _, big_div hn⟩
  | pomnibig_rand _ hn _ _ => exact ⟨_, _, big_rand (n1 := 0) ⟨le_refl 0, hn⟩⟩
  | @pomnibig_ref _ s _ _ _ _ =>
    obtain ⟨p, hp, -⟩ := exists_fresh null s
    exact ⟨_, _, big_ref hp⟩
  | pomnibig_get hp _ => exact ⟨_, _, big_get hp⟩
  | pomnibig_set hp _ => exact ⟨_, _, big_set hp⟩
  | pomnibig_free hp _ => exact ⟨_, _, big_free hp⟩

/-- If `omnibig s t Q` for some `Q`, then `pomnibig s t (strongestpost s t)`. Related to
`omnibig_inv_strongestpost_qimpl`. -/
theorem pomnibig_of_omnibig {s : state} {t : trm} {Q : val → hprop} (M : omnibig s t Q) :
    pomnibig s t (strongestpost s t) := by
  induction M with
  | omnibig_val _ =>
    refine pomnibig_val (strongestpost_one fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_val
  | omnibig_fix _ =>
    refine pomnibig_fix (strongestpost_one fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_fix
  | @omnibig_app_fix s v1 v2 f x t1 _ E _ IH =>
    subst E
    have h : strongestpost s (trm_app (val_fix f x t1) v2) =
        strongestpost s (subst x v2 (subst f (val_fix f x t1) t1)) := by
      funext v' s'
      refine propext ⟨fun R => ?_, fun R => big_app_fix rfl R⟩
      cases R with
      | big_app_fix E R' =>
        cases E
        exact R'
    rw [h]
    exact pomnibig_app_fix rfl IH
  | @omnibig_let Q1 s x t1 t2 Q M1 _ IH1 IH2 =>
    refine pomnibig_let (strongestpost s t1) (fun v1 s2 => strongestpost s2 (subst x v1 t2)) IH1
      (fun v1 s2 R1 => IH2 _ _ (omnibig_inv_strongestpost_qimpl M1 v1 s2 R1)) ?_
    funext v' s'
    refine propext ⟨fun R => ?_, fun ⟨_, _, R1, R2⟩ => big_let R1 R2⟩
    cases R with
    | big_let R1 R2 => exact ⟨_, _, R1, R2⟩
  | @omnibig_if s b t1 t2 _ _ IH =>
    have h : strongestpost s (trm_if (val_bool b) t1 t2) =
        strongestpost s (if b then t1 else t2) := by
      funext v' s'
      refine propext ⟨fun R => ?_, fun R => big_if R⟩
      cases R with
      | big_if R' => exact R'
    rw [h]
    exact pomnibig_if IH
  | omnibig_div hn _ =>
    refine pomnibig_div hn (strongestpost_one fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_div hn
  | @omnibig_rand s n _ hn _ =>
    refine pomnibig_rand (fun n1 => exactly (val_int n1) s) hn (fun _ _ => rfl) ?_
    funext v' s'
    refine propext ⟨fun R => ?_, ?_⟩
    · cases R with
      | big_app_fix E _ => cases E
      | big_rand h1 => exact ⟨_, h1, exactly_intro _ _⟩
    · rintro ⟨n1, h1, rfl, rfl⟩
      exact big_rand h1
  | @omnibig_ref s v _ _ =>
    refine pomnibig_ref (fun p => exactly (val_loc p) (update s p v)) (fun _ _ => rfl) ?_
    funext v' s'
    refine propext ⟨fun R => ?_, ?_⟩
    · cases R with
      | big_app_fix E _ => cases E
      | big_ref hp => exact ⟨_, hp, exactly_intro _ _⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      exact big_ref hp
  | omnibig_get hp _ =>
    refine pomnibig_get hp (strongestpost_one fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R with
      | big_app_fix E _ => cases E
      | big_get _ => exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_get hp
  | omnibig_set hp _ =>
    refine pomnibig_set hp (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_set hp
  | omnibig_free hp _ =>
    refine pomnibig_free hp (strongestpost_eq_exactly fun v' s' => ⟨fun R => ?_, ?_⟩)
    · cases R with
      | big_app_fix E _ => cases E
      | big_free _ => exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact big_free hp

/-! ## Relationship with the weakest-precondition formulation -/

/-- The let rule in weakest-precondition style. -/
theorem omnibig_let' {s1 : state} {x : var} {t1 t2 : trm} {Q : val → hprop}
    (M : omnibig s1 t1 fun v1 s2 => omnibig s2 (subst x v1 t2) Q) :
    omnibig s1 (trm_let x t1 t2) Q :=
  omnibig_let _ M fun _ _ h => h

/-- The let rule of `omnibig`, derived from `omnibig_let'` and `omnibig_conseq`. -/
theorem omnibig_let_of_omnibig_let' {Q1 : val → hprop} {s1 : state} {x : var} {t1 t2 : trm}
    {Q : val → hprop} (M1 : omnibig s1 t1 Q1)
    (M2 : ∀ v1 s2, Q1 v1 s2 → omnibig s2 (subst x v1 t2) Q) :
    omnibig s1 (trm_let x t1 t2) Q :=
  omnibig_let' (omnibig_conseq M1 fun v1 s2 K => M2 v1 s2 K)

/- The Rocq file also records that the weakest-precondition-style rule cannot serve as the
constructor: `omnibig'` would occur non-strictly-positively in its own premise
(`omnibig' s1 t1 (fun v1 s2 => omnibig' s2 (subst x v1 t2) Q)`). Lean's positivity checker
rejects that declaration for the same reason. -/

/-! ## Compiler correctness for terminating programs -/

section CompilerCorrectnessTerminating

-- A compilation function that leaves the memory state unchanged.
variable (compile : trm → trm)

-- Omni-forward-preservation for `compile`.
variable (omni_forward_preservation_for_compile :
  ∀ s t Q, omnibig s t Q → omnibig s (compile t) Q)

include omni_forward_preservation_for_compile in
/-- Omni-forward-preservation entails correctness for terminating programs. -/
theorem compile_correct {s : state} {t : trm} (HT : bigterminates s t) :
    bigterminates s (compile t) ∧ ∀ s' v, big s (compile t) s' v → big s t s' v := by
  have R := omni_forward_preservation_for_compile s t (strongestpost s t)
    (omnibig_strongestpost_of_bigterminates HT)
  exact ⟨bigterminates_of_omnibig R, fun _ _ M => omnibig_and_big_inv R M⟩

end CompilerCorrectnessTerminating

end Omni
