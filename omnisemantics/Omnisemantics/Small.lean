/-
Imperative λ-calculus: small-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/Small.v`.

Rocq `CoInductive` predicates become Lean `coinductive` predicates. For each one,
`X.coind` is the coinduction principle in functor form: to prove `pred ⊆ X`, show that
every `pred`-configuration is the conclusion of an `X` rule whose coinductive premises are
`pred`-configurations (`X._functor pred`). It plays the role of Rocq's `cofix`.

`partial` is a Lean keyword; the Rocq judgment `partial` is `partial'` here.
-/
import Omnisemantics.Hprop

namespace Omni

open Fmap

/-! # Definitions -/

/-! ## Small-step judgment -/

/-- `step s t s' t'`: the configuration `(s,t)` takes one reduction step to `(s',t')`. -/
inductive step : state → trm → state → trm → Prop
  /- unique context rule -/
  | step_let_ctx {s1 s2 x t1 t1' t2} :
      step s1 t1 s2 t1' →
      step s1 (trm_let x t1 t2) s2 (trm_let x t1' t2)
  /- β-reductions -/
  | step_fix {s f x t1} :
      step s (trm_fix f x t1) s (val_fix f x t1)
  | step_app_fix {s} {v1 v2 : val} {f x t1} :
      v1 = val_fix f x t1 →
      step s (trm_app v1 v2) s (subst x v2 (subst f v1 t1))
  | step_if {s} {b : Bool} {t1 t2} :
      step s (trm_if (val_bool b) t1 t2) s (if b then t1 else t2)
  | step_let {s x t2} {v1 : val} :
      step s (trm_let x v1 t2) s (subst x v1 t2)
  /- primitive operations -/
  | step_div {s} {n1 n2 : ℤ} :
      n2 ≠ 0 →
      step s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) s
        (val_int (Int.tdiv n1 n2))
  | step_rand {s} {n n1 : ℤ} :
      0 ≤ n1 ∧ n1 < n →
      step s (trm_app (val_prim val_rand) (val_int n)) s (val_int n1)
  | step_ref {s} {v : val} {p} :
      ¬ indom s p →
      step s (trm_app (val_prim val_ref) v) (update s p v) (val_loc p)
  | step_get {s p} :
      indom s p →
      step s (trm_app (val_prim val_get) (val_loc p)) s (read s p : val)
  | step_set {s p} {v : val} :
      indom s p →
      step s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) (update s p v) val_unit
  | step_free {s p} :
      indom s p →
      step s (trm_app (val_prim val_free) (val_loc p)) (remove s p) val_unit

export step (step_let_ctx step_fix step_app_fix step_if step_let step_div step_rand step_ref
  step_get step_set step_free)

/-! ## Reducible and stuck configurations -/

/-- `(s,t)` can take a step. -/
def reducible (s : state) (t : trm) : Prop := ∃ s' t', step s t s' t'

/-- `t` is a value. -/
def trm_is_val : trm → Prop
  | trm_val _ => True
  | _ => False

/-- `t` is a value or `(s,t)` is reducible. -/
def notstuck (s : state) (t : trm) : Prop := trm_is_val t ∨ reducible s t

/-! ## Reflexive-transitive closure of the small-step judgment -/

/-- `steps s t s' t'`: `(s,t)` reduces in zero or more steps to `(s',t')`. -/
inductive steps : state → trm → state → trm → Prop
  | steps_refl {s t} :
      steps s t s t
  | steps_step {s1 s2 s3 t1 t2 t3} :
      step s1 t1 s2 t2 →
      steps s2 t2 s3 t3 →
      steps s1 t1 s3 t3

export steps (steps_refl steps_step)

/-! ## Small-step-eventually judgment -/

/-- `seventually s t P`: every execution from `(s,t)` eventually reaches a configuration
satisfying `P`. -/
inductive seventually : state → trm → (state → trm → Prop) → Prop
  | seventually_here {s t P} :
      P s t →
      seventually s t P
  | seventually_step {s t P} :
      reducible s t →
      (∀ s' t', step s t s' t' → seventually s' t' P) →
      seventually s t P

export seventually (seventually_here seventually_step)

/-! ## Postconditions as predicates over configurations -/

/-- The configurations `(s', v')` with `Q v' s'`. -/
def pred_of_post (Q : val → hprop) : state → trm → Prop :=
  fun s' t' => ∃ v' : val, t' = trm_val v' ∧ Q v' s'

/-! ## Closure-based characterization of partial correctness -/

/-- Rocq `partial s t Q`: executions of `(s,t)` are safe, and those that terminate satisfy
`Q`. -/
def partial' (s1 : state) (t1 : trm) (Q : val → state → Prop) : Prop :=
  ∀ s2 t2, steps s1 t1 s2 t2 →
    (∃ v2 : val, t2 = trm_val v2 ∧ Q v2 s2) ∨ (∃ s3 t3, step s2 t2 s3 t3)

/-! ## Closure-based characterization of divergence -/

/-- `stepsinf s t`: every execution prefix can be extended. -/
def stepsinf (s : state) (t : trm) : Prop :=
  ∀ s2 t2, steps s t s2 t2 → ∃ s3 t3, step s2 t2 s3 t3

/-! ## Inductive characterization of total correctness -/

/-- `stepsinto s t Q`: every execution from `(s,t)` reaches a final configuration
satisfying `Q`. -/
inductive stepsinto : state → trm → (val → hprop) → Prop
  | stepsinto_val {s} {v : val} {Q} :
      Q v s →
      stepsinto s v Q
  | stepsinto_step {s t Q} :
      reducible s t →
      (∀ s' t', step s t s' t' → stepsinto s' t' Q) →
      stepsinto s t Q

export stepsinto (stepsinto_val stepsinto_step)

/-! ## Coinductive characterization of partial correctness -/

/-- `costepsinto s t Q`: every execution of `(s,t)` is safe, and those that terminate
satisfy `Q`. -/
coinductive costepsinto : state → trm → (val → hprop) → Prop
  | costepsinto_val {s} {v : val} {Q} :
      Q v s →
      costepsinto s v Q
  | costepsinto_step {s t Q} :
      reducible s t →
      (∀ s' t', step s t s' t' → costepsinto s' t' Q) →
      costepsinto s t Q

export costepsinto (costepsinto_val costepsinto_step)

theorem costepsinto.coind (pred : state → trm → (val → hprop) → Prop)
    (h : ∀ s t Q, pred s t Q → costepsinto._functor pred s t Q) :
    ∀ s t Q, pred s t Q → costepsinto s t Q :=
  costepsinto.coinduct pred fun s t Q hp =>
    (costepsinto._functor.existential_equiv pred s t Q).1 (h s t Q hp)

/-! The functor constructors are internal to this module; other modules introduce
`costepsinto._functor` with the following lemmas. -/

theorem costepsinto.functor_val {pred : state → trm → (val → hprop) → Prop} {s : state}
    {v : val} {Q : val → hprop} (h : Q v s) : costepsinto._functor pred s v Q :=
  .costepsinto_val _ h

theorem costepsinto.functor_step {pred : state → trm → (val → hprop) → Prop} {s : state}
    {t : trm} {Q : val → hprop} (R : reducible s t)
    (h : ∀ s' t', step s t s' t' → pred s' t' Q) : costepsinto._functor pred s t Q :=
  .costepsinto_step _ R h

/-! ## Coinductive characterization of divergence -/

/-- `costeps s t`: the coinductive counterpart of `stepsinf`. -/
coinductive costeps : state → trm → Prop
  | costeps_step {s1 t1} :
      reducible s1 t1 →
      (∀ s2 t2, step s1 t1 s2 t2 → costeps s2 t2) →
      costeps s1 t1

export costeps (costeps_step)

theorem costeps.coind (pred : state → trm → Prop)
    (h : ∀ s t, pred s t → costeps._functor pred s t) :
    ∀ s t, pred s t → costeps s t :=
  costeps.coinduct pred fun s t hp => (costeps._functor.existential_equiv pred s t).1 (h s t hp)

/-! ## Properties of a small-step semantics -/

/-- `safe s t`: no reachable configuration is stuck. -/
def safe (s : state) (t : trm) : Prop :=
  ∀ s' t', steps s t s' t' → notstuck s' t'

/-- `correct s t Q`: every reachable final configuration satisfies `Q`. -/
def correct (s : state) (t : trm) (Q : val → hprop) : Prop :=
  ∀ s' (v : val), steps s t s' v → Q v s'

/-- `terminates s t`: every execution from `(s,t)` terminates. A value takes no step, so
it terminates. -/
inductive terminates : state → trm → Prop
  | terminates_step {s t} :
      (∀ s' t', step s t s' t' → terminates s' t') →
      terminates s t

export terminates (terminates_step)

/-! # Properties -/

/-! ## Properties of the small-step judgment -/

/-- Values do not step. -/
theorem step_val_inv {s s' : state} {v : val} {t' : trm} (S : step s (trm_val v) s' t') :
    False := by
  cases S

theorem exists_step_val_inv {s : state} {v : val} (h : ∃ s' t', step s (trm_val v) s' t') :
    False := by
  obtain ⟨_, _, S⟩ := h
  exact step_val_inv S

/-! ## Properties of the partial-correctness judgment -/

theorem partial_val_inv {s : state} {v : val} {Q : val → hprop} (M : partial' s v Q) :
    Q v s := by
  rcases M s v steps_refl with ⟨v1, E1, P1⟩ | ⟨_, _, R⟩
  · cases E1
    exact P1
  · exact (step_val_inv R).elim

/-- Preservation for `partial'`. -/
theorem partial_inv_step {s1 s2 : state} {t1 t2 : trm} {Q : val → hprop}
    (M : partial' s1 t1 Q) (R1 : step s1 t1 s2 t2) : partial' s2 t2 Q :=
  fun s3 t3 R2 => M s3 t3 (steps_step R1 R2)

/-- Progress for `partial'`. -/
theorem partial_inv {s1 : state} {t1 : trm} {Q : val → hprop} (M : partial' s1 t1 Q) :
    (∃ v1 : val, t1 = trm_val v1 ∧ Q v1 s1) ∨
      (∃ s2 t2, step s1 t1 s2 t2 ∧ partial' s2 t2 Q) := by
  rcases M s1 t1 steps_refl with h | ⟨s2, t2, R⟩
  · exact Or.inl h
  · exact Or.inr ⟨s2, t2, R, partial_inv_step M R⟩

theorem partial_not_val_inv {s1 : state} {t1 : trm} {Q : val → hprop} (M : partial' s1 t1 Q)
    (N : ∀ v : val, t1 ≠ trm_val v) : ∃ s2 t2, step s1 t1 s2 t2 ∧ partial' s2 t2 Q := by
  rcases partial_inv M with ⟨v1, E1, _⟩ | R
  · exact (N v1 E1).elim
  · exact R

/-! ## Covariance of `stepsinto` and `costepsinto` -/

/-- Consequence rule for `stepsinto`, by induction. -/
theorem stepsinto_conseq {s : state} {t : trm} {Q Q' : val → hprop} (M : stepsinto s t Q')
    (WQ : Q' ===> Q) : stepsinto s t Q := by
  induction M with
  | stepsinto_val h => exact stepsinto_val (WQ _ _ h)
  | stepsinto_step R _ IH => exact stepsinto_step R fun s' t' S => IH s' t' S WQ

/-- Consequence rule for `costepsinto`, by coinduction. -/
theorem costepsinto_conseq {s : state} {t : trm} {Q Q' : val → hprop} (M : costepsinto s t Q')
    (WQ : Q' ===> Q) : costepsinto s t Q := by
  refine costepsinto.coind (fun s t Q => ∃ Q', costepsinto s t Q' ∧ Q' ===> Q) ?_ s t Q
    ⟨Q', M, WQ⟩
  rintro s t Q ⟨Q', M, WQ⟩
  cases M with
  | costepsinto_val h => exact .costepsinto_val _ (WQ _ _ h)
  | costepsinto_step R M' => exact .costepsinto_step _ R fun s' t' S => ⟨Q', M' s' t' S, WQ⟩

/-! ## `stepsinto` and `seventually` -/

/-- `stepsinto s t Q` holds iff every execution eventually reaches a final configuration
satisfying `Q`. -/
theorem stepsinto_iff_eventually {s : state} {t : trm} {Q : val → hprop} :
    stepsinto s t Q ↔ seventually s t (pred_of_post Q) := by
  constructor
  · intro M
    induction M with
    | stepsinto_val h => exact seventually_here ⟨_, rfl, h⟩
    | stepsinto_step R _ IH => exact seventually_step R IH
  · intro M
    generalize E : pred_of_post Q = P at M
    induction M with
    | seventually_here h =>
      subst E
      obtain ⟨v, rfl, hv⟩ := h
      exact stepsinto_val hv
    | seventually_step R _ IH => exact stepsinto_step R fun s' t' S => IH s' t' S E

/-! ## Total correctness entails partial correctness -/

theorem costepsinto_of_stepsinto {s : state} {t : trm} {Q : val → hprop}
    (M : stepsinto s t Q) : costepsinto s t Q := by
  induction M with
  | stepsinto_val h => exact costepsinto_val h
  | stepsinto_step R _ IH => exact costepsinto_step R IH

/-! ## Divergence is partial correctness with the empty postcondition -/

theorem stepsinf_iff_omnibigps_Empty {s : state} {t : trm} :
    stepsinf s t ↔ partial' s t Omni.Empty := by
  constructor
  · intro M s2 t2 R
    exact Or.inr (M s2 t2 R)
  · intro M s2 t2 R
    rcases M s2 t2 R with ⟨_, _, h⟩ | C
    · exact h.elim
    · exact C

theorem costeps_iff_costepsinto_Empty {s : state} {t : trm} :
    costeps s t ↔ costepsinto s t Omni.Empty := by
  constructor
  · intro M
    refine costepsinto.coind (fun s t Q => costeps s t ∧ Q = Omni.Empty) ?_ s t _ ⟨M, rfl⟩
    rintro s t Q ⟨M, rfl⟩
    cases M with
    | costeps_step S M' => exact .costepsinto_step _ S fun s' t' S' => ⟨M' s' t' S', rfl⟩
  · intro M
    refine costeps.coind (fun s t => costepsinto s t Omni.Empty) ?_ s t M
    intro s t M
    cases M with
    | costepsinto_val h => exact h.elim
    | costepsinto_step S M' => exact .costeps_step _ S M'

/-! ## Coinductive and closure-based characterizations agree -/

theorem costepsinto_eq_partial : costepsinto = partial' := by
  funext s t Q
  apply propext
  constructor
  · intro M s2 t2 R
    induction R with
    | steps_refl =>
      cases M with
      | costepsinto_val h => exact Or.inl ⟨_, rfl, h⟩
      | costepsinto_step M1 _ => exact Or.inr M1
    | steps_step R1 _ IH =>
      cases M with
      | costepsinto_val _ => exact (step_val_inv R1).elim
      | costepsinto_step _ M2 => exact IH (M2 _ _ R1)
  · intro M
    refine costepsinto.coind partial' ?_ s t Q M
    intro s t Q M
    by_cases C : ∃ v : val, t = trm_val v
    · obtain ⟨v, rfl⟩ := C
      exact .costepsinto_val _ (partial_val_inv M)
    · obtain ⟨s2, t2, R2, _⟩ := partial_not_val_inv M fun v h => C ⟨v, h⟩
      exact .costepsinto_step _ ⟨s2, t2, R2⟩ fun s' t' R' => partial_inv_step M R'

theorem costeps_eq_stepsinf : costeps = stepsinf := by
  funext s t
  apply propext
  rw [stepsinf_iff_omnibigps_Empty, costeps_iff_costepsinto_Empty, costepsinto_eq_partial]

/-! ## What total correctness captures, inductive characterization -/

/-- Values are not reducible. -/
theorem reducible_val_inv {s : state} {v : val} : ¬ reducible s v := by
  rintro ⟨_, _, M⟩
  cases M

/-- `stepsinto` captures safety. -/
theorem stepsinto_safe {s : state} {t : trm} {Q : val → hprop} (M : stepsinto s t Q) :
    safe s t := by
  intro s' t' R
  induction R with
  | steps_refl =>
    cases M with
    | stepsinto_val _ => exact Or.inl trivial
    | stepsinto_step R _ => exact Or.inr R
  | steps_step S _ IH =>
    cases M with
    | stepsinto_val _ => cases S
    | stepsinto_step _ M' => exact IH (M' _ _ S)

/-- `stepsinto` captures correctness. -/
theorem stepsinto_correct {s : state} {t : trm} {Q : val → hprop} (M : stepsinto s t Q) :
    correct s t Q := by
  induction M with
  | stepsinto_val h =>
    intro s' v' R
    cases R with
    | steps_refl => exact h
    | steps_step S _ => cases S
  | stepsinto_step R _ IH =>
    intro s' v' R'
    cases R' with
    | steps_refl => exact (reducible_val_inv R).elim
    | steps_step S R'' => exact IH _ _ S _ _ R''

/-- `stepsinto` captures termination. -/
theorem stepsinto_terminates {s : state} {t : trm} {Q : val → hprop} (M : stepsinto s t Q) :
    terminates s t := by
  induction M with
  | stepsinto_val _ => exact terminates_step fun _ _ R => by cases R
  | stepsinto_step _ _ IH => exact terminates_step IH

/-! ## What partial correctness captures, coinductive characterization -/

/-- `costepsinto` captures safety. -/
theorem costepsinto_safe {s : state} {t : trm} {Q : val → hprop} (M : costepsinto s t Q) :
    safe s t := by
  intro s' t' R
  induction R with
  | steps_refl =>
    cases M with
    | costepsinto_val _ => exact Or.inl trivial
    | costepsinto_step R _ => exact Or.inr R
  | steps_step S _ IH =>
    cases M with
    | costepsinto_val _ => cases S
    | costepsinto_step _ M' => exact IH (M' _ _ S)

/-- `costepsinto` captures correctness. -/
theorem costepsinto_correct {s : state} {t : trm} {Q : val → hprop} (M : costepsinto s t Q) :
    correct s t Q := by
  intro s' v R
  generalize E : trm_val v = t' at R
  induction R with
  | steps_refl =>
    subst E
    cases M with
    | costepsinto_val h => exact h
    | costepsinto_step R _ => exact (reducible_val_inv R).elim
  | steps_step S _ IH =>
    cases M with
    | costepsinto_val _ => cases S
    | costepsinto_step _ M' => exact IH (M' _ _ S) E

/-! ## What partial correctness captures, closure-based characterization -/

/-- `partial'` captures safety. -/
theorem partial_safe {s : state} {t : trm} {Q : val → hprop} (M : partial' s t Q) :
    safe s t := by
  intro s' t' R
  rcases M s' t' R with ⟨_, rfl, _⟩ | h
  · exact Or.inl trivial
  · exact Or.inr h

/-- `partial'` with the always-true postcondition is exactly safety. -/
theorem ssafe_eq_safe {s : state} {t : trm} : partial' s t Any ↔ safe s t := by
  constructor
  · exact partial_safe
  · intro M s2 t2 R
    rcases M s2 t2 R with K | K
    · left
      cases t2 with
      | trm_val v => exact ⟨v, rfl, trivial⟩
      | _ => exact K.elim
    · exact Or.inr K

/-- `partial'` captures correctness. -/
theorem partial_correct {s : state} {t : trm} {Q : val → hprop} (M : partial' s t Q) :
    correct s t Q := by
  intro s' v R
  rcases M s' v R with ⟨_, E, h⟩ | ⟨_, _, S⟩
  · cases E
    exact h
  · cases S

/-! # Big-step evaluation rules derived for `stepsinto` -/

theorem stepsinto_fix {s : state} {f x : var} {t1 : trm} {Q : val → hprop}
    (M : Q (val_fix f x t1) s) : stepsinto s (trm_fix f x t1) Q := by
  refine stepsinto_step ⟨_, _, step_fix⟩ fun s' t' R => ?_
  cases R
  exact stepsinto_val M

theorem stepsinto_app_fix {s : state} {f x : var} {v1 v2 : val} {t1 : trm} {Q : val → hprop}
    (E : v1 = val_fix f x t1) (M : stepsinto s (subst x v2 (subst f v1 t1)) Q) :
    stepsinto s (trm_app v1 v2) Q := by
  subst E
  refine stepsinto_step ⟨_, _, step_app_fix rfl⟩ fun s' t' R => ?_
  cases R with
  | step_app_fix E' =>
    cases E'
    exact M

theorem stepsinto_let {s : state} {x : var} {t1 t2 : trm} {Q1 Q : val → hprop}
    (M1 : stepsinto s t1 Q1) (M2 : ∀ s1 (v1 : val), Q1 v1 s1 → stepsinto s1 (subst x v1 t2) Q) :
    stepsinto s (trm_let x t1 t2) Q := by
  induction M1 with
  | stepsinto_val h =>
    refine stepsinto_step ⟨_, _, step_let⟩ fun s' t' R => ?_
    cases R with
    | step_let_ctx R' => cases R'
    | step_let => exact M2 _ _ h
  | stepsinto_step RE _ IH =>
    obtain ⟨s', t', RE⟩ := RE
    refine stepsinto_step ⟨_, _, step_let_ctx RE⟩ fun s'' t'' R => ?_
    cases R with
    | step_let_ctx R' => exact IH _ _ R' M2
    | step_let => cases RE

theorem stepsinto_if {s : state} {b : Bool} {t1 t2 : trm} {Q : val → hprop}
    (M : stepsinto s (if b then t1 else t2) Q) : stepsinto s (trm_if (val_bool b) t1 t2) Q := by
  refine stepsinto_step ⟨_, _, step_if⟩ fun s' t' R => ?_
  cases R
  exact M

end Omni
