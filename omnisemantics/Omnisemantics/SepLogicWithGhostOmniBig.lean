/-
Imperative λ-calculus: Separation Logic with ghost state, on omni-big-step.

Lean port of `RocqDevelopments/formalmetacoq/omni/SepLogicWithGhostOmniBig.v`
(Arthur Charguéraud). The Rocq file is marked "Work in progress".

The Rocq file is organized in ML modules: a module type `GhostState` axiomatizing ghost
state with `Parameter`s, a functor `SLGhost (G : GhostState)` building the logic, a module
`GhostStateCredits <: GhostState` realizing ghost state with time credits, the instance
`SLCredits := SLGhost(GhostStateCredits)`, and a sealed module `TickImpl : Tick`.
Lean has no ML modules; the correspondence is:

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | `Module Type GhostState`, its `Parameter`s | `class GhostState (heap : Type)`, one field per `Parameter`, same names | the Rocq `Parameter heap : Type` becomes the class argument `heap`; a structure field instead of a `Parameter` adds no axiom |
| 2 | `Parameter gstep_refl : refl gstep`, `gstep_trans : trans gstep` (TLC `LibRelation`) | fields `gstep_refl : ∀ h, gstep h h`, `gstep_trans : ∀ h1 h2 h3, gstep h1 h2 → gstep h2 h3 → gstep h1 h3` | TLC `refl`, `trans` unfolded; TLC's `trans` quantifies the middle element first |
| 3 | `Coercion heap_state : heap >-> state` (in `GhostState` and `GhostStateCredits`) | none; `heap_state` is written explicitly | as in the Rocq statements |
| 4 | `Module SLGhost (G : GhostState)`, `Export G` | `namespace Omni.SLGhost` with `variable {heap : Type} [GhostState heap]`; `export GhostState (…)` | the functor argument is the instance |
| 5 | `Module GhostStateCredits <: GhostState` | `namespace Omni.GhostStateCredits` and `instance : GhostState GhostStateCredits.heap` | the instance plays the role of the signature check `<:` |
| 6 | `Module Import SLCredits := SLGhost(GhostStateCredits)`, `Import GhostStateCredits` | `namespace Omni.SLCredits` with `open SLGhost`; the generic lemmas are used at `heap := GhostStateCredits.heap` by instance resolution | |
| 7 | `Module Type Tick` (`Parameter tick`, `Parameter triple_tick`) | `structure Tick` with fields `tick`, `triple_tick` | |
| 8 | `Module Import TickImpl : Tick` | `namespace TickImpl` (`tick`, `triple_tick`) and `def TickImpl : Tick` | Rocq's sealing hides the body of `tick`; Lean's `def` does not |
| 9 | `hprop := heap -> Prop` | `hprop heap := heap → Prop` | the heap type is an explicit argument |
| 10 | `Definition heap_compat (h1 h2) := let (s1,n1) := h1 in …` (and `heap_union`, `gstep`) in `GhostStateCredits` | same definitions with projections `h.1`, `h.2` | equal by η for pairs |
| 11 | notations `==>`, `===>`, `\|==>`, `\|===>`, `\u`, `\[]`, `\[P]`, `~~>`, `\*`, `\*+`, `\-*`, `\--*`, `\GC`, `\$ n` | scoped notations with the same tokens | precedences are rescaled to Lean's scale, where `=` is 50 and higher binds tighter, keeping the Rocq relative order; `==>` and `===>` overload the scoped notations of `Hprop.lean`, and elaboration picks the one whose heap type fits |
| 12 | notations `\exists x1 .. xn, H`, `\forall x1 .. xn, H` | none; `hexists fun x => H`, `hforall fun x => H` | |
| 13 | `hexists`, `hforall` over `A : Type` | over `A : Sort u` | `hpure P` quantifies over a proof of `P : Prop`, which Rocq accepts by cumulativity |
| 14 | `Hint Resolve`, `Hint Rewrite`, `Hint Extern`, `Hint Constructors`, `Implicit Types` | none | Lean proofs name the lemmas they use |
| 15 | tactic `rew_heaps` (autorewrite `heap_union_empty_l`, `heap_union_empty_r`, `heap_union_assoc`) | `rew_heaps` (`simp only [heap_union_empty_l, heap_union_empty_r]`) | `heap_union_assoc` has compatibility premises that `simp` cannot discharge; it is applied by `rw` with its premises |
| 16 | tactic `xsimpl` | `xsimpl` | the cases `_ \* ?H ==> ?H \* _` (via `hstar_comm`) and the evar case are not handled |
| 17 | tactic `xchange` | `xchange` | |
| 18 | `Z.quot` | `Int.tdiv` | both truncate toward zero |
| 19 | `val_div n1 n2`, `val_ref v`, … (coercion `trm_app >-> Funclass`) | `trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)`, … | as in `OmniBig.lean` |
| 20 | `ghimpl_haffine_hempty` stated twice (in `SLGhost` and after `SLCredits`) | `SLGhost.ghimpl_haffine_hempty` and `SLCredits.ghimpl_haffine_hempty` | |
| 21 | proofs by `neutral_r_of_comm_neutral_l`, `pred_ext_1`, `fun_ext_1` (TLC) | `funext`, `propext`, rewriting | |
-/
import Omnisemantics.OmniBig

namespace Omni

open Fmap

/-! # Ghost state axiomatization -/

/-- Ghost state: a type `heap` of ghost states, each with a physical state, and the
operations and properties that the Separation Logic below needs (Rocq: `Module Type
GhostState`). -/
class GhostState (heap : Type) where
  /-- Projection of the physical state component. -/
  heap_state : heap → state
  /-- Update of the physical state component. -/
  heap_with_state : heap → state → heap
  /-- Empty heap. -/
  heap_empty : heap
  /-- Compatibility of two heaps. -/
  heap_compat : heap → heap → Prop
  /-- Union of two compatible heaps. -/
  heap_union : heap → heap → heap
  heap_state_heap_empty : heap_state heap_empty = Fmap.empty
  heap_state_union : ∀ h1 h2,
    heap_state (heap_union h1 h2) = Fmap.union (heap_state h1) (heap_state h2)
  heap_state_heap_with_state : ∀ h s, heap_state (heap_with_state h s) = s
  heap_with_state_heap_with_state : ∀ h s s',
    heap_with_state (heap_with_state h s) s' = heap_with_state h s'
  heap_with_state_heap_empty_state_empty : heap_with_state heap_empty state_empty = heap_empty
  disjoint_heap_state_of_heap_compat : ∀ h1 h2,
    heap_compat h1 h2 → Fmap.disjoint (heap_state h1) (heap_state h2)
  heap_compat_update : ∀ h1 h2 (p : loc) (v : val),
    heap_compat h1 h2 → Fmap.indom (heap_state h1) p →
    heap_compat (heap_with_state h1 (update (heap_state h1) p v)) h2
  heap_compat_alloc : ∀ h1 h2 (p : loc) (v : val),
    heap_compat h1 h2 → ¬ indom (heap_state h1) p → ¬ indom (heap_state h2) p →
    heap_compat (heap_with_state h1 (update (heap_state h1) p v)) h2
  heap_compat_remove : ∀ h1 h2 (p : loc),
    heap_compat h1 h2 → heap_compat (heap_with_state h1 (remove (heap_state h1) p)) h2
  heap_with_state_union_update : ∀ h1 h2 (p : loc) (v : val),
    heap_compat h1 h2 → Fmap.indom (heap_state h1) p →
    heap_with_state (heap_union h1 h2) (Fmap.union (update (heap_state h1) p v) (heap_state h2))
      = heap_union (heap_with_state h1 (update (heap_state h1) p v)) h2
  heap_with_state_union_alloc : ∀ h1 h2 (p : loc) (v : val),
    heap_compat h1 h2 → ¬ indom (heap_state h1) p → ¬ indom (heap_state h2) p →
    heap_with_state (heap_union h1 h2) (Fmap.union (update (heap_state h1) p v) (heap_state h2))
      = heap_union (heap_with_state h1 (update (heap_state h1) p v)) h2
  heap_with_state_union_remove : ∀ h1 h2 (p : loc),
    heap_with_state (heap_union h1 h2) (Fmap.union (remove (heap_state h1) p) (heap_state h2))
      = heap_union (heap_with_state h1 (remove (heap_state h1) p)) h2
  heap_compat_sym : ∀ h1 h2, heap_compat h1 h2 → heap_compat h2 h1
  heap_compat_empty_l : ∀ h, heap_compat heap_empty h
  heap_compat_union_l_eq : ∀ h1 h2 h3,
    heap_compat h1 h2 →
    heap_compat (heap_union h1 h2) h3 = (heap_compat h1 h3 ∧ heap_compat h2 h3)
  heap_union_empty_l : ∀ h, heap_union heap_empty h = h
  heap_union_comm : ∀ h1 h2, heap_compat h1 h2 → heap_union h1 h2 = heap_union h2 h1
  heap_union_assoc : ∀ h1 h2 h3,
    heap_compat h1 h2 → heap_compat h2 h3 → heap_compat h1 h3 →
    heap_union (heap_union h1 h2) h3 = heap_union h1 (heap_union h2 h3)
  /-- Ghost step. -/
  gstep : heap → heap → Prop
  gstep_refl : ∀ h, gstep h h
  gstep_trans : ∀ h1 h2 h3, gstep h1 h2 → gstep h2 h3 → gstep h1 h3
  heap_state_gstep : ∀ h h', gstep h h' → heap_state h' = heap_state h
  gstep_frame_l : ∀ h2 h1 h1',
    gstep h1 h1' → heap_compat h1 h2 →
    heap_compat h1' h2 ∧ gstep (heap_union h1 h2) (heap_union h1' h2)

/-! # Construction of heap predicates over ghost state -/

namespace SLGhost

export GhostState (heap_state heap_with_state heap_empty heap_compat heap_union
  heap_state_heap_empty heap_state_union heap_state_heap_with_state
  heap_with_state_heap_with_state heap_with_state_heap_empty_state_empty
  disjoint_heap_state_of_heap_compat heap_compat_update heap_compat_alloc heap_compat_remove
  heap_with_state_union_update heap_with_state_union_alloc heap_with_state_union_remove
  heap_compat_sym heap_compat_empty_l heap_compat_union_l_eq heap_union_empty_l heap_union_comm
  heap_union_assoc gstep gstep_refl gstep_trans heap_state_gstep gstep_frame_l)

@[inherit_doc] scoped infixr:65 " \\u " => heap_union

variable {heap : Type} [GhostState heap]

/-! ## Derived properties of operations on heaps -/

theorem heap_compat_sym_eq (h1 h2 : heap) : heap_compat h1 h2 = heap_compat h2 h1 :=
  propext ⟨heap_compat_sym h1 h2, heap_compat_sym h2 h1⟩

theorem heap_compat_empty_r (h : heap) : heap_compat h heap_empty :=
  heap_compat_sym _ _ (heap_compat_empty_l h)

theorem heap_union_empty_r (h : heap) : h \u heap_empty = h := by
  rw [heap_union_comm _ _ (heap_compat_empty_r h), heap_union_empty_l]

theorem heap_compat_union_r_eq (h1 h2 h3 : heap) (M : heap_compat h2 h3) :
    heap_compat h1 (h2 \u h3) = (heap_compat h1 h2 ∧ heap_compat h1 h3) := by
  rw [heap_compat_sym_eq h1 (h2 \u h3), heap_compat_union_l_eq _ _ _ M,
    heap_compat_sym_eq h2 h1, heap_compat_sym_eq h3 h1]

theorem heap_compat_union_l {h1 h2 h3 : heap} (M1 : heap_compat h1 h2)
    (M2 : heap_compat h1 h3) (M3 : heap_compat h2 h3) : heap_compat (h1 \u h2) h3 := by
  rw [heap_compat_union_l_eq _ _ _ M1]; exact ⟨M2, M3⟩

theorem heap_compat_union_r {h1 h2 h3 : heap} (M1 : heap_compat h1 h2)
    (M2 : heap_compat h1 h3) (M3 : heap_compat h2 h3) : heap_compat h1 (h2 \u h3) := by
  rw [heap_compat_union_r_eq _ _ _ M3]; exact ⟨M1, M2⟩

/-! ## Heap predicates -/

/-- Heap predicates. -/
abbrev hprop (heap : Type) : Type := heap → Prop

/-- Heap entailment. -/
def himpl (H1 H2 : hprop heap) : Prop := ∀ h, H1 h → H2 h

@[inherit_doc] scoped infix:55 " ==> " => himpl

/-- Entailment on postconditions. -/
def qimpl (Q1 Q2 : val → hprop heap) : Prop := ∀ v, himpl (Q1 v) (Q2 v)

@[inherit_doc] scoped infix:55 " ===> " => qimpl

/-! ## Properties of entailments -/

omit [GhostState heap] in
theorem himpl_refl (H : hprop heap) : H ==> H := fun _ M => M

omit [GhostState heap] in
theorem himpl_trans {H2 H1 H3 : hprop heap} (M1 : H1 ==> H2) (M2 : H2 ==> H3) : H1 ==> H3 :=
  fun h M => M2 h (M1 h M)

omit [GhostState heap] in
theorem himpl_antisym {H1 H2 : hprop heap} (M1 : H1 ==> H2) (M2 : H2 ==> H1) : H1 = H2 :=
  funext fun h => propext ⟨M1 h, M2 h⟩

omit [GhostState heap] in
theorem qimpl_refl (Q : val → hprop heap) : Q ===> Q := fun _ => himpl_refl _

omit [GhostState heap] in
theorem qimpl_trans {Q1 Q2 Q3 : val → hprop heap} (M1 : Q1 ===> Q2) (M2 : Q2 ===> Q3) :
    Q1 ===> Q3 :=
  fun v => himpl_trans (M1 v) (M2 v)

/-! ## Ghost update -/

/-- Ghost update modality: `hupdate H` holds of `h` if `H` holds after a `gstep` from `h`. -/
def hupdate (H : hprop heap) : hprop heap := fun h => ∃ h', gstep h h' ∧ H h'

/-- Ghost update modality for postconditions. -/
def qupdate (Q : val → hprop heap) : val → hprop heap := fun v => hupdate (Q v)

/-- Ghost update (view shift). -/
def ghimpl (H1 H2 : hprop heap) : Prop := H1 ==> hupdate H2

@[inherit_doc] scoped infix:55 " |==> " => ghimpl

/-- Ghost update on postconditions. -/
def gqimpl (Q1 Q2 : val → hprop heap) : Prop := ∀ v, ghimpl (Q1 v) (Q2 v)

@[inherit_doc] scoped infix:55 " |===> " => gqimpl

theorem gqimpl_eq_qimpl (Q1 Q2 : val → hprop heap) : gqimpl Q1 Q2 = qimpl Q1 (qupdate Q2) :=
  rfl

/-! ## Properties of the ghost update modality -/

theorem hupdate_intro {H : hprop heap} {h h' : heap} (G : gstep h h') (K : H h') :
    hupdate H h :=
  ⟨h', G, K⟩

/-- Introduction of `hupdate` when no update is needed. -/
theorem gupdate_intro_same {H : hprop heap} {h : heap} (K : H h) : hupdate H h :=
  hupdate_intro (gstep_refl h) K

/-! ## Properties of ghost updates -/

theorem hupdate_hupdate (H : hprop heap) : hupdate (hupdate H) = hupdate H := by
  apply himpl_antisym
  · rintro h ⟨h', G', h'', G'', K⟩
    exact ⟨h'', gstep_trans _ _ _ G' G'', K⟩
  · rintro h ⟨h', G', K⟩
    exact ⟨h', G', gupdate_intro_same K⟩

theorem hupdate_conseq {H1 H2 : hprop heap} (W : H1 ==> H2) : hupdate H1 ==> hupdate H2 := by
  rintro h ⟨h', G, K⟩
  exact ⟨h', G, W h' K⟩

theorem qupdate_conseq {Q1 Q2 : val → hprop heap} (W : Q1 ===> Q2) :
    qupdate Q1 ===> qupdate Q2 :=
  fun v => hupdate_conseq (W v)

theorem ghimpl_refl (H : hprop heap) : H |==> H := fun _ Hh => gupdate_intro_same Hh

theorem gqimpl_refl (Q : val → hprop heap) : Q |===> Q := fun _ => ghimpl_refl _

theorem ghimpl_trans {H2 H1 H3 : hprop heap} (M1 : H1 |==> H2) (M2 : H2 |==> H3) :
    H1 |==> H3 := by
  unfold ghimpl at *
  refine himpl_trans M1 ?_
  rw [← hupdate_hupdate H3]
  exact hupdate_conseq M2

theorem gqimpl_trans {Q1 Q2 Q3 : val → hprop heap} (M1 : Q1 |===> Q2) (M2 : Q2 |===> Q3) :
    Q1 |===> Q3 :=
  fun v => ghimpl_trans (M1 v) (M2 v)

theorem ghimpl_of_himpl {H1 H2 : hprop heap} (M : H1 ==> H2) : H1 |==> H2 :=
  fun h Hh => ⟨h, gstep_refl h, M h Hh⟩

theorem gqimpl_of_qimpl {Q1 Q2 : val → hprop heap} (M : Q1 ===> Q2) : Q1 |===> Q2 :=
  fun v => ghimpl_of_himpl (M v)

/-! ## Inductive WP over ghost state -/

/-- `eval h t Q`: all executions of `t` from the ghost state `h` terminate and satisfy `Q`. -/
inductive eval : heap → trm → (val → hprop heap) → Prop
  | eval_val {h} {v : val} {Q} :
      Q v h →
      eval h (trm_val v) Q
  | eval_fix {h f x t1 Q} :
      Q (val_fix f x t1) h →
      eval h (trm_fix f x t1) Q
  | eval_app_fix {h} {v1 v2 : val} {f x t1 Q} :
      v1 = val_fix f x t1 →
      eval h (subst x v2 (subst f v1 t1)) Q →
      eval h (trm_app v1 v2) Q
  | eval_let (Q1 : val → hprop heap) {h x t1 t2 Q} :
      eval h t1 Q1 →
      (∀ v1 h2, Q1 v1 h2 → eval h2 (subst x v1 t2) Q) →
      eval h (trm_let x t1 t2) Q
  | eval_if {h} {b : Bool} {t1 t2 Q} :
      eval h (if b then t1 else t2) Q →
      eval h (trm_if (val_bool b) t1 t2) Q
  | eval_div {h} {n1 n2 : ℤ} {Q} :
      n2 ≠ 0 →
      Q (val_int (Int.tdiv n1 n2)) h →
      eval h (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) Q
  | eval_rand {h} {n : ℤ} {Q} :
      n > 0 →
      (∀ n1 : ℤ, 0 ≤ n1 ∧ n1 < n → Q (val_int n1) h) →
      eval h (trm_app (val_prim val_rand) (val_int n)) Q
  | eval_ref {h} {v : val} {Q} :
      (∀ p, ¬ indom (heap_state h) p →
        Q (val_loc p) (heap_with_state h (update (heap_state h) p v))) →
      eval h (trm_app (val_prim val_ref) v) Q
  | eval_get {h p Q} :
      indom (heap_state h) p →
      Q (read (heap_state h) p : val) h →
      eval h (trm_app (val_prim val_get) (val_loc p)) Q
  | eval_set {h p} {v : val} {Q} :
      indom (heap_state h) p →
      Q val_unit (heap_with_state h (update (heap_state h) p v)) →
      eval h (trm_app (trm_app (val_prim val_set) (val_loc p)) v) Q
  | eval_free {h p Q} :
      indom (heap_state h) p →
      Q val_unit (heap_with_state h (remove (heap_state h) p)) →
      eval h (trm_app (val_prim val_free) (val_loc p)) Q
  | eval_ghost_pre {h' h t Q} :
      gstep h h' →
      eval h' t Q →
      eval h t Q
  | eval_ghost_post {h t Q} :
      eval h t (qupdate Q) →
      eval h t Q

export eval (eval_val eval_fix eval_app_fix eval_let eval_if eval_div eval_rand eval_ref
  eval_get eval_set eval_free eval_ghost_pre eval_ghost_post)

/-- Separation Logic triples. -/
def triple (t : trm) (H : hprop heap) (Q : val → hprop heap) : Prop :=
  ∀ h, H h → eval h t Q

/-! ## Soundness of WP -/

/-- `state_st H s`: `H` holds of at least one heap whose physical state is `s`. -/
def state_st (H : hprop heap) (s : state) : Prop := ∃ h, H h ∧ s = heap_state h

theorem state_st_heap_state {H : hprop heap} {h : heap} (M : H h) :
    state_st H (heap_state h) :=
  ⟨h, M, rfl⟩

theorem omnibig_of_eval {h : heap} {t : trm} {Q : val → hprop heap} (M : eval h t Q) :
    omnibig (heap_state h) t (fun v => state_st (Q v)) := by
  induction M with
  | eval_val K => exact omnibig_val (state_st_heap_state K)
  | eval_fix K => exact omnibig_fix (state_st_heap_state K)
  | eval_app_fix E _ IH => exact omnibig_app_fix E IH
  | eval_let Q1 _ _ IH1 IH2 =>
    refine omnibig_let (fun v => state_st (Q1 v)) IH1 ?_
    rintro v1 _ ⟨h2, K2, rfl⟩
    exact IH2 v1 h2 K2
  | eval_if _ IH => exact omnibig_if IH
  | eval_div hn K => exact omnibig_div hn (state_st_heap_state K)
  | eval_rand hn K => exact omnibig_rand hn fun n1 h1 => state_st_heap_state (K n1 h1)
  | eval_ref K =>
    exact omnibig_ref fun p Hp => ⟨_, K p Hp, (heap_state_heap_with_state _ _).symm⟩
  | eval_get hp K => exact omnibig_get hp (state_st_heap_state K)
  | eval_set hp K => exact omnibig_set hp ⟨_, K, (heap_state_heap_with_state _ _).symm⟩
  | eval_free hp K => exact omnibig_free hp ⟨_, K, (heap_state_heap_with_state _ _).symm⟩
  | eval_ghost_pre G _ IH =>
    rw [← heap_state_gstep _ _ G]
    exact IH
  | eval_ghost_post _ IH =>
    refine omnibig_conseq IH ?_
    rintro v s ⟨hb, ⟨ha, G, R0⟩, rfl⟩
    exact ⟨ha, R0, (heap_state_gstep _ _ G).symm⟩

/-- Triples are sound with respect to the omni-big-step semantics. -/
theorem triple_sound {t : trm} {H : hprop heap} {Q : val → hprop heap} (M : triple t H Q) :
    ∀ s, state_st H s → omnibig s t (fun v => state_st (Q v)) := by
  rintro s ⟨h, Hh, rfl⟩
  exact omnibig_of_eval (M h Hh)

/-! ## Consequence property for WP -/

/-- Consequence with respect to entailment. -/
theorem eval_conseq {h : heap} {t : trm} {Q1 Q2 : val → hprop heap} (M : eval h t Q1)
    (W : Q1 ===> Q2) : eval h t Q2 := by
  induction M generalizing Q2 with
  | eval_val K => exact eval_val (W _ _ K)
  | eval_fix K => exact eval_fix (W _ _ K)
  | eval_app_fix E _ IH => exact eval_app_fix E (IH W)
  | eval_let Q1' M1 _ _ IH2 => exact eval_let Q1' M1 fun v1 h2 K => IH2 v1 h2 K W
  | eval_if _ IH => exact eval_if (IH W)
  | eval_div hn K => exact eval_div hn (W _ _ K)
  | eval_rand hn K => exact eval_rand hn fun n1 h1 => W _ _ (K n1 h1)
  | eval_ref K => exact eval_ref fun p Hp => W _ _ (K p Hp)
  | eval_get hp K => exact eval_get hp (W _ _ K)
  | eval_set hp K => exact eval_set hp (W _ _ K)
  | eval_free hp K => exact eval_free hp (W _ _ K)
  | eval_ghost_pre G _ IH => exact eval_ghost_pre G (IH W)
  | eval_ghost_post _ IH => exact eval_ghost_post (IH (qupdate_conseq W))

/-- Consequence with respect to ghost update. -/
theorem eval_conseq_ghost {h : heap} {t : trm} {Q1 Q2 : val → hprop heap} (M : eval h t Q1)
    (W : Q1 |===> Q2) : eval h t Q2 :=
  eval_ghost_post (eval_conseq M W)

/-! # Construction of Separation Logic predicates -/

/-! ## Core heap predicates -/

/-- The empty heap predicate `\[]`. -/
def hempty : hprop heap := fun h => h = heap_empty

/-- The singleton heap predicate `p ~~> v`. -/
def hsingle (p : loc) (v : val) : hprop heap :=
  fun h => h = heap_with_state heap_empty (single p v)

/-- The separating conjunction `H1 \* H2`. -/
def hstar (H1 H2 : hprop heap) : hprop heap :=
  fun h => ∃ h1 h2, H1 h1 ∧ H2 h2 ∧ heap_compat h1 h2 ∧ h = heap_union h1 h2

/-- The existential heap predicate. -/
def hexists {A : Sort _} (J : A → hprop heap) : hprop heap := fun h => ∃ x, J x h

/-- The universal heap predicate. -/
def hforall {A : Sort _} (J : A → hprop heap) : hprop heap := fun h => ∀ x, J x h

/-- The pure heap predicate `\[P]`, encoded as `hexists (fun (p : P) => \[])`. -/
def hpure (P : Prop) : hprop heap := hexists fun (_ : P) => hempty

@[inherit_doc] scoped notation "\\[]" => hempty
@[inherit_doc] scoped notation "\\[" P "]" => hpure P
@[inherit_doc] scoped infix:75 " ~~> " => hsingle
@[inherit_doc] scoped infixr:70 " \\* " => hstar
/-- `Q \*+ H` extends a postcondition with a separating conjunction. -/
scoped notation:71 Q:72 " \\*+ " H:72 => fun x => hstar (Q x) H

/-- The magic wand `H1 \-* H2`. -/
def hwand (H1 H2 : hprop heap) : hprop heap :=
  hexists fun H0 => H0 \* \[ H1 \* H0 ==> H2 ]

@[inherit_doc] scoped infixr:68 " \\-* " => hwand

/-- The magic wand on postconditions `Q1 \--* Q2`. -/
def qwand (Q1 Q2 : val → hprop heap) : hprop heap :=
  hforall fun v => (Q1 v) \-* (Q2 v)

@[inherit_doc] scoped infix:68 " \\--* " => qwand

/-! ## Introduction and inversion lemmas for core heap predicates -/

theorem hempty_intro : (\[] : hprop heap) heap_empty := rfl

theorem hempty_inv {h : heap} (M : (\[] : hprop heap) h) : h = heap_empty := M

theorem hstar_intro {H1 H2 : hprop heap} {h1 h2 : heap} (M1 : H1 h1) (M2 : H2 h2)
    (D : heap_compat h1 h2) : (H1 \* H2) (h1 \u h2) :=
  ⟨h1, h2, M1, M2, D, rfl⟩

theorem hstar_inv {H1 H2 : hprop heap} {h : heap} (M : (H1 \* H2) h) :
    ∃ h1 h2, H1 h1 ∧ H2 h2 ∧ heap_compat h1 h2 ∧ h = h1 \u h2 :=
  M

omit [GhostState heap] in
theorem hexists_intro {A : Sort _} (J : A → hprop heap) (x : A) {h : heap} (M : J x h) :
    hexists J h :=
  ⟨x, M⟩

omit [GhostState heap] in
theorem hexists_inv {A : Sort _} {J : A → hprop heap} {h : heap} (M : hexists J h) :
    ∃ x, J x h :=
  M

omit [GhostState heap] in
theorem hforall_intro {A : Sort _} {J : A → hprop heap} {h : heap} (M : ∀ x, J x h) :
    hforall J h :=
  M

omit [GhostState heap] in
theorem hforall_inv {A : Sort _} {J : A → hprop heap} {h : heap} (M : hforall J h) :
    ∀ x, J x h :=
  M

theorem hpure_intro {P : Prop} (M : P) : (\[P] : hprop heap) heap_empty :=
  ⟨M, hempty_intro⟩

theorem hpure_inv {P : Prop} {h : heap} (M : (\[P] : hprop heap) h) : P ∧ h = heap_empty := by
  obtain ⟨p, M⟩ := M
  exact ⟨p, M⟩

/-! ## Rewriting tactic `rew_heaps` -/

/-- `rew_heaps` removes `heap_empty` from unions of heaps. -/
macro "rew_heaps" : tactic => `(tactic| simp only [heap_union_empty_l, heap_union_empty_r])

/-! ## Properties of `hstar` -/

/-- Star is commutative. -/
theorem hstar_comm (H1 H2 : hprop heap) : H1 \* H2 = H2 \* H1 := by
  apply himpl_antisym <;>
  · rintro h ⟨h1, h2, M1, M2, D, rfl⟩
    exact ⟨h2, h1, M2, M1, heap_compat_sym _ _ D, heap_union_comm _ _ D⟩

/-- Star is associative. -/
theorem hstar_assoc (H1 H2 H3 : hprop heap) : (H1 \* H2) \* H3 = H1 \* (H2 \* H3) := by
  apply himpl_antisym
  · rintro h ⟨h', h3, ⟨h1, h2, P1, P2, M2, rfl⟩, P3, M1, rfl⟩
    rw [heap_compat_union_l_eq _ _ _ M2] at M1
    exact ⟨h1, h2 \u h3, P1, hstar_intro P2 P3 M1.2, heap_compat_union_r M2 M1.1 M1.2,
      heap_union_assoc _ _ _ M2 M1.2 M1.1⟩
  · rintro h ⟨h1, h', P1, ⟨h2, h3, P2, P3, M23, rfl⟩, M1, rfl⟩
    rw [heap_compat_union_r_eq _ _ _ M23] at M1
    exact ⟨h1 \u h2, h3, hstar_intro P1 P2 M1.1, P3, heap_compat_union_l M1.1 M1.2 M23,
      (heap_union_assoc _ _ _ M1.1 M23 M1.2).symm⟩

/-- Empty is neutral for star. -/
theorem hstar_hempty_l (H : hprop heap) : \[] \* H = H := by
  apply himpl_antisym
  · rintro h ⟨h1, h2, M1, M2, _, rfl⟩
    rw [hempty_inv M1]
    rew_heaps
    exact M2
  · intro h M
    exact ⟨heap_empty, h, hempty_intro, M, heap_compat_empty_l h, (heap_union_empty_l h).symm⟩

theorem hstar_hempty_r (H : hprop heap) : H \* \[] = H := by
  rw [hstar_comm, hstar_hempty_l]

/-- Extrusion of existentials out of star. -/
theorem hstar_hexists {A : Sort _} (J : A → hprop heap) (H : hprop heap) :
    (hexists J) \* H = hexists (fun x => (J x) \* H) := by
  apply himpl_antisym
  · rintro h ⟨h1, h2, ⟨x, M1⟩, M2, D, rfl⟩
    exact ⟨x, h1, h2, M1, M2, D, rfl⟩
  · rintro h ⟨x, h1, h2, M1, M2, D, rfl⟩
    exact ⟨h1, h2, ⟨x, M1⟩, M2, D, rfl⟩

/-- Extrusion of universals out of star. -/
theorem hstar_hforall (H : hprop heap) {A : Sort _} (J : A → hprop heap) :
    (hforall J) \* H ==> hforall (J \*+ H) := by
  rintro h ⟨h1, h2, M1, M2, D, rfl⟩ x
  exact ⟨h1, h2, M1 x, M2, D, rfl⟩

/-- The frame property for entailment, on the left. -/
theorem himpl_frame_l {H2 H1 H1' : hprop heap} (W : H1 ==> H1') : (H1 \* H2) ==> (H1' \* H2) := by
  rintro h ⟨h1, h2, M1, M2, D, rfl⟩
  exact ⟨h1, h2, W h1 M1, M2, D, rfl⟩

/-- The frame property for entailment, on the right. -/
theorem himpl_frame_r {H1 H2 H2' : hprop heap} (M : H2 ==> H2') : (H1 \* H2) ==> (H1 \* H2') := by
  rw [hstar_comm H1 H2, hstar_comm H1 H2']
  exact himpl_frame_l M

/-- The frame property for ghost update. -/
theorem ghimpl_frame_l {H1 H2 H1' : hprop heap} (W : H1 |==> H1') : H1 \* H2 |==> H1' \* H2 := by
  rintro h ⟨h1, h2, K1, K2, D, rfl⟩
  obtain ⟨h1', G1, R1⟩ := W h1 K1
  obtain ⟨D', G'⟩ := gstep_frame_l h2 h1 h1' G1 D
  exact ⟨h1' \u h2, G', hstar_intro R1 K2 D'⟩

theorem qhimpl_frame_l {Q1 Q1' : val → hprop heap} {H2 : hprop heap} (M : Q1 |===> Q1') :
    Q1 \*+ H2 |===> Q1' \*+ H2 :=
  fun v => ghimpl_frame_l (M v)

theorem hstar_hpure_l (P : Prop) (H : hprop heap) (h : heap) :
    (\[P] \* H) h = (P ∧ H h) := by
  apply propext
  constructor
  · rintro ⟨h1, h2, ⟨p, M1⟩, M2, _, rfl⟩
    rw [hempty_inv M1]
    rew_heaps
    exact ⟨p, M2⟩
  · rintro ⟨p, M⟩
    exact ⟨heap_empty, h, hpure_intro p, M, heap_compat_empty_l h, (heap_union_empty_l h).symm⟩

/-! ## Properties of `hpure` -/

theorem himpl_hstar_hpure_r {P : Prop} {H H' : hprop heap} (HP : P) (W : H ==> H') :
    H ==> (\[P] \* H') := by
  intro h K
  rw [hstar_hpure_l]
  exact ⟨HP, W h K⟩

theorem himpl_hstar_hpure_l {P : Prop} {H H' : hprop heap} (W : P → H ==> H') :
    (\[P] \* H) ==> H' := by
  intro h Hh
  rw [hstar_hpure_l] at Hh
  exact W Hh.1 h Hh.2

/-! ## Properties of `hexists` -/

omit [GhostState heap] in
theorem himpl_hexists_l {A : Sort _} {H : hprop heap} {J : A → hprop heap}
    (W : ∀ x, J x ==> H) : (hexists J) ==> H := by
  rintro h ⟨x, Hh⟩
  exact W x h Hh

omit [GhostState heap] in
theorem himpl_hexists_r {A : Sort _} (x : A) {H : hprop heap} {J : A → hprop heap}
    (W : H ==> J x) : H ==> (hexists J) :=
  fun h Hh => ⟨x, W h Hh⟩

omit [GhostState heap] in
theorem himpl_hexists {J1 J2 : val → hprop heap} (W : J1 ===> J2) : hexists J1 ==> hexists J2 :=
  himpl_hexists_l fun x => himpl_hexists_r x (W x)

/-! ## Properties of `hforall` -/

omit [GhostState heap] in
theorem himpl_hforall_r {A : Sort _} {J : A → hprop heap} {H : hprop heap}
    (M : ∀ x, H ==> J x) : H ==> (hforall J) :=
  fun h Hh x => M x h Hh

omit [GhostState heap] in
theorem himpl_hforall_l {A : Sort _} (x : A) {J : A → hprop heap} {H : hprop heap}
    (M : J x ==> H) : (hforall J) ==> H :=
  fun h Hh => M h (Hh x)

omit [GhostState heap] in
theorem himpl_hforall {J1 J2 : val → hprop heap} (W : J1 ===> J2) : hforall J1 ==> hforall J2 :=
  himpl_hforall_r fun x => himpl_hforall_l x (W x)

/-! ## Properties of `hsingle` -/

theorem hstar_hsingle_same_loc (p : loc) (v1 v2 : val) :
    ((p ~~> v1) \* (p ~~> v2) : hprop heap) ==> \[False] := by
  rintro h ⟨h1, h2, E1, E2, D, -⟩
  exfalso
  have D' := disjoint_heap_state_of_heap_compat _ _ D
  rw [E1, E2, heap_state_heap_with_state, heap_state_heap_with_state] at D'
  exact disjoint_single_single_same_inv p v1 v2 D'

/-! ## Basic tactics for simplifying entailments -/

/-- `xsimpl` performs immediate simplifications on entailments: it normalizes stars and
cancels identical heap predicates at the head of both sides. -/
macro "xsimpl" : tactic => `(tactic| (
  try (first | exact qimpl_refl _ | (show qimpl _ _; intro _))
  try simp only [hstar_assoc, hstar_hempty_l, hstar_hempty_r]
  repeat (first | exact himpl_refl _ | apply himpl_frame_r | apply himpl_frame_l)))

/-- Rewriting in entailments. -/
theorem xchange_lemma {H1 H1' : hprop heap} (M1 : H1 ==> H1') {H H' H2 : hprop heap}
    (M2 : H ==> H1 \* H2) (M3 : H1' \* H2 ==> H') : H ==> H' :=
  himpl_trans M2 (himpl_trans (himpl_frame_l M1) M3)

/-- `xchange M` rewrites with the entailment `M` on the left of the goal. -/
macro "xchange " M:term : tactic =>
  `(tactic| (refine xchange_lemma $M (H2 := ?_) ?m2 ?_; case' m2 => xsimpl))

example (H1 H1' H2 : hprop heap) (M : H1 ==> H1') : H1 \* H2 ==> H1' \* H2 := by
  xchange M
  exact himpl_refl _

/-! ## Properties of `hwand` -/

theorem hwand_equiv (H0 H1 H2 : hprop heap) : (H0 ==> H1 \-* H2) ↔ (H1 \* H0 ==> H2) := by
  unfold hwand
  constructor
  · rintro M h ⟨h1, h0, K1, K0, D, rfl⟩
    obtain ⟨H, K⟩ := M h0 K0
    rw [hstar_comm, hstar_hpure_l] at K
    exact K.1 _ ⟨h1, h0, K1, K.2, D, rfl⟩
  · intro M
    refine himpl_hexists_r H0 ?_
    rw [hstar_comm]
    exact himpl_hstar_hpure_r M (himpl_refl _)

theorem hwand_cancel (H1 H2 : hprop heap) : H1 \* (H1 \-* H2) ==> H2 :=
  (hwand_equiv _ _ _).1 (himpl_refl _)

/-! ## Properties of `qwand` -/

theorem qwand_specialize (v : val) (Q1 Q2 : val → hprop heap) :
    (Q1 \--* Q2) ==> (Q1 v \-* Q2 v) :=
  himpl_hforall_l v (himpl_refl _)

theorem qwand_cancel (Q1 Q2 : val → hprop heap) : Q1 \*+ (Q1 \--* Q2) ===> Q2 :=
  fun v => himpl_trans (himpl_frame_r (qwand_specialize v Q1 Q2)) (hwand_cancel _ _)

/-! # Affine -/

/-! ## Definition and properties of `heap_affine` -/

/-- `heap_affine h`: `h` may be discarded, i.e. reduced to `heap_empty` by a ghost update. -/
def heap_affine (h : heap) : Prop := gstep h heap_empty

theorem heap_affine_empty : heap_affine (heap_empty : heap) := gstep_refl _

theorem heap_affine_union {h1 h2 : heap} (M1 : heap_affine h1) (M2 : heap_affine h2)
    (D : heap_compat h1 h2) : heap_affine (h1 \u h2) := by
  unfold heap_affine at *
  refine gstep_trans _ _ _ (gstep_frame_l h2 h1 heap_empty M1 D).2 ?_
  rew_heaps
  exact M2

/-! ## Definition and properties of `haffine` -/

/-- `haffine H`: every heap satisfying `H` is affine. -/
def haffine (H : hprop heap) : Prop := ∀ h, H h → heap_affine h

/-- Alternative definition of `haffine`. -/
def haffine' (H : hprop heap) : Prop := H |==> \[]

theorem haffine_eq_haffine' : (haffine : hprop heap → Prop) = haffine' := by
  funext H
  apply propext
  unfold haffine haffine' ghimpl himpl hupdate heap_affine hempty
  constructor
  · intro M h Hh
    exact ⟨heap_empty, M h Hh, rfl⟩
  · intro M h Hh
    obtain ⟨h', G, rfl⟩ := M h Hh
    exact G

theorem haffine_hempty : haffine (\[] : hprop heap) := by
  intro h K
  rw [hempty_inv K]
  exact heap_affine_empty

theorem haffine_hpure (P : Prop) : haffine (\[P] : hprop heap) := by
  intro h K
  rw [(hpure_inv K).2]
  exact heap_affine_empty

theorem haffine_hstar {H1 H2 : hprop heap} (M1 : haffine H1) (M2 : haffine H2) :
    haffine (H1 \* H2) := by
  rintro h ⟨h1, h2, K1, K2, D, rfl⟩
  exact heap_affine_union (M1 h1 K1) (M2 h2 K2) D

theorem haffine_hexists {A : Sort _} {J : A → hprop heap} (F1 : ∀ x, haffine (J x)) :
    haffine (hexists fun x => J x) := by
  rintro h ⟨x, Hx⟩
  exact F1 x h Hx

theorem haffine_hforall' {A : Sort _} {J : A → hprop heap} (F : ∃ x, haffine (J x)) :
    haffine (hforall fun x => J x) := by
  obtain ⟨x, Hx⟩ := F
  intro h M
  exact Hx h (hforall_inv M x)

theorem haffine_hforall {A : Sort _} [Inhabited A] {J : A → hprop heap}
    (M : ∀ x, haffine (J x)) : haffine (hforall fun x => J x) :=
  haffine_hforall' ⟨default, M default⟩

theorem haffine_hstar_hpure_l {P : Prop} {H : hprop heap} (M : P → haffine H) :
    haffine (\[P] \* H) := by
  intro h K
  rw [hstar_hpure_l] at K
  exact M K.1 h K.2

/-! ## The "affine top" heap predicate -/

/-- `\GC` holds of every affine heap: `\exists H, \[haffine H] \* H`. -/
def hgc : hprop heap := hexists fun H => \[haffine H] \* H

@[inherit_doc] scoped notation "\\GC" => hgc

theorem hgc_intro {h : heap} (K : heap_affine h) : \GC h := by
  refine hexists_intro _ (fun h' => h' = h) ?_
  rw [hstar_hpure_l]
  refine ⟨?_, rfl⟩
  rintro h' rfl
  exact K

theorem hgc_inv {h : heap} (M : \GC h) : heap_affine h := by
  obtain ⟨H, K⟩ := hexists_inv M
  rw [hstar_hpure_l] at K
  exact K.1 h K.2

theorem haffine_hgc : haffine (\GC : hprop heap) :=
  haffine_hexists fun _ => haffine_hstar_hpure_l fun M => M

theorem himpl_hgc_r {H : hprop heap} (M : haffine H) : H ==> \GC :=
  fun h K => hgc_intro (M h K)

/-! ## Ghost updates for `haffine` -/

theorem ghimpl_haffine_hempty {H : hprop heap} (M : haffine H) : H |==> \[] :=
  fun h Hh => ⟨heap_empty, M h Hh, rfl⟩

theorem ghimpl_hgc_hempty : (\GC : hprop heap) |==> \[] :=
  ghimpl_haffine_hempty haffine_hgc

theorem ghimpl_hstar_haffine_l {H H' : hprop heap} (N : haffine H') : H' \* H |==> H := by
  refine ghimpl_trans (ghimpl_frame_l (ghimpl_haffine_hempty N)) ?_
  rw [hstar_hempty_l]
  exact ghimpl_refl _

theorem ghimpl_hstar_hgc_l (H : hprop heap) : H \* \GC |==> H := by
  rw [hstar_comm]
  refine ghimpl_trans (ghimpl_frame_l ghimpl_hgc_hempty) ?_
  rw [hstar_hempty_l]
  exact ghimpl_refl _

theorem gqimpl_hstar_hgc_l (Q : val → hprop heap) : Q \*+ \GC |===> Q :=
  fun _ => ghimpl_hstar_hgc_l _

/-! # Rules of Separation Logic that do not depend on the ghost state -/

/-! ## Frame property for ghost update -/

theorem hupdate_frame (H1 H2 : hprop heap) : (hupdate H1) \* H2 ==> hupdate (H1 \* H2) := by
  rintro h ⟨h1, h2, ⟨h1', G, H1'⟩, K2, D, rfl⟩
  obtain ⟨D', G'⟩ := gstep_frame_l h2 h1 h1' G D
  exact ⟨h1' \u h2, G', hstar_intro H1' K2 D'⟩

theorem qupdate_frame (Q : val → hprop heap) (H : hprop heap) :
    qupdate Q \*+ H ===> qupdate (Q \*+ H) :=
  fun _ => hupdate_frame _ _

/-! ## Frame property for WP -/

theorem eval_frame {h1 h2 : heap} {t : trm} {Q : val → hprop heap} (M : eval h1 t Q)
    (HD : heap_compat h1 h2) : eval (h1 \u h2) t (Q \*+ (· = h2)) := by
  induction M generalizing h2 with
  | eval_val K => exact eval_val (hstar_intro K rfl HD)
  | eval_fix K => exact eval_fix (hstar_intro K rfl HD)
  | eval_app_fix E _ IH => exact eval_app_fix E (IH HD)
  | eval_let Q1 _ _ IH1 IH2 =>
    refine eval_let _ (IH1 HD) ?_
    rintro v1 _ ⟨h1', _, K1', rfl, KD, rfl⟩
    exact IH2 v1 h1' K1' KD
  | eval_if _ IH => exact eval_if (IH HD)
  | eval_div hn K => exact eval_div hn (hstar_intro K rfl HD)
  | eval_rand hn K => exact eval_rand hn fun n1 h1 => hstar_intro (K n1 h1) rfl HD
  | @eval_ref h v Q K =>
    refine eval_ref fun p Hp => ?_
    rw [heap_state_union, indom_union_eq, not_or] at Hp
    rw [heap_state_union, update_union_not_r _ v Hp.2,
      heap_with_state_union_alloc _ _ _ _ HD Hp.1 Hp.2]
    exact hstar_intro (K p Hp.1) rfl (heap_compat_alloc _ _ _ _ HD Hp.1 Hp.2)
  | eval_get hp K =>
    refine eval_get ?_ ?_
    · rw [heap_state_union]; exact indom_union_l _ hp
    · rw [heap_state_union, read_union_l _ hp]
      exact hstar_intro K rfl HD
  | @eval_set h p v Q hp K =>
    refine eval_set ?_ ?_
    · rw [heap_state_union]; exact indom_union_l _ hp
    · rw [heap_state_union, update_union_l _ v hp, heap_with_state_union_update _ _ _ _ HD hp]
      exact hstar_intro K rfl (heap_compat_update _ _ _ _ HD hp)
  | eval_free hp K =>
    have D' := disjoint_heap_state_of_heap_compat _ _ HD
    refine eval_free ?_ ?_
    · rw [heap_state_union]; exact indom_union_l _ hp
    · rw [heap_state_union, remove_disjoint_union_l hp D', heap_with_state_union_remove]
      exact hstar_intro K rfl (heap_compat_remove _ _ _ HD)
  | eval_ghost_pre G _ IH =>
    obtain ⟨D', G'⟩ := gstep_frame_l h2 _ _ G HD
    exact eval_ghost_pre G' (IH D')
  | @eval_ghost_post h t Q _ IH =>
    exact eval_ghost_post (eval_conseq (IH HD) (qupdate_frame Q (· = h2)))

/-! ## Structural rules -/

theorem triple_conseq {t : trm} {H' : hprop heap} {Q' : val → hprop heap} {H : hprop heap}
    {Q : val → hprop heap} (M : triple t H' Q') (MH : H ==> H') (MQ : Q' ===> Q) :
    triple t H Q :=
  fun h HF => eval_conseq (M h (MH h HF)) MQ

theorem triple_frame {t : trm} {H : hprop heap} {Q : val → hprop heap} (H' : hprop heap)
    (M : triple t H Q) : triple t (H \* H') (Q \*+ H') := by
  rintro h ⟨h1, h2, M1, M2, MD, rfl⟩
  refine eval_conseq (eval_frame (M h1 M1) MD) ?_
  rintro v h' ⟨ha, hb, K1, rfl, D, rfl⟩
  exact ⟨ha, hb, K1, M2, D, rfl⟩

theorem triple_ramified_frame {H1 : hprop heap} {Q1 : val → hprop heap} {t : trm}
    {H : hprop heap} {Q : val → hprop heap} (M : triple t H1 Q1) (W : H ==> H1 \* (Q1 \--* Q)) :
    triple t H Q :=
  triple_conseq (triple_frame (Q1 \--* Q) M) W (qwand_cancel Q1 Q)

theorem triple_hexists {t : trm} {A : Sort _} {J : A → hprop heap} {Q : val → hprop heap}
    (M : ∀ x, triple t (J x) Q) : triple t (hexists J) Q := by
  rintro h ⟨x, Hh⟩
  exact M x h Hh

theorem triple_hpure {t : trm} {P : Prop} {H : hprop heap} {Q : val → hprop heap}
    (M : P → triple t H Q) : triple t (\[P] \* H) Q := by
  intro h K
  rw [hstar_hpure_l] at K
  exact M K.1 h K.2

/-! ### Ghost updates -/

theorem triple_conseq_post_ghost {t : trm} {H : hprop heap} {Q1 Q2 : val → hprop heap}
    (M : triple t H Q1) (MH : Q1 |===> Q2) : triple t H Q2 :=
  fun h Hh => eval_conseq_ghost (M h Hh) MH

theorem triple_conseq_pre_ghost {t : trm} {H1 H2 : hprop heap} {Q : val → hprop heap}
    (M : triple t H2 Q) (MH : H1 |==> H2) : triple t H1 Q := by
  intro h Hh
  obtain ⟨h', G, H'⟩ := MH h Hh
  exact eval_ghost_pre G (M h' H')

theorem triple_post_ghost {t : trm} {H : hprop heap} {Q : val → hprop heap}
    (M : triple t H (qupdate Q)) : triple t H Q :=
  fun h Hh => eval_conseq_ghost (M h Hh) fun _ => himpl_refl _

theorem triple_ramified_frame_ghost {H1 : hprop heap} {Q1 : val → hprop heap} {t : trm}
    {H : hprop heap} {Q : val → hprop heap} (M : triple t H1 Q1)
    (W : H |==> (H1 \* (Q1 \--* qupdate Q))) : triple t H Q :=
  triple_post_ghost (triple_conseq_pre_ghost
    (triple_conseq_post_ghost (triple_frame (Q1 \--* qupdate Q) M)
      (gqimpl_of_qimpl (qwand_cancel _ _))) W)

/-! ### Garbage-collection rules -/

theorem triple_hgc_post {t : trm} {H : hprop heap} {Q : val → hprop heap}
    (M : triple t H (Q \*+ \GC)) : triple t H Q :=
  triple_conseq_post_ghost M (gqimpl_hstar_hgc_l Q)

theorem triple_haffine_post {t : trm} {H H' : hprop heap} {Q : val → hprop heap}
    (M : triple t H (Q \*+ H')) (K : haffine H') : triple t H Q := by
  refine triple_hgc_post (triple_conseq M (himpl_refl _) ?_)
  xsimpl
  exact himpl_hgc_r K

theorem triple_haffine_pre {t : trm} {H H' : hprop heap} {Q : val → hprop heap}
    (M : triple t H Q) (K : haffine H') : triple t (H' \* H) Q :=
  triple_conseq_pre_ghost M (ghimpl_hstar_haffine_l K)

/-! ## Reasoning rules for terms -/

theorem triple_val {v : val} {H : hprop heap} {Q : val → hprop heap} (M : H ==> Q v) :
    triple (trm_val v) H Q :=
  fun h Hs => eval_val (M h Hs)

theorem triple_fix {f x : var} {t1 : trm} {H : hprop heap} {Q : val → hprop heap}
    (M : H ==> Q (val_fix f x t1)) : triple (trm_fix f x t1) H Q :=
  fun h Hs => eval_fix (M h Hs)

theorem triple_if {b : Bool} {t1 t2 : trm} {H : hprop heap} {Q : val → hprop heap}
    (M : triple (if b then t1 else t2) H Q) : triple (trm_if (val_bool b) t1 t2) H Q :=
  fun h Hs => eval_if (M h Hs)

theorem triple_app_fix {v1 v2 : val} {f x : var} {t1 : trm} {H : hprop heap}
    {Q : val → hprop heap} (E : v1 = val_fix f x t1) (M : triple (subst x v2 (subst f v1 t1)) H Q) :
    triple (trm_app v1 v2) H Q :=
  fun h Hs => eval_app_fix E (M h Hs)

theorem triple_let {x : var} {t1 t2 : trm} {Q1 : val → hprop heap} {H : hprop heap}
    {Q : val → hprop heap} (M1 : triple t1 H Q1) (M2 : ∀ v1, triple (subst x v1 t2) (Q1 v1) Q) :
    triple (trm_let x t1 t2) H Q :=
  fun h Hs => eval_let Q1 (M1 h Hs) fun v1 h2 K => M2 v1 h2 K

/-! ## Specification of primitive operations -/

theorem triple_div (n1 n2 : ℤ) (Hn2 : n2 ≠ 0) :
    triple (heap := heap) (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2))
      \[]
      (fun r => \[r = val_int (Int.tdiv n1 n2)]) := by
  intro h Hs
  obtain rfl := hempty_inv Hs
  exact eval_div Hn2 (hpure_intro rfl)

theorem triple_rand (n : ℤ) (Hn : n > 0) :
    triple (heap := heap) (trm_app (val_prim val_rand) (val_int n))
      \[]
      (fun r => \[∃ n1, r = val_int n1 ∧ 0 ≤ n1 ∧ n1 < n]) := by
  intro h Hs
  obtain rfl := hempty_inv Hs
  exact eval_rand Hn fun n1 Hn1 => hpure_intro ⟨n1, rfl, Hn1⟩

theorem triple_ref (v : val) :
    triple (heap := heap) (trm_app (val_prim val_ref) v)
      \[]
      (fun r => hexists fun p => \[r = val_loc p] \* (p ~~> v)) := by
  intro s1 K
  obtain rfl := hempty_inv K
  refine eval_ref fun p _ => hexists_intro _ p ?_
  rw [hstar_hpure_l]
  refine ⟨rfl, ?_⟩
  show _ = _
  rw [heap_state_heap_empty, update_empty]

theorem triple_get (v : val) (p : loc) :
    triple (heap := heap) (trm_app (val_prim val_get) (val_loc p))
      (p ~~> v)
      (fun r => \[r = v] \* (p ~~> v)) := by
  rintro s rfl
  refine eval_get ?_ ?_
  · rw [heap_state_heap_with_state]; exact indom_single p v
  · rw [hstar_hpure_l, heap_state_heap_with_state, read_single]
    exact ⟨rfl, rfl⟩

theorem triple_set (w : val) (p : loc) (v : val) :
    triple (heap := heap) (trm_app (trm_app (val_prim val_set) (val_loc p)) v)
      (p ~~> w)
      (fun _ => p ~~> v) := by
  rintro s1 rfl
  refine eval_set ?_ ?_
  · rw [heap_state_heap_with_state]; exact indom_single p w
  · show _ = _
    rw [heap_state_heap_with_state, update_single, heap_with_state_heap_with_state]

theorem triple_free (p : loc) (v : val) :
    triple (heap := heap) (trm_app (val_prim val_free) (val_loc p))
      (p ~~> v)
      (fun _ => \[]) := by
  rintro s1 rfl
  refine eval_free ?_ ?_
  · rw [heap_state_heap_with_state]; exact indom_single p v
  · show _ = _
    rw [heap_state_heap_with_state, remove_single, heap_with_state_heap_with_state,
      heap_with_state_heap_empty_state_empty]

end SLGhost

/-! # Realization of a ghost state with time credits -/

namespace GhostStateCredits

/-- A heap is a pair of a physical state and a number of credits. -/
def heap : Type := state × ℤ

def heap_make (s : state) (n : ℤ) : heap := (s, n)

/-- The physical state of a heap (Rocq: a coercion). -/
def heap_state (h : heap) : state := h.1

def heap_credits (h : heap) : ℤ := h.2

/-- Update of the physical state component. -/
def heap_with_state (h : heap) (s : state) : heap := heap_make s (heap_credits h)

/-- Empty heap. -/
def heap_empty : heap := heap_make Fmap.empty 0

/-- Compatibility of two heaps: disjoint physical states. -/
def heap_compat (h1 h2 : heap) : Prop := Fmap.disjoint h1.1 h2.1

/-- Union of two compatible heaps. -/
def heap_union (h1 h2 : heap) : heap := heap_make (Fmap.union h1.1 h2.1) (h1.2 + h2.2)

@[inherit_doc] scoped infixr:65 " \\u " => heap_union

/-! ## Properties of ghost state operations -/

theorem heap_state_heap_empty : heap_state heap_empty = Fmap.empty := rfl

theorem heap_state_union (h1 h2 : heap) :
    heap_state (h1 \u h2) = Fmap.union (heap_state h1) (heap_state h2) := rfl

theorem heap_state_heap_with_state (h : heap) (s : state) :
    heap_state (heap_with_state h s) = s := rfl

theorem heap_with_state_heap_with_state (h : heap) (s s' : state) :
    heap_with_state (heap_with_state h s) s' = heap_with_state h s' := rfl

theorem heap_with_state_heap_empty_state_empty :
    heap_with_state heap_empty state_empty = heap_empty := rfl

theorem disjoint_heap_state_of_heap_compat (h1 h2 : heap) (K : heap_compat h1 h2) :
    Fmap.disjoint (heap_state h1) (heap_state h2) := K

theorem heap_compat_update (h1 h2 : heap) (p : loc) (v : val) (K : heap_compat h1 h2)
    (N : Fmap.indom (heap_state h1) p) :
    heap_compat (heap_with_state h1 (update (heap_state h1) p v)) h2 :=
  disjoint_update_l v K N

theorem heap_compat_alloc (h1 h2 : heap) (p : loc) (v : val) (K : heap_compat h1 h2)
    (_N1 : ¬ indom (heap_state h1) p) (N2 : ¬ indom (heap_state h2) p) :
    heap_compat (heap_with_state h1 (update (heap_state h1) p v)) h2 :=
  disjoint_update_not_r v K N2

theorem heap_compat_remove (h1 h2 : heap) (p : loc) (K : heap_compat h1 h2) :
    heap_compat (heap_with_state h1 (remove (heap_state h1) p)) h2 :=
  disjoint_remove_l p K

theorem heap_with_state_union_update (h1 h2 : heap) (p : loc) (v : val)
    (_K : heap_compat h1 h2) (_N : Fmap.indom (heap_state h1) p) :
    heap_with_state (h1 \u h2) (Fmap.union (update (heap_state h1) p v) (heap_state h2))
      = (heap_with_state h1 (update (heap_state h1) p v)) \u h2 := rfl

theorem heap_with_state_union_alloc (h1 h2 : heap) (p : loc) (v : val)
    (_K : heap_compat h1 h2) (_N1 : ¬ indom (heap_state h1) p)
    (_N2 : ¬ indom (heap_state h2) p) :
    heap_with_state (h1 \u h2) (Fmap.union (update (heap_state h1) p v) (heap_state h2))
      = (heap_with_state h1 (update (heap_state h1) p v)) \u h2 := rfl

theorem heap_with_state_union_remove (h1 h2 : heap) (p : loc) :
    heap_with_state (h1 \u h2) (Fmap.union (remove (heap_state h1) p) (heap_state h2))
      = (heap_with_state h1 (remove (heap_state h1) p)) \u h2 := rfl

theorem heap_compat_sym (h1 h2 : heap) (K : heap_compat h1 h2) : heap_compat h2 h1 :=
  disjoint_sym K

theorem heap_compat_empty_l (h : heap) : heap_compat heap_empty h :=
  disjoint_empty_l _

theorem heap_compat_union_l_eq (h1 h2 h3 : heap) (_N : heap_compat h1 h2) :
    heap_compat (h1 \u h2) h3 = (heap_compat h1 h3 ∧ heap_compat h2 h3) := by
  show disjoint (union h1.1 h2.1) h3.1 = (disjoint h1.1 h3.1 ∧ disjoint h2.1 h3.1)
  rw [disjoint_union_eq_l, disjoint_comm h3.1 h1.1, disjoint_comm h3.1 h2.1]

theorem heap_union_empty_l (h : heap) : heap_empty \u h = h := by
  obtain ⟨s, n⟩ := h
  show (union empty s, 0 + n) = (s, n)
  rw [union_empty_l, zero_add]

theorem heap_union_comm (h1 h2 : heap) (N : heap_compat h1 h2) : h1 \u h2 = h2 \u h1 := by
  obtain ⟨s1, n1⟩ := h1
  obtain ⟨s2, n2⟩ := h2
  show (union s1 s2, n1 + n2) = (union s2 s1, n2 + n1)
  rw [union_comm_of_disjoint _ _ N, add_comm]

theorem heap_union_assoc (h1 h2 h3 : heap) (_N1 : heap_compat h1 h2)
    (_N2 : heap_compat h2 h3) (_N3 : heap_compat h1 h3) :
    (h1 \u h2) \u h3 = h1 \u (h2 \u h3) := by
  obtain ⟨s1, n1⟩ := h1
  obtain ⟨s2, n2⟩ := h2
  obtain ⟨s3, n3⟩ := h3
  show (union (union s1 s2) s3, n1 + n2 + n3) = (union s1 (union s2 s3), n1 + (n2 + n3))
  rw [union_assoc, add_assoc]

/-! ## Realization of ghost updates -/

/-- Ghost step: the number of credits may decrease. -/
def gstep (h1 h2 : heap) : Prop := h1.1 = h2.1 ∧ h2.2 ≤ h1.2

theorem gstep_refl (h : heap) : gstep h h := ⟨rfl, le_refl _⟩

theorem gstep_trans (h1 h2 h3 : heap) (G1 : gstep h1 h2) (G2 : gstep h2 h3) : gstep h1 h3 :=
  ⟨G1.1.trans G2.1, G2.2.trans G1.2⟩

theorem heap_state_gstep (h h' : heap) (G : gstep h h') : heap_state h' = heap_state h :=
  G.1.symm

theorem gstep_frame_l (h2 h1 h1' : heap) (G : gstep h1 h1') (K : heap_compat h1 h2) :
    heap_compat h1' h2 ∧ gstep (h1 \u h2) (h1' \u h2) := by
  obtain ⟨E, N⟩ := G
  refine ⟨?_, ?_, ?_⟩
  · show disjoint h1'.1 h2.1
    rw [← E]
    exact K
  · show union h1.1 h2.1 = union h1'.1 h2.1
    rw [E]
  · show h1'.2 + h2.2 ≤ h1.2 + h2.2
    omega

instance : GhostState heap where
  heap_state := heap_state
  heap_with_state := heap_with_state
  heap_empty := heap_empty
  heap_compat := heap_compat
  heap_union := heap_union
  heap_state_heap_empty := heap_state_heap_empty
  heap_state_union := heap_state_union
  heap_state_heap_with_state := heap_state_heap_with_state
  heap_with_state_heap_with_state := heap_with_state_heap_with_state
  heap_with_state_heap_empty_state_empty := heap_with_state_heap_empty_state_empty
  disjoint_heap_state_of_heap_compat := disjoint_heap_state_of_heap_compat
  heap_compat_update := heap_compat_update
  heap_compat_alloc := heap_compat_alloc
  heap_compat_remove := heap_compat_remove
  heap_with_state_union_update := heap_with_state_union_update
  heap_with_state_union_alloc := heap_with_state_union_alloc
  heap_with_state_union_remove := heap_with_state_union_remove
  heap_compat_sym := heap_compat_sym
  heap_compat_empty_l := heap_compat_empty_l
  heap_compat_union_l_eq := heap_compat_union_l_eq
  heap_union_empty_l := heap_union_empty_l
  heap_union_comm := heap_union_comm
  heap_union_assoc := heap_union_assoc
  gstep := gstep
  gstep_refl := gstep_refl
  gstep_trans := gstep_trans
  heap_state_gstep := heap_state_gstep
  gstep_frame_l := gstep_frame_l

end GhostStateCredits

/-! # Separation Logic with time credits -/

namespace SLCredits

open SLGhost

/-! ## Heap with credits -/

/-- `heap_creds n`: empty physical state and `n` time credits. -/
def heap_creds (n : ℤ) : GhostStateCredits.heap := (Fmap.empty, n)

theorem heap_compat_creds (n m : ℤ) : heap_compat (heap_creds n) (heap_creds m) :=
  disjoint_empty_l _

theorem heap_creds_zero : heap_creds 0 = heap_empty := rfl

theorem heap_creds_add (n m : ℤ) :
    heap_creds (n + m) = heap_union (heap_creds n) (heap_creds m) := by
  show ((Fmap.empty : state), n + m) = (union empty empty, n + m)
  rw [union_empty_l]

theorem heap_creds_affine (n : ℤ) (M : n ≥ 0) : heap_affine (heap_creds n) :=
  ⟨rfl, M⟩

/-! ## Time credits assertion -/

/-- The time credits assertion `\$ n`. -/
def hcredits (n : ℤ) : SLGhost.hprop GhostStateCredits.heap := fun h => h = heap_creds n

@[inherit_doc] scoped notation:80 "\\$ " n:max => hcredits n

theorem hcredits_zero : \$ 0 = \[] := by
  funext h
  show (h = heap_creds 0) = (h = heap_empty)
  rw [heap_creds_zero]

theorem hcredits_add (n m : ℤ) : \$ (n + m) = \$ n \* \$ m := by
  funext h
  apply propext
  constructor
  · rintro rfl
    exact ⟨heap_creds n, heap_creds m, rfl, rfl, heap_compat_creds n m, heap_creds_add n m⟩
  · rintro ⟨h1, h2, rfl, rfl, _, rfl⟩
    exact heap_creds_add n m

theorem haffine_hcredits (n : ℤ) (H : n ≥ 0) : haffine (\$ n) := by
  rintro h rfl
  exact heap_creds_affine n H

theorem hcredits_sub (n m : ℤ) : \$ (n - m) = \$ n \* \$ (-m) := by
  rw [sub_eq_add_neg, hcredits_add]

theorem hcredits_cancel (n : ℤ) : \$ n \* \$ (-n) = \[] := by
  rw [← hcredits_add, add_neg_cancel, hcredits_zero]

theorem hcredits_extract (m n : ℤ) : \$ n = \$ m \* \$ (n - m) := by
  rw [← hcredits_add]
  congr 1
  omega

theorem hwand_hcredits_l (H : SLGhost.hprop GhostStateCredits.heap) (n : ℤ) :
    (\$ n \-* H) = (\$ (-n) \* H) := by
  unfold hwand
  apply SLGhost.himpl_antisym
  · refine himpl_hexists_l fun H2 => ?_
    show H2 \* _ ==> _
    rw [hstar_comm H2]
    refine himpl_hstar_hpure_l fun M => ?_
    rw [show H2 = (\$ (-n) \* \$ n) \* H2 by
      rw [hstar_comm (\$ (-n)), hcredits_cancel, hstar_hempty_l], hstar_assoc]
    exact himpl_frame_r M
  · refine himpl_hexists_r (\$ (-n) \* H) ?_
    rw [hstar_comm _ (hpure _)]
    refine himpl_hstar_hpure_r ?_ (SLGhost.himpl_refl _)
    rw [← hstar_assoc, hcredits_cancel, hstar_hempty_l]
    exact SLGhost.himpl_refl _

theorem ghimpl_haffine_hempty {H : SLGhost.hprop GhostStateCredits.heap} (M : haffine H) : H |==> \[] :=
  fun h Hh => ⟨heap_empty, M h Hh, rfl⟩

/-! ## Ghost updates for time credits -/

/-- A ghost update may discard a nonnegative number of credits. -/
theorem hcredits_discard (n : ℤ) (N : n ≥ 0) : (\$ n) |==> \[] :=
  ghimpl_haffine_hempty (haffine_hcredits n N)

/-! ## Tick function -/

/-- The `tick` function consumes one time credit (Rocq: `Module Type Tick`). In the
operational semantics a call to `tick` is a no-op; making `tick` abstract forces reasoning
through its specification. -/
structure Tick where
  tick : val
  triple_tick : triple (trm_app tick val_unit) (\$ 1) (fun _ => \[])

namespace TickImpl

def tick : val := val_fix "f" "x" val_unit

theorem triple_tick : triple (trm_app tick val_unit) (\$ 1) (fun _ => \[]) := by
  refine triple_app_fix rfl ?_
  show triple (trm_val val_unit) _ _
  refine triple_conseq_pre_ghost (H2 := \[]) ?_ (hcredits_discard 1 (by norm_num))
  exact triple_val (SLGhost.himpl_refl _)

end TickImpl

/-- The implementation of `Tick` (Rocq: `Module Import TickImpl : Tick`). -/
def TickImpl : Tick := ⟨TickImpl.tick, TickImpl.triple_tick⟩

end SLCredits

end Omni
