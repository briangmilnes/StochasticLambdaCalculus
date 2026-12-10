/-
The Calculus of Constructions: subject reduction for `beta` and `beta star`. The
counterpart in Charguéraud's Rocq development is `ln/CoC_Preservation.v` (April 2007; 374
lines, 17 lemmas).

| #  | Rocq                              | Lean                              | Note |
| -- | --------------------------------- | --------------------------------- | ---- |
| 1  | `less_type_any_inv`               | `less_type_any_inv`               | |
| 2  | `less_type_type_inv`              | `less_type_type_inv`              | |
| 3  | `less_prod_any_inv`               | `less_prod_any_inv`               | |
| 4  | `less_prod_prod_inv`              | `less_prod_prod_inv`              | |
| 5  | `typing_prod_inv`                 | `typing_prod_inv`                 | its inner induction (`gen_eq`) is `typing_prod_inv_core` |
| 6  | `typing_abs_inv`                  | `typing_abs_inv`                  | its inner induction is `typing_abs_inv_core` |
| 7  | `typing_prod_type_inv`            | `typing_prod_type_inv`            | |
| 8  | `typing_weaken`                   | `typing_weaken`                   | its inner induction is `typing_weaken_core` |
| 9  | `less_red_out`                    | `less_red_out`                    | |
| 10 | `typing_substitution`             | `typing_substitution`             | its mutual induction (`typing_induct` with `P`, `P0`) is `typing_substitution_core` |
| 11 | `typing_wf_from_context`          | `typing_wf_from_context`          | |
| 12 | `typing_wf_from_typing`           | `typing_wf_from_typing`           | |
| 13 | `env_less_binds`                  | `env_less_binds`                  | |
| 14 | `typing_sub_env`                  | `typing_sub_env`                  | |
| 15 | `subject_reduction_ind`           | `subject_reduction_ind`           | |
| 16 | `subject_reduction_result`        | `subject_reduction_result`        | `subject_reduction beta` |
| 17 | `subject_reduction_star_result`   | `subject_reduction_star_result`   | `subject_reduction (star_ lc beta)` |

Definition: the Rocq `env_less` is `env_less` (constructors `.head`, `.tail`).

Inductions over `typing` use `induction … using typing.rec (motive_2 := …)`; where the Rocq
proof uses the non-mutual `typing_ind`, the `wf` motive is `True`.
-/
import LocallyNameless.Models.CoC.CoC_Conversion

namespace LN.CoC

open trm

/-! ## Inversion lemmas for subtyping -/

theorem less_type_any_inv {T1 T2 : trm} (h : less T1 T2) :
    ∀ i1, conv T1 (.type i1) → ∃ i2, i1 ≤ i2 ∧ conv T2 (.type i2) := by
  induction h with
  | conv h => exact fun i1 C1 => ⟨i1, le_refl _, equiv_.trans (equiv_.sym h) C1⟩
  | @univ i j hij =>
    intro i1 C1
    obtain rfl := conv_type_type_inv C1
    exact ⟨j, hij, equiv_.refl (lc.type j)⟩
  | prod _ _ _ _ => exact fun i1 C1 => (conv_type_prod_inv (equiv_.sym C1)).elim
  | refl _ => exact fun i1 C1 => ⟨i1, le_refl _, C1⟩
  | trans _ _ ih1 ih2 =>
    intro i1 C1
    obtain ⟨i2, h2, C2⟩ := ih1 i1 C1
    obtain ⟨i3, h3, C3⟩ := ih2 i2 C2
    exact ⟨i3, le_trans h2 h3, C3⟩

theorem less_type_type_inv {i j : ℕ} (Le : less (.type i) (.type j)) : i ≤ j := by
  obtain ⟨i', h, C⟩ := less_type_any_inv Le i (equiv_.refl (lc.type i))
  have := conv_type_type_inv C
  omega

theorem less_prod_any_inv {P1 P2 : trm} (h : less P1 P2) :
    ∀ U1 T1, conv P1 (.prod U1 T1) → ∃ U2 T2, conv P2 (.prod U2 T2) ∧ conv U1 U2 ∧
      ∃ L : Finset Atom, ∀ x ∉ L, less (T1 ^ fvar x) (T2 ^ fvar x) := by
  induction h with
  | conv h =>
    intro U1 T1 C1
    have K := (red_regular_conv _ _ C1).2
    cases K with
    | prod L hU hT =>
      exact ⟨U1, T1, equiv_.trans (equiv_.sym h) C1, equiv_.refl hU, L,
        fun x hx => less.refl (hT x hx)⟩
  | univ _ => exact fun U1 T1 C1 => (conv_type_prod_inv C1).elim
  | @prod U U' T T' L hc hl _ =>
    intro U1 T1 C1
    obtain ⟨C11, L1, C12⟩ := conv_prod_prod_inv C1
    have K := red_regular_less _ _ (less.prod L hc hl)
    refine ⟨U', T', equiv_.refl K.2, equiv_.trans (equiv_.sym C11) hc, L ∪ L1, fun x hx => ?_⟩
    simp only [Finset.mem_union, not_or] at hx
    exact less.trans (less.conv (equiv_.sym (C12 x hx.2))) (hl x hx.1)
  | refl _ =>
    intro U1 T1 C1
    have K := (red_regular_conv _ _ C1).2
    cases K with
    | prod L hU hT => exact ⟨U1, T1, C1, equiv_.refl hU, L, fun x hx => less.refl (hT x hx)⟩
  | trans _ _ ih1 ih2 =>
    intro U1 T1 C1
    obtain ⟨U2, T2, C2, C21, L2, C22⟩ := ih1 U1 T1 C1
    obtain ⟨U3, T3, C3, C31, L3, C32⟩ := ih2 U2 T2 C2
    refine ⟨U3, T3, C3, equiv_.trans C21 C31, L2 ∪ L3, fun x hx => ?_⟩
    simp only [Finset.mem_union, not_or] at hx
    exact less.trans (C22 x hx.1) (C32 x hx.2)

theorem less_prod_prod_inv {U1 T1 U2 T2 : trm} (Le : less (.prod U1 T1) (.prod U2 T2)) :
    conv U1 U2 ∧ ∃ L : Finset Atom, ∀ x ∉ L, less (T1 ^ fvar x) (T2 ^ fvar x) := by
  obtain ⟨U2', T2', C, C1', L', C2'⟩ :=
    less_prod_any_inv Le U1 T1 (equiv_.refl (red_regular_less _ _ Le).1)
  obtain ⟨C1, L, C2⟩ := conv_prod_prod_inv C
  refine ⟨equiv_.trans C1' (equiv_.sym C1), L' ∪ L, fun x hx => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  exact less.trans (C2' x hx.1) (less.conv (equiv_.sym (C2 x hx.2)))

/-! ## Inversion lemmas for typing -/

/-- The induction inside the Rocq proof of `typing_prod_inv`. -/
theorem typing_prod_inv_core {E : env trm} {t P : trm} (h : typing E t P) :
    ∀ U T, t = .prod U T → ∃ i k, less (.type i) P ∧ typing E U (.type k) ∧ (i = k ∨ i = 0) ∧
      ∃ L : Finset Atom, ∀ x ∉ L, typing (E & x ~ U) (T ^ fvar x) (.type i) := by
  induction h using typing.rec (motive_2 := fun _ _ => True) with
  | type => intro U T e; cases e
  | var => intro U T e; cases e
  | @prod k L i E U0 T0 hU hT hik =>
    intro U T e
    simp only [prod.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i, k, less.refl (lc.type i), hU, hik, L, hT⟩
  | abs => intro U T e; cases e
  | app => intro U T e; cases e
  | sub _ hle _ _ ih1 _ =>
    intro U T e
    obtain ⟨i', k', hle', hU, hik, L, hT⟩ := ih1 U T e
    exact ⟨i', k', less.trans hle' hle, hU, hik, L, hT⟩
  | nil => trivial
  | cons => trivial

theorem typing_prod_inv {E : env trm} {U T P : trm} (Typ : typing E (.prod U T) P) :
    ∃ i k, less (.type i) P ∧ typing E U (.type k) ∧ (i = k ∨ i = 0) ∧
      ∃ L : Finset Atom, ∀ x ∉ L, typing (E & x ~ U) (T ^ fvar x) (.type i) :=
  typing_prod_inv_core Typ U T rfl

/-- The induction inside the Rocq proof of `typing_abs_inv`. -/
theorem typing_abs_inv_core {E : env trm} {u P : trm} (h : typing E u P) :
    ∀ V t, u = .abs V t → ∃ T i, typing E (.prod V T) (.type i) ∧ less (.prod V T) P ∧
      ∃ L : Finset Atom, ∀ x ∉ L, typing (E & x ~ V) (t ^ fvar x) (T ^ fvar x) := by
  induction h using typing.rec (motive_2 := fun _ _ => True) with
  | type => intro V t e; cases e
  | var => intro V t e; cases e
  | prod => intro V t e; cases e
  | @abs i L E U0 t0 T hP ht =>
    intro V t e
    simp only [abs.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨T, i, hP, less.refl (regular_typing hP).2.2.2.1, L, ht⟩
  | app => intro V t e; cases e
  | sub _ hle _ _ ih1 _ =>
    intro V t e
    obtain ⟨T', i', hP, hle', L, ht⟩ := ih1 V t e
    exact ⟨T', i', hP, less.trans hle' hle, L, ht⟩
  | nil => trivial
  | cons => trivial

theorem typing_abs_inv {E : env trm} {V t P : trm} (Typ : typing E (.abs V t) P) :
    ∃ T i, typing E (.prod V T) (.type i) ∧ less (.prod V T) P ∧
      ∃ L : Finset Atom, ∀ x ∉ L, typing (E & x ~ V) (t ^ fvar x) (T ^ fvar x) :=
  typing_abs_inv_core Typ V t rfl

theorem typing_prod_type_inv {E : env trm} {U T : trm} {i : ℕ}
    (Typ : typing E (.prod U T) (.type i)) :
    ∃ L : Finset Atom, ∀ x ∉ L, typing (E & x ~ U) (T ^ fvar x) (.type i) := by
  obtain ⟨i', k', Le, _, _, L, TypT⟩ := typing_prod_inv Typ
  exact ⟨L, fun x hx =>
    typing.sub (i + 1) Le (TypT x hx) (typing.type (regular_typing (TypT x hx)).1)⟩

/-! ## Typing preserved by weakening -/

/-- The induction inside the Rocq proof of `typing_weaken`, generalized over the environment. -/
theorem typing_weaken_core {E F : env trm} {Env : env trm} {t T : trm} (h : typing Env t T) :
    ∀ G, Env = E & G → wf (E & F & G) → typing (E & F & G) t T := by
  induction h using typing.rec (motive_2 := fun _ _ => True) with
  | type => intro G _ W; exact typing.type W
  | var _ hb =>
    intro G e W
    subst e
    exact typing.var W (binds_weaken hb (ok_from_wf W))
  | @prod k L i Env U T _ _ hik ih1 ih2 =>
    intro G e W
    subst e
    have hU := ih1 G rfl W
    refine typing.prod (L ∪ dom (E & F & G)) hU (fun y hy => ?_) hik
    simp only [Finset.mem_union, not_or] at hy
    exact ih2 y hy.1 (G & y ~ U) rfl (wf.cons hy.2 hU)
  | @abs i L Env U t T _ _ ih1 ih2 =>
    intro G e W
    subst e
    have hP := ih1 G rfl W
    obtain ⟨_, k, _, hU, _⟩ := typing_prod_inv hP
    refine typing.abs (L ∪ dom (E & F & G)) hP fun y hy => ?_
    simp only [Finset.mem_union, not_or] at hy
    exact ih2 y hy.1 (G & y ~ U) rfl (wf.cons hy.2 hU)
  | app _ _ ih1 ih2 => intro G e W; exact typing.app (ih1 G e W) (ih2 G e W)
  | sub i hle _ _ ih1 ih2 => intro G e W; exact typing.sub i hle (ih1 G e W) (ih2 G e W)
  | nil => trivial
  | cons => trivial

theorem typing_weaken {G E F : env trm} {t T : trm} (Typ : typing (E & G) t T)
    (W : wf (E & F & G)) : typing (E & F & G) t T :=
  typing_weaken_core Typ G rfl W

/-! ## Subtyping preserved by substitution -/

theorem less_red_out : red_out less := by
  intro x u t t' hu h
  induction h with
  | conv h => exact less.conv (conv_red_out x u _ _ hu h)
  | univ h => exact less.univ h
  | @prod U U' T T' L hc _ ih =>
    simp only [subst]
    refine less.prod (L ∪ {x}) (conv_red_out x u _ _ hu hc) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var T hy.2 hu, subst_open_var T' hy.2 hu]
    exact ih y hy.1
  | refl h => exact less.refl (subst_term hu h)
  | trans _ _ ih1 ih2 => exact less.trans ih1 ih2

/-! ## Typing preserved by substitution -/

/-- The mutual induction (`typing_induct` with motives `P` and `P0`) inside the Rocq proof
of `typing_substitution`. -/
theorem typing_substitution_core {V v : trm} {E : env trm} {x : Atom} (Typv : typing E v V)
    {G : env trm} {t T : trm} (h : typing G t T) :
    ∀ F, G = E & x ~ V & F → typing (E & map (subst x v) F) (subst x v t) (subst x v T) := by
  have hv : lc v := (regular_typing Typv).2.2.2.1
  induction h using typing.rec
    (motive_2 := fun G _ => ∀ F, G = E & x ~ V & F → wf (E & map (subst x v) F)) with
  | type _ ih => intro F e; exact typing.type (ih F e)
  | @var G y U hw hb ih =>
    intro F e
    subst e
    have W := ih F rfl
    by_cases hyx : y = x
    · subst hyx
      obtain rfl : U = V := binds_functional hb (binds_mid (ok_from_wf hw))
      simp only [subst, ↓reduceIte]
      rw [subst_fresh (notin_fv_from_wf hw)]
      exact typing_weaken (G := []) (E := E) (F := map (subst y v) F) Typv W
    · simp only [subst, hyx, ↓reduceIte]
      rcases binds_not_middle_inv hb hyx with hbF | ⟨hyF, hbE⟩
      · exact typing.var W (binds_concat_right E (binds_map (subst x v) hbF))
      · rw [subst_fresh (notin_fv_from_binds' hw hbE)]
        exact typing.var W (binds_concat_left _ hbE (by simpa using hyF))
  | @prod k L i G U T _ _ hik ih1 ih2 =>
    intro F e
    subst e
    have h1 := ih1 F rfl
    simp only [subst] at h1 ⊢
    refine typing.prod (L ∪ {x}) h1 (fun y hy => ?_) hik
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var T hy.2 hv]
    exact ih2 y hy.1 (F & y ~ U) rfl
  | @abs i L G U t T _ _ ih1 ih2 =>
    intro F e
    subst e
    have h1 := ih1 F rfl
    simp only [subst] at h1 ⊢
    refine typing.abs (L ∪ {x}) h1 fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_open_var t hy.2 hv, subst_open_var T hy.2 hv]
    exact ih2 y hy.1 (F & y ~ U) rfl
  | app _ _ ih1 ih2 =>
    intro F e
    rw [subst_open hv]
    have h1 := ih1 F e
    simp only [subst] at h1
    exact typing.app h1 (ih2 F e)
  | sub i hle _ _ ih1 ih2 =>
    intro F e
    have h2 := ih2 F e
    simp only [subst] at h2
    exact typing.sub i (less_red_out x v _ _ hv hle) (ih1 F e) h2
  | nil F e => cases F <;> cases e
  | @cons i G y U hy hU ih F e =>
    cases F with
    | nil =>
      simp only [concat_single, concat_nil, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact (regular_typing hU).1
    | cons p F =>
      obtain ⟨z, W⟩ := p
      simp only [concat_single, concat_cons, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      have h := ih F rfl
      simp only [subst] at h
      have hy' : y ∉ dom (E & map (subst x v) F) := by
        simp only [dom_concat, dom_map, dom_cons, Finset.mem_union, Finset.mem_insert,
          not_or] at hy ⊢
        exact ⟨hy.1.2, hy.2⟩
      exact wf.cons hy' h

theorem typing_substitution {V : trm} {F : env trm} {v : trm} {E : env trm} {x : Atom}
    {t T : trm} (Typv : typing E v V) (Typt : typing (E & x ~ V & F) t T) :
    typing (E & map (subst x v) F) (subst x v t) (subst x v T) :=
  typing_substitution_core Typv Typt F rfl

/-! ## Types are themselves well typed -/

theorem typing_wf_from_context {x : Atom} {U : trm} {E : env trm} (B : binds x U E)
    (W : wf E) : ∃ i, typing E U (.type i) := by
  induction E using env_ind with
  | h0 => exact absurd B binds_empty_inv
  | h1 E y V ih =>
    rcases binds_push_inv B with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · obtain ⟨i, _, hV⟩ := wf_cons_inv W
      exact ⟨i, typing_weaken (G := []) (E := E) (F := x ~ U) hV W⟩
    · obtain ⟨k, hk⟩ := ih hb (wf_push_inv W).1
      exact ⟨k, typing_weaken (G := []) (E := E) (F := y ~ V) hk W⟩

theorem typing_wf_from_typing {E : env trm} {t T : trm} (h : typing E t T) :
    ∃ i, typing E T (.type i) := by
  induction h using typing.rec (motive_2 := fun _ _ => True) with
  | @type E i hw _ => exact ⟨i + 1 + 1, typing.type hw⟩
  | var hw hb _ => exact typing_wf_from_context hb hw
  | @prod k L i E U T hU _ _ _ _ => exact ⟨i + 1, typing.type (regular_typing hU).1⟩
  | @abs i _ _ _ _ _ hP _ _ _ => exact ⟨i, hP⟩
  | @app E t u T U _ hu ih1 _ =>
    obtain ⟨i, Typ⟩ := ih1
    obtain ⟨i', _, _, _, _, L, TypT⟩ := typing_prod_inv Typ
    obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv T)
    simp only [Finset.mem_union, not_or] at hx
    refine ⟨i', ?_⟩
    rw [subst_intro u hx.2]
    exact typing_substitution (F := []) (x := x) hu (TypT x hx.1)
  | sub i _ _ hU _ _ => exact ⟨i, hU⟩
  | nil => trivial
  | cons => trivial

/-! ## Typing preserved by subtyping in the environment -/

/-- `env_less E' E`: `E'` is `E` with one binding replaced by a subtype. -/
inductive env_less : env trm → env trm → Prop
  | head {E : env trm} {U U' : trm} {x : Atom} : less U U' → env_less (E & x ~ U) (E & x ~ U')
  | tail {E E' : env trm} {x : Atom} {U : trm} :
      lc U → env_less E E' → env_less (E & x ~ U) (E' & x ~ U)

theorem env_less_binds {x : Atom} {U : trm} {E E' : env trm} (Le : env_less E' E)
    (WfE : wf E) (WfE' : wf E') (Has : binds x U E) :
    binds x U E' ∨ ∃ U' i, binds x U' E' ∧ less U' U ∧ typing E' U (.type i) := by
  induction Le with
  | @head E0 U0 U0' y hle =>
    rcases binds_push_inv Has with ⟨rfl, rfl⟩ | ⟨hxy, hb⟩
    · obtain ⟨i, _, hU'⟩ := wf_cons_inv WfE
      exact Or.inr ⟨U0, i, binds_push_eq _ _ _, hle,
        typing_weaken (G := []) (E := E0) (F := x ~ U0) hU' WfE'⟩
    · exact Or.inl (binds_push_neq hb hxy)
  | @tail E0 E0' y U0 _ _ ih =>
    rcases binds_push_inv Has with ⟨rfl, rfl⟩ | ⟨hxy, hb⟩
    · exact Or.inl (binds_push_eq _ _ _)
    · rcases ih (wf_push_inv WfE).1 (wf_push_inv WfE').1 hb with hb' | ⟨U', i', P1, P2, P3⟩
      · exact Or.inl (binds_push_neq hb' hxy)
      · exact Or.inr ⟨U', i', binds_push_neq P1 hxy, P2,
          typing_weaken (G := []) (E := E0) (F := y ~ U0) P3 WfE'⟩

theorem typing_sub_env {E : env trm} {t T : trm} (Typ : typing E t T) :
    ∀ E', env_less E' E → wf E' → typing E' t T := by
  induction Typ using typing.rec (motive_2 := fun _ _ => True) with
  | type => intro E' _ W; exact typing.type W
  | var hw hb =>
    intro E' C W
    rcases env_less_binds C hw W hb with B | ⟨U', i, B, Le, Typ⟩
    · exact typing.var W B
    · exact typing.sub i Le (typing.var W B) Typ
  | @prod k L i E U T hU _ hik ih1 ih2 =>
    intro E' C W
    have hU' := ih1 E' C W
    refine typing.prod (L ∪ dom E') hU' (fun y hy => ?_) hik
    simp only [Finset.mem_union, not_or] at hy
    exact ih2 y hy.1 (E' & y ~ U) (env_less.tail (regular_typing hU).2.2.2.1 C) (wf.cons hy.2 hU')
  | @abs i L E U t T _ _ ih1 ih2 =>
    intro E' C W
    have TypP := ih1 E' C W
    obtain ⟨_, k, _, Typt1, _⟩ := typing_prod_inv TypP
    refine typing.abs (L ∪ dom E') TypP fun y hy => ?_
    simp only [Finset.mem_union, not_or] at hy
    exact ih2 y hy.1 (E' & y ~ U) (env_less.tail (regular_typing Typt1).2.2.2.1 C)
      (wf.cons hy.2 Typt1)
  | app _ _ ih1 ih2 => intro E' C W; exact typing.app (ih1 E' C W) (ih2 E' C W)
  | sub i hle _ _ ih1 ih2 => intro E' C W; exact typing.sub i hle (ih1 E' C W) (ih2 E' C W)
  | nil => trivial
  | cons => trivial

/-! ## Subject reduction: induction -/

theorem subject_reduction_ind {E : env trm} {t T : trm} (Typ : typing E t T) :
    ∀ t', beta t t' → typing E t' T := by
  induction Typ using typing.rec (motive_2 := fun _ _ => True) with
  | type => intro t' Red; cases Red
  | var => intro t' Red; cases Red
  | @prod k L i E U T hU hT hik ih1 ih2 =>
    intro t' Red
    cases Red with
    | prod1 _ hUU =>
      -- case: trm_prod 1
      have hU' := ih1 _ hUU
      refine typing.prod (L ∪ dom E) hU' (fun y hy => ?_) hik
      simp only [Finset.mem_union, not_or] at hy
      exact typing_sub_env (hT y hy.1) _
        (env_less.head (less.conv (equiv_.sym (equiv_.step hUU)))) (wf.cons hy.2 hU')
    | prod2 L' _ hTT =>
      -- case: trm_prod 2
      refine typing.prod (L ∪ L') hU (fun y hy => ?_) hik
      simp only [Finset.mem_union, not_or] at hy
      exact ih2 y hy.1 _ (hTT y hy.2)
  | @abs i L E U t T hP ht ih1 ih2 =>
    intro t' Red
    cases Red with
    | @abs1 _ U' _ _ hUU =>
      -- case: trm_abs 1
      have hbT : body T := body_prod2 (regular_typing hP).2.2.2.1
      have Typt1'T := ih1 (.prod U' T) (beta.prod1 hbT hUU)
      obtain ⟨_, k, _, hU', _⟩ := typing_prod_inv Typt1'T
      refine typing.sub i
        (less.prod L (equiv_.sym (equiv_.step hUU))
          fun y hy => less.refl (regular_typing (ht y hy)).2.2.2.2)
        (typing.abs (L ∪ dom E) Typt1'T fun y hy => ?_) hP
      simp only [Finset.mem_union, not_or] at hy
      exact typing_sub_env (ht y hy.1) _
        (env_less.head (less.conv (equiv_.sym (equiv_.step hUU)))) (wf.cons hy.2 hU')
    | abs2 L' _ htt =>
      -- case: trm_abs 2
      refine typing.abs (L ∪ L') hP fun y hy => ?_
      simp only [Finset.mem_union, not_or] at hy
      exact ih2 y hy.1 _ (htt y hy.2)
  | @app E t u T U ht hu ih1 ih2 =>
    intro t' Red
    cases Red with
    | @red t1 t2 _ _ _ =>
      -- case: trm_app, beta reduction
      obtain ⟨T', i, TypP, LeP, L1, Typt2⟩ := typing_abs_inv ht
      obtain ⟨_, k, _, Typt1, _, _⟩ := typing_prod_inv TypP
      obtain ⟨C, L3, LeT⟩ := less_prod_prod_inv LeP
      obtain ⟨j, TypUT⟩ := typing_wf_from_typing ht
      obtain ⟨L4, TypT⟩ := typing_prod_type_inv TypUT
      obtain ⟨x, hx⟩ := exists_fresh (L1 ∪ L3 ∪ L4 ∪ fv t2 ∪ fv T)
      simp only [Finset.mem_union, not_or] at hx
      rw [subst_intro u hx.1.2, subst_intro u hx.2]
      have hu1 : typing E u t1 := typing.sub k (less.conv (equiv_.sym C)) hu Typt1
      have hW : wf (E & x ~ t1) := (regular_typing (Typt2 x hx.1.1.1.1)).1
      have hb : typing (E & x ~ t1) (t2 ^ fvar x) (T ^ fvar x) :=
        typing.sub j (LeT x hx.1.1.1.2) (Typt2 x hx.1.1.1.1)
          (typing_sub_env (TypT x hx.1.1.2) _ (env_less.head (less.conv C)) hW)
      exact typing_substitution (F := []) (x := x) hu1 hb
    | app1 _ htt =>
      -- case: trm_app 1
      exact typing.app (ih1 _ htt) hu
    | @app2 _ _ u' _ huu =>
      -- case: trm_app 2
      obtain ⟨i, TypUT⟩ := typing_wf_from_typing ht
      obtain ⟨L, TypT⟩ := typing_prod_type_inv TypUT
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv T)
      simp only [Finset.mem_union, not_or] at hx
      have hTu : typing E (T ^ u) (.type i) := by
        rw [subst_intro u hx.2]
        exact typing_substitution (F := []) (x := x) hu (TypT x hx.1)
      have hbT : body T := body_prod2 (regular_typing ht).2.2.2.2
      exact typing.sub i (less.conv (conv_from_open_beta hbT huu)) (typing.app ht (ih2 _ huu)) hTu
  | sub i hle _ hU ih1 _ => intro t' Red; exact typing.sub i hle (ih1 _ Red) hU
  | nil => trivial
  | cons => trivial

/-! ## Subject reduction: beta and beta star preserve typing -/

theorem subject_reduction_result : subject_reduction beta :=
  fun _ _ t' _ Red Typ => subject_reduction_ind Typ t' Red

theorem subject_reduction_star_result : subject_reduction (star_ lc beta) := by
  intro E t t' T h
  induction h with
  | refl _ => exact id
  | trans _ _ ih1 ih2 => exact fun Typ => ih2 (ih1 Typ)
  | step h => exact subject_reduction_result E _ _ T h

end LN.CoC
