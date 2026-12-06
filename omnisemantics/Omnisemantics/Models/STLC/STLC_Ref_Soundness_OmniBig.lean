/-
Safety for STLC with references: proof in co-omni-big-step.

Lean port of `RocqDevelopments/formalmetacoq/ln/STLC_Ref_Soundness_OmniBig.v` (Arthur Charguéraud).

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | top-level names `coomnibig`, `post`, `himpl`, … | namespace `Omni.Models.STLC_Ref.Soundness_OmniBig` | `STLC_Ref_Soundness_OmniSmall` also defines `post` |
| 2 | `CoInductive coomnibig` | Lean `coinductive coomnibig`; `coomnibig.coind` is its coinduction principle in functor form | Lean has no `cofix` |
| 3 | `cofix IH` in `coomnibig_conseq` and `coomnibig_soundness_result'` | `coomnibig.coind` with an explicit invariant `pred` | |
| 4 | `coomnibig_soundness_result_without_guard_condition` (ends in `Abort`: Rocq's guard condition rejects the proof) | stated, and proved from `coomnibig_soundness_result` | Lean's coinduction principle has no syntactic guard condition |
| 5 | `post Y T` by `fun '(t,mu) => …` | projections `c.1`, `c.2` | |
| 6 | notation `H1 ==> H2` | `himpl H1 H2` | |
| 7 | `0 <= m < max n 1` on `nat` | `m < max n 1` | |
| 8 | tactic `sound_ctx`, `Hint Extern` for `post`, `tests`, `inverts`, `applys*` | explicit case analysis (`by_cases`, `cases`) and terms | |
| 9 | the `set` case's store-typing argument | `sto_typing_set` (in `STLC_Ref_Soundness_Common.lean`) | |
-/
import Omnisemantics.Models.STLC.STLC_Ref_Soundness_Common

namespace Omni.Models.STLC_Ref.Soundness_OmniBig

open Cslib LambdaCalculus.LocallyNameless

/-! ## Co-omni-big-step semantics -/

/-- `coomnibig c P`: no evaluation of `c` gets stuck, and the final configurations it reaches
satisfy `P`. Coinductive: partial correctness. Each rule evaluates exactly one subterm
(pretty-big-step presentation). -/
coinductive coomnibig : conf → (conf → Prop) → Prop
  | coomnibig_val {c : conf} {P : conf → Prop} :
      value c.1 → P c → coomnibig c P
  | coomnibig_beta {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      sto_ok mu → term (trm_abs t1) → value t2 →
      coomnibig (open' t1 t2, mu) P →
      coomnibig (trm_app (trm_abs t1) t2, mu) P
  | coomnibig_rand {mu : sto} {n : ℕ} {P : conf → Prop} :
      (∀ m : ℕ, m < max n 1 → P (trm_int m, mu)) →
      coomnibig (trm_rand (trm_int n), mu) P
  | coomnibig_ref {mu : sto} {t1 : trm} {P : conf → Prop} :
      sto_ok mu → value t1 →
      (∀ l, l ∉ Context.dom mu → P (trm_loc l, push mu l t1)) →
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get {mu : sto} {l : loc} {t : trm} {P : conf → Prop} :
      sto_ok mu → binds l t mu → P (t, mu) →
      coomnibig (trm_get (trm_loc l), mu) P
  | coomnibig_set {mu : sto} {l : loc} {t2 : trm} {P : conf → Prop} :
      sto_ok mu → value t2 → P (trm_unit, push mu l t2) →
      coomnibig (trm_set (trm_loc l) t2, mu) P
  | coomnibig_app_1 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      ¬ value t1 → coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1', mu') → coomnibig (trm_app t1' t2, mu') P) →
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_app_2 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      value t1 → ¬ value t2 → coomnibig (t2, mu) P1 →
      (∀ t2' mu', P1 (t2', mu') → coomnibig (trm_app t1 t2', mu') P) →
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_ref_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      ¬ value t1 → coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1', mu') → coomnibig (trm_ref t1', mu') P) →
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1', mu') → coomnibig (trm_get t1', mu') P) →
      coomnibig (trm_get t1, mu) P
  | coomnibig_set_1 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      ¬ value t1 → coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1', mu') → coomnibig (trm_set t1' t2, mu') P) →
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_set_2 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      value t1 → ¬ value t2 → coomnibig (t2, mu) P1 →
      (∀ t2' mu', P1 (t2', mu') → coomnibig (trm_set t1 t2', mu') P) →
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_rand_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      ¬ value t1 → coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1', mu') → coomnibig (trm_rand t1', mu') P) →
      coomnibig (trm_rand t1, mu) P

/-- The coinduction principle of `coomnibig`, in functor form. -/
theorem coomnibig.coind (pred : conf → (conf → Prop) → Prop)
    (h : ∀ c P, pred c P → coomnibig._functor pred c P) :
    ∀ c P, pred c P → coomnibig c P :=
  coomnibig.coinduct pred fun c P hp =>
    (coomnibig._functor.existential_equiv pred c P).1 (h c P hp)

/-! ## Statement -/

/-- The postcondition of a well-typed configuration; in big-step, postconditions are about
final configurations only. -/
def post (Y : phi) (T : typ) : conf → Prop :=
  fun c => ∃ Y', «extends» Y Y' ∧ sto_typing Y' c.2 ∧ value c.1 ∧ typing empty Y' c.1 T

/-- Co-omni-big-step soundness: well-typed configurations reach only final configurations
satisfying the postcondition of their type. -/
def coomnibig_soundness : Prop :=
  ∀ mu t Y T, sto_typing Y mu → typing empty Y t T → coomnibig (t, mu) (post Y T)

/-! ## Entailment -/

/-- Entailment between predicates on configurations. -/
def himpl (H1 H2 : conf → Prop) : Prop := ∀ h, H1 h → H2 h

theorem himpl_refl (H : conf → Prop) : himpl H H := fun _ M => M

theorem himpl_trans (H2 : conf → Prop) {H1 H3 : conf → Prop} (M1 : himpl H1 H2)
    (M2 : himpl H2 H3) : himpl H1 H3 :=
  fun h M => M2 h (M1 h M)

/-! ## Covariance and extensions -/

/-- `coomnibig` is covariant in the postcondition. -/
theorem coomnibig_conseq (c : conf) (P1 Q2 : conf → Prop) (M : coomnibig c P1)
    (W : himpl P1 Q2) : coomnibig c Q2 := by
  refine coomnibig.coind (fun c Q => ∃ P, coomnibig c P ∧ himpl P Q) ?_ c Q2 ⟨P1, M, W⟩
  rintro c Q ⟨P, M, W⟩
  cases M with
  | coomnibig_val hv hp => exact .coomnibig_val _ hv (W _ hp)
  | coomnibig_beta h1 h2 h3 M => exact .coomnibig_beta _ h1 h2 h3 ⟨P, M, W⟩
  | coomnibig_rand h => exact .coomnibig_rand _ fun m hm => W _ (h m hm)
  | coomnibig_ref h1 h2 h => exact .coomnibig_ref _ h1 h2 fun l hl => W _ (h l hl)
  | coomnibig_get h1 h2 hp => exact .coomnibig_get _ h1 h2 (W _ hp)
  | coomnibig_set h1 h2 hp => exact .coomnibig_set _ h1 h2 (W _ hp)
  | coomnibig_app_1 P1 hnv M1 M2 =>
    exact .coomnibig_app_1 _ P1 hnv ⟨P1, M1, himpl_refl _⟩ fun t1' mu' h => ⟨P, M2 t1' mu' h, W⟩
  | coomnibig_app_2 P1 hv hnv M1 M2 =>
    exact .coomnibig_app_2 _ P1 hv hnv ⟨P1, M1, himpl_refl _⟩
      fun t2' mu' h => ⟨P, M2 t2' mu' h, W⟩
  | coomnibig_ref_1 P1 hnv M1 M2 =>
    exact .coomnibig_ref_1 _ P1 hnv ⟨P1, M1, himpl_refl _⟩ fun t1' mu' h => ⟨P, M2 t1' mu' h, W⟩
  | coomnibig_get_1 P1 M1 M2 =>
    exact .coomnibig_get_1 _ P1 ⟨P1, M1, himpl_refl _⟩ fun t1' mu' h => ⟨P, M2 t1' mu' h, W⟩
  | coomnibig_set_1 P1 hnv M1 M2 =>
    exact .coomnibig_set_1 _ P1 hnv ⟨P1, M1, himpl_refl _⟩ fun t1' mu' h => ⟨P, M2 t1' mu' h, W⟩
  | coomnibig_set_2 P1 hv hnv M1 M2 =>
    exact .coomnibig_set_2 _ P1 hv hnv ⟨P1, M1, himpl_refl _⟩
      fun t2' mu' h => ⟨P, M2 t2' mu' h, W⟩
  | coomnibig_rand_1 P1 hnv M1 M2 =>
    exact .coomnibig_rand_1 _ P1 hnv ⟨P1, M1, himpl_refl _⟩
      fun t1' mu' h => ⟨P, M2 t1' mu' h, W⟩

theorem extends_trans (Y2 : phi) {Y1 Y3 : phi} (E1 : «extends» Y1 Y2) (E2 : «extends» Y2 Y3) :
    «extends» Y1 Y3 :=
  fun x v B => E2 x v (E1 x v B)

theorem post_extends (Y Y' : phi) (T : typ) (EY : «extends» Y Y') :
    himpl (post Y' T) (post Y T) := by
  rintro c ⟨Y'', EY', Hs, Hv, Ht⟩
  exact ⟨Y'', extends_trans Y' EY EY', Hs, Hv, Ht⟩

/-! ## Type soundness -/

/-- The invariant of the coinduction: a well-typed configuration whose postcondition `P`
over-approximates the postcondition of its type. -/
def sound_inv (c : conf) (P : conf → Prop) : Prop :=
  ∃ Y T, sto_typing Y c.2 ∧ typing empty Y c.1 T ∧ himpl (post Y T) P

/-- The continuation of a context rule: a sub-configuration that reached `post Y T1`
in an extended store typing `Y'` can be plugged back. -/
theorem sound_inv_ctx {Y : phi} {T1 T : typ} {P : conf → Prop} {K : trm → trm}
    (HQ : himpl (post Y T) P)
    (HK : ∀ Y' t1', «extends» Y Y' → typing empty Y' t1' T1 → typing empty Y' (K t1') T)
    (t1' : trm) (mu' : sto) (H : post Y T1 (t1', mu')) : sound_inv (K t1', mu') P := by
  obtain ⟨Y', EY, HS', _, Ht'⟩ := H
  exact ⟨Y', T, HS', HK Y' t1' EY Ht', himpl_trans _ (post_extends Y Y' T EY) HQ⟩

theorem value_post {Y : phi} {T : typ} {P : conf → Prop} {t : trm} {mu : sto}
    (HQ : himpl (post Y T) P) (HS : sto_typing Y mu) (Hv : value t) (Ht : typing empty Y t T) :
    P (t, mu) :=
  HQ _ ⟨Y, extends_refl Y, HS, Hv, Ht⟩

/-- Soundness, with a postcondition `P` that over-approximates `post Y T` (the form Rocq's
guard condition requires). -/
theorem coomnibig_soundness_result' (t : trm) (mu : sto) (Y : phi) (T : typ)
    (P : conf → Prop) (HS : sto_typing Y mu) (HT : typing empty Y t T)
    (HQ : himpl (post Y T) P) : coomnibig (t, mu) P := by
  refine coomnibig.coind sound_inv ?_ (t, mu) P ⟨Y, T, HS, HT, HQ⟩
  rintro ⟨t, mu⟩ P ⟨Y, T, HS, HT, HQ⟩
  simp only at HS HT
  cases HT with
  | typing_var _ _ x _ _ hb => simp [binds] at hb
  | typing_abs L _ _ U T' t1 M =>
    have Wf1 : term (trm_abs t1) :=
      .term_abs L t1 fun x hx => (typing_regular _ _ _ _ (M x hx)).2
    exact .coomnibig_val _ (.value_abs t1 Wf1)
      (value_post HQ HS (.value_abs t1 Wf1) (.typing_abs L _ _ U T' t1 M))
  | typing_app T1 _ _ _ t1 t2 Ht1 Ht2 =>
    by_cases V1 : value t1
    · by_cases V2 : value t2
      · cases V1 with
        | value_abs t1' hterm =>
          cases Ht1 with
          | typing_abs L _ _ _ _ _ M =>
            refine .coomnibig_beta _ HS.1 hterm V2 ⟨Y, T, HS, ?_, HQ⟩
            obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ fv t1')
            simp only [Finset.mem_union, not_or] at hx
            simp only
            rw [subst_intro x t1' t2 hx.2 (value_regular _ V2)]
            exact typing_subst empty empty Y _ T x t2 T1 (M x hx.1) Ht2
        | value_unit => cases Ht1
        | value_int n => cases Ht1
        | value_loc l => cases Ht1
      · exact .coomnibig_app_2 _ (post Y T1) V1 V2 ⟨Y, T1, HS, Ht2, himpl_refl _⟩
          (sound_inv_ctx HQ fun Y' t2' EY Ht2' =>
            .typing_app _ _ _ _ _ _ (typing_stability _ _ _ _ _ Ht1 EY) Ht2')
    · exact .coomnibig_app_1 _ (post Y (typ_arrow T1 T)) V1 ⟨Y, _, HS, Ht1, himpl_refl _⟩
        (sound_inv_ctx HQ fun Y' t1' EY Ht1' =>
          .typing_app _ _ _ _ _ _ Ht1' (typing_stability _ _ _ _ _ Ht2 EY))
  | typing_unit _ _ hok =>
    exact .coomnibig_val _ .value_unit (value_post HQ HS .value_unit (.typing_unit _ _ hok))
  | typing_int _ _ n hok =>
    exact .coomnibig_val _ (.value_int n) (value_post HQ HS (.value_int n) (.typing_int _ _ n hok))
  | typing_loc _ _ l _ hok hb =>
    exact .coomnibig_val _ (.value_loc l)
      (value_post HQ HS (.value_loc l) (.typing_loc _ _ l _ hok hb))
  | typing_ref _ _ t1 T0 Ht1 =>
    by_cases V1 : value t1
    · refine .coomnibig_ref _ HS.1 V1 fun l Hl => HQ _ ?_
      have HlY : l ∉ Context.dom Y := HS.2.1 l Hl
      exact ⟨push Y l T0, extends_push HlY, sto_typing_push Y mu l t1 T0 HS V1 Ht1 Hl HlY,
        .value_loc l, .typing_loc _ _ l _ ok_empty (binds_push_self _ _ _)⟩
    · exact .coomnibig_ref_1 _ (post Y T0) V1 ⟨Y, T0, HS, Ht1, himpl_refl _⟩
        (sound_inv_ctx HQ fun _ _ _ Ht1' => .typing_ref _ _ _ _ Ht1')
  | typing_get _ _ t1 _ Ht1 =>
    by_cases V1 : value t1
    · cases V1 with
      | value_loc l0 =>
        cases Ht1 with
        | typing_loc _ _ _ _ _ hb =>
          obtain ⟨r, Vr, Hr, Tr⟩ := HS.2.2 l0 T hb
          exact .coomnibig_get _ HS.1 Hr (value_post HQ HS Vr Tr)
      | value_abs _ _ => cases Ht1
      | value_unit => cases Ht1
      | value_int n => cases Ht1
    · exact .coomnibig_get_1 _ (post Y (typ_ref T)) ⟨Y, _, HS, Ht1, himpl_refl _⟩
        (sound_inv_ctx HQ fun _ _ _ Ht1' => .typing_get _ _ _ _ Ht1')
  | typing_set _ _ t1 t2 T0 Ht1 Ht2 =>
    by_cases V1 : value t1
    · by_cases V2 : value t2
      · cases V1 with
        | value_loc l0 =>
          cases Ht1 with
          | typing_loc _ _ _ _ hok hb =>
            exact .coomnibig_set _ HS.1 V2
              (value_post HQ (sto_typing_set HS hb V2 Ht2) .value_unit (.typing_unit _ _ hok))
        | value_abs _ _ => cases Ht1
        | value_unit => cases Ht1
        | value_int n => cases Ht1
      · exact .coomnibig_set_2 _ (post Y T0) V1 V2 ⟨Y, T0, HS, Ht2, himpl_refl _⟩
          (sound_inv_ctx HQ fun Y' t2' EY Ht2' =>
            .typing_set _ _ _ _ _ (typing_stability _ _ _ _ _ Ht1 EY) Ht2')
    · exact .coomnibig_set_1 _ (post Y (typ_ref T0)) V1 ⟨Y, _, HS, Ht1, himpl_refl _⟩
        (sound_inv_ctx HQ fun Y' t1' EY Ht1' =>
          .typing_set _ _ _ _ _ Ht1' (typing_stability _ _ _ _ _ Ht2 EY))
  | typing_rand _ _ t1 Ht1 =>
    by_cases V1 : value t1
    · cases V1 with
      | value_int n =>
        exact .coomnibig_rand _ fun m _ =>
          value_post HQ HS (.value_int m) (.typing_int _ _ m ok_empty)
      | value_abs _ _ => cases Ht1
      | value_unit => cases Ht1
      | value_loc l => cases Ht1
    · exact .coomnibig_rand_1 _ (post Y typ_int) V1 ⟨Y, _, HS, Ht1, himpl_refl _⟩
        (sound_inv_ctx HQ fun _ _ _ Ht1' => .typing_rand _ _ _ Ht1')

/-- Co-omni-big-step soundness. -/
theorem coomnibig_soundness_result : coomnibig_soundness :=
  fun _ _ _ _ HM HT => coomnibig_soundness_result' _ _ _ _ _ HM HT (himpl_refl _)

/-- The statement Rocq's guard condition rejects (`Abort` in Rocq). -/
theorem coomnibig_soundness_result_without_guard_condition : coomnibig_soundness :=
  coomnibig_soundness_result

end Omni.Models.STLC_Ref.Soundness_OmniBig
