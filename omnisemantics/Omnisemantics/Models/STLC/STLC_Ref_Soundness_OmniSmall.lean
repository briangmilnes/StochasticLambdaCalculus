/-
Safety for STLC with references: proof in omni-small-step.

Lean port of `RocqDevelopments/formalmetacoq/ln/STLC_Ref_Soundness_OmniSmall.v` (Arthur Charguéraud).

| # | Rocq | Lean | Note |
| - | ---- | ---- | ---- |
| 1 | top-level names `omnismall`, `post`, … | namespace `Omni.Models.STLC_Ref.Soundness_OmniSmall` | `STLC_Ref_Soundness_OmniBig` also defines `post` |
| 2 | `CoInductive omnismall` | Lean `coinductive omnismall`; `omnismall.coind` is its coinduction principle in functor form | |
| 3 | `Parameter omnismall_equiv_red : forall c P, omnismall c P <-> ((exists c', c --> c') /\ (forall c', c --> c' -> P c'))` (an axiom) | `theorem omnismall_equiv_red` with the added hypotheses `term c.1` and `sto_ok c.2`, proved | the Rocq statement is false: `omnismall_rand` has no `sto_ok` premise while `red_rand` does, and `omnismall_app_1`, `omnismall_set_1` have no `term t2` premise while `red_app_1`, `red_set_1` do; for example `omnismall (trm_app (trm_rand (trm_int 0)) (trm_bvar 0), mu) (fun _ => True)` holds and the configuration has no step. Both hypotheses hold for every well-typed configuration, which is where `soundness_of_omnismall_soundness` uses the lemma |
| 4 | none | added lemmas `value_not_red`, `omnismall_not_value`, `omnismall_red` (the `→` direction), `red_omnismall` (the `←` direction) | the proof of `omnismall_equiv_red` |
| 5 | `post Y T` by `fun '(t,mu) => …` | projections `c.1`, `c.2` | |
| 6 | `0 <= m < max n 1` on `nat` | `m < max n 1` | |
| 7 | tactic `sound_ctx`, `Hint Resolve post_current`, `Hint Constructors typing`, `gen_eq`, `inversions` | explicit terms, `generalize`, `cases` | |
| 8 | the `set` case's store-typing argument | `sto_typing_set` (in `STLC_Ref_Soundness_Common.lean`) | |
-/
import Omnisemantics.Models.STLC.STLC_Ref_Soundness_Common

namespace Omni.Models.STLC_Ref.Soundness_OmniSmall

open Cslib LambdaCalculus.LocallyNameless

/-! ## Omni-small-step semantics -/

/-- `omnismall c P`: `c` is not stuck, and every configuration it reaches in one step
satisfies `P`. -/
coinductive omnismall : conf → (conf → Prop) → Prop
  | omnismall_beta {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      sto_ok mu → term (trm_abs t1) → value t2 → P (open' t1 t2, mu) →
      omnismall (trm_app (trm_abs t1) t2, mu) P
  | omnismall_ref {mu : sto} {t1 : trm} {P : conf → Prop} :
      sto_ok mu → value t1 → (∀ l, l ∉ Context.dom mu → P (trm_loc l, push mu l t1)) →
      omnismall (trm_ref t1, mu) P
  | omnismall_get {mu : sto} {l : loc} {t : trm} {P : conf → Prop} :
      sto_ok mu → binds l t mu → P (t, mu) →
      omnismall (trm_get (trm_loc l), mu) P
  | omnismall_set {mu : sto} {l : loc} {t2 : trm} {P : conf → Prop} :
      sto_ok mu → value t2 → P (trm_unit, push mu l t2) →
      omnismall (trm_set (trm_loc l) t2, mu) P
  | omnismall_rand {mu : sto} {n : ℕ} {P : conf → Prop} :
      (∀ m : ℕ, m < max n 1 → P (trm_int m, mu)) →
      omnismall (trm_rand (trm_int n), mu) P
  | omnismall_app_1 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      omnismall (t1, mu) P1 → (∀ t1' mu', P1 (t1', mu') → P (trm_app t1' t2, mu')) →
      omnismall (trm_app t1 t2, mu) P
  | omnismall_app_2 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      value t1 → omnismall (t2, mu) P1 →
      (∀ t2' mu', P1 (t2', mu') → P (trm_app t1 t2', mu')) →
      omnismall (trm_app t1 t2, mu) P
  | omnismall_ref_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      omnismall (t1, mu) P1 → (∀ t1' mu', P1 (t1', mu') → P (trm_ref t1', mu')) →
      omnismall (trm_ref t1, mu) P
  | omnismall_get_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      omnismall (t1, mu) P1 → (∀ t1' mu', P1 (t1', mu') → P (trm_get t1', mu')) →
      omnismall (trm_get t1, mu) P
  | omnismall_set_1 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      omnismall (t1, mu) P1 → (∀ t1' mu', P1 (t1', mu') → P (trm_set t1' t2, mu')) →
      omnismall (trm_set t1 t2, mu) P
  | omnismall_set_2 (P1 : conf → Prop) {mu : sto} {t1 t2 : trm} {P : conf → Prop} :
      value t1 → omnismall (t2, mu) P1 →
      (∀ t2' mu', P1 (t2', mu') → P (trm_set t1 t2', mu')) →
      omnismall (trm_set t1 t2, mu) P
  | omnismall_rand_1 (P1 : conf → Prop) {mu : sto} {t1 : trm} {P : conf → Prop} :
      omnismall (t1, mu) P1 → (∀ t1' mu', P1 (t1', mu') → P (trm_rand t1', mu')) →
      omnismall (trm_rand t1, mu) P

/-- The coinduction principle of `omnismall`, in functor form. -/
theorem omnismall.coind (pred : conf → (conf → Prop) → Prop)
    (h : ∀ c P, pred c P → omnismall._functor pred c P) :
    ∀ c P, pred c P → omnismall c P :=
  omnismall.coinduct pred fun c P hp =>
    (omnismall._functor.existential_equiv pred c P).1 (h c P hp)

/-! ## Relation with the small-step reduction -/

/-- Values do not reduce. -/
theorem value_not_red {t : trm} {mu : sto} {c' : conf} (Hv : value t) (R : red (t, mu) c') :
    False := by
  cases Hv <;> cases R

/-- `omnismall` never holds of a value. -/
theorem omnismall_not_value {t : trm} {mu : sto} {P : conf → Prop} (Hv : value t)
    (M : omnismall (t, mu) P) : False := by
  cases Hv <;> cases M

/-- The `→` direction of `omnismall_equiv_red`. -/
theorem omnismall_red : ∀ (t : trm) (mu : sto) (P : conf → Prop), omnismall (t, mu) P →
    term t → sto_ok mu → (∃ c', red (t, mu) c') ∧ ∀ c', red (t, mu) c' → P c' := by
  intro t
  induction t with
  | trm_app t1 t2 ih1 ih2 =>
    intro mu P M Ht Hs
    cases Ht with
    | term_app _ _ Ht1 Ht2 =>
    cases M with
    | omnismall_beta hs hterm hv hp =>
      refine ⟨⟨_, .red_beta mu _ t2 hs hterm hv⟩, fun c' R => ?_⟩
      cases R with
      | red_beta => exact hp
      | red_app_1 _ _ _ _ _ _ R1 => exact (value_not_red (.value_abs _ hterm) R1).elim
      | red_app_2 _ _ _ _ _ _ R2 => exact (value_not_red hv R2).elim
    | omnismall_app_1 P1 M1 K =>
      obtain ⟨⟨⟨t1', mu'⟩, R1⟩, H1⟩ := ih1 mu P1 M1 Ht1 Hs
      refine ⟨⟨_, .red_app_1 mu mu' t1 t1' t2 Ht2 R1⟩, fun c' R => ?_⟩
      cases R with
      | red_beta _ _ _ _ hterm _ => exact (omnismall_not_value (.value_abs _ hterm) M1).elim
      | red_app_1 _ _ _ _ _ _ R1' => exact K _ _ (H1 _ R1')
      | red_app_2 _ _ _ _ _ hv1 _ => exact (omnismall_not_value hv1 M1).elim
    | omnismall_app_2 P1 hv1 M2 K =>
      obtain ⟨⟨⟨t2', mu'⟩, R2⟩, H2⟩ := ih2 mu P1 M2 Ht2 Hs
      refine ⟨⟨_, .red_app_2 mu mu' t1 t2 t2' hv1 R2⟩, fun c' R => ?_⟩
      cases R with
      | red_beta _ _ _ _ _ hv2 => exact (omnismall_not_value hv2 M2).elim
      | red_app_1 _ _ _ _ _ _ R1 => exact (value_not_red hv1 R1).elim
      | red_app_2 _ _ _ _ _ _ R2' => exact K _ _ (H2 _ R2')
  | trm_ref t1 ih =>
    intro mu P M Ht Hs
    cases Ht with
    | term_ref _ Ht1 =>
    cases M with
    | omnismall_ref hs hv H =>
      obtain ⟨l, hl⟩ := HasFresh.fresh_exists (Context.dom mu)
      refine ⟨⟨_, .red_ref mu t1 l hs hv hl⟩, fun c' R => ?_⟩
      cases R with
      | red_ref _ _ l' _ _ hl' => exact H l' hl'
      | red_ref_1 _ _ _ _ R1 => exact (value_not_red hv R1).elim
    | omnismall_ref_1 P1 M1 K =>
      obtain ⟨⟨⟨t1', mu'⟩, R1⟩, H1⟩ := ih mu P1 M1 Ht1 Hs
      refine ⟨⟨_, .red_ref_1 mu mu' t1 t1' R1⟩, fun c' R => ?_⟩
      cases R with
      | red_ref _ _ _ _ hv _ => exact (omnismall_not_value hv M1).elim
      | red_ref_1 _ _ _ _ R1' => exact K _ _ (H1 _ R1')
  | trm_get t1 ih =>
    intro mu P M Ht Hs
    cases Ht with
    | term_get _ Ht1 =>
    cases M with
    | omnismall_get hs hb hp =>
      refine ⟨⟨_, .red_get mu _ _ hs hb⟩, fun c' R => ?_⟩
      cases R with
      | red_get _ _ _ _ hb' => rw [binds_functional hb' hb]; exact hp
      | red_get_1 _ _ _ _ R1 => exact (value_not_red (.value_loc _) R1).elim
    | omnismall_get_1 P1 M1 K =>
      obtain ⟨⟨⟨t1', mu'⟩, R1⟩, H1⟩ := ih mu P1 M1 Ht1 Hs
      refine ⟨⟨_, .red_get_1 mu mu' t1 t1' R1⟩, fun c' R => ?_⟩
      cases R with
      | red_get => exact (omnismall_not_value (.value_loc _) M1).elim
      | red_get_1 _ _ _ _ R1' => exact K _ _ (H1 _ R1')
  | trm_set t1 t2 ih1 ih2 =>
    intro mu P M Ht Hs
    cases Ht with
    | term_set _ _ Ht1 Ht2 =>
    cases M with
    | omnismall_set hs hv hp =>
      refine ⟨⟨_, .red_set mu _ t2 hs hv⟩, fun c' R => ?_⟩
      cases R with
      | red_set => exact hp
      | red_set_1 _ _ _ _ _ R1 _ => exact (value_not_red (.value_loc _) R1).elim
      | red_set_2 _ _ _ _ _ _ R2 => exact (value_not_red hv R2).elim
    | omnismall_set_1 P1 M1 K =>
      obtain ⟨⟨⟨t1', mu'⟩, R1⟩, H1⟩ := ih1 mu P1 M1 Ht1 Hs
      refine ⟨⟨_, .red_set_1 mu mu' t1 t1' t2 R1 Ht2⟩, fun c' R => ?_⟩
      cases R with
      | red_set => exact (omnismall_not_value (.value_loc _) M1).elim
      | red_set_1 _ _ _ _ _ R1' _ => exact K _ _ (H1 _ R1')
      | red_set_2 _ _ _ _ _ hv1 _ => exact (omnismall_not_value hv1 M1).elim
    | omnismall_set_2 P1 hv1 M2 K =>
      obtain ⟨⟨⟨t2', mu'⟩, R2⟩, H2⟩ := ih2 mu P1 M2 Ht2 Hs
      refine ⟨⟨_, .red_set_2 mu mu' t1 t2 t2' hv1 R2⟩, fun c' R => ?_⟩
      cases R with
      | red_set _ _ _ _ hv2 => exact (omnismall_not_value hv2 M2).elim
      | red_set_1 _ _ _ _ _ R1 _ => exact (value_not_red hv1 R1).elim
      | red_set_2 _ _ _ _ _ _ R2' => exact K _ _ (H2 _ R2')
  | trm_rand t1 ih =>
    intro mu P M Ht Hs
    cases Ht with
    | term_rand _ Ht1 =>
    cases M with
    | @omnismall_rand _ n _ H =>
      refine ⟨⟨_, .red_rand mu n 0 Hs (by omega)⟩, fun c' R => ?_⟩
      cases R with
      | red_rand _ _ m _ hm => exact H m (by rwa [max_comm])
      | red_rand_1 _ _ _ _ R1 => exact (value_not_red (.value_int _) R1).elim
    | omnismall_rand_1 P1 M1 K =>
      obtain ⟨⟨⟨t1', mu'⟩, R1⟩, H1⟩ := ih mu P1 M1 Ht1 Hs
      refine ⟨⟨_, .red_rand_1 mu mu' t1 t1' R1⟩, fun c' R => ?_⟩
      cases R with
      | red_rand => exact (omnismall_not_value (.value_int _) M1).elim
      | red_rand_1 _ _ _ _ R1' => exact K _ _ (H1 _ R1')
  | trm_bvar => intro mu P M; cases M
  | trm_fvar => intro mu P M; cases M
  | trm_abs => intro mu P M; cases M
  | trm_unit => intro mu P M; cases M
  | trm_int => intro mu P M; cases M
  | trm_loc => intro mu P M; cases M

/-- The `←` direction of `omnismall_equiv_red`; it needs no hypothesis. -/
theorem red_omnismall (c : conf) (P : conf → Prop) (H1 : ∃ c', red c c')
    (H2 : ∀ c', red c c' → P c') : omnismall c P := by
  refine omnismall.coind (fun c P => (∃ c', red c c') ∧ ∀ c', red c c' → P c') ?_ c P ⟨H1, H2⟩
  rintro c P ⟨⟨c0, R⟩, H⟩
  cases R with
  | red_beta mu t1 t2 hs ht hv => exact .omnismall_beta _ hs ht hv (H _ (.red_beta mu t1 t2 hs ht hv))
  | red_ref mu t1 l hs hv _ =>
    exact .omnismall_ref _ hs hv fun l' hl' => H _ (.red_ref mu t1 l' hs hv hl')
  | red_get mu l t hs hb => exact .omnismall_get _ hs hb (H _ (.red_get mu l t hs hb))
  | red_set mu l t2 hs hv => exact .omnismall_set _ hs hv (H _ (.red_set mu l t2 hs hv))
  | red_rand mu n m hs _ =>
    exact .omnismall_rand _ fun m' hm' => H _ (.red_rand mu n m' hs (by rwa [max_comm]))
  | red_app_1 mu mu' t1 t1' t2 ht2 R1 =>
    exact .omnismall_app_1 _ (fun c' => red (t1, mu) c') ⟨⟨_, R1⟩, fun _ h => h⟩
      fun t1'' mu'' h => H _ (.red_app_1 _ _ _ _ _ ht2 h)
  | red_app_2 mu mu' t1 t2 t2' hv1 R2 =>
    exact .omnismall_app_2 _ (fun c' => red (t2, mu) c') hv1 ⟨⟨_, R2⟩, fun _ h => h⟩
      fun t2'' mu'' h => H _ (.red_app_2 _ _ _ _ _ hv1 h)
  | red_ref_1 mu mu' t1 t1' R1 =>
    exact .omnismall_ref_1 _ (fun c' => red (t1, mu) c') ⟨⟨_, R1⟩, fun _ h => h⟩
      fun t1'' mu'' h => H _ (.red_ref_1 _ _ _ _ h)
  | red_get_1 mu mu' t1 t1' R1 =>
    exact .omnismall_get_1 _ (fun c' => red (t1, mu) c') ⟨⟨_, R1⟩, fun _ h => h⟩
      fun t1'' mu'' h => H _ (.red_get_1 _ _ _ _ h)
  | red_set_1 mu mu' t1 t1' t2 R1 ht2 =>
    exact .omnismall_set_1 _ (fun c' => red (t1, mu) c') ⟨⟨_, R1⟩, fun _ h => h⟩
      fun t1'' mu'' h => H _ (.red_set_1 _ _ _ _ _ h ht2)
  | red_set_2 mu mu' t1 t2 t2' hv1 R2 =>
    exact .omnismall_set_2 _ (fun c' => red (t2, mu) c') hv1 ⟨⟨_, R2⟩, fun _ h => h⟩
      fun t2'' mu'' h => H _ (.red_set_2 _ _ _ _ _ hv1 h)
  | red_rand_1 mu mu' t1 t1' R1 =>
    exact .omnismall_rand_1 _ (fun c' => red (t1, mu) c') ⟨⟨_, R1⟩, fun _ h => h⟩
      fun t1'' mu'' h => H _ (.red_rand_1 _ _ _ _ h)

/-- Omni-small-step is equivalent to progress plus a property of every step, for
configurations with a locally closed term and a well-formed store. Rocq states this without
the two hypotheses, as an unproved `Parameter`; see the table in the header. -/
theorem omnismall_equiv_red (c : conf) (P : conf → Prop) (Ht : term c.1) (Hs : sto_ok c.2) :
    omnismall c P ↔ (∃ c', red c c') ∧ ∀ c', red c c' → P c' :=
  ⟨fun M => omnismall_red c.1 c.2 P M Ht Hs, fun ⟨H1, H2⟩ => red_omnismall c P H1 H2⟩

/-! ## Postconditions for types -/

/-- Configurations of a given type, for an extension of the store typing. -/
def post (Y : phi) (T : typ) : conf → Prop :=
  fun c => ∃ Y', «extends» Y Y' ∧ sto_typing Y' c.2 ∧ typing empty Y' c.1 T

/-- The postcondition holds of a well-typed configuration. -/
theorem post_current (Y : phi) (mu : sto) (t : trm) (T : typ) (HS : sto_typing Y mu)
    (HT : typing empty Y t T) : post Y T (t, mu) :=
  ⟨Y, extends_refl Y, HS, HT⟩

/-! ## Omni-small-step soundness -/

/-- Well-typed configurations are values or step to configurations of the same type, for an
extended store typing. -/
def omnismall_soundness : Prop :=
  ∀ mu t Y T, sto_typing Y mu → typing empty Y t T → value t ∨ omnismall (t, mu) (post Y T)

/-- The continuation of a context rule. -/
theorem post_ctx {Y : phi} {T1 T : typ} {K : trm → trm}
    (HK : ∀ Y' t1', «extends» Y Y' → typing empty Y' t1' T1 → typing empty Y' (K t1') T)
    (t1' : trm) (mu' : sto) (H : post Y T1 (t1', mu')) : post Y T (K t1', mu') := by
  obtain ⟨Y', EY, HS', Ht'⟩ := H
  exact ⟨Y', EY, HS', HK Y' t1' EY Ht'⟩

theorem omnismall_soundness_result : omnismall_soundness := by
  intro mu t Y T HS HT
  generalize hE : (empty : env) = E at HT
  induction HT generalizing mu with
  | typing_var _ _ x _ _ hb => subst hE; simp [binds] at hb
  | typing_abs L _ _ U _ t1 M _ =>
    exact .inl (.value_abs t1 (.term_abs L t1 fun x hx => (typing_regular _ _ _ _ (M x hx)).2))
  | typing_app T1 _ _ Y t1 t2 Ht1 Ht2 ih1 ih2 =>
    subst hE
    refine .inr ?_
    rcases ih1 mu HS rfl with V1 | HR1
    · rcases ih2 mu HS rfl with V2 | HR2
      · cases V1 with
        | value_abs t1' hterm =>
          cases Ht1 with
          | typing_abs L _ _ _ _ _ M =>
            refine .omnismall_beta HS.1 hterm V2 (post_current _ _ _ _ HS ?_)
            obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ fv t1')
            simp only [Finset.mem_union, not_or] at hx
            rw [subst_intro x t1' t2 hx.2 (value_regular _ V2)]
            exact typing_subst empty empty Y _ _ x t2 T1 (M x hx.1) Ht2
        | value_unit => cases Ht1
        | value_int n => cases Ht1
        | value_loc l => cases Ht1
      · exact .omnismall_app_2 _ V1 HR2 (post_ctx fun Y' t2' EY Ht2' =>
          .typing_app _ _ _ _ _ _ (typing_stability _ _ _ _ _ Ht1 EY) Ht2')
    · exact .omnismall_app_1 _ HR1 (post_ctx fun Y' t1' EY Ht1' =>
        .typing_app _ _ _ _ _ _ Ht1' (typing_stability _ _ _ _ _ Ht2 EY))
  | typing_unit => exact .inl .value_unit
  | typing_int _ _ n => exact .inl (.value_int n)
  | typing_loc _ _ l => exact .inl (.value_loc l)
  | typing_ref _ Y t1 T0 Ht1 ih =>
    subst hE
    refine .inr ?_
    rcases ih mu HS rfl with V1 | HR1
    · refine .omnismall_ref HS.1 V1 fun l Hl => ?_
      have HlY : l ∉ Context.dom Y := HS.2.1 l Hl
      exact ⟨push Y l T0, extends_push HlY, sto_typing_push Y mu l t1 T0 HS V1 Ht1 Hl HlY,
        .typing_loc _ _ l _ ok_empty (binds_push_self _ _ _)⟩
    · exact .omnismall_ref_1 _ HR1 (post_ctx fun _ _ _ Ht1' => .typing_ref _ _ _ _ Ht1')
  | typing_get _ Y t1 T Ht1 ih =>
    subst hE
    refine .inr ?_
    rcases ih mu HS rfl with V1 | HR1
    · cases V1 with
      | value_loc l0 =>
        cases Ht1 with
        | typing_loc _ _ _ _ _ hb =>
          obtain ⟨r, _, Hr, Tr⟩ := HS.2.2 l0 T hb
          exact .omnismall_get HS.1 Hr (post_current _ _ _ _ HS Tr)
      | value_abs _ _ => cases Ht1
      | value_unit => cases Ht1
      | value_int n => cases Ht1
    · exact .omnismall_get_1 _ HR1 (post_ctx fun _ _ _ Ht1' => .typing_get _ _ _ _ Ht1')
  | typing_set _ Y t1 t2 T0 Ht1 Ht2 ih1 ih2 =>
    subst hE
    refine .inr ?_
    rcases ih1 mu HS rfl with V1 | HR1
    · rcases ih2 mu HS rfl with V2 | HR2
      · cases V1 with
        | value_loc l0 =>
          cases Ht1 with
          | typing_loc _ _ _ _ _ hb =>
            exact .omnismall_set HS.1 V2
              ⟨Y, extends_refl Y, sto_typing_set HS hb V2 Ht2, .typing_unit _ _ ok_empty⟩
        | value_abs _ _ => cases Ht1
        | value_unit => cases Ht1
        | value_int n => cases Ht1
      · exact .omnismall_set_2 _ V1 HR2 (post_ctx fun Y' t2' EY Ht2' =>
          .typing_set _ _ _ _ _ (typing_stability _ _ _ _ _ Ht1 EY) Ht2')
    · exact .omnismall_set_1 _ HR1 (post_ctx fun Y' t1' EY Ht1' =>
        .typing_set _ _ _ _ _ Ht1' (typing_stability _ _ _ _ _ Ht2 EY))
  | typing_rand _ Y t1 Ht1 ih =>
    subst hE
    refine .inr ?_
    rcases ih mu HS rfl with V1 | HR1
    · cases V1 with
      | value_int n =>
        exact .omnismall_rand fun m _ => post_current _ _ _ _ HS (.typing_int _ _ m ok_empty)
      | value_abs _ _ => cases Ht1
      | value_unit => cases Ht1
      | value_loc l => cases Ht1
    · exact .omnismall_rand_1 _ HR1 (post_ctx fun _ _ _ Ht1' => .typing_rand _ _ _ Ht1')

/-! ## Type soundness follows from omni-small-step soundness -/

theorem soundness_of_omnismall_soundness (Sou : omnismall_soundness) : soundness := by
  rintro c ⟨Y, T, HT, HY⟩ c' HR
  induction HR generalizing Y T with
  | reds_here c _ =>
    rcases Sou c.2 c.1 Y T HY HT with HV | M
    · exact .inl HV
    · exact .inr ((omnismall_equiv_red c _ (typing_regular _ _ _ _ HT).2 HY.1).1 M).1
  | reds_step c1 c2 c3 R12 _ ih =>
    rcases Sou c1.2 c1.1 Y T HY HT with HV | M
    · exact (value_not_red HV R12).elim
    · obtain ⟨Y', _, HY', HT'⟩ :=
        ((omnismall_equiv_red c1 _ (typing_regular _ _ _ _ HT).2 HY.1).1 M).2 c2 R12
      exact ih Y' T HT' HY'

end Omni.Models.STLC_Ref.Soundness_OmniSmall
