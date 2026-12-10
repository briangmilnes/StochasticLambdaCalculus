/-
Type soundness for System F with subtyping: the properties of subtyping (reflexivity,
weakening, narrowing, transitivity: POPLmark 1A), the properties of typing, and preservation
and progress. The counterpart in Charguéraud's Rocq development is `ln/Fsub_Soundness.v`
(Aydemir and Charguéraud, March 2007). The parenthesised numbers are the Rocq file's labels
for the lemmas of the POPLmark
challenge description.

| #  | Rocq                          | Lean                          | Statement |
| -- | ----------------------------- | ----------------------------- | --------- |
| 1  | `sub_reflexivity` (1)         | `sub_reflexivity`             | okt E ∧ wft E T ⇒ E ⊢ T <: T |
| 2  | `sub_weakening` (2)           | `sub_weakening`               | E, G ⊢ S <: T ∧ okt (E, F, G) ⇒ E, F, G ⊢ S <: T |
| 3  | `transitivity_on` (definition) | `transitivity_on`            | ∀ E S T, E ⊢ S <: Q ⇒ E ⊢ Q <: T ⇒ E ⊢ S <: T |
| 4  | `sub_narrowing_aux` (3)       | `sub_narrowing_aux`           | narrowing, given transitivity at `Q` |
| 5  | `sub_transitivity` (3)        | `sub_transitivity`            | `transitivity_on Q` for every `Q` |
| 6  | `sub_narrowing` (3)           | `sub_narrowing`               | E ⊢ P <: Q ∧ E, Z <: Q, F ⊢ S <: T ⇒ E, Z <: P, F ⊢ S <: T |
| 7  | `sub_through_subst_tt` (10)   | `sub_through_subst_tt`        | type substitution preserves subtyping |
| 8  | `typing_weakening` (5)        | `typing_weakening`            | E, G ⊢ e : T ∧ okt (E, F, G) ⇒ E, F, G ⊢ e : T |
| 9  | `sub_strengthening` (6)       | `sub_strengthening`           | E, x : U, F ⊢ S <: T ⇒ E, F ⊢ S <: T |
| 10 | `typing_narrowing` (7)        | `typing_narrowing`            | E ⊢ P <: Q ∧ E, X <: Q, F ⊢ e : T ⇒ E, X <: P, F ⊢ e : T |
| 11 | `typing_through_subst_ee` (8) | `typing_through_subst_ee`     | E, x : U, F ⊢ e : T ∧ E ⊢ u : U ⇒ E, F ⊢ [x ~> u] e : T |
| 12 | `typing_through_subst_te` (11) | `typing_through_subst_te`    | E, Z <: Q, F ⊢ e : T ∧ E ⊢ P <: Q ⇒ E, [Z ~> P] F ⊢ [Z ~> P] e : [Z ~> P] T |
| 13 | `typing_inv_abs` (13)         | `typing_inv_abs`              | inversion of typing for `λ` |
| 14 | `typing_inv_tabs` (13)        | `typing_inv_tabs`             | inversion of typing for `Λ` |
| 15 | `preservation_result` (20)    | `preservation_result`         | `preservation` |
| 16 | `canonical_form_abs` (14)     | `canonical_form_abs`          | a closed value of arrow type is a `λ` |
| 17 | `canonical_form_tabs` (14)    | `canonical_form_tabs`         | a closed value of `∀` type is a `Λ` |
| 18 | `progress_result` (16)        | `progress_result`             | `progress` |

All 17 lemmas (rows other than 3) are proved under the Rocq names with the Rocq hypotheses;
none is "not needed". The Rocq `Section NarrowTrans` only scopes two `Hint`s; Lean needs no section.

`sub_reflexivity` is proved by induction on the `wft E T` derivation; the Rocq proof inducts on the
`type T` derivation extracted from it, because TLC's `inversions` re-derives the `wft`
premises. `sub_transitivity` follows the Rocq proof: induction on `type Q`, then on the derivation of
`E ⊢ S <: Q`, then case analysis of `E ⊢ Q <: T`; the `∀/∀` case narrows with
`sub_narrowing_aux` and the induction hypothesis at the bound.
-/
import LocallyNameless.Models.Fsub.Fsub_Infrastructure

namespace LN.Fsub

/-! ## Properties of subtyping -/

/-- Reflexivity (1). -/
theorem sub_reflexivity {E : env bind} {T : typ} (hok : okt E) (hw : wft E T) : sub E T T := by
  induction hw with
  | top => exact sub.top hok wft.top
  | var hb => exact sub.refl_tvar hok (wft.var hb)
  | arrow _ _ ih1 ih2 => exact sub.arrow (ih1 hok) (ih2 hok)
  | @all E T1 T2 L h1 _ ih1 ih2 =>
    refine sub.all (L ∪ dom E) (ih1 hok) fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    exact ih2 X hX.1 (okt.sub hok h1 hX.2)

/-- Weakening (2). -/
theorem sub_weakening {E F G : env bind} {S T : typ} (h : sub (E & G) S T)
    (hok : okt (E & F & G)) : sub (E & F & G) S T := by
  generalize hK : E & G = K at h
  induction h generalizing G with
  | top _ hw => subst hK; exact sub.top hok (wft_weaken hw (ok_from_okt hok))
  | refl_tvar _ hw => subst hK; exact sub.refl_tvar hok (wft_weaken hw (ok_from_okt hok))
  | trans_tvar hb _ ih =>
    subst hK; exact sub.trans_tvar (binds_weaken hb (ok_from_okt hok)) (ih hok rfl)
  | arrow _ _ ih1 ih2 => subst hK; exact sub.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hK
    have h1 := ih1 hok rfl
    refine sub.all (L ∪ dom (E & F & G)) h1 fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    exact ih2 X hX.1 (G := G & X ~<: T1) (okt.sub hok (sub_regular h1).2.1 hX.2) rfl

/-! ## Narrowing and transitivity (3) -/

/-- Subtyping is transitive through `Q`. -/
def transitivity_on (Q : typ) : Prop :=
  ∀ (E : env bind) (S T : typ), sub E S Q → sub E Q T → sub E S T

/-- Narrowing, assuming transitivity at the bound `Q` being narrowed. -/
theorem sub_narrowing_aux {Q : typ} {F E : env bind} {Z : Atom} {P S T : typ}
    (hQ : transitivity_on Q) (h : sub (E & Z ~<: Q & F) S T) (hPQ : sub E P Q) :
    sub (E & Z ~<: P & F) S T := by
  have hPw := (sub_regular hPQ).2.1
  generalize hG : E & Z ~<: Q & F = G at h
  induction h generalizing F with
  | top hok hw =>
    subst hG
    have hok' := okt_narrow hok hPw
    exact sub.top hok' (wft_narrow hw (ok_from_okt hok'))
  | refl_tvar hok hw =>
    subst hG
    have hok' := okt_narrow hok hPw
    exact sub.refl_tvar hok' (wft_narrow hw (ok_from_okt hok'))
  | @trans_tvar U G T X hb hUT ih =>
    subst hG
    have hok := (sub_regular hUT).1
    have hok' := okt_narrow hok hPw
    by_cases hX : X = Z
    · subst hX
      cases binds_functional hb (binds_mid (ok_from_okt hok))
      refine sub.trans_tvar (U := P) (binds_mid (ok_from_okt hok')) ?_
      have h1 := sub_weakening (E := E) (F := X ~<: P & F) (G := []) hPQ
        (by simpa only [concat_nil, concat_assoc] using hok')
      simp only [concat_nil, concat_assoc] at h1
      exact hQ _ _ _ h1 (ih rfl)
    · refine sub.trans_tvar (U := U) ?_ (ih rfl)
      unfold binds at hb ⊢
      rw [get_remove hX] at hb ⊢
      exact hb
  | arrow _ _ ih1 ih2 => subst hG; exact sub.arrow (ih1 rfl) (ih2 rfl)
  | @all G S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hG
    exact sub.all L (ih1 rfl) fun X hX => ih2 X hX (F := F & X ~<: T1) rfl

/-- Transitivity (3): POPLmark 1A. -/
theorem sub_transitivity (Q : typ) : transitivity_on Q := by
  intro E S T hSQ hQT
  have W : type Q := wft_type (sub_regular hSQ).2.2
  induction W generalizing E S T with
  | top =>
    cases hQT with
    | top hok _ => exact sub.top hok (sub_regular hSQ).2.1
  | var X =>
    generalize hQ : typ.fvar X = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ; exact hQT
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow _ _ _ _ => cases hQ
    | all _ _ _ _ _ => cases hQ
  | @arrow Q1 Q2 _ _ ih1 ih2 =>
    generalize hQ : typ.arrow Q1 Q2 = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow hTS1 hS2T2 _ _ =>
      cases hQ
      cases hQT with
      | top hok _ => exact sub.top hok (sub_regular (sub.arrow hTS1 hS2T2)).2.1
      | arrow hU1 hU2 => exact sub.arrow (ih1 _ _ _ hU1 hTS1) (ih2 _ _ _ hS2T2 hU2)
    | all _ _ _ _ _ => cases hQ
  | @all Q1 Q2 L _ _ ih1 ih2 =>
    generalize hQ : typ.all Q1 Q2 = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow _ _ _ _ => cases hQ
    | @all E S1 S2 T1 T2 L1 hTS1 hS2 _ _ =>
      cases hQ
      cases hQT with
      | top hok _ => exact sub.top hok (sub_regular (sub.all L1 hTS1 hS2)).2.1
      | all L2 hU1 hU2 =>
        refine sub.all (L ∪ L1 ∪ L2) (ih1 _ _ _ hU1 hTS1) fun Y hY => ?_
        simp only [Finset.mem_union, not_or] at hY
        have hn := sub_narrowing_aux (F := []) (ih1 · · ·) (hS2 Y hY.1.2) hU1
        exact ih2 Y hY.1.1 _ _ _ hn (hU2 Y hY.2)

/-- Narrowing (3). -/
theorem sub_narrowing {Q : typ} {E F : env bind} {Z : Atom} {P S T : typ}
    (hPQ : sub E P Q) (h : sub (E & Z ~<: Q & F) S T) : sub (E & Z ~<: P & F) S T :=
  sub_narrowing_aux (sub_transitivity Q) h hPQ

/-! ## Type substitution preserves subtyping (10) -/

theorem sub_through_subst_tt {Q : typ} {E F : env bind} {Z : Atom} {S T P : typ}
    (h : sub (E & Z ~<: Q & F) S T) (hPQ : sub E P Q) :
    sub (E & map (subst_tb Z P) F) (subst_tt Z P S) (subst_tt Z P T) := by
  have hPw := (sub_regular hPQ).2.1
  have hPt := wft_type hPw
  have hokE := (sub_regular hPQ).1
  generalize hG : E & Z ~<: Q & F = G at h
  induction h generalizing F with
  | top hok hw =>
    subst hG
    have hok' := okt_subst_tb hok hPw
    exact sub.top hok' (wft_subst_tb hw hPw (ok_from_okt hok'))
  | refl_tvar hok hw =>
    subst hG
    have hok' := okt_subst_tb hok hPw
    exact sub_reflexivity hok' (wft_subst_tb hw hPw (ok_from_okt hok'))
  | @trans_tvar U G T X hb hUT ih =>
    subst hG
    have hok := (sub_regular hUT).1
    have hok' := okt_subst_tb hok hPw
    have hZE : Z ∉ dom E := (ok_push_inv (ok_concat_inv (ok_from_okt hok)).1).2
    have ih' := ih rfl
    by_cases hX : X = Z
    · subst hX
      cases binds_functional hb (binds_mid (ok_from_okt hok))
      simp only [subst_tt, ↓reduceIte]
      rw [subst_tt_fresh (notin_fv_wf (sub_regular hPQ).2.2 hZE)] at ih'
      exact sub_transitivity _ _ _ _ (sub_weakening (G := []) hPQ hok') ih'
    · simp only [subst_tt, hX, ↓reduceIte]
      refine sub.trans_tvar (U := subst_tt Z P U) ?_ ih'
      rcases binds_concat_inv hb with hF | ⟨hnF, hE⟩
      · exact binds_concat_right E (binds_map (subst_tb Z P) hF)
      · rcases binds_push_inv hE with ⟨h, _⟩ | ⟨_, hE'⟩
        · exact absurd h hX
        · have hm := binds_map (subst_tb Z P) hE'
          rw [← map_subst_tb_id P hokE hZE] at hm
          exact binds_concat_left _ hm (by simpa using hnF)
  | arrow _ _ ih1 ih2 => subst hG; exact sub.arrow (ih1 rfl) (ih2 rfl)
  | @all G S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hG
    simp only [subst_tt]
    refine sub.all (L ∪ {Z}) (ih1 rfl) fun X hX => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hX
    rw [subst_tt_open_tt_var S2 hX.2 hPt, subst_tt_open_tt_var T2 hX.2 hPt]
    exact ih2 X hX.1 (F := F & X ~<: T1) rfl

/-! ## Properties of typing -/

/-- Weakening (5). -/
theorem typing_weakening {E F G : env bind} {e : trm} {T : typ} (h : typing (E & G) e T)
    (hok : okt (E & F & G)) : typing (E & F & G) e T := by
  generalize hK : E & G = K at h
  induction h generalizing G with
  | var _ hb => subst hK; exact typing.var hok (binds_weaken hb (ok_from_okt hok))
  | @abs K V e1 T1 L h1 ih =>
    subst hK
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    have hV : wft (E & G) V := (okt_push_typ_inv (typing_regular (h1 x hx.1)).1).2.1
    exact ih x hx.1 (G := G & x ~: V) (okt.typ hok (wft_weaken hV (ok_from_okt hok)) hx.2) rfl
  | app _ _ ih1 ih2 => subst hK; exact typing.app (ih1 hok rfl) (ih2 hok rfl)
  | @tabs K V e1 T1 L h1 ih =>
    subst hK
    refine typing.tabs (L ∪ dom (E & F & G)) fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    have hV : wft (E & G) V := (okt_push_sub_inv (typing_regular (h1 X hX.1)).1).2.1
    exact ih X hX.1 (G := G & X ~<: V) (okt.sub hok (wft_weaken hV (ok_from_okt hok)) hX.2) rfl
  | tapp _ hs ih => subst hK; exact typing.tapp (ih hok rfl) (sub_weakening hs hok)
  | sub _ hs ih => subst hK; exact typing.sub (ih hok rfl) (sub_weakening hs hok)

/-- Strengthening (6). -/
theorem sub_strengthening {x : Atom} {U : typ} {E F : env bind} {S T : typ}
    (h : sub (E & x ~: U & F) S T) : sub (E & F) S T := by
  generalize hG : E & x ~: U & F = G at h
  induction h generalizing F with
  | top hok hw => subst hG; exact sub.top (okt_strengthen hok) (wft_strengthen hw)
  | refl_tvar hok hw => subst hG; exact sub.refl_tvar (okt_strengthen hok) (wft_strengthen hw)
  | @trans_tvar U0 G T X hb _ ih =>
    subst hG
    refine sub.trans_tvar (U := U0) ?_ (ih rfl)
    rcases binds_concat_inv hb with hF | ⟨hnF, hE⟩
    · exact binds_concat_right E hF
    · rcases binds_push_inv hE with ⟨_, h⟩ | ⟨_, hE'⟩
      · cases h
      · exact binds_concat_left F hE' hnF
  | arrow _ _ ih1 ih2 => subst hG; exact sub.arrow (ih1 rfl) (ih2 rfl)
  | @all G S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hG
    exact sub.all L (ih1 rfl) fun X hX => ih2 X hX (F := F & X ~<: T1) rfl

/-- Preservation by type narrowing (7). -/
theorem typing_narrowing {Q : typ} {E F : env bind} {X : Atom} {P : typ} {e : trm} {T : typ}
    (hPQ : sub E P Q) (h : typing (E & X ~<: Q & F) e T) : typing (E & X ~<: P & F) e T := by
  have hPw := (sub_regular hPQ).2.1
  generalize hG : E & X ~<: Q & F = G at h
  induction h generalizing F with
  | @var G y T hok hb =>
    subst hG
    refine typing.var (okt_narrow hok hPw) ?_
    by_cases hy : y = X
    · subst hy; cases binds_functional hb (binds_mid (ok_from_okt hok))
    · unfold binds at hb ⊢; rw [get_remove hy] at hb ⊢; exact hb
  | @abs G V e1 T1 L _ ih =>
    subst hG; exact typing.abs L fun y hy => ih y hy (F := F & y ~: V) rfl
  | app _ _ ih1 ih2 => subst hG; exact typing.app (ih1 rfl) (ih2 rfl)
  | @tabs G V e1 T1 L _ ih =>
    subst hG; exact typing.tabs L fun Y hY => ih Y hY (F := F & Y ~<: V) rfl
  | tapp _ hs ih => subst hG; exact typing.tapp (ih rfl) (sub_narrowing hPQ hs)
  | sub _ hs ih => subst hG; exact typing.sub (ih rfl) (sub_narrowing hPQ hs)

/-- Preservation by term substitution (8). -/
theorem typing_through_subst_ee {U : typ} {E F : env bind} {x : Atom} {T : typ} {e u : trm}
    (h : typing (E & x ~: U & F) e T) (hu : typing E u U) :
    typing (E & F) (subst_ee x u e) T := by
  have hut := (typing_regular hu).2.1
  generalize hG : E & x ~: U & F = G at h
  induction h generalizing F with
  | @var G y T hok hb =>
    subst hG
    by_cases hy : y = x
    · subst hy
      cases binds_functional hb (binds_mid (ok_from_okt hok))
      simp only [subst_ee, ↓reduceIte]
      have hok' : okt (E & F) := okt_strengthen hok
      exact typing_weakening (E := E) (F := F) (G := []) hu hok'
    · simp only [subst_ee, hy, ↓reduceIte]
      refine typing.var (okt_strengthen hok) ?_
      unfold binds at hb ⊢
      rw [get_remove hy] at hb
      exact hb
  | @abs G V e1 T1 L _ ih =>
    subst hG
    simp only [subst_ee]
    refine typing.abs (L ∪ {x}) fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [subst_ee_open_ee_var e1 hy.2 hut]
    exact ih y hy.1 (F := F & y ~: V) rfl
  | app _ _ ih1 ih2 => subst hG; exact typing.app (ih1 rfl) (ih2 rfl)
  | @tabs G V e1 T1 L _ ih =>
    subst hG
    simp only [subst_ee]
    refine typing.tabs L fun Y hY => ?_
    rw [subst_ee_open_te_var x e1 Y hut]
    exact ih Y hY (F := F & Y ~<: V) rfl
  | tapp _ hs ih => subst hG; exact typing.tapp (ih rfl) (sub_strengthening hs)
  | sub _ hs ih => subst hG; exact typing.sub (ih rfl) (sub_strengthening hs)

/-- Preservation by type substitution (11). -/
theorem typing_through_subst_te {Q : typ} {E F : env bind} {Z : Atom} {e : trm} {T P : typ}
    (h : typing (E & Z ~<: Q & F) e T) (hPQ : sub E P Q) :
    typing (E & map (subst_tb Z P) F) (subst_te Z P e) (subst_tt Z P T) := by
  have hPw := (sub_regular hPQ).2.1
  have hPt := wft_type hPw
  have hokE := (sub_regular hPQ).1
  generalize hG : E & Z ~<: Q & F = G at h
  induction h generalizing F with
  | @var G y T hok hb =>
    subst hG
    have hZE : Z ∉ dom E := (ok_push_inv (ok_concat_inv (ok_from_okt hok)).1).2
    refine typing.var (okt_subst_tb hok hPw) ?_
    rcases binds_concat_inv hb with hF | ⟨hnF, hE⟩
    · exact binds_concat_right E (binds_map (subst_tb Z P) hF)
    · rcases binds_push_inv hE with ⟨_, h⟩ | ⟨_, hE'⟩
      · cases h
      · have hm := binds_map (subst_tb Z P) hE'
        rw [← map_subst_tb_id P hokE hZE] at hm
        exact binds_concat_left _ hm (by simpa using hnF)
  | @abs G V e1 T1 L _ ih =>
    subst hG
    simp only [subst_te, subst_tt]
    refine typing.abs L fun y hy => ?_
    rw [subst_te_open_ee_var]
    exact ih y hy (F := F & y ~: V) rfl
  | app _ _ ih1 ih2 => subst hG; exact typing.app (ih1 rfl) (ih2 rfl)
  | @tabs G V e1 T1 L _ ih =>
    subst hG
    simp only [subst_te, subst_tt]
    refine typing.tabs (L ∪ {Z}) fun Y hY => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hY
    rw [subst_te_open_te_var e1 hY.2 hPt, subst_tt_open_tt_var T1 hY.2 hPt]
    exact ih Y hY.1 (F := F & Y ~<: V) rfl
  | tapp _ hs ih =>
    subst hG
    rw [subst_tt_open_tt _ _ _ hPt]
    exact typing.tapp (ih rfl) (sub_through_subst_tt hs hPQ)
  | sub _ hs ih => subst hG; exact typing.sub (ih rfl) (sub_through_subst_tt hs hPQ)

/-! ## Preservation -/

/-- Inversion for typing of `λ` (13). -/
theorem typing_inv_abs {E : env bind} {S1 : typ} {e1 : trm} {T : typ}
    (h : typing E (.abs S1 e1) T) :
    ∀ U1 U2, sub E T (.arrow U1 U2) →
      sub E U1 S1 ∧ ∃ S2, ∃ L : Finset Atom, ∀ x ∉ L,
        typing (E & x ~: S1) (open_ee e1 (.fvar x)) S2 ∧ sub E S2 U2 := by
  generalize he : trm.abs S1 e1 = e at h
  induction h with
  | var _ _ => cases he
  | @abs E V e T1 L h1 _ =>
    cases he
    intro U1 U2 hs
    cases hs with
    | arrow hU1 hT1 => exact ⟨hU1, T1, L, fun x hx => ⟨h1 x hx, hT1⟩⟩
  | app _ _ _ _ => cases he
  | tabs _ _ _ => cases he
  | tapp _ _ _ => cases he
  | @sub S E e T _ hs ih =>
    intro U1 U2 hT
    exact ih he U1 U2 (sub_transitivity T _ _ _ hs hT)

/-- Inversion for typing of `Λ` (13). -/
theorem typing_inv_tabs {E : env bind} {S1 : typ} {e1 : trm} {T : typ}
    (h : typing E (.tabs S1 e1) T) :
    ∀ U1 U2, sub E T (.all U1 U2) →
      sub E U1 S1 ∧ ∃ S2, ∃ L : Finset Atom, ∀ X ∉ L,
        typing (E & X ~<: U1) (open_te e1 (.fvar X)) (open_tt S2 (.fvar X)) ∧
        sub (E & X ~<: U1) (open_tt S2 (.fvar X)) (open_tt U2 (.fvar X)) := by
  generalize he : trm.tabs S1 e1 = e at h
  induction h with
  | var _ _ => cases he
  | abs _ _ _ => cases he
  | app _ _ _ _ => cases he
  | @tabs E V e T1 L h1 _ =>
    cases he
    intro U1 U2 hs
    cases hs with
    | all L' hU1 hT1 =>
      refine ⟨hU1, T1, L ∪ L', fun X hX => ?_⟩
      simp only [Finset.mem_union, not_or] at hX
      exact ⟨typing_narrowing (F := []) hU1 (h1 X hX.1), hT1 X hX.2⟩
  | tapp _ _ _ => cases he
  | @sub S E e T _ hs ih =>
    intro U1 U2 hT
    exact ih he U1 U2 (sub_transitivity T _ _ _ hs hT)

/-- Preservation (20). -/
theorem preservation_result : preservation := by
  intro E e e' T h hr
  induction h generalizing e' with
  | var _ _ => cases hr
  | abs _ _ _ => cases hr
  | @app T1 E e1 e2 T2 h1 h2 ih1 ih2 =>
    cases hr with
    | app_1 _ hr1 => exact typing.app (ih1 _ hr1) h2
    | app_2 _ hr2 => exact typing.app h1 (ih2 _ hr2)
    | @abs V e0 _ _ hv =>
      obtain ⟨P1, S2, L, P2⟩ :=
        typing_inv_abs h1 T1 T2 (sub_reflexivity (typing_regular h1).1 (typing_regular h1).2.2)
      obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv_ee e0)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨K1, K2⟩ := P2 x hx.1
      rw [subst_ee_intro hx.2 (value_regular hv)]
      have hK : typing (E & x ~: V) (open_ee e0 (.fvar x)) T2 :=
        typing.sub K1 (sub_weakening (F := x ~: V) (G := []) K2 (typing_regular K1).1)
      exact typing_through_subst_ee (F := []) hK (typing.sub h2 P1)
  | tabs _ _ _ => cases hr
  | @tapp T1 E e1 T T2 h1 hs ih =>
    cases hr with
    | tapp _ hr1 => exact typing.tapp (ih _ hr1) hs
    | @tabs V1 e0 _ _ hT =>
      obtain ⟨_, S2, L, P2⟩ :=
        typing_inv_tabs h1 T1 T2 (sub_reflexivity (typing_regular h1).1 (typing_regular h1).2.2)
      obtain ⟨X, hX⟩ := exists_fresh (L ∪ fv_te e0 ∪ fv_tt T2)
      simp only [Finset.mem_union, not_or] at hX
      obtain ⟨K1, K2⟩ := P2 X hX.1.1
      rw [subst_te_intro hX.1.2 hT, subst_tt_intro hX.2 hT]
      exact typing_through_subst_te (F := []) (typing.sub K1 K2) hs
  | sub _ hs ih => exact typing.sub (ih _ hr) hs

/-! ## Progress -/

/-- Canonical forms for arrow types (14). -/
theorem canonical_form_abs {t : trm} {U1 U2 : typ} (hv : value t)
    (h : typing [] t (.arrow U1 U2)) : ∃ V e1, t = .abs V e1 := by
  generalize hE : ([] : env bind) = E at h
  generalize hT : typ.arrow U1 U2 = T at h
  induction h generalizing U1 U2 with
  | var _ _ => cases hv
  | abs _ _ _ => exact ⟨_, _, rfl⟩
  | app _ _ _ _ => cases hv
  | tabs _ _ _ => cases hT
  | tapp _ _ _ => cases hv
  | sub _ hs ih =>
    subst hE hT
    cases hs with
    | trans_tvar hb _ => exact absurd hb binds_empty_inv
    | arrow _ _ => exact ih hv rfl rfl

/-- Canonical forms for universal types (14). -/
theorem canonical_form_tabs {t : trm} {U1 U2 : typ} (hv : value t)
    (h : typing [] t (.all U1 U2)) : ∃ V e1, t = .tabs V e1 := by
  generalize hE : ([] : env bind) = E at h
  generalize hT : typ.all U1 U2 = T at h
  induction h generalizing U1 U2 with
  | var _ _ => cases hv
  | abs _ _ _ => cases hT
  | app _ _ _ _ => cases hv
  | tabs _ _ _ => exact ⟨_, _, rfl⟩
  | tapp _ _ _ => cases hv
  | sub _ hs ih =>
    subst hE hT
    cases hs with
    | trans_tvar hb _ => exact absurd hb binds_empty_inv
    | all _ _ _ => exact ih hv rfl rfl

/-- Progress (16). -/
theorem progress_result : progress := by
  intro e T h
  generalize hE : ([] : env bind) = E at h
  induction h with
  | var _ hb => subst hE; exact absurd hb binds_empty_inv
  | abs L hL _ => exact Or.inl (value.abs (typing_regular (typing.abs L hL)).2.1)
  | app h1 h2 ih1 ih2 =>
    subst hE
    right
    rcases ih1 rfl with hv1 | ⟨e1', hr1⟩
    · rcases ih2 rfl with hv2 | ⟨e2', hr2⟩
      · obtain ⟨S, e3, rfl⟩ := canonical_form_abs hv1 h1
        exact ⟨_, red.abs (value_regular hv1) hv2⟩
      · exact ⟨_, red.app_2 hv1 hr2⟩
    · exact ⟨_, red.app_1 (typing_regular h2).2.1 hr1⟩
  | tabs L hL _ => exact Or.inl (value.tabs (typing_regular (typing.tabs L hL)).2.1)
  | tapp h1 hs ih =>
    subst hE
    right
    have hT := wft_type (sub_regular hs).2.1
    rcases ih rfl with hv1 | ⟨e1', hr1⟩
    · obtain ⟨S, e3, rfl⟩ := canonical_form_tabs hv1 h1
      exact ⟨_, red.tabs (value_regular hv1) hT⟩
    · exact ⟨_, red.tapp hT hr1⟩
  | sub _ _ ih => exact ih hE

end LN.Fsub
