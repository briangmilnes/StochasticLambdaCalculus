/-
Safety for the simply-typed λ-calculus with references: type soundness by small-step
preservation and progress. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Ref_Soundness_Small.v` (July 2007, updated Dec 2023).

| # | Rocq                   | Lean                   | Statement |
| - | ---------------------- | ---------------------- | --------- |
| 1 | `preservation`         | `preservation`         | definition: ∅ ! Y ⊢ t : T ∧ (t, mu) --> (t', mu') ∧ Y ⊨ mu ⇒ ∃ Y' ⊇ Y, ∅ ! Y' ⊢ t' : T ∧ Y' ⊨ mu' |
| 2 | `progress`             | `progress`             | definition: ∅ ! Y ⊢ t : T ∧ Y ⊨ mu ⇒ value t ∨ ∃ t' mu', (t, mu) --> (t', mu') |
| 3 | `pres` (`Ltac`)        | not needed: each congruence case destructs its induction hypothesis with `obtain` (no custom tactics, a design decision of this port) | |
| 4 | `preservation_result`  | `preservation_result`  | `preservation` |
| 5 | `progress_result`      | `progress_result`      | `progress` |
| 6 | `soundness_result`     | `soundness_result`     | `soundness` |
-/
import LocallyNameless.Models.STLC_Ref.STLC_Ref_Soundness_Common

namespace LN.STLC_Ref

open trm

/-! ## Statements -/

/-- Typing is preserved by reduction, under an extension of the store typing. -/
def preservation : Prop :=
  ∀ (Y : phi) (t t' : trm) (mu mu' : sto) (T : typ),
    typing [] Y t T → red (t, mu) (t', mu') → sto_typing Y mu →
    ∃ Y', «extends» Y Y' ∧ typing [] Y' t' T ∧ sto_typing Y' mu'

/-- A closed well-typed term under a typed store is a value or takes a step. -/
def progress : Prop :=
  ∀ (Y : phi) (t : trm) (mu : sto) (T : typ),
    typing [] Y t T → sto_typing Y mu → value t ∨ ∃ t' mu', red (t, mu) (t', mu')

/-! ## Proofs -/

/-- Preservation: typing is preserved by reduction. -/
theorem preservation_result : preservation := by
  intro Y t t' mu mu' T h hs hst
  generalize hE : ([] : env typ) = E at h
  induction h generalizing t' mu' with
  | var _ _ => cases hs
  | abs _ _ _ => cases hs
  | @app E Y T1 T2 t1 t2 h1 h2 ih1 ih2 =>
    subst hE
    cases hs with
    | @beta _ t3 _ _ _ _ =>
      refine ⟨Y, extends_refl Y, ?_, hst⟩
      cases h1 with
      | abs L hL =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t3)
        simp only [Finset.mem_union, not_or] at hx
        rw [subst_intro t2 hx.2]
        exact typing_subst (F := []) (hL x hx.1) h2
    | app_1 _ hs1 =>
      obtain ⟨Y', hext, h1', hst'⟩ := ih1 _ _ hs1 hst rfl
      exact ⟨Y', hext, typing.app h1' (typing_stability h2 hext), hst'⟩
    | app_2 _ hs2 =>
      obtain ⟨Y', hext, h2', hst'⟩ := ih2 _ _ hs2 hst rfl
      exact ⟨Y', hext, typing.app (typing_stability h1 hext) h2', hst'⟩
  | unit _ => cases hs
  | int _ => cases hs
  | loc _ _ => cases hs
  | @ref E Y t1 T h1 ih =>
    subst hE
    cases hs with
    | @ref _ _ l _ hv hl =>
      have hlY : l ∉ dom Y := hst.2.1 l hl
      exact ⟨Y & l ~ T, extends_push T hlY, typing.loc ok.nil (binds_push_eq _ _ _),
        sto_typing_push hst hv h1 hl hlY⟩
    | ref_1 hs1 =>
      obtain ⟨Y', hext, h1', hst'⟩ := ih _ _ hs1 hst rfl
      exact ⟨Y', hext, typing.ref h1', hst'⟩
  | @get E Y t1 T h1 ih =>
    subst hE
    cases hs with
    | get _ hb =>
      cases h1 with
      | loc _ hbY =>
        obtain ⟨t0, _, hb0, ht0⟩ := hst.2.2 _ T hbY
        rw [binds_functional hb hb0]
        exact ⟨Y, extends_refl Y, ht0, hst⟩
    | get_1 hs1 =>
      obtain ⟨Y', hext, h1', hst'⟩ := ih _ _ hs1 hst rfl
      exact ⟨Y', hext, typing.get h1', hst'⟩
  | @set E Y t1 t2 T h1 h2 ih1 ih2 =>
    subst hE
    cases hs with
    | @set _ l _ hmu hv =>
      cases h1 with
      | loc _ hbY =>
        obtain ⟨hok, hdom, hmap⟩ := hst
        refine ⟨Y, extends_refl Y, typing.unit ok.nil,
          sto_ok.push hok (value_regular hv), fun l0 h0 => ?_, fun l0 T0 hb0 => ?_⟩
        · simp only [concat_single, dom_cons, Finset.mem_insert, not_or] at h0
          exact hdom l0 h0.2
        · by_cases hl : l0 = l
          · subst hl
            rw [binds_functional hb0 hbY]
            exact ⟨t2, hv, binds_push_eq _ _ _, h2⟩
          · obtain ⟨t0, hv0, hb0', ht0⟩ := hmap l0 T0 hb0
            exact ⟨t0, hv0, binds_push_neq hb0' hl, ht0⟩
    | set_1 hs1 _ =>
      obtain ⟨Y', hext, h1', hst'⟩ := ih1 _ _ hs1 hst rfl
      exact ⟨Y', hext, typing.set h1' (typing_stability h2 hext), hst'⟩
    | set_2 _ hs2 =>
      obtain ⟨Y', hext, h2', hst'⟩ := ih2 _ _ hs2 hst rfl
      exact ⟨Y', hext, typing.set (typing_stability h1 hext) h2', hst'⟩
  | @rand E Y t1 h1 ih =>
    subst hE
    cases hs with
    | rand _ _ => exact ⟨Y, extends_refl Y, typing.int ok.nil, hst⟩
    | rand_1 hs1 =>
      obtain ⟨Y', hext, h1', hst'⟩ := ih _ _ hs1 hst rfl
      exact ⟨Y', hext, typing.rand h1', hst'⟩

/-- Progress: a closed well-typed term under a typed store is a value or takes a step. -/
theorem progress_result : progress := by
  intro Y t mu T h hst
  have hmu : sto_ok mu := hst.1
  generalize hE : ([] : env typ) = E at h
  induction h with
  | var _ hb =>
    subst hE
    exact absurd hb binds_empty_inv
  | abs L hL _ => exact Or.inl (value.abs (typing_regular (typing.abs L hL)).2)
  | app h1 h2 ih1 ih2 =>
    subst hE
    right
    rcases ih1 hst rfl with hv1 | ⟨t1', mu', hs1⟩
    · rcases ih2 hst rfl with hv2 | ⟨t2', mu', hs2⟩
      · cases hv1 with
        | abs hl => exact ⟨_, _, red.beta hmu hl hv2⟩
        | unit => cases h1
        | int _ => cases h1
        | loc _ => cases h1
      · exact ⟨_, _, red.app_2 hv1 hs2⟩
    · exact ⟨_, _, red.app_1 (typing_regular h2).2 hs1⟩
  | unit _ => exact Or.inl value.unit
  | int _ => exact Or.inl (value.int _)
  | loc _ _ => exact Or.inl (value.loc _)
  | ref _ ih =>
    subst hE
    right
    rcases ih hst rfl with hv | ⟨t1', mu', hs1⟩
    · obtain ⟨l, hl⟩ := exists_fresh (dom mu)
      exact ⟨_, _, red.ref hmu hv hl⟩
    · exact ⟨_, _, red.ref_1 hs1⟩
  | get h1 ih =>
    subst hE
    right
    rcases ih hst rfl with hv | ⟨t1', mu', hs1⟩
    · cases hv with
      | abs _ => cases h1
      | unit => cases h1
      | int _ => cases h1
      | loc l =>
        cases h1 with
        | loc _ hb =>
          obtain ⟨t', _, hb', _⟩ := hst.2.2 _ _ hb
          exact ⟨t', mu, red.get hmu hb'⟩
    · exact ⟨_, _, red.get_1 hs1⟩
  | set h1 h2 ih1 ih2 =>
    subst hE
    right
    rcases ih1 hst rfl with hv1 | ⟨t1', mu', hs1⟩
    · rcases ih2 hst rfl with hv2 | ⟨t2', mu', hs2⟩
      · cases hv1 with
        | abs _ => cases h1
        | unit => cases h1
        | int _ => cases h1
        | loc l => exact ⟨_, _, red.set hmu hv2⟩
      · exact ⟨_, _, red.set_2 hv1 hs2⟩
    · exact ⟨_, _, red.set_1 hs1 (typing_regular h2).2⟩
  | rand h1 ih =>
    subst hE
    right
    rcases ih hst rfl with hv | ⟨t1', mu', hs1⟩
    · cases hv with
      | abs _ => cases h1
      | unit => cases h1
      | int n => exact ⟨.int 0, mu, red.rand hmu (by omega)⟩
      | loc _ => cases h1
    · exact ⟨_, _, red.rand_1 hs1⟩

/-! ## Type soundness follows from preservation and progress -/

/-- Type soundness: a well-typed configuration reaches only terminal or reducible
configurations. -/
theorem soundness_result : soundness := by
  rintro c ⟨Y, T, hT, hS⟩ c' hR
  induction hR generalizing Y T with
  | here _ =>
    rcases progress_result Y _ _ T hT hS with hv | ⟨t', mu', hs⟩
    · exact Or.inl hv
    · exact Or.inr ⟨(t', mu'), hs⟩
  | step h _ ih =>
    obtain ⟨Y', _, hT', hS'⟩ := preservation_result Y _ _ _ _ T hT h hS
    exact ih Y' T hT' hS'

end LN.STLC_Ref
