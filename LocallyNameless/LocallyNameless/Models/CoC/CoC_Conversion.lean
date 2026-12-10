/-
The Calculus of Constructions: properties of conversion and its inversion lemmas. The
counterpart in Charguéraud's Rocq development is `ln/CoC_Conversion.v` (April 2007; 124 lines,
9 lemmas).

The inversion lemmas (rows 7–9) follow from `church_rosser_beta`: two convertible terms have a
common `beta star` reduct, and `beta star` preserves the head constructor of a sort or a
product.

| # | Rocq                          | Lean                          | Note |
| - | ----------------------------- | ----------------------------- | ---- |
| 1 | `conv_red_out`                | `conv_red_out`                | |
| 2 | `conv_from_beta_star`         | `conv_from_beta_star`         | |
| 3 | `conv_from_beta_star_trans`   | `conv_from_beta_star_trans`   | |
| 4 | `conv_from_open_beta`         | `conv_from_open_beta`         | |
| 5 | `beta_star_prod_any_inv`      | `beta_star_prod_any_inv`      | its inner induction (`gen_eq`) is `beta_star_prod_any_inv_core` |
| 6 | `beta_star_type_any_inv`      | `beta_star_type_any_inv`      | |
| 7 | `conv_prod_prod_inv`          | `conv_prod_prod_inv`          | |
| 8 | `conv_type_type_inv`          | `conv_type_type_inv`          | |
| 9 | `conv_type_prod_inv`          | `conv_type_prod_inv`          | |

The Rocq file's local tactic `helper` (section `ProdInv`) is not needed: each case gives its witnesses
explicitly.
-/
import LocallyNameless.Models.CoC.CoC_ChurchRosser

namespace LN.CoC

open trm

/-! ## Some properties of conversion -/

theorem conv_red_out : red_out conv := by
  intro x u t t' hu h
  induction h with
  | refl h => exact equiv_.refl (subst_term hu h)
  | sym _ ih => exact equiv_.sym ih
  | trans _ _ ih1 ih2 => exact equiv_.trans ih1 ih2
  | step h => exact equiv_.step (beta_red_out x u _ _ hu h)

theorem conv_from_beta_star : simulated (star_ lc beta) conv := by
  intro t t' h
  induction h with
  | refl h => exact equiv_.refl h
  | trans _ _ ih1 ih2 => exact equiv_.trans ih1 ih2
  | step h => exact equiv_.step h

theorem conv_from_beta_star_trans {T U1 U2 : trm} (R1 : star_ lc beta U1 T)
    (R2 : star_ lc beta U2 T) : conv U1 U2 :=
  equiv_.trans (conv_from_beta_star _ _ R1) (equiv_.sym (conv_from_beta_star _ _ R2))

theorem conv_from_open_beta {u u' t : trm} (hb : body t) (h : beta u u') :
    conv (t ^ u') (t ^ u) := by
  obtain ⟨L, hL⟩ := hb
  obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t)
  simp only [Finset.mem_union, not_or] at hx
  rw [subst_intro u hx.2, subst_intro u' hx.2]
  exact equiv_.sym (conv_from_beta_star _ _
    (beta_star_red_in _ x u u' (hL x hx.1) (star_.step h)))

/-! ## Inversion lemmas for conversion -/

/-- The induction inside the Rocq proof of `beta_star_prod_any_inv`, on a `beta star` derivation from
a product. -/
theorem beta_star_prod_any_inv_core {Q P : trm} (h : star_ lc beta Q P) :
    ∀ U1 T1, Q = .prod U1 T1 → ∃ U2 T2, P = .prod U2 T2 ∧ star_ lc beta U1 U2 ∧
      ∃ L : Finset Atom, ∀ x ∉ L, star_ lc beta (T1 ^ fvar x) (T2 ^ fvar x) := by
  induction h with
  | refl h =>
    intro U1 T1 e
    subst e
    cases h with
    | prod L hU hT => exact ⟨U1, T1, rfl, star_.refl hU, L, fun x hx => star_.refl (hT x hx)⟩
  | trans _ _ ih1 ih2 =>
    intro U1 T1 e
    obtain ⟨U3, T3, rfl, H3, L3, R3⟩ := ih1 U1 T1 e
    obtain ⟨U2, T2, rfl, H2, L2, R2⟩ := ih2 U3 T3 rfl
    refine ⟨U2, T2, rfl, star_.trans H3 H2, L3 ∪ L2, fun x hx => ?_⟩
    simp only [Finset.mem_union, not_or] at hx
    exact star_.trans (R3 x hx.1) (R2 x hx.2)
  | step h =>
    intro U1 T1 e
    subst e
    cases h with
    | prod1 hb h =>
      obtain ⟨L, hL⟩ := hb
      exact ⟨_, T1, rfl, star_.step h, L, fun x hx => star_.refl (hL x hx)⟩
    | prod2 L hU h =>
      exact ⟨U1, _, rfl, star_.refl hU, L, fun x hx => star_.step (h x hx)⟩

theorem beta_star_prod_any_inv {P U1 T1 : trm} (h : star_ lc beta (.prod U1 T1) P) :
    ∃ U2 T2, P = .prod U2 T2 ∧ star_ lc beta U1 U2 ∧
      ∃ L : Finset Atom, ∀ x ∉ L, star_ lc beta (T1 ^ fvar x) (T2 ^ fvar x) :=
  beta_star_prod_any_inv_core h U1 T1 rfl

theorem beta_star_type_any_inv {P : trm} {i : ℕ} (h : star_ lc beta (.type i) P) :
    P = .type i := by
  generalize e : trm.type i = Q at h
  induction h with
  | refl _ => rfl
  | trans _ _ ih1 ih2 => exact (ih2 (e.trans (ih1 e).symm)).trans (ih1 e)
  | step h => subst e; cases h

theorem conv_prod_prod_inv {U1 T1 U2 T2 : trm} (C : conv (.prod U1 T1) (.prod U2 T2)) :
    conv U1 U2 ∧ ∃ L : Finset Atom, ∀ x ∉ L, conv (T1 ^ fvar x) (T2 ^ fvar x) := by
  obtain ⟨P3, Red1, Red2⟩ := church_rosser_beta _ _ C
  obtain ⟨P11, P12, rfl, R1, L1, S1⟩ := beta_star_prod_any_inv Red1
  obtain ⟨P21, P22, EQ2, R2, L2, S2⟩ := beta_star_prod_any_inv Red2
  simp only [prod.injEq] at EQ2
  obtain ⟨rfl, rfl⟩ := EQ2
  refine ⟨conv_from_beta_star_trans R1 R2, L1 ∪ L2, fun x hx => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  exact conv_from_beta_star_trans (S1 x hx.1) (S2 x hx.2)

theorem conv_type_type_inv {i j : ℕ} (C : conv (.type i) (.type j)) : i = j := by
  obtain ⟨T, Red1, Red2⟩ := church_rosser_beta _ _ C
  rw [beta_star_type_any_inv Red1] at Red2
  have K := beta_star_type_any_inv Red2
  simp only [type.injEq] at K
  exact K

theorem conv_type_prod_inv {U1 U2 : trm} {i : ℕ} (C : conv (.type i) (.prod U1 U2)) :
    False := by
  obtain ⟨P3, Red1, Red2⟩ := church_rosser_beta _ _ C
  obtain ⟨_, _, EQ1, _⟩ := beta_star_prod_any_inv Red2
  rw [beta_star_type_any_inv Red1] at EQ1
  cases EQ1

end LN.CoC
