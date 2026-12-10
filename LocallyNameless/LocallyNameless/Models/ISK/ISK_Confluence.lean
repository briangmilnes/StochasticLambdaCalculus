/-
The diamond property of parallel reduction in the ISK combinator system.
The counterpart in Charguéraud's Rocq development is `ln/ISK_Confluence.v` (147 lines,
formalmetacoq commit `1308fc39`), whose header reads "NOT COMPLETE: contains only the diamond property for parallel reductions".

ISK terms have no binders, so nothing here is locally nameless: no atoms, no opening, no `lc`.
The Rocq file has no `_Definitions`/`_Infrastructure` split, so neither does this one; the
trusted definitions are `term`, `base`, and `para` (the "Definitions" section of the Rocq file).
The terms live in `namespace LN.ISK` so that `LN.ISK.term` does not clash with Lambda's
`LN.trm`. The Rocq `relation` is `LN.Relation term` from `LibRelation.lean`.
Constructor names follow the convention of `Lambda_Definitions.lean`: the Rocq `base_I` is
`base.I`, `para_refl` is `para.refl`, `red_app1` is `red.app1`, and so on.

| #  | Rocq (`ISK_Confluence.v`) | Lean                      | Note                                     |
| -- | ------------------------- | ------------------------- | ---------------------------------------- |
| 1  | `term`                    | `term`                    | constructors `I`, `K`, `S`, `App`        |
| 2  | `relation`                | `Relation term`           | `LibRelation.lean`                       |
| 3  | `base`                    | `base`                    | `base.I`, `base.K`, `base.S`             |
| 4  | `para`                    | `para`                    | `para.refl`, `para.base`, `para.app`     |
| 5  | `not_base`                | `not_base`                |                                          |
| 6  | `not_base_I`              | `not_base_I`              |                                          |
| 7  | `not_base_K`              | `not_base_K`              |                                          |
| 8  | `not_base_S`              | `not_base_S`              |                                          |
| 9  | `not_base_K_arg`          | `not_base_K_arg`          |                                          |
| 10 | `base_functional`         | `base_functional`         |                                          |
| 11 | `join_base_base`          | `join_base_base`          |                                          |
| 12 | `para_app_k`              | `para_app_k`              |                                          |
| 13 | `para_app_s`              | `para_app_s`              |                                          |
| 14 | `base_app_para`           | `base_app_para`           |                                          |
| 15 | `join_base_para`          | `join_base_para`          |                                          |
| 16 | `para_diamond`            | `para_diamond`            | main result                              |
| 17 | (none)                    | `para_confluence`         | `para_diamond` as `confluence para`      |
| 18 | `red`                     | `red`                     | defined, unused (as in the Rocq file)    |

The Rocq file notes that rows 6–9 are unused later, since `cases` on a `base` hypothesis
derives them; the same holds here. The Rocq file states no confluence theorem for `red`; row 17 only restates
row 16 with the `confluence` predicate of `LibRelation.lean`.
-/
import LocallyNameless.LibRelation

namespace LN.ISK

/-! ## Definitions -/

/-- ISK terms: `M := I | K | S | App M M`. -/
inductive term : Type
  | I : term
  | K : term
  | S : term
  | App : term → term → term
  deriving DecidableEq, Repr

/-- Head reduction by one combinator rule. -/
inductive base : Relation term
  | I (M : term) : base (.App .I M) M
  | K (M N : term) : base (.App (.App .K M) N) M
  | S (F G N : term) : base (.App (.App (.App .S F) G) N) (.App (.App F N) (.App G N))

/-- Parallel reduction. -/
inductive para : Relation term
  | refl (M : term) : para M M
  | base {M N : term} : base M N → para M N
  | app {M1 M2 N1 N2 : term} : para M1 M2 → para N1 N2 → para (.App M1 N1) (.App M2 N2)

/-! ## Facts -/

/-- `T` is not the left side of a `base` step. -/
def not_base (T : term) : Prop := ∀ M, ¬ base T M

theorem not_base_I : not_base .I := fun _ h => nomatch h

theorem not_base_K : ∀ M, ¬ base .K M := fun _ h => nomatch h

theorem not_base_S : ∀ M, ¬ base .S M := fun _ h => nomatch h

theorem not_base_K_arg : ∀ M N, ¬ base (.App .K M) N := fun _ _ h => nomatch h

/-! ## Lemmas -/

theorem base_functional {M N1 N2 : term} (h1 : base M N1) (h2 : base M N2) : N1 = N2 := by
  cases h1 <;> cases h2 <;> rfl

theorem join_base_base {M N1 N2 : term} (h1 : base M N1) (h2 : base M N2) :
    ∃ Q, para N1 Q ∧ para N2 Q := by
  rw [base_functional h1 h2]
  exact ⟨N2, .refl _, .refl _⟩

theorem para_app_k {M N : term} (h : para (.App .K M) N) : ∃ P, para M P ∧ N = .App .K P := by
  cases h with
  | refl => exact ⟨M, .refl _, rfl⟩
  | base hb => cases hb
  | app h1 h2 =>
    cases h1 with
    | refl => exact ⟨_, h2, rfl⟩
    | base hb => cases hb

theorem para_app_s {F1 G1 N : term} (h : para (.App (.App .S F1) G1) N) :
    ∃ F2 G2, para F1 F2 ∧ para G1 G2 ∧ N = .App (.App .S F2) G2 := by
  cases h with
  | refl => exact ⟨F1, G1, .refl _, .refl _, rfl⟩
  | base hb => cases hb
  | app h1 h2 =>
    cases h1 with
    | refl => exact ⟨F1, _, .refl _, h2, rfl⟩
    | base hb => cases hb
    | app h3 h4 =>
      cases h3 with
      | refl => exact ⟨_, _, h4, h2, rfl⟩
      | base hb => cases hb

theorem base_app_para {M1 M2 N1 N2 P : term} (h0 : base (.App M1 N1) P) (h1 : para M1 M2)
    (h2 : para N1 N2) : ∃ Q, para P Q ∧ para (.App M2 N2) Q := by
  cases h0 with
  | I =>
    refine ⟨N2, h2, ?_⟩
    cases h1 with
    | refl => exact .base (.I _)
    | base hb => cases hb
  | K M =>
    obtain ⟨Q, h3, rfl⟩ := para_app_k h1
    exact ⟨Q, h3, .base (.K _ _)⟩
  | S F G =>
    obtain ⟨F2, G2, h3, h4, rfl⟩ := para_app_s h1
    exact ⟨.App (.App F2 N2) (.App G2 N2), .app (.app h3 h2) (.app h4 h2), .base (.S _ _ _)⟩

theorem join_base_para {M N1 N2 : term} (h1 : base M N1) (h2 : para M N2) :
    ∃ Q, para N1 Q ∧ para N2 Q := by
  cases h2 with
  | refl => exact ⟨N1, .refl _, .base h1⟩
  | base hb => exact join_base_base h1 hb
  | app h3 h4 => exact base_app_para h1 h3 h4

/-- Diamond property of parallel reduction (the main result of the Rocq file). -/
theorem para_diamond {M N P : term} (h1 : para M N) (h2 : para M P) :
    ∃ Q, para N Q ∧ para P Q := by
  induction h1 generalizing P with
  | refl => exact ⟨P, h2, .refl _⟩
  | base hb => exact join_base_para hb h2
  | app h3 h4 ih3 ih4 =>
    cases h2 with
    | refl => exact ⟨_, .refl _, .app h3 h4⟩
    | base hb =>
      obtain ⟨Q, h5, h6⟩ := base_app_para hb h3 h4
      exact ⟨Q, h6, h5⟩
    | app h5 h6 =>
      obtain ⟨Q1, h7, h8⟩ := ih3 h5
      obtain ⟨Q2, h9, h10⟩ := ih4 h6
      exact ⟨.App Q1 Q2, .app h7 h9, .app h8 h10⟩

/-- `para_diamond` stated with the `confluence` predicate of `LibRelation.lean`. -/
theorem para_confluence : confluence para := fun _ _ _ h1 h2 => para_diamond h1 h2

/-! ## Additional definitions -/

/-- One-step reduction: a `base` step in any context. -/
inductive red : Relation term
  | base {M N : term} : base M N → red M N
  | app1 {M1 M2 N : term} : red M1 M2 → red (.App M1 N) (.App M2 N)
  | app2 {M N1 N2 : term} : red N1 N2 → red (.App M N1) (.App M N2)

end LN.ISK
