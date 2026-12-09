/-
Alternative statements of type soundness for λ→ with call-by-value reduction: safety of
well-typed terms, a combined preservation-and-progress statement for deterministic languages,
and soundness through a cps-small-step judgment. Arthur's counterpart is
`ln/STLC_Core_Safety.v` (Charguéraud, February 2021).

| #  | Arthur (Rocq)                              | Lean                                       | Note                       |
| -- | ------------------------------------------ | ------------------------------------------ | -------------------------- |
| 1  | `reds` (inductive)                         | `reds`                                     |                            |
| 2  | `canred` (def)                             | `canred`                                   |                            |
| 3  | `stuck` (def)                              | `stuck`                                    |                            |
| 4  | `safe` (def)                               | `safe`                                     |                            |
| 5  | `safe_iff`                                 | `safe_iff`                                 | classical (`by_cases`)     |
| 6  | `soundness` (def)                          | `soundness`                                |                            |
| 7  | `preservation`, `progress` (defs, `STLC_Core_Soundness.v`) | `preservation_stmt`, `progress_stmt` | Lean's `preservation`, `progress` are the theorems |
| 8  | `preservation_for_empty` (def)             | `preservation_for_empty`                   |                            |
| 9  | `preservation_for_empty_of_preservation`   | `preservation_for_empty_of_preservation`   |                            |
| 10 | `soundness_of_preservation_and_progress`   | `soundness_of_preservation_and_progress`   |                            |
| 11 | `deterministic` (def)                      | `deterministic`                            |                            |
| 12 | `combined_deterministic_soundness` (def)   | `combined_deterministic_soundness`         |                            |
| 13 | `red_value_inv`                            | `red_value_inv`                            |                            |
| 14 | `combined_deterministic_soundness_inv`     | `combined_deterministic_soundness_inv`     |                            |
| 15 | `combined_deterministic_soundness_result`  | `combined_deterministic_soundness_result`  |                            |
| 16 | `Parameter cpssmall`                       | `cpssmall` (inductive)                     | gap 2: defined             |
| 17 | `Parameter cpssmall_characterization`      | `cpssmall_characterization` (theorem)      | gap 2: proved              |
| 18 | `cpssmall_soundness` (def)                 | `cpssmall_soundness`                       |                            |
| 19 | `soundness_of_cpssmall_soundness`          | `soundness_of_cpssmall_soundness`          | no assumption              |
| 20 | (none)                                     | `soundness_result`, `cpssmall_soundness_result` | added: the hypotheses hold |

Gap 2. Arthur declares `cpssmall : trm → (trm → Prop) → Prop` as a `Parameter` and assumes
its characterization `cpssmall t P ↔ (∃ t', t −→cbv t') ∧ ∀ t', t −→cbv t' ⇒ P t'` as a second
`Parameter`. Here `cpssmall` is the
inductive cps-small-step (omni-small-step) judgment of call-by-value: one rule per `cbv` rule,
where the postcondition `P` of a congruence rule is pushed under the evaluation context
(`fun t1' => P (app t1' t2)`). `cpssmall_characterization` is then a theorem: ⇐ by induction
on the witness step; ⇒ by induction on `cpssmall`, with `red_value_inv` and the fact that an
abstraction does not step ruling out the other `cbv` rules. No result of this file depends on
an assumed constant; the hypotheses of the conditional lemmas (rows 9, 10, 14, 19) are
discharged by `soundness_result` and `cpssmall_soundness_result`, except `deterministic`,
which Arthur's file does not prove either.
-/
import LocallyNameless.Models.STLC_Core.STLC_Core_Soundness

namespace LN

open trm

/-! ## General statement of type soundness -/

/-- Reflexive-transitive closure of `cbv`, reflexive on locally closed terms. -/
inductive reds : trm → trm → Prop
  | here {t : trm} : lc t → reds t t
  | trans {t1 t2 t3 : trm} : cbv t1 t2 → reds t2 t3 → reds t1 t3

/-- `t` can take a `cbv` step. -/
def canred (t : trm) : Prop := ∃ t', cbv t t'

/-- `t` is neither a value nor can step. -/
def stuck (t : trm) : Prop := ¬ value t ∧ ¬ canred t

/-- No `cbv`-reduct of `t` is stuck. -/
def safe (t : trm) : Prop := ∀ t', reds t t' → ¬ stuck t'

/-- Not being stuck is being a value or able to step (classical). -/
theorem safe_iff (t : trm) :
    safe t ↔ ∀ t', reds t t' → value t' ∨ ∃ t'', cbv t' t'' := by
  constructor
  · intro M t' R
    by_cases hv : value t'
    · exact Or.inl hv
    · by_cases hc : canred t'
      · exact Or.inr hc
      · exact (M t' R ⟨hv, hc⟩).elim
  · intro M t' R ⟨N1, N2⟩
    rcases M t' R with hv | hc
    · exact N1 hv
    · exact N2 hc

/-- Type soundness: every closed well-typed term is safe. -/
def soundness : Prop := ∀ t T, typing [] t T → safe t

/-- Arthur's `preservation` statement (`STLC_Core_Soundness.v`). -/
def preservation_stmt : Prop := ∀ E t t' T, typing E t T → cbv t t' → typing E t' T

/-- Arthur's `progress` statement (`STLC_Core_Soundness.v`). -/
def progress_stmt : Prop := ∀ t T, typing [] t T → value t ∨ ∃ t', cbv t t'

/-- Preservation restricted to the empty environment. -/
def preservation_for_empty : Prop := ∀ t t' T, typing [] t T → cbv t t' → typing [] t' T

theorem preservation_for_empty_of_preservation (Pre : preservation_stmt) :
    preservation_for_empty :=
  fun t t' T HT HR => Pre [] t t' T HT HR

theorem soundness_of_preservation_and_progress (Pre : preservation_stmt) (Pro : progress_stmt) :
    soundness := by
  intro t T HT
  rw [safe_iff]
  intro t' R
  induction R generalizing T with
  | here _ => exact Pro _ T HT
  | trans hs _ ih => exact ih T (Pre [] _ _ T HT hs)

/-- Both hypotheses hold (`preservation`, `progress` of `STLC_Core_Soundness.lean`). -/
theorem soundness_result : soundness :=
  soundness_of_preservation_and_progress (fun _ _ _ _ h hs => preservation h hs)
    (fun _ _ h => progress h)

/-! ## Deterministic languages -/

/-- `cbv` is a partial function. -/
def deterministic : Prop := ∀ t t1' t2', cbv t t1' → cbv t t2' → t1' = t2'

/-- Preservation and progress combined into one statement. -/
def combined_deterministic_soundness : Prop :=
  ∀ t T, typing [] t T → value t ∨ ∃ t', cbv t t' ∧ typing [] t' T

/-- Values do not step. -/
theorem red_value_inv {t t' : trm} (hs : cbv t t') : ¬ value t := by
  intro hv
  cases hv
  cases hs

theorem combined_deterministic_soundness_inv (Com : combined_deterministic_soundness)
    (Det : deterministic) : preservation_for_empty ∧ progress_stmt := by
  refine ⟨fun t t' T HT HR => ?_, fun t T HT => ?_⟩
  · rcases Com t T HT with HV | ⟨t'', HR', HT'⟩
    · exact (red_value_inv HR HV).elim
    · rw [Det t t' t'' HR HR']
      exact HT'
  · rcases Com t T HT with HV | ⟨t', HR, _⟩
    · exact Or.inl HV
    · exact Or.inr ⟨t', HR⟩

/-- The combined statement, by one induction on the typing derivation. -/
theorem combined_deterministic_soundness_result : combined_deterministic_soundness := by
  intro t T h
  generalize hE : ([] : env typ) = E at h
  induction h with
  | var _ hb =>
    subst hE
    cases hb
  | abs L hL _ =>
    exact Or.inl (value.abs ((lc_abs_iff_body _).1 (typing_regular (typing.abs L hL)).2))
  | @app E t1 t2 T1 T2 h1 h2 ih1 ih2 =>
    subst hE
    right
    rcases ih1 rfl with hv1 | ⟨t1', hs1, h1'⟩
    · rcases ih2 rfl with hv2 | ⟨t2', hs2, h2'⟩
      · cases hv1 with
        | @abs t3 hb =>
          refine ⟨t3 ^ t2, cbv.reduce hb hv2, ?_⟩
          cases h1 with
          | abs L hL =>
            obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t3)
            simp only [Finset.mem_union, not_or] at hx
            rw [subst_intro t2 hx.2]
            exact typing_subst (hL x hx.1) h2
      · exact ⟨app t1 t2', cbv.app_2 hv1 hs2, typing.app h1 h2'⟩
    · exact ⟨app t1' t2, cbv.app_1 hs1 (typing_regular h2).2, typing.app h1' h2⟩

/-! ## Type soundness through cps-small-step -/

/-- Cps-small-step for `cbv`: `t` can step, and every `cbv`-successor of `t` satisfies `P`.
The congruence rules push `P` under the evaluation context. -/
inductive cpssmall : trm → (trm → Prop) → Prop
  | beta {t u : trm} {P : trm → Prop} :
      body t → value u → P (t ^ u) → cpssmall (app (abs t) u) P
  | app_1 {t1 t2 : trm} {P : trm → Prop} :
      cpssmall t1 (fun t1' => P (app t1' t2)) → lc t2 → cpssmall (app t1 t2) P
  | app_2 {t1 t2 : trm} {P : trm → Prop} :
      value t1 → cpssmall t2 (fun t2' => P (app t1 t2')) → cpssmall (app t1 t2) P

/-- Arthur's `Parameter cpssmall_characterization`, proved: `cpssmall t P ↔ (∃ t', t −→ t') ∧ ∀ t', t −→ t' ⇒ P t'`. -/
theorem cpssmall_characterization (t : trm) (P : trm → Prop) :
    cpssmall t P ↔ (∃ t', cbv t t') ∧ ∀ t', cbv t t' → P t' := by
  constructor
  · intro h
    induction h with
    | beta hb hv hP =>
      refine ⟨⟨_, cbv.reduce hb hv⟩, fun t' hs => ?_⟩
      cases hs with
      | reduce _ _ => exact hP
      | app_1 hs1 _ => cases hs1
      | app_2 _ hs2 => exact (red_value_inv hs2 hv).elim
    | app_1 _ h2 ih =>
      obtain ⟨⟨t1', hs1⟩, hall⟩ := ih
      refine ⟨⟨_, cbv.app_1 hs1 h2⟩, fun t' hs => ?_⟩
      cases hs with
      | reduce _ _ => cases hs1
      | app_1 hs1' _ => exact hall _ hs1'
      | app_2 hv _ => exact (red_value_inv hs1 hv).elim
    | app_2 hv _ ih =>
      obtain ⟨⟨t2', hs2⟩, hall⟩ := ih
      refine ⟨⟨_, cbv.app_2 hv hs2⟩, fun t' hs => ?_⟩
      cases hs with
      | reduce _ hv2 => exact (red_value_inv hs2 hv2).elim
      | app_1 hs1 _ => exact (red_value_inv hs1 hv).elim
      | app_2 _ hs2' => exact hall _ hs2'
  · rintro ⟨⟨t0, hs⟩, hall⟩
    induction hs generalizing P with
    | reduce hb hv => exact cpssmall.beta hb hv (hall _ (cbv.reduce hb hv))
    | app_1 _ h2 ih => exact cpssmall.app_1 (ih _ fun _ h => hall _ (cbv.app_1 h h2)) h2
    | app_2 hv _ ih => exact cpssmall.app_2 hv (ih _ fun _ h => hall _ (cbv.app_2 hv h))

/-- Soundness stated with cps-small-step. -/
def cpssmall_soundness : Prop :=
  ∀ t T, typing [] t T → value t ∨ cpssmall t (fun t' => typing [] t' T)

theorem soundness_of_cpssmall_soundness (Sou : cpssmall_soundness) : soundness := by
  intro t T HT
  rw [safe_iff]
  intro t' R
  induction R generalizing T with
  | here _ =>
    rcases Sou _ T HT with M | M
    · exact Or.inl M
    · exact Or.inr ((cpssmall_characterization _ _).1 M).1
  | trans hs _ ih =>
    rcases Sou _ T HT with HV | M
    · exact (red_value_inv hs HV).elim
    · exact ih T (((cpssmall_characterization _ _).1 M).2 _ hs)

/-- The hypothesis of `soundness_of_cpssmall_soundness` holds, by `progress` and
`preservation`. -/
theorem cpssmall_soundness_result : cpssmall_soundness := by
  intro t T HT
  rcases progress HT with hv | hs
  · exact Or.inl hv
  · exact Or.inr ((cpssmall_characterization _ _).2 ⟨hs, fun _ h => preservation HT h⟩)

end LN
