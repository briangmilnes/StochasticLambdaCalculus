/-
Relation combinators shared by the models, from `ln/Lambda_Definitions.v` (lines 58–120) and
`ln/Lambda_Infrastructure.v` (lines 66–85) in Charguéraud's Rocq development, which redefines
them in each family that needs them (`Lambda_*`, `CoC_Definitions.v` lines 73–224,
`CoC_ChurchRosser.v` line 44, `ISK_Confluence.v` line 21); here they are defined once, generic
in the term type `T`.

The Rocq reflexive rules carry a well-formedness premise (`term t`, its local closure). That
predicate depends on the language, so the combinators that have a reflexive rule take it as
the parameter `wf`; each model instantiates `wf := lc`.

| # | Rocq                                | Lean                    | Note                               |
| - | ----------------------------------- | ----------------------- | ---------------------------------- |
| 1 | `relation := trm -> trm -> Prop`    | `Relation T`            | `T → T → Prop`                     |
| 2 | `star_ R` (`R star`)                | `star_ wf R`            | refl needs `wf t`; trans; step     |
| 3 | `equiv_ R` (`R equiv`)              | `equiv_ wf R`           | refl needs `wf t`; sym; trans; step |
| 4 | `iter_ R` (`R iter`)                | `iter_ R`               | transitive closure; no refl        |
| 5 | `simulated R1 R2` (`simulated_by`)  | `simulated R1 R2`       | inclusion                          |
| 6 | `confluence R`                      | `confluence R`          |                                    |
| 7 | `church_rosser R`                   | `church_rosser wf R`    | uses `equiv_ wf R` and `star_ wf R` |

The Rocq definitions `red_regular`, `red_refl`, `red_in`, `red_all`, `red_out`, `red_rename`,
`red_through` mention substitution, opening, or free variables, so they stay in each model's
`_Infrastructure` file.
-/
import Mathlib

namespace LN

/-- `relation`: a binary relation on terms. -/
abbrev Relation (T : Type) := T → T → Prop

variable {T : Type}

/-- Reflexive-transitive closure, restricted to well-formed terms (`R star`). -/
inductive star_ (wf : T → Prop) (R : Relation T) : Relation T
  | refl {t : T} : wf t → star_ wf R t t
  | trans {t1 t2 t3 : T} : star_ wf R t1 t2 → star_ wf R t2 t3 → star_ wf R t1 t3
  | step {t t' : T} : R t t' → star_ wf R t t'

/-- Reflexive-symmetric-transitive closure, restricted to well-formed terms (`R equiv`). -/
inductive equiv_ (wf : T → Prop) (R : Relation T) : Relation T
  | refl {t : T} : wf t → equiv_ wf R t t
  | sym {t t' : T} : equiv_ wf R t t' → equiv_ wf R t' t
  | trans {t1 t2 t3 : T} : equiv_ wf R t1 t2 → equiv_ wf R t2 t3 → equiv_ wf R t1 t3
  | step {t t' : T} : R t t' → equiv_ wf R t t'

/-- Transitive closure (`R iter`). -/
inductive iter_ (R : Relation T) : Relation T
  | trans {t1 t2 t3 : T} : iter_ R t1 t2 → iter_ R t2 t3 → iter_ R t1 t3
  | step {t t' : T} : R t t' → iter_ R t t'

/-- `R1 simulated_by R2`: every `R1` step is an `R2` step. -/
def simulated (R1 R2 : Relation T) : Prop := ∀ t t', R1 t t' → R2 t t'

/-- Confluence: two `R`-successors of one term have a common `R`-successor. -/
def confluence (R : Relation T) : Prop :=
  ∀ M S U, R M S → R M U → ∃ P, R S P ∧ R U P

/-- Church–Rosser: `R`-convertible terms have a common `R∗`-reduct. -/
def church_rosser (wf : T → Prop) (R : Relation T) : Prop :=
  ∀ t1 t2, equiv_ wf R t1 t2 → ∃ t, star_ wf R t1 t ∧ star_ wf R t2 t

end LN
