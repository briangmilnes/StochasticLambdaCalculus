/-
Charguéraud 2012, §5.3: the simply-typed λ-calculus λ→ in locally nameless style: simple types
and the typing judgment. The counterpart in Charguéraud's Rocq development is
`ln/STLC_Core_Definitions.v`.

| # | Paper (section)              | Paper statement                                        | Lean                   |
| - | ---------------------------- | ------------------------------------------------------ | ---------------------- |
| 1 | simple types (§5.3)          | T := A ∣ T1 → T2                                       | `typ`                  |
| 2 | typing (§5.3)                | E ⊢ t : T, rules typing-var, typing-abs, typing-app    | `typing`               |

| 3 | (Rocq name `red`)            | call-by-value reduction t −→ t'                        | `red`, an `abbrev` of Lambda's `cbv` |
| 4 | (Rocq name `preservation`)   | E ⊢ t : T ∧ t −→ t' ⇒ E ⊢ t' : T (the statement)       | `preservation`         |
| 5 | (Rocq name `progress`)       | ∅ ⊢ t : T ⇒ value t ∨ ∃ t', t −→ t' (the statement)    | `progress`             |

Terms, `term`, and `value` are those of `Models/Lambda/Lambda_Definitions.lean`; unlike the Rocq file
`STLC_Core_Definitions.v`, this file does not redefine them. The Rocq `red` (constructors
`red_beta`, `red_app_1`, `red_app_2`) has exactly the premises of the paper's `cbv`, so `red` is
an `abbrev` of `cbv` with aliases for the Rocq constructor names. The family is in
`namespace LN.STLC_Core`, so the Rocq names `red`, `red_regular`, `preservation` and `progress` do not
collide with Lambda's names. The Rocq `preservation` and `progress` are the statements; the
theorems are the Rocq `preservation_result` and `progress_result` (`STLC_Core_Soundness.lean`). The
paper calls the theorems "preservation" and "progress" (§6.3–§6.4); those names are taken by
the Rocq definitions, so they have no alias.
Environments are the lists of `LibEnv.lean`; the paper's `E, F, G` is `E & F & G`, defined as
the list `G ++ F ++ E` internally, and `E, x : T` is `E & x ~ T`.
Atomic types `A` are `typ.base n` for `n : ℕ`.
-/
import LocallyNameless.Models.Lambda.Lambda_Definitions
import LocallyNameless.LibEnv

namespace LN.STLC_Core

open trm

/-- The Rocq `red`: call-by-value reduction, Lambda's `cbv`. -/
abbrev red := LN.cbv
alias red.beta := LN.cbv.reduce
alias red.app_1 := LN.cbv.app_1
alias red.app_2 := LN.cbv.app_2

/-- Simple types: `T := A | T1 → T2`. -/
inductive typ : Type
  | base  : ℕ → typ
  | arrow : typ → typ → typ
  deriving DecidableEq, Repr

/-- `E ⊢ t : T`. -/
inductive typing : env typ → trm → typ → Prop
  | var {E : env typ} {x : Atom} {T : typ} : ok E → get x E = some T → typing E (fvar x) T
  | abs {E : env typ} {t : trm} {T1 T2 : typ} (L : Finset Atom) :
      (∀ x ∉ L, typing (E & x ~ T1) (t ^ fvar x) T2) → typing E (abs t) (typ.arrow T1 T2)
  | app {E : env typ} {t1 t2 : trm} {T1 T2 : typ} :
      typing E t1 (typ.arrow T1 T2) → typing E t2 T1 → typing E (app t1 t2) T2

/-- The Rocq definition `preservation`: the statement of type preservation. -/
def preservation : Prop := ∀ E t t' T, typing E t T → red t t' → typing E t' T

/-- The Rocq definition `progress`: the statement of progress. -/
def progress : Prop := ∀ t T, typing [] t T → value t ∨ ∃ t', red t t'

end LN.STLC_Core
