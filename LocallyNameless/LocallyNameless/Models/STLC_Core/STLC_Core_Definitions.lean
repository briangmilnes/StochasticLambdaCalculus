/-
Charguéraud 2012, §5.3: the simply-typed λ-calculus λ→ in locally nameless style: simple types
and the typing judgment. Arthur's counterpart is `ln/STLC_Core_Definitions.v`.

| # | Paper (section)              | Paper statement                                        | Lean                   |
| - | ---------------------------- | ------------------------------------------------------ | ---------------------- |
| 1 | simple types (§5.3)          | T := A ∣ T1 → T2                                       | `typ`                  |
| 2 | typing (§5.3)                | E ⊢ t : T, rules typing-var, typing-abs, typing-app    | `typing`               |

Terms, `value`, and `cbv` are those of `Models/Lambda/Lambda_Definitions.lean`; unlike Arthur's
`STLC_Core_Definitions.v`, this file does not redefine them.
Environments are the lists of `LibEnv.lean`; the paper's `E, F, G` is `E & F & G`, defined as
the list `G ++ F ++ E` internally, and `E, x : T` is `E & x ~ T`.
Atomic types `A` are `typ.base n` for `n : ℕ`.
-/
import LocallyNameless.Models.Lambda.Lambda_Definitions
import LocallyNameless.LibEnv

namespace LN

open trm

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

end LN
