/-
Tactics for cofinite quantification: the Lean counterparts of TLC's `LibLN.v` tactics
`gather_vars`, `pick_fresh`, `apply_fresh`, and `notin_solve`.

| # | TLC (`LibLN.v`)       | Lean              | What it does |
| - | --------------------- | ----------------- | ------------ |
| 1 | `gather_vars`         | `LN.gatherVars`   | the union of every `Finset Atom`, every `{a}` for an atom `a`, and every `HasFv.fv t` (unfolded, e.g. `fv t`, `dom E`) in the local context |
| 2 | `pick_fresh x`        | `pick_fresh x`    | introduces `x` and `Fr : x ∉ S` for the gathered set `S` |
| 3 | `apply_fresh R as y`  | `apply_fresh R as y` | `apply R S` with the gathered set `S` as the rule's cofinite set, then `intro y Fr` on the cofinite premise |
| 4 | `notin_solve`         | `notin_solve`     | proves `x ∉ A` or `x ≠ y` from the `Fr` hypotheses in the context |

A family makes its terms visible to `gatherVars` with one instance, `instance : HasFv trm := ⟨fv⟩`.
`env A` is visible through `dom`. Rules used with `apply_fresh` must take the cofinite set as
their first explicit argument and the cofinite premise as their first premise, as every rule
in this development does (`lc.abs L h`, `para.reduce L h1 h2`, `typing.abs L h`).
-/
import LocallyNameless.LibEnv

namespace LN

open Lean Elab Tactic Meta

/-- The free-variable function of a syntax, used by `gatherVars`. -/
class HasFv (T : Type) where
  fv : T → Finset Atom

instance {A : Type} : HasFv (env A) := ⟨dom⟩

/-- TLC `gather_vars`: the union of the finite sets of atoms in the local context. Each
`HasFv.fv t` is unfolded through its instance, so the result mentions `fv t`, not `HasFv.fv t`. -/
def gatherVars : TacticM (Array Expr) := withMainContext do
  let atom := mkConst ``LN.Atom
  let finsetAtom ← mkAppM ``Finset #[atom]
  let mut parts : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ← isProp ty then continue
    if ← withNewMCtxDepth (isDefEq ty finsetAtom) then
      parts := parts.push decl.toExpr
    else if ← withNewMCtxDepth (isDefEq ty atom) then
      parts := parts.push (← mkAppOptM ``Singleton.singleton #[atom, finsetAtom, none, decl.toExpr])
    else if (← inferType ty).isType then
      if let some inst ← synthInstance? (mkApp (mkConst ``LN.HasFv) ty) then
        let e := mkApp3 (mkConst ``LN.HasFv.fv) ty inst decl.toExpr
        let e := (← unfoldProjInst? e).getD e
        parts := parts.push e.headBeta
  return parts

/-- The gathered set as a term, `S₁ ∪ … ∪ Sₙ` (or `∅`), elaborated where it is used. -/
def gatherVarsSyntax : TacticM Term := withMainContext do
  let parts ← (← gatherVars).mapM fun e => (Term.exprToSyntax e : TermElabM Term)
  if h : 0 < parts.size then
    parts[1:].foldlM (fun acc q => `($acc ∪ $q)) parts[0]
  else
    `((∅ : Finset Atom))

/-- TLC `pick_fresh x`: introduce an atom `x` and `Fr : x ∉ S`, where `S` is the union of the
finite sets of atoms in the context (`gatherVars`). -/
syntax (name := pickFresh) "pick_fresh " ident : tactic

@[tactic pickFresh] def evalPickFresh : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| pick_fresh $x:ident) =>
    let s ← gatherVarsSyntax
    evalTactic (← `(tactic| obtain ⟨$x, $(mkIdent `Fr)⟩ := exists_fresh $s))
  | _ => throwUnsupportedSyntax

/-- TLC `apply_fresh R as y`: apply the rule `R` with the gathered set as its cofinite set, and
introduce `y` and `Fr : y ∉ S` in the cofinite premise. -/
syntax (name := applyFresh) "apply_fresh " term " as " ident : tactic

@[tactic applyFresh] def evalApplyFresh : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| apply_fresh $r as $y:ident) =>
    let s ← gatherVarsSyntax
    evalTactic (← `(tactic| apply $r $s))
    evalTactic (← `(tactic| intro $y $(mkIdent `Fr)))
  | _ => throwUnsupportedSyntax

/-- TLC `notin_solve`: prove `x ∉ A` (for `A` a union of parts of a gathered set) or `x ≠ y`
from the `Fr` hypotheses. Membership in unions and singletons is unfolded, then `simp_all`
closes the goal from the hypothesis negated by `intro`. -/
macro "notin_solve" : tactic =>
  `(tactic|
    (intro h
     try subst h
     simp_all only [Finset.mem_union, Finset.mem_singleton, not_or, true_or, or_true,
       not_true_eq_false, and_false, false_and, and_true, true_and, ne_eq,
       not_false_eq_true]))

end LN
