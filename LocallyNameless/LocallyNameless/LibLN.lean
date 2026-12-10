/-
Tactics for cofinite quantification: the Lean counterparts of TLC's `LibLN.v` tactics
`gather_vars`, `pick_fresh`, `apply_fresh`, and `notin_solve`, and of the notations
`pick_fresh x from E` and `exists_fresh` that the Rocq families define on them (rows 3, 5, 6 are
from `CPS_Infrastructure.v`, `CoC_Infrastructure.v`, `Lambda_JAR_paper.v`, `ML_Soundness.v`).

| # | TLC or Rocq family    | Lean              | What it does |
| - | --------------------- | ----------------- | ------------ |
| 1 | `gather_vars`         | `LN.gatherVars`   | the union of every `Finset Atom`, every `{a}` for an atom `a`, and every `HasFv.fv t` (unfolded, e.g. `fv t`, `dom E`) in the local context |
| 2 | `pick_fresh x`        | `pick_fresh x`    | introduces `x` and `Fr : x ∉ S` for the gathered set `S` |
| 3 | `pick_fresh x from E` | `pick_fresh x from e₁, …, eₙ` | as `pick_fresh x`, with `S ∪ P₁ ∪ … ∪ Pₙ`, where `Pᵢ` is `eᵢ` if `eᵢ : Finset Atom`, `{eᵢ}` if `eᵢ : Atom`, and `HasFv.fv eᵢ` (unfolded) otherwise |
| 4 | `apply_fresh R as y`  | `apply_fresh R as y` | `apply R S` with the gathered set `S` as the rule's cofinite set, then `intro y Fr` on the cofinite premise |
| 5 | `apply_fresh R as y; intros y f Fr` | `apply_fresh R as y f` | as `apply_fresh R as y`, for a premise that binds two names: `intro y f Fr` |
| 6 | `exists_fresh`        | `exists_fresh`, `exists_fresh as y` | proves a goal `∃ L, …` with the witness `S`; with `as y`, then `intro y Fr` |
| 7 | `notin_solve`         | `notin_solve`     | proves `x ∉ A` or `x ≠ y` from the `Fr` hypotheses in the context |
| 8 | `pick_freshes n xs`   | `pick_freshes n xs` | introduces `xs` and `Fr : fresh_names S n xs` for the gathered set `S` |
| 9 | `fresh_solve`         | `fresh_solve`     | proves `fresh_names A n xs` from `Fr : fresh_names S n xs` when every part of `A` is a part of `S` |

A family makes its terms visible to `gatherVars` with one instance, `instance : HasFv trm := ⟨fv⟩`.
`env A` is visible through `dom`. `apply_fresh R` runs `apply R S`, then introduces names in the
first goal left, so that goal must be the cofinite premise. Every rule in this development takes
its cofinite set as its first explicit argument, and many take the cofinite premise as their first
premise (`lc.abs L h`, `para.reduce L h1 h2`, `typing.abs L h`). Others take another premise first
(`wft.all L h1 h2`, `lc.match L h1 h2 h3`, `typing.prod L h1 h2 h3`); for them the other premises are
supplied and `R` is a function of the set and the cofinite premise:
`apply_fresh (wft.all · h1) as X`, `apply_fresh (lc.match · h1 · h3) as ys`.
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
  let mut parts : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ← isProp ty then continue
    if let some e ← atomsOf? decl.toExpr ty then
      parts := parts.push e
  return parts
where
  /-- The finite set of atoms of `e : ty`: `e` itself, `{e}`, or `HasFv.fv e` unfolded. -/
  atomsOf? (e ty : Expr) : MetaM (Option Expr) := do
    let atom := mkConst ``LN.Atom
    let finsetAtom ← mkAppM ``Finset #[atom]
    if ← withNewMCtxDepth (isDefEq ty finsetAtom) then
      return some e
    else if ← withNewMCtxDepth (isDefEq ty atom) then
      return some (← mkAppOptM ``Singleton.singleton #[atom, finsetAtom, none, e])
    else if (← inferType ty).isType then
      if let some inst ← synthInstance? (mkApp (mkConst ``LN.HasFv) ty) then
        let e := mkApp3 (mkConst ``LN.HasFv.fv) ty inst e
        return some ((← unfoldProjInst? e).getD e).headBeta
    return none

/-- The finite sets of atoms of the terms `es` (`gatherVars.atomsOf?`), for `pick_fresh x from`. -/
def fromVars (es : Array Term) : TacticM (Array Expr) := withMainContext do
  es.mapM fun stx => do
    let e ← elabTerm stx none
    match ← gatherVars.atomsOf? e (← instantiateMVars (← inferType e)) with
    | some s => return s
    | none => throwErrorAt stx "pick_fresh: {e} is not a Finset Atom, an Atom, or a HasFv term"

/-- The gathered set, followed by the parts `extra`, as a term `S₁ ∪ … ∪ Sₙ` (or `∅`),
elaborated where it is used. -/
def gatherVarsSyntax (extra : Array Expr := #[]) : TacticM Term := withMainContext do
  let parts ← (← gatherVars).append extra |>.mapM fun e => (Term.exprToSyntax e : TermElabM Term)
  if h : 0 < parts.size then
    parts[1:].foldlM (fun acc q => `($acc ∪ $q)) parts[0]
  else
    `((∅ : Finset Atom))

/-- TLC `pick_fresh x`: introduce an atom `x` and `Fr : x ∉ S`, where `S` is the union of the
finite sets of atoms in the context (`gatherVars`). `pick_fresh x from e₁, …, eₙ` adds the atoms
of each `eᵢ` (`fromVars`) to `S`. -/
syntax (name := pickFresh) "pick_fresh " ident (" from " term,+)? : tactic

@[tactic pickFresh] def evalPickFresh : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| pick_fresh $x:ident $[from $es,*]?) =>
    let extra ← match es with
      | some es => fromVars es.getElems
      | none => pure #[]
    let s ← gatherVarsSyntax extra
    evalTactic (← `(tactic| obtain ⟨$x, $(mkIdent `Fr)⟩ := exists_fresh $s))
  | _ => throwUnsupportedSyntax

/-- TLC `apply_fresh R as y`: apply the rule `R` with the gathered set as its cofinite set, and
introduce `y` and `Fr : y ∉ S` in the cofinite premise. `apply_fresh R as y f`, for a premise
`∀ y f, fresh_names S 2 [y, f] → …`, introduces `y`, `f` and `Fr` (TLC: `apply_fresh R` followed
by `intros y f Fr`). -/
syntax (name := applyFresh) "apply_fresh " term " as " ident (ppSpace colGt ident)? : tactic

@[tactic applyFresh] def evalApplyFresh : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| apply_fresh $r as $y:ident $[$f:ident]?) =>
    let s ← gatherVarsSyntax
    evalTactic (← `(tactic| apply $r $s))
    match f with
    | some f => evalTactic (← `(tactic| intro $y $f $(mkIdent `Fr)))
    | none => evalTactic (← `(tactic| intro $y $(mkIdent `Fr)))
  | _ => throwUnsupportedSyntax

/-- TLC `exists_fresh`: prove a goal `∃ L, P L` by `refine ⟨S, ?_⟩`, where `S` is the gathered
set. `exists_fresh as y` then introduces `y` and `Fr : y ∉ S` (or `Fr : fresh_names S n y`) in
`P S`, as the `exists_fresh` of TLC's CPS and JAR-paper developments does. -/
syntax (name := existsFreshTac) "exists_fresh" (" as " ident)? : tactic

@[tactic existsFreshTac] def evalExistsFresh : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| exists_fresh $[as $y:ident]?) =>
    let s ← gatherVarsSyntax
    evalTactic (← `(tactic| refine ⟨$s, ?_⟩))
    if let some y := y then
      evalTactic (← `(tactic| intro $y $(mkIdent `Fr)))
  | _ => throwUnsupportedSyntax

/-- TLC `notin_solve`: prove `x ∉ A` (for `A` a union of parts of a gathered set) or `x ≠ y`
from the `Fr` hypotheses. Membership in unions, singletons, `insert`, and `dom` of `E & F`,
`x ~ v`, a cons and a `map` is unfolded, then `simp_all`
closes the goal from the hypothesis negated by `intro`. -/
macro "notin_solve" : tactic =>
  `(tactic|
    (intro h
     try subst h
     simp_all only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, not_or,
       true_or, or_true, false_or, or_false, or_self, not_true_eq_false, and_false, false_and,
       and_true, true_and, ne_eq, not_false_eq_true, dom_concat, dom_single, dom_cons,
       dom_map]))

/-- TLC `pick_freshes n xs`: introduce a list `xs` and `Fr : fresh_names S n xs` (`n` distinct
atoms, none in `S`), where `S` is the gathered set (`gatherVars`). -/
syntax (name := pickFreshes) "pick_freshes " term:max ident : tactic

@[tactic pickFreshes] def evalPickFreshes : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| pick_freshes $n $xs:ident) =>
    let s ← gatherVarsSyntax
    evalTactic (← `(tactic| obtain ⟨$xs, $(mkIdent `Fr)⟩ := exists_fresh_names $s $n))
  | _ => throwUnsupportedSyntax

/-- TLC `fresh_solve`: prove `fresh_names A n xs` from `Fr : fresh_names S n xs`, where every
union part of `A` is a union part of `S` (`fresh_names_mono`); `dom` of `E & F`, `x ~ v`, a cons
and a `map` is unfolded first, as in `notin_solve`. -/
macro "fresh_solve" : tactic =>
  `(tactic|
    (refine fresh_names_mono $(mkIdent `Fr) ?_
     intro a ha
     simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, dom_concat,
       dom_single, dom_cons, dom_map] at ha ⊢
     tauto))

end LN
