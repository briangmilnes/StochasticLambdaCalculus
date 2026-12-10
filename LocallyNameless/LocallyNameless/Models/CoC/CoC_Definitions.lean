/-
The Calculus of Constructions: the definitions the statements of the main results mention.
The counterpart in Charguéraud's Rocq development is `ln/CoC_Definitions.v` (April 2007; 234
lines, 0 lemmas).

Terms and types share one syntax: a sort `type n`, application, abstraction `abs U t`
(`λ x : U. t`), and the dependent product `prod U T` (`Π x : U. T`). Both binders bind
index 0 in their second argument only.

| #  | Rocq                                       | Lean                                   |
| -- | ------------------------------------------ | -------------------------------------- |
| 1  | `trm` (`trm_bvar` … `trm_prod`)             | `trm` (`.bvar`, `.fvar`, `.type`, `.app`, `.abs`, `.prod`) |
| 2  | `open_rec k u t`, `{k ~> u} t`              | `open_rec k u t`                       |
| 3  | `open t u`, `t ^^ u`                        | `open_trm t u`, `t ^ u`                |
| 4  | `t ^ x`                                    | `t ^ fvar x`                           |
| 5  | `term`                                     | `term` (constructors `term.var` … `term.prod`; paper's `lc` is an `abbrev`) |
| 6  | `body`                                     | `body`                                 |
| 7  | `relation`                                 | `Relation trm` (`LibRelation.lean`)    |
| 8  | `beta` (`beta_red` … `beta_prod2`)          | `beta` (`.red`, `.app1`, `.app2`, `.abs1`, `.abs2`, `.prod1`, `.prod2`) |
| 9  | `star_ R`, `R star`                         | `star_ lc R` (`LibRelation.lean`)      |
| 10 | `equiv_ R`, `R equiv`                       | `equiv_ lc R` (`LibRelation.lean`)     |
| 11 | `conv := beta equiv`                        | `conv := equiv_ lc beta`               |
| 12 | `less` (`less_conv` … `less_trans`)         | `less` (`.conv`, `.univ`, `.prod`, `.refl`, `.trans`) |
| 13 | `env := LibEnv.env trm`                     | `env trm` (`LibEnv.lean`)              |
| 14 | `typing`, `wf` (mutual)                     | `typing`, `wf` (mutual)                |
| 15 | `confluence R`                              | `confluence R` (`LibRelation.lean`)    |
| 16 | `church_rosser R`                           | `church_rosser lc R` (`LibRelation.lean`) |
| 17 | `subject_reduction R`                       | `subject_reduction R`                  |

Everything is in `namespace LN.CoC`. The Rocq rule names become constructor names:
`typing_prod` is `typing.prod`, `wf_cons` is `wf.cons`, and so on. The Rocq `x # E` is
`x ∉ dom E`. The generic `star_`, `equiv_`, `confluence`, `church_rosser` of
`LibRelation.lean` are used with `wf := lc` instead of the CoC-local copies in the Rocq file.
-/
import LocallyNameless.LibEnv
import LocallyNameless.LibRelation

namespace LN.CoC

/-! ## Pre-terms -/

/-- Pre-terms of the calculus of constructions. -/
inductive trm : Type
  | bvar : ℕ → trm
  | fvar : Atom → trm
  | type : ℕ → trm
  | app : trm → trm → trm
  | abs : trm → trm → trm
  | prod : trm → trm → trm
  deriving DecidableEq, Repr

open trm

/-! ## Opening -/

/-- `{k ~> u} t`. -/
@[simp] def open_rec (k : ℕ) (u : trm) : trm → trm
  | bvar i       => if i = k then u else bvar i
  | fvar x       => fvar x
  | .type n      => .type n
  | app t1 t2    => app (open_rec k u t1) (open_rec k u t2)
  | .abs t1 t2   => .abs (open_rec k u t1) (open_rec (k + 1) u t2)
  | .prod t1 t2  => .prod (open_rec k u t1) (open_rec (k + 1) u t2)

/-- `t ^^ u ≡ {0 ~> u} t`. -/
def open_trm (t u : trm) : trm := open_rec 0 u t

/-- `t ^ u` is opening; the Rocq `t ^ x` is `t ^ fvar x`. -/
instance : HPow trm trm trm := ⟨open_trm⟩

@[simp] theorem hpow_eq_open_trm (t u : trm) : t ^ u = open_trm t u := rfl

/-! ## Terms as locally closed pre-terms -/

/-- The Rocq predicate `term`, with cofinite rules for the two binders. -/
inductive term : trm → Prop
  | var (x : Atom) : term (fvar x)
  | app {t1 t2 : trm} : term t1 → term t2 → term (app t1 t2)
  | type (n : ℕ) : term (.type n)
  | abs {t1 t2 : trm} (L : Finset Atom) :
      term t1 → (∀ x ∉ L, term (t2 ^ fvar x)) → term (.abs t1 t2)
  | prod {t1 t2 : trm} (L : Finset Atom) :
      term t1 → (∀ x ∉ L, term (t2 ^ fvar x)) → term (.prod t1 t2)

/-- The paper's name for the Rocq predicate `term` (locally closed, §3.3). -/
abbrev lc := term
alias lc.var := term.var
alias lc.app := term.app
alias lc.type := term.type
alias lc.abs := term.abs
alias lc.prod := term.prod

/-- The body of a binder. -/
def body (t : trm) : Prop := ∃ L : Finset Atom, ∀ x ∉ L, lc (t ^ fvar x)

/-! ## Beta reduction -/

/-- Full β-reduction, under both binders and in both positions of each binder. -/
inductive beta : Relation trm
  | red {t1 t2 u : trm} : lc (.abs t1 t2) → lc u → beta (app (.abs t1 t2) u) (t2 ^ u)
  | app1 {t1 t1' t2 : trm} : lc t2 → beta t1 t1' → beta (app t1 t2) (app t1' t2)
  | app2 {t1 t2 t2' : trm} : lc t1 → beta t2 t2' → beta (app t1 t2) (app t1 t2')
  | abs1 {t1 t1' t2 : trm} : body t2 → beta t1 t1' → beta (.abs t1 t2) (.abs t1' t2)
  | abs2 {t1 t2 t2' : trm} (L : Finset Atom) : lc t1 →
      (∀ x ∉ L, beta (t2 ^ fvar x) (t2' ^ fvar x)) → beta (.abs t1 t2) (.abs t1 t2')
  | prod1 {t1 t1' t2 : trm} : body t2 → beta t1 t1' → beta (.prod t1 t2) (.prod t1' t2)
  | prod2 {t1 t2 t2' : trm} (L : Finset Atom) : lc t1 →
      (∀ x ∉ L, beta (t2 ^ fvar x) (t2' ^ fvar x)) → beta (.prod t1 t2) (.prod t1 t2')

/-! ## Conversion and subtyping -/

/-- Conversion: the reflexive-symmetric-transitive closure of `beta` on terms. -/
abbrev conv : Relation trm := equiv_ lc beta

/-- Subtyping (cumulativity of the sorts, covariant in the codomain of products). -/
inductive less : Relation trm
  | conv {t1 t2 : trm} : conv t1 t2 → less t1 t2
  | univ {i j : ℕ} : i ≤ j → less (.type i) (.type j)
  | prod {U U' T T' : trm} (L : Finset Atom) : conv U U' →
      (∀ x ∉ L, less (T ^ fvar x) (T' ^ fvar x)) → less (.prod U T) (.prod U' T')
  | refl {T : trm} : lc T → less T T
  | trans {U T V : trm} : less T U → less U V → less T V

/-! ## Typing and well-formed environments -/

mutual

/-- `typing E t T`: `t` has type `T` in `E`. -/
inductive typing : env trm → trm → trm → Prop
  | type {E : env trm} {i : ℕ} : wf E → typing E (.type i) (.type (i + 1))
  | var {E : env trm} {x : Atom} {U : trm} : wf E → binds x U E → typing E (fvar x) U
  | prod {k : ℕ} (L : Finset Atom) {i : ℕ} {E : env trm} {U T : trm} :
      typing E U (.type k) →
      (∀ x ∉ L, typing (E & x ~ U) (T ^ fvar x) (.type i)) →
      (i = k ∨ i = 0) →
      typing E (.prod U T) (.type i)
  | abs {i : ℕ} (L : Finset Atom) {E : env trm} {U t T : trm} :
      typing E (.prod U T) (.type i) →
      (∀ x ∉ L, typing (E & x ~ U) (t ^ fvar x) (T ^ fvar x)) →
      typing E (.abs U t) (.prod U T)
  | app {E : env trm} {t u T U : trm} :
      typing E t (.prod U T) → typing E u U → typing E (app t u) (T ^ u)
  | sub {T : trm} (i : ℕ) {E : env trm} {t U : trm} :
      less T U → typing E t T → typing E U (.type i) → typing E t U

/-- `wf E`: every type bound in `E` is well typed in the prefix before it. -/
inductive wf : env trm → Prop
  | nil : wf []
  | cons {i : ℕ} {E : env trm} {x : Atom} {U : trm} :
      x ∉ dom E → typing E U (.type i) → wf (E & x ~ U)

end

/-! ## The statements to prove -/

/-- Subject reduction for a relation `R`: `R` preserves typing. -/
def subject_reduction (R : Relation trm) : Prop :=
  ∀ (E : env trm) (t t' T : trm), R t t' → typing E t T → typing E t' T

end LN.CoC
