# UnivSemSLC reading order

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

Four reading lists and three tables:

1. the papers in `/home/milnes/projects/StochasticLambdaCalculus/papers/`;
2. UnivSemSLC's own Lean files;
3. the Mathlib files that hold the definitions and theorems `/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/TossingProcesses.lean` uses;
4. the CSLib locally nameless files, each after every file it imports;
5. three tables: the definitions UnivSemSLC uses from Mathlib, from CSLib, and from the Lean core library.

Each list entry is a numbered title line, then the absolute path alone on its own line, then a summary.

## 1. Papers

Ordered by what the formalization needs next: the target paper, then the syntax representation, then the operational semantics, then the denotational model, then background.

1. Azevedo de Amorim, Kozen, Mardare, Panangaden, Roberts, "Universal Semantics for the Stochastic λ-Calculus", LICS 2021
/home/milnes/projects/StochasticLambdaCalculus/papers/Amorim2021-UniversalSemanticsStochasticLambda.pdf
The paper UnivSemSLC formalizes. §II is the syntax and capsule operational semantics, §III (pages 3–4) the tossing processes formalized in /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/TossingProcesses.lean, §III.C the Scott domain 2^{≤ω}, which is not started.

2. Charguéraud, "The Locally Nameless Representation", JAR 2012
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2012-LocallyNamelessRepresentation.pdf
Bound variables as de Bruijn indices, free variables as names; opening, closing, local closure and cofinite quantification. The representation /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean uses in place of capsules.

3. Aydemir, Charguéraud, Pierce, Pollack, Weirich, "Engineering Formal Metatheory", POPL 2008
/home/milnes/projects/StochasticLambdaCalculus/papers/Aydemir2008-EngineeringFormalMetatheory.pdf
Introduces cofinite quantification for locally nameless binders, the form of the `abs` rule of `LC` in /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean and in CSLib.

4. Charguéraud, Chlipala, Erbsen, Gruetter, "Omnisemantics: Smooth Handling of Nondeterminism", TOPLAS 2023
/home/milnes/projects/StochasticLambdaCalculus/papers/Chargueraud2023-Omnisemantics.pdf
Omni-small-step and omni-big-step semantics: a judgment relating a configuration to a set of outcomes. The next step of the plan, for the untyped λ-calculus, then STLC, then the stochastic λ-calculus.

5. Furber, Mardare, Panangaden, Scott, "Interpreting Lambda Calculus in Domain-Valued Random Variables", arXiv:2112.06339
/home/milnes/projects/StochasticLambdaCalculus/papers/Furber2021-InterpretingLambdaCalculusDomainValuedRandomVariables.pdf
Boolean-valued domain theory and a reflexive domain of domain-valued random variables. The candidate formulation of Scott domains for §III.C.

6. Xi, Shen, Zhao, "Probabilistic Powerdomains of Pointed FS-Domains are FS-Domains", arXiv:2610.25051v1, 2026
/home/milnes/projects/StochasticLambdaCalculus/papers/Xi2026-ProbabilisticPowerdomainsPointedFSDomains.pdf
The subprobability and probability valuation powerdomains of every pointed FS-domain are FS-domains, a closure form of the Jung–Tix problem. Domain-theoretic background for the probabilistic powerdomain that a Scott-domain semantics of the stochastic λ-calculus needs.

7. Bacci, Furber, Kozen, Mardare, Panangaden, Scott, "Boolean-Valued Semantics for the Stochastic λ-Calculus", LICS 2018
/home/milnes/projects/StochasticLambdaCalculus/papers/Bacci2018-BooleanValuedSemantics.pdf
The Boolean-valued model of the stochastic λ-calculus that the starting paper builds on.

8. Mardare, Panangaden, Scott, "A Stochastic Lambda-Calculus for Probabilistic Programming (Preliminary Report)", 2017
/home/milnes/projects/StochasticLambdaCalculus/papers/MardarePanangadenScott2017-StochasticLambdaProbabilisticProgramming.pdf
Slides for the Simons Institute talk of 12 December 2017: the random-variable model of the stochastic λ-calculus.

9. Scott, "Stochastic λ-Calculi: An Extended Abstract", PROGIC 2013
/home/milnes/projects/StochasticLambdaCalculus/papers/Scott2013-PROGIC-StochasticLambdaCalculi.pdf
Scott's first account of the stochastic λ-calculus: the graph model with a random-variable interpretation.

10. Scott, "Stochastic Lambda-Calculus", Simons Institute slides
/home/milnes/projects/StochasticLambdaCalculus/papers/Scott-StochasticLambdaCalculus-Simons.pdf
Talk slides on the same model.

11. Scott, "Data Types as Lattices", SIAM J. Computing 1976
/home/milnes/projects/StochasticLambdaCalculus/papers/Scott1976-DataTypesAsLattices.pdf
The graph model Pω of the λ-calculus, the base of the stochastic model.

12. Scott, "A Proof of the Independence of the Continuum Hypothesis", 1967
/home/milnes/projects/StochasticLambdaCalculus/papers/Scott1967-IndependenceContinuumHypothesis.pdf
Boolean-valued models built from random variables over a measure algebra, the origin of the Boolean-valued method.

13. Keisler, "Randomizing a Model", Advances in Mathematics 1999
/home/milnes/projects/StochasticLambdaCalculus/papers/Keisler1999-RandomizingAModel.pdf
Randomizations of first-order models: structures whose elements are random variables.

14. Borgström, Dal Lago, Gordon, Szymczak, "A Lambda-Calculus Foundation for Universal Probabilistic Programming", ICFP 2016
/home/milnes/projects/StochasticLambdaCalculus/papers/Borgstrom2016-arXiv1512.08990.pdf
Operational semantics of a probabilistic λ-calculus driven by an explicit trace of random draws; related work to the starting paper's explicit source of randomness.

15. Heunen, Kammar, Staton, Yang, "A Convenient Category for Higher-Order Probability Theory", LICS 2017, arXiv:1701.02547
/home/milnes/projects/StochasticLambdaCalculus/papers/Heunen2017-ConvenientCategoryHigherOrderProbability.pdf
Quasi-Borel spaces: a cartesian closed category for higher-order probability, with a measure monad and a de Finetti theorem. An alternative to the starting paper's domain-theoretic model; `/home/milnes/projects/StochasticLambdaCalculus/quasi-Borel/` formalizes it.

16. Heunen, Kammar, Moss, Ścibior, Staton, Vákár, Yang, "The Semantic Structure of Quasi-Borel Spaces", PPS 2018
/home/milnes/projects/StochasticLambdaCalculus/papers/Heunen2018-SemanticStructureQuasiBorelSpaces.pdf
Extended abstract: Qbs is a Grothendieck quasi-topos, locally c⁺-presentable, with dependent products and strong subobjects; it has no solution of mixed-variance domain equations, so it gives no model of the untyped λ-calculus. Overview in `/home/milnes/projects/StochasticLambdaCalculus/quasi-Borel/MathematicalOverview.md`.

17. Jeannin, Kozen, "Computing with Capsules", 2011
/home/milnes/projects/StochasticLambdaCalculus/papers/Kozen2011-ComputingWithCapsules.pdf
Capsules, the closure-based syntax of the starting paper's §II.A. /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean replaced capsules with the locally nameless representation; read only to follow the paper's §II.

18. Jeannin, Kozen, "Computing with Capsules", Cornell CS 6110 lecture notes, Spring 2012, with highlights
/home/milnes/projects/StochasticLambdaCalculus/papers/Kozen2011-ComputingWithCapsules-CS6110Highlights.pdf
The lecture-notes version of entry 17.

19. Ramos, de Oliveira, de Queiroz, de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization of Lambda Calculi with Products and Sums", 2025
/home/milnes/projects/StochasticLambdaCalculus/papers/Ramos2025-MetatheoryLean4ConfluenceStrongNormalization.pdf
The paper for the Metatheory submodule: de Bruijn λ-calculi in Lean 4, confluence and strong normalization.

20. Erbsen, Philipoom, Jamner, Lin, Gruetter, Pit-Claudel, Chlipala, "Foundational Integration Verification of a Cryptographic Server", PLDI 2024
/home/milnes/projects/StochasticLambdaCalculus/papers/Erbsen2024-FoundationalIntegrationVerificationCryptoServer.pdf
A large verification that uses omnisemantics.

21. Ebner, Ullrich, Roesch, Avigad, de Moura, "A Metaprogramming Framework for Formal Verification", ICFP 2017
/home/milnes/projects/StochasticLambdaCalculus/papers/Ebner2017-LeanMetaprogrammingFramework.pdf
Lean's metaprogramming framework, the basis of its tactic language.

## 2. UnivSemSLC Lean files

1. 2 lines
/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC.lean
Root module; imports the two files below.

2. 197 lines
/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean
Locally nameless `Term` with `bvar`, `fvar`, `abs`, `app`, `choice`; `openRec`, `open'`, `closeRec`, `close`, `subst`, `fv`, `LcAt`, `LC`, `IsAbs`, `Value`. Copies CSLib's Untyped/Basic.lean and Untyped/LcAt.lean (section 4, entries 13 and 14) with a `choice` case added.

3. 1400 lines
/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/TossingProcesses.lean
§III, §III.A and §III.B of the starting paper: Cantor space, `Pr`, tossing processes, Lemmas 1–5, prefix codes, Theorem 6, tree processes. 1 `sorry`, in `exists_almostContinuous`.

## 3. Mathlib files used by /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/TossingProcesses.lean

Each file holds at least one definition of table 5.1 or a theorem a proof applies. Order: sets and filters, topology, uniform and metric spaces, measure theory, then the product measure.

1. 356 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Set/Operations.lean
`Set.pi` (line 277), the finite boxes `pr_pattern` rewrites to; `Set.InjOn` (line 308).

2. 561 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Order/Filter/Defs.lean
`Filter` (line 74), the type behind `nhds`, uniformities and `ae`.

3. 265 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Basic.lean
`IsClosed` (line 105) and `Continuous` (line 158).

4. 363 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Filter.lean
`nhds` (line 131), `ContinuousOn` (line 194), `CompactSpace` (line 301).

5. 750 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/UniformSpace/Defs.lean
`UniformSpace` (line 195), `UniformContinuous` (line 663), `UniformContinuousOn` (line 674).

6. 154 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/UniformSpace/HeineCantor.lean
`CompactSpace.uniformContinuous_of_continuous` (line 41), the Heine–Cantor theorem; the proof of `lemma2_uniformContinuous`.

7. 1257 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean
`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed` (line 339), Cantor's intersection theorem; the proof of `lemma5`. Read only that theorem.

8. 263 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/Defs.lean
`MetricSpace` (line 70).

9. 1175 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/PiNat.lean
Spaces `Π n : ℕ, E n`: `PiNat.cylinder` (line 116), `mem_cylinder_iff_dist_le` (line 308), `apply_eq_of_dist_lt` (line 320), `PiNat.metricSpaceOfDiscreteUniformity` (line 413), the metric d(α, β) = 2^{-n} with the product uniformity. Read lines 1–430.

10. 384 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/GDelta/Basic.lean
`IsGδ` (line 65), used in `AlmostContinuous`.

11. 805 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Basic/ENNReal/Basic.lean
`ENNReal` (line 104), [0, ∞], the codomain of measures.

12. 589 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean
`MeasurableSpace` (line 47), `MeasurableSet` (line 63), `MeasurableSpace.generateFrom` (line 329), `Measurable` (line 492).

13. 732 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/PiSystem.lean
`IsPiSystem` (line 73); the intervals form a π-system (`isPiSystem_I`).

14. 509 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean
`Measure` (line 77), a σ-additive outer measure.

15. 337 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/OuterMeasure/AE.lean
`ae` (line 48), the almost-everywhere filter, and the notation `∀ᵐ x ∂μ` (line 56), used in `EquivModNull`.

16. 501 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/NullMeasurable.lean
`NullMeasurableSet` (line 91), the sets of the completion; UnivSemSLC's `LebesgueMeasurable`.

17. 327 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Map.lean
`Measure.map` (line 98), the pushforward measure.

18. 194 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Count.lean
`Measure.count` (line 35), counting measure; `coin` is 2⁻¹ • count on `Bool`.

19. 665 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean
`ext_of_generate_finite` (line 459): two finite measures that agree on a generating π-system and on `univ` are equal; the converse direction of `lemma1`. Read only that theorem.

20. 247 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean
`IsProbabilityMeasure` (line 67).

21. 256 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean
`MeasurePreserving` (line 44): measurable with `map f μ = ν`; UnivSemSLC's `IsTossingProcess`.

22. 606 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Probability/ProductMeasure.lean
`Measure.infinitePi` (line 354), the product of countably many probability measures; `infinitePi_pi` (line 401) gives its value on finite boxes. `Pr` is `infinitePi` of `coin`.

23. 255 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Nat/Find.lean
`Nat.find` (line 67), the least witness of a decidable predicate; `ZeroStar.firstOne`.

24. 253 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Logic/Function/Iterate.lean
`Nat.iterate` (line 40), notation `f^[n]`; `ZeroStar.T`.

## 4. CSLib locally nameless files

Every file each locally nameless file imports comes before it. Sections 4.1, 4.2 and 4.4 are what UnivSemSLC needs first; sections 4.3, 4.5 and 4.6 can wait.

### 4.1 CSLib foundations the locally nameless files use

1. 23 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Init.lean
Root file imported by nearly every CSLib file; turns on CSLib's linters and imports the three files below. Skim.

2. 36 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Lint/Basic.lean
CSLib's default linters. Skim.

3. 26 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Tactic/GrindAttrs.lean
Registers CSLib's custom grind lemma sets, which the proofs use. Skim.

4. 27 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Tactic/Membership.lean
Membership annotations. Skim.

5. 183 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Data/HasFresh.lean
Class HasFresh: fresh : Finset α → α with fresh_notMem; instances for ℕ, ℤ, ℚ, Finset; HasFresh α ↔ Infinite α.

6. 48 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Syntax/HasSubstitution.lean
Class HasSubstitution, behind the M[x := N] notation.

7. 25 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Syntax/HasWellFormed.lean
Notation class for well-formedness, used by typing contexts.

8. 86 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Relation/Attr.lean
The reduction_sys attribute, which generates notation for a reduction relation and its closures.

9. 190 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Relation/Defs.lean
Properties and constructions on relations, extending Mathlib.Logic.Relation.

10. 183 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Relation/Basic.lean
Basic lemmas about those relations.

11. 118 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Relation/Termination.lean
Termination (well-foundedness) of relations.

12. 327 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Relation/Confluence.lean
Confluence: Diamond.to_confluent (diamond implies confluence) and Newman's lemma.

### 4.2 Untyped λ-calculus, the core UnivSemSLC copies

13. 145 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean
Term (bvar, fvar, abs, app); openRec, notation e⟦i ↝ s⟧; open', notation e ^ u; closeRec and close (^*); subst; fv.

14. 144 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LcAt.lean
LcAt k (index counting, as in /home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean), depth, the cofinite inductive LC, Value, IsAbs; lcAt_iff_LC : LcAt 0 M ↔ M.LC at line 107.

15. 159 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Properties.lean
Lemmas relating opening, closing, substitution, fv and LC.

16. 62 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Congruence.lean
Closure of a relation under the term constructors.

17. 204 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullBeta.lean
The full β-step, with cofinite quantification under abs; reduction preserves LC.

18. 86 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/CallByName.lean
Call-by-name evaluation, the closest file to the starting paper's call-by-value capsule rule.

### 4.3 Untyped λ-calculus, further reductions and confluence

19. 219 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullBetaConfluence.lean
Confluence of full β.

20. 163 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullEta.lean
The η-step.

21. 78 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullEtaConfluence.lean
Confluence of η.

22. 62 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullBetaEta.lean
βη-reduction.

23. 105 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullBetaEtaConfluence.lean
Confluence of βη.

24. 222 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/BetaAt.lean
β-reduction at a given redex position.

25. 419 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/StandardReduction.lean
Standard reduction and the standardization theorem.

26. 142 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LeftmostReduction.lean
The leftmost reduction theorem.

### 4.4 STLC

27. 87 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Context.lean
Typing contexts: lists of (name, type) pairs with distinct names.

28. 129 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Stlc/Basic.lean
STLC types and typing judgments.

29. 89 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Stlc/Safety.lean
Preservation and progress for STLC.

### 4.5 Strong normalization

30. 164 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/MultiApp.lean
Application to a list of arguments.

31. 160 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/StrongNorm.lean
Strong normalization of full β on the untyped terms it applies to.

32. 89 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/MultiSubst.lean
Simultaneous substitution; imports Stlc/Basic.lean, so it comes after STLC.

33. 123 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Stlc/StrongNorm.lean
Strong normalization of full β for STLC.

### 4.6 System F<:

34. 114 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Basic.lean
Syntax of types and terms for System F<:.

35. 435 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Opening.lean
Opening, local closure and substitution, for both term and type variables.

36. 196 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/WellFormed.lean
Well-formed types and contexts.

37. 173 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Subtype.lean
Subtyping.

38. 120 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Reduction.lean
Call-by-value reduction.

39. 264 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Typing.lean
Typing judgments.

40. 162 lines
/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/Safety.lean
Preservation and progress.

## 5. Definitions UnivSemSLC uses

Definitions only; the theorems the proofs apply are named in the section 3 summaries. Line numbers are for the checked-out Mathlib, CSLib and Lean v4.37.0-rc1.

### 5.1 From Mathlib

All 39 are used in `/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/TossingProcesses.lean`.

| # | Definition | Kind | Use in UnivSemSLC | File:line |
| - | ---------- | ---- | ----------- | --------- |
| 1 | `Set.pi` | def | finite boxes in `pr_pattern` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Set/Operations.lean:277` |
| 2 | `Set.InjOn` | def | distinct coin positions in `pr_pattern` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Set/Operations.lean:308` |
| 3 | `Function.invFunOn` | def | the inverse of the position map in `pr_pattern` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Set/Function.lean:953` |
| 4 | `Nat.find` | def | `ZeroStar.firstOne` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Data/Nat/Find.lean:67` |
| 5 | `Nat.iterate` (`f^[n]`) | def | `ZeroStar.T` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Logic/Function/Iterate.lean:40` |
| 6 | `Filter` | structure | `nhds`, uniformities, `ae` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Order/Filter/Defs.lean:74` |
| 7 | `IsClosed` | class | `isClosed_I`, `IsFSigma`, `lemma5` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Basic.lean:105` |
| 8 | `Continuous` | structure | Lemmas 2 and 5 | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Basic.lean:158` |
| 9 | `nhds` | def | `lemma3_continuousOn` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Filter.lean:131` |
| 10 | `ContinuousOn` | def | partial processes, Lemma 3, Theorem 6 | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Filter.lean:194` |
| 11 | `CompactSpace` | class | `2^ω` is compact (Heine–Cantor, Cantor intersection) | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Defs/Filter.lean:301` |
| 12 | `UniformSpace` | class | product uniformity on `ℕ → Bool` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/UniformSpace/Defs.lean:195` |
| 13 | `UniformContinuous` | def | Lemma 2, tree processes | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/UniformSpace/Defs.lean:663` |
| 14 | `UniformContinuousOn` | def | Lemma 3 | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/UniformSpace/Defs.lean:674` |
| 15 | `MetricSpace` | class | `cantorMetric` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/Defs.lean:70` |
| 16 | `PiNat.cylinder` | def | the intervals `I_x` as cylinders; Lemmas 2 and 3 | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/PiNat.lean:116` |
| 17 | `PiNat.metricSpaceOfDiscreteUniformity` | def | `cantorMetric`, d(α, β) = 2^{-n} | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/PiNat.lean:413` |
| 18 | `IsGδ` | def | `AlmostContinuous` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/GDelta/Basic.lean:65` |
| 19 | `ENNReal` | def | measure values | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Basic/ENNReal/Basic.lean:104` |
| 20 | `MeasurableSpace` | structure (class) | the product σ-algebra on `CantorSpace`, equal to `B` (`B_eq`) | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean:47` |
| 21 | `MeasurableSet` | def | `measurableSet_I`, partial processes | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean:63` |
| 22 | `MeasurableSpace.generateFrom` | def | `generateFrom_I` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean:329` |
| 23 | `Measurable` | def | Lemma 1 hypothesis | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean:492` |
| 24 | `IsPiSystem` | def | `isPiSystem_I` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/PiSystem.lean:73` |
| 25 | `Measure` | structure | `coin`, `Pr` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean:77` |
| 26 | `MeasureTheory.ae` (`∀ᵐ`) | def | `EquivModNull` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/OuterMeasure/AE.lean:48` |
| 27 | `NullMeasurableSet` | def | `LebesgueMeasurable` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/NullMeasurable.lean:91` |
| 28 | `Measure.map` | def | Lemma 1 | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Map.lean:98` |
| 29 | `Measure.count` | def | `coin` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Count.lean:35` |
| 30 | `IsProbabilityMeasure` | class | instances for `coin`, `Pr` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean:67` |
| 31 | `MeasurePreserving` | structure | `IsTossingProcess` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean:44` |
| 32 | `Measure.infinitePi` | def | `Pr` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Probability/ProductMeasure.lean:354` |
| 33 | `Pi.topologicalSpace` | instance | `topology_eq`: the topological power of `ω` copies of `2` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Constructions.lean:64` |
| 34 | `TopologicalSpace.generateFrom` | def | `topology_eq_generateFrom_I` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Order.lean:70` |
| 35 | `TopologicalSpace.IsTopologicalBasis` | structure | `isTopologicalBasis_I` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/Bases.lean:73` |
| 36 | `PiNat.firstDiff` | def | `d`: the length of the longest common prefix | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/Topology/MetricSpace/PiNat.lean:79` |
| 37 | `borel` | def | `B` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean:51` |
| 38 | `BorelSpace` | class | `B_eq` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean:114` |
| 39 | `Measure.restrict` | def | `pr_I_inter_shift`, `ZeroStar.process` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Restrict.lean:50` |

### 5.2 From CSLib

`/home/milnes/projects/StochasticLambdaCalculus/UnivSemSLC/UnivSemSLC/Syntax.lean` imports two CSLib classes and copies twelve declarations, adding a `choice` case to each inductive type and each recursive function.

| # | Definition | Kind | Relation to UnivSemSLC | File:line |
| - | ---------- | ---- | ---------------- | --------- |
| 1 | `HasSubstitution` | class | used: `instHasSubstitutionTerm`, notation `m[x := n]` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Syntax/HasSubstitution.lean:18` |
| 2 | `HasFresh` | class | imported, not yet used; needed for `Decidable LC` and the cofinite proofs | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Foundations/Data/HasFresh.lean:22` |
| 3 | `Term` | inductive | copied as `UnivSemSLC.Term`, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:35` |
| 4 | `Term.openRec` (`e⟦i ↝ s⟧`) | def | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:50` |
| 5 | `Term.open'` (`e ^ u`) | def | copied | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:69` |
| 6 | `Term.closeRec` (`e⟦k ↜ x⟧`) | def | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:76` |
| 7 | `Term.close` (`e ^* x`) | def | copied | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:89` |
| 8 | `Term.subst` | def | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:96` |
| 9 | `Term.instHasSubstitutionTerm` | instance | copied | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:104` |
| 10 | `Term.fv` | def | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean:109` |
| 11 | `Term.LcAt` | def | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LcAt.lean:30` |
| 12 | `Term.LC` | inductive | copied, plus `choice` | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LcAt.lean:84` |
| 13 | `Term.Value` | inductive | copied | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LcAt.lean:92` |
| 14 | `Term.IsAbs` | inductive | copied, with its `Decidable` instance (line 100) | `/home/milnes/projects/StochasticLambdaCalculus/.lake/packages/cslib/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/LcAt.lean:97` |

### 5.3 From the Lean core library

Neither Mathlib nor CSLib: these four come with Lean.

| # | Definition | Kind | Use in UnivSemSLC | File:line |
| - | ---------- | ---- | ----------- | --------- |
| 1 | `Function.Injective` | def | `isTossingProcess_comp` | `/home/milnes/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/src/lean/Init/Data/Function.lean:53` |
| 2 | `Function.Surjective` | def | `lemma5` | `/home/milnes/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/src/lean/Init/Data/Function.lean:62` |
| 3 | `List.IsPrefix` (`<+:`) | def | prefix codes, coding functions, labeled trees | `/home/milnes/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/src/lean/Init/Data/List/Basic.lean:1266` |
| 4 | `List.ofFn` | def | `take`, `generateFrom_I` | `/home/milnes/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/src/lean/Init/Data/List/OfFn.lean:34` |
