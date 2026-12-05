# SLCL: the Stochastic Lambda Calculus in Lean

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
</style>

 This is a project under construction to formalize the Stochastic Lambda Calculus in Lean4
and hopefully to formalize its semantics using Chargeurard's et al.'s Omnisemantics. 

## Layout

| # | Path | Contents |
| - | ---- | -------- |
| 1 | `SLCL/`, `SLCL.lean` | The Lean library short for Stochastic Lambda Calculus in Lean |
| 2 | `papers/` | The research papers the work draws on |
| 3 | `formalmetacoq/` | Arthur Charguéraud's Coq developments, including the omnisemantics in Rocq. |
| 4 | `Stlc_deBruijn/` | Elif Üsküplü's Lean 4 STLC with de Bruijn indices: confluence, normalization, call-by-value (submodule) |
| 5 | `Metatheory/` | Arthur Ramos's Lean 4 framework for confluence and strong normalization of λ-calculi with products and sums (submodule) |
| 6 | `HigherLambdaModel/` | Arthur Ramos's Lean 4 formalization of higher λ-models and the K∞ homotopy λ-model for the untyped λ-calculus (submodule) |
| 7 | `docs/` | Documentation |
| 8 | `omnisemantics/` | A separate Lean project (Mathlib, CSLib): a port of `formalmetacoq/omni/`, covering small-step, big-step, omni-small-step and omni-big-step semantics and their equivalences |

## Build

```
lake exe cache get
lake build
```

## Packages

| # | Package | Path | Comment | 
| - | ------- | ---------------------- | ------------|
| 1 | Mathlib | .lake/packages/        | |
| 2 | CSLib   | .lake/packages/cslib/  | CSLib has a locally nameless representation that might be useful for this work. |

## Papers

From the foundations up: Boolean-valued models, the graph model and
randomization; the stochastic λ-calculus and its semantics; the starting paper;
then omnisemantics and Lean.

| # | Title | Authors | File in `papers/` |
| - | ----- | ------- | ----------------- |
| 1 | A Proof of the Independence of the Continuum Hypothesis | Scott | `Scott1967-IndependenceContinuumHypothesis.pdf` |
| 2 | Data Types as Lattices | Scott | `Scott1976-DataTypesAsLattices.pdf` |
| 3 | Randomizing a Model | Keisler | `Keisler1999-RandomizingAModel.pdf` |
| 4 | Stochastic λ-Calculi: An Extended Abstract | Scott | `Scott2013-PROGIC-StochasticLambdaCalculi.pdf` |
| 5 | Stochastic Lambda-Calculus | Scott | `Scott-StochasticLambdaCalculus-Simons.pdf` |
| 6 | A Stochastic Lambda-Calculus for Probabilistic Programming (Preliminary Report) | Mardare, Panangaden, Scott | `MardarePanangadenScott2017-StochasticLambdaProbabilisticProgramming.pdf` |
| 7 | Boolean-Valued Semantics for the Stochastic λ-Calculus | Bacci, Furber, Kozen, Mardare, Panangaden, Scott | `Bacci2018-BooleanValuedSemantics.pdf` |
| 8 | Interpreting Lambda Calculus in Domain-Valued Random Variables (arXiv:2112.06339) | Furber, Mardare, Panangaden, Scott | `Furber2021-InterpretingLambdaCalculusDomainValuedRandomVariables.pdf` |
| 9 | Computing with Capsules | Jeannin, Kozen | `Kozen2011-ComputingWithCapsules.pdf` |
| 10 | Computing with Capsules, Cornell CS 6110 lecture notes, Spring 2012, with highlights | Jeannin, Kozen | `Kozen2011-ComputingWithCapsules-CS6110Highlights.pdf` |
| 11 | A Lambda-Calculus Foundation for Universal Probabilistic Programming | Borgström, Dal Lago, Gordon, Szymczak | `Borgstrom2016-arXiv1512.08990.pdf` |
| 12 | A Convenient Category for Higher-Order Probability Theory (LICS 2017, arXiv:1701.02547) | Heunen, Kammar, Staton, Yang | `Heunen2017-ConvenientCategoryHigherOrderProbability.pdf` |
| 13 | The Semantic Structure of Quasi-Borel Spaces (PPS 2018) | Heunen, Kammar, Moss, Ścibior, Staton, Vákár, Yang | `Heunen2018-SemanticStructureQuasiBorelSpaces.pdf` |
| 14 | Universal Semantics for the Stochastic λ-Calculus | Azevedo de Amorim, Kozen, Mardare, Panangaden, Roberts | `Amorim2021-UniversalSemanticsStochasticLambda.pdf` |
| 15 | Engineering Formal Metatheory | Aydemir, Charguéraud, Pierce, Pollack, Weirich | `Aydemir2008-EngineeringFormalMetatheory.pdf` |
| 16 | The Locally Nameless Representation | Charguéraud | `Chargueraud2012-LocallyNamelessRepresentation.pdf` |
| 17 | Omnisemantics: Smooth Handling of Nondeterminism | Charguéraud, Chlipala, Erbsen, Gruetter | `Chargueraud2023-Omnisemantics.pdf` |
| 18 | Foundational Integration Verification of a Cryptographic Server | Erbsen, Philipoom, Jamner, Lin, Gruetter, Pit-Claudel, Chlipala | `Erbsen2024-FoundationalIntegrationVerificationCryptoServer.pdf` |
| 19 | A Metaprogramming Framework for Formal Verification | Ebner, Ullrich, Roesch, Avigad, de Moura | `Ebner2017-LeanMetaprogrammingFramework.pdf` |
| 20 | A Modular Lean 4 Framework for Confluence and Strong Normalization of Lambda Calculi with Products and Sums | Ramos, de Oliveira, de Queiroz, de Veras | `Ramos2025-MetatheoryLean4ConfluenceStrongNormalization.pdf` |

Missing from `papers/`:

| # | Work | Where |
| - | ---- | ----- |
| 1 | Scott, "Stochastic λ-Calculus", Oxford seminar, 10 May 2016: slides and notes | `https://www.cs.ox.ac.uk/people/samuel.staton/scott2016/`; returned HTTP 500 on 2026-12-03, and the Wayback Machine has no copy |
| 2 | Scott, "A Stochastic Lambda-Calculus for Probabilistic Programming", Simons Institute talk, 12 December 2017 | Talk page: `https://simons.berkeley.edu/talks/dana-scott-12-12-17`; the slides are row 6 above |
