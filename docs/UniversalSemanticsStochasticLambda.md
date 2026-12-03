# Universal Semantics for the Stochastic λ-Calculus: a dissection

<style>
.md-reader__markdown-content, .markdown-body, main, article { max-width: none !important; width: auto !important; }
.md-reader__markdown-content td, .md-reader__markdown-content th { min-width: 0 !important; padding: .3em .8em !important; }
.md-reader__markdown-content td:nth-child(3) { white-space: nowrap !important; }
</style>

## 1. The starting paper

Pedro H. Azevedo de Amorim, Dexter Kozen, Radu Mardare, Prakash Panangaden and
Michael Roberts. "Universal Semantics for the Stochastic λ-Calculus." In
*Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer Science
(LICS 2021)*, pages 1–12. IEEE, 2021. DOI
[10.1109/LICS52264.2021.9470747](https://doi.org/10.1109/LICS52264.2021.9470747).

On disk:
[`papers/Amorim2021-UniversalSemanticsStochasticLambda.pdf`](../papers/Amorim2021-UniversalSemanticsStochasticLambda.pdf),

## 2. Introduction (§I, pages 1–3): mathematical concepts

Every mathematical concept the introduction uses, in three tables: the
mathematical background the paper assumes, the concepts it takes from [1], and
the concepts the paper itself introduces. Within each table the rows are in
order of first use, and the row numbers are fixed identifiers. The *Meaning*
column gives the sense in which the introduction uses the term; where the
introduction only names a concept, the meaning is the standard one and the
*Developed in* column says where the paper defines it. *First use* names the
paragraph by the italic label the paper gives it, or by its topic for the
unlabelled opening paragraphs.

### 2.1 Mathematical background

| # | Concept | Notation | Meaning | First use | Developed in |
| - | ------- | -------- | ------- | --------- | ------------ |
| 5 | Random variable | | A measurable function from a sample space Ω to a space of values | Opening, ¶2 | §IV |
| 8 | ZF set theory | ZF | Zermelo–Fraenkel set theory | Opening, ¶2 | |
| 9 | Boolean-valued model of ZF | V^𝔹 | A model of ZF in which membership and equality take values in a complete Boolean algebra 𝔹 (Scott [4]; Bell [3]) | Opening, ¶2 | [3], [4] |
| 10 | Cohen forcing | | Cohen's method of extending a model of ZF by a generic set, to prove a statement independent of ZF | Opening, ¶2 | |
| 13 | Real-valued random variable | | A measurable function Ω → ℝ | Opening, ¶2 | |
| 14 | Standard Borel space | Ω | A measurable space isomorphic to a Polish space with its Borel σ-algebra | Opening, ¶2 | |
| 15 | Measure algebra | | The Borel σ-algebra of Ω modulo the null sets; a complete Boolean algebra | Opening, ¶2 | |
| 16 | Complete Boolean algebra | | A Boolean algebra in which every subset has a supremum and an infimum | Opening, ¶2 | |
| 17 | Two-element Boolean algebra | 2 = {0, 1} | The usual truth values, which the measure algebra replaces as "generalized truth values" | Opening, ¶2 | |
| 20 | Program transformation | | A rewriting of a term that should preserve its meaning; the equational theory is to justify such rewritings | Opening, ¶3 | |
| 23 | Infinite binary sequences | 2^ω | Sequences α = α₀α₁α₂⋯ with αᵢ ∈ {0, 1}; the coin sequences | Opening, ¶4 | §III |
| 24 | Independence of coin flips | | Each flip is a fair Bernoulli trial independent of every other flip | Opening, ¶4 | §III |
| 26 | β-reduction | (λx.M)N → M[N/x] | Substitution of the argument for the bound variable | Comparison with [1] | §II, §VII |
| 27 | Soundness of a reduction | | A reduction is sound when it preserves the denotation; under static scoping, unrestricted β-reduction is not | Comparison with [1] | §VIII |
| 28 | Operational semantics | | A definition of evaluation by rules on terms | Comparison with [1] | §VII |
| 29 | Adequacy | | Agreement of the denotational with the operational semantics on termination: a term whose denotation is defined evaluates to a value | Comparison with [1] | §VIII |
| 31 | Domain-theoretic semantics | | A denotational semantics in ordered structures (CPOs, Scott domains) with Scott-continuous functions | Comparison with [1] | §III, §V |
| 32 | Markov chain Monte Carlo over traces | trace MCMC | Sampling from a distribution by a Markov chain whose states are execution traces; [5] proves an implementation of it correct | Comparison with [5] | [5] |
| 33 | Big-step and small-step operational semantics | | Evaluation defined as a relation from a term to its final value (big-step), or as a relation of single reduction steps (small-step) | Programme of the paper | §VII |
| 35 | Free variables | FV(M) | The variables of M not bound by a λ | *Syntax* | §II-A |
| 36 | Domain of a partial function | dom σ | The set of variables σ binds | *Syntax* | §II-A |
| 37 | Fixpoint constructor | | A term former for recursion, such as fix; capsules make it unnecessary | *Syntax* | §II-A |
| 38 | Coalgebra; finite coalgebraic representation | | A capsule is a finite system of equations whose solution is a possibly infinite term | *Syntax* | §II-A |
| 39 | Regular closed λ-coterm | | An infinite λ-term with finitely many distinct subterms (regular) and no free variables (closed) | *Syntax* | §II-A |
| 40 | Measure-preserving transformation | | A measurable map T with Pr(T⁻¹(A)) = Pr(A) for every measurable A | *Tossing Processes* | §III |
| 41 | Cantor space | 2^ω | Infinite binary sequences with the product topology | *Tossing Processes* | §III |
| 43 | Computable process | | A map 2^ω → 2^ω that outputs each bit after reading finitely many input bits | *Tossing Processes* | §III-A |
| 44 | Continuous process | | A map 2^ω → 2^ω that is continuous for the Cantor topology | *Tossing Processes* | §III-A |
| 45 | Partial and total processes | | A process defined on a subset of 2^ω (partial) or on all of it (total) | *Tossing Processes* | §III-A |
| 46 | Prefix code | | A set of finite strings, none a proper prefix of another | *Tossing Processes* | §III |
| 48 | Scott domain | | A bounded-complete algebraic DCPO | *Computability of tossing processes* | §III |
| 49 | Finite and infinite binary strings | 2^≤ω, 2^* | 2^≤ω: all finite and infinite strings; 2^*: the finite ones | *Computability of tossing processes* | §III |
| 50 | Prefix order | x ⪯ y | x is a prefix of y | *Computability of tossing processes* | §III |
| 51 | DCPO | | A partial order in which every directed subset has a supremum | *Computability of tossing processes* | §III |
| 52 | Algebraic DCPO; compact element | | x is compact when x ⪯ sup D implies x ⪯ d for some d in D; the DCPO is algebraic when every element is the supremum of the compact elements below it. In 2^≤ω the compact elements are the finite strings | *Computability of tossing processes* | §III |
| 53 | Upward closure | x↑ = {y ∈ 2^≤ω \| x ⪯ y} | All extensions of x | *Computability of tossing processes* | §III |
| 54 | Scott topology; basic Scott-open set | x↑, x ∈ 2^* | The topology whose open sets are upward closed and inaccessible by directed suprema; the sets x↑ for finite x form a base | *Computability of tossing processes* | §III |
| 55 | Domain of binary streams | 2^≤ω | The paper's name for 2^≤ω with the prefix order | *Computability of tossing processes* | §III |
| 56 | Subspace topology; homeomorphism | | The topology a subset inherits; a continuous bijection with a continuous inverse. The infinite strings, as a subspace of 2^≤ω, are homeomorphic to Cantor space | *Computability of tossing processes* | §III, Lemmas 7, 8 |
| 58 | Scott-continuous function | | A monotone function that preserves suprema of directed sets | *Computability of tossing processes* | §III |
| 61 | Reflexive CPO | Val | A CPO of which its own function space [Val → Val] is a retract, so that it models the untyped λ-calculus | *A Simplified Stochastic Semantics* | §IV, §V |
| 62 | CPO | | A partial order with a least element ⊥ in which every directed set has a supremum | *A Simplified Stochastic Semantics* | |
| 64 | Continuation | c : RV → RV | A function representing the rest of the computation | *A Simplified Stochastic Semantics* | §IV |
| 65 | S-combinator | S x y z = x z (y z) | The combinator from combinatory logic (footnote 2); the restricted continuations are S_F = λf.λω. F ω (f ω) for F : Ω → [Val → Val] | *A Simplified Stochastic Semantics* | §IV |
| 66 | Space of Scott-continuous maps | [Val → Val] | The Scott-continuous functions Val → Val | *A Simplified Stochastic Semantics* | §IV |
| 67 | Sample space | Ω | The probability space a random variable is defined on; the paper fixes Ω = 2^ω | *A Simplified Stochastic Semantics* | §IV |
| 68 | Lebesgue (uniform) measure on 2^ω | Pr | The measure giving the set of sequences extending a finite string x the measure 2^−\|x\| | *A Simplified Stochastic Semantics* | §III |
| 70 | Measurable map | | A map under which the preimage of every measurable set is measurable | *A Simplified Stochastic Semantics* | §III |
| 73 | Sample point; trial | ω ∈ Ω | One outcome of the random experiment; one run of the program | *Deterministic Denotational Semantics* | §V |
| 75 | Reflexive domain | | A Scott domain isomorphic to a domain containing its own function space; here built from the Scottified Cantor space | *Deterministic Denotational Semantics* | §V |
| 77 | Structural operational semantics | | Plotkin's style [8]: evaluation rules defined by induction on term structure | *Operational Rules* | §VII |
| 83 | Logical relation | | A type-indexed relation between syntax and semantics, the usual tool for adequacy proofs; this paper does not need one | *Soundness and Adequacy* | |
| 84 | Inductive argument | | Proof by induction (here on derivations), which suffices because the denotational and big-step semantics use coins in the same pattern | *Soundness and Adequacy* | §VIII |

### 2.2 Concepts from [1]

[1] Giorgio Bacci, Robert Furber, Dexter Kozen, Radu Mardare, Prakash
Panangaden and Dana Scott. "Boolean-Valued Semantics for the Stochastic
λ-Calculus." In *Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in
Computer Science (LICS 2018)*, pages 669–678. ACM, 2018. DOI
[10.1145/3209108.3209175](https://doi.org/10.1145/3209108.3209175). On disk:
[`papers/Bacci2018-BooleanValuedSemantics.pdf`](../papers/Bacci2018-BooleanValuedSemantics.pdf).

| # | Concept | Notation | Meaning | First use | Developed in |
| - | ------- | -------- | ------- | --------- | ------------ |
| 3 | Boolean-valued model | | An interpretation in which a formula takes its truth value in a complete Boolean algebra 𝔹, not in {0, 1} | Opening, ¶2 | [1] |
| 4 | Stochastic λ-calculus | | The untyped λ-calculus extended with a binary probabilistic choice operator ⊕ | Opening, ¶2 | §II |
| 7 | Set-theoretic model of the λ-calculus | | A model in which λ-terms denote sets; [1] interprets random variables in one | Opening, ¶2 | [1] |
| 18 | Probabilistic interpretation | | Reading a Boolean truth value in the measure algebra as the event on which a statement holds, so that it has a probability | Opening, ¶3 | [1], [2] |
| 19 | Equational theory | | A set of equations between terms closed under derivation; here each equation between stochastic λ-terms takes a value in a complete Boolean algebra | Opening, ¶3 | [1] |
| 21 | Binary probabilistic choice | M ⊕ N | Evaluates to M or to N according to one fair coin flip | Opening, ¶4 | §II |
| 22 | Tossing process, as in [1] | T : Ω → 2^ω | A random variable whose value is a sequence of independent fair coin flips | Opening, ¶4 | §III |
| 25 | Static scoping of coins | | The coin sequence a function uses is fixed where the function is defined | Comparison with [1] | §IV |
| 59 | Stochastic semantic map of [1] | ⦇−⦈ : Exp → Env → Cont → Toss → RV | Sends a term, an environment, a continuation and a tossing process to a random variable; ⦇M⦈ECT : RV | *A Simplified Stochastic Semantics* | §IV |
| 60 | Random variables over values | RV = Ω → Val | The random variables from the sample space to Val | *A Simplified Stochastic Semantics* | §IV |
| 63 | Terms, environments, continuations, tossing processes | Exp; Env = Var → RV; Cont = RV → RV; Toss | The four argument sets of ⦇−⦈ | *A Simplified Stochastic Semantics* | §IV |

### 2.3 Concepts in the paper

| # | Concept | Notation | Meaning | First use | Developed in |
| - | ------- | -------- | ------- | --------- | ------------ |
| 30 | Dynamic scoping of coins | | The coins a function uses are supplied when the function is called | Comparison with [1] | §IV, §V |
| 34 | Capsule | ⟨M, σ⟩ | A term M with an environment σ such that FV(M) ⊆ dom σ and FV(σ(x)) ⊆ dom σ for every x ∈ dom σ (Jeannin and Kozen [7]) | *Syntax* | §II-A |
| 42 | Behavioural invariance | | Programs that behave the same except for the order in which they use coins | *Tossing Processes* | §III |
| 47 | Tree process | | A class of tossing processes, named here and defined in §III, used to relate the coin usage of the big-step and small-step semantics | *Tossing Processes* | §III, §VII |
| 57 | "Scottified" Cantor space | | The paper's name for 2^ω viewed inside the Scott domain 2^≤ω | *Computability of tossing processes* | §III |
| 69 | Tossing process, as in this paper | T : 2^ω → 2^ω | A measurable map whose inverse T⁻¹ preserves measure | *A Simplified Stochastic Semantics* | §III |
| 71 | Tail and even-position maps | tl(α) = α₁α₂α₃⋯; evens(α) = α₀α₂α₄⋯ | Two examples of tossing processes | *A Simplified Stochastic Semantics* | §III |
| 72 | Linearity of coin use | | Each coin is consumed by at most one probabilistic choice; static scoping breaks it, as in (λx. xa(xb))(λy. cy ⊕ dy) | β-reduction paragraph | §III, §IV |
| 74 | Deterministic denotational semantics | | A semantics in which all probabilistic choices are resolved in advance from a presampled infinite stack of random numbers, after which the program runs deterministically | *Deterministic Denotational Semantics* | §V |
| 76 | Equivalence of two semantics | Theorem 16 | The stochastic semantics of §IV and the deterministic semantics of §V assign corresponding meanings | *Deterministic Denotational Semantics* | §VI |
| 78 | Normal form | ⟨v, f⟩ | A reduced capsule, whose term is a λ-abstraction | *Operational Rules* | §II, §VII |
| 79 | Big-step judgment | ⟨M, e⟩ ⇓_α ⟨v, f⟩ | ⟨M, e⟩ reduces to the normal form ⟨v, f⟩ using coins α ∈ 2^ω | *Operational Rules* | §VII |
| 80 | Small-step judgment | ⟨M, e⟩ →_x ⟨N, f⟩ | ⟨M, e⟩ reduces to ⟨N, f⟩ consuming exactly the finite prefix x ∈ 2^* of the coin sequence | *Operational Rules* | §VII |
| 81 | Equivalence of big-step and small-step | Theorem 17 | The two semantics agree; their coin-usage patterns differ by a tree process | *Operational Rules* | §VII |
| 82 | Soundness and adequacy of the denotational semantics | Theorem 18 | The denotational semantics agrees with the big-step semantics | *Soundness and Adequacy* | §VIII |

Not checked: the exact statements of Theorems 16, 17 and 18. Rows 27, 29, 76,
81 and 82 give the standard meanings of soundness, adequacy and equivalence;
the paper's precise formulations are in §VI–§VIII and will be checked when
those sections are dissected.
