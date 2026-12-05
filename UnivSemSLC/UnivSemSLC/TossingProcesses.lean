/-
Copyright (c) 2026 Brian G. Milnes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian G. Milnes
-/

module

public import Mathlib

/-! # Tossing processes

§III, §III.A and §III.B of Azevedo de Amorim, Kozen, Mardare, Panangaden, Roberts,
"Universal Semantics for the Stochastic λ-Calculus", LICS 2021
(`papers/Amorim2021-UniversalSemanticsStochasticLambda.pdf`, pages 3–4). §III.C
(the Scott domain `2^{≤ω}`) is not covered.

The Cantor space `2^ω` is `CantorSpace := ℕ → Bool` with the product topology and the
product σ-algebra, which is the Borel σ-algebra `B` (`B_eq`). Finite strings `2*` are
`List Bool`. `Pr` is the uniform (Lebesgue) measure, constructed as the product of fair
coins.

The declarations follow the order of the paper. The first two paragraphs of §III give:

* `CantorSpace`, `topology_eq`: `2^ω`, the topological power of `ω` copies of the
  discrete space `2`.
* `IsPrefix` (notation `x ≺ α`), `I`: the intervals `I_x = {α ∈ 2^ω | x ≺ α}`.
* `isTopologicalBasis_I`, `topology_eq_generateFrom_I`: the intervals generate the
  topology.
* `d`, `dist_eq_d`, `topology_eq_metric`: the standard metric generates the same topology.
* `B`, `B_eq`: the Borel sets.
* `Pr`, `pr_I`, `pr_unique`: `Pr` is determined by its values on intervals.
* `LebesgueMeasurable`, `𝒩`: the Lebesgue measurable sets and the null sets.

## Main results

* `lemma1`: a measurable `T` is a tossing process iff `Pr({α | x ≺ Tα}) = 2^{-|x|}`.
* `lemma2_continuous`, `lemma2_uniformContinuous`: Lemma 2.
* `lemma3_continuousOn`, `lemma3_counterexample`: Lemma 3.
* `lemma4`: Lemma 4, with a simpler witness than the paper's (`Lemma4.T`).
* `lemma5`: Lemma 5 for total processes; `lemma5_partial_false` refutes the partial case.
* `exists_almostContinuous`: the claim before Theorem 6 (not proved; see its docstring).
* `theorem6`, `theorem6_exhaustive`: Theorem 6. `theorem6_literal_forces_total` shows the
  displayed form of (i) forces `T` total; `theorem6_converse_false` refutes the converse
  for the paper's definition of a coding function.
* `LabeledTree.isTossingProcess`, `LabeledTree.uniformContinuous`: tree processes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace

namespace UnivSemSLC.Toss

/-! ### §III, paragraph 1: the Cantor space, intervals, the standard metric -/

/-- The Cantor space `2^ω`, the space of infinite bitstreams `α, β, …`. -/
abbrev CantorSpace := ℕ → Bool

/-- The topology of `2^ω` is the topological power of `ω` copies of the two-element
discrete space `2 = {0, 1}`: the product topology of the discrete topology `⊥` on `Bool`. -/
theorem topology_eq :
    (inferInstance : TopologicalSpace CantorSpace) = Pi.topologicalSpace (t₂ := fun _ => ⊥) :=
  rfl

/-- `x ≺ α`: the finite string `x ∈ 2*` is a prefix of the stream `α ∈ 2^ω`. The paper
calls `≺` the strict prefix relation; a finite string is never equal to an infinite
stream, so prefix and strict prefix coincide here. -/
def IsPrefix (x : List Bool) (α : CantorSpace) : Prop := ∀ i (h : i < x.length), α i = x[i]

@[inherit_doc IsPrefix]
scoped infix:50 " ≺ " => IsPrefix

/-- The interval `I_x = {α ∈ 2^ω | x ≺ α}`, for `x ∈ 2*`. -/
def I (x : List Bool) : Set CantorSpace := {α | x ≺ α}

lemma I_nil : I [] = univ := eq_univ_of_forall fun _ _ hi => absurd hi (by simp)

/-- The prefix of length `n` of `α`. -/
def take (α : CantorSpace) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => α i

lemma mem_I_take (α : CantorSpace) (n : ℕ) : α ∈ I (take α n) :=
  fun i hi => by simp [take]

/-- A prefix of a prefix of `α` is a prefix of `α`. -/
lemma IsPrefix.of_prefix {y z : List Bool} {α : CantorSpace} (hyz : y <+: z) (hz : z ≺ α) :
    y ≺ α := by
  obtain ⟨t, rfl⟩ := hyz
  intro i hi
  rw [hz i (by simp; omega), List.getElem_append_left]

/-- `y ≼ z` implies `I_z ⊆ I_y`. -/
lemma I_subset_of_prefix {y z : List Bool} (h : y <+: z) : I z ⊆ I y :=
  fun _ hα => IsPrefix.of_prefix h hα

/-- Two prefixes of the same stream are comparable. -/
lemma prefix_of_isPrefix {x y : List Bool} {α : CantorSpace} (hx : x ≺ α) (hy : y ≺ α)
    (hle : x.length ≤ y.length) : x <+: y := by
  have : x = y.take x.length := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    rw [List.getElem_take, ← hy i (by omega), hx i h1]
  rw [this]
  exact List.take_prefix _ _

/-- Intervals of prefix-incomparable strings are disjoint. -/
lemma disjoint_I {x y : List Bool} (hxy : ¬ x <+: y) (hyx : ¬ y <+: x) :
    Disjoint (I x) (I y) := by
  refine Set.disjoint_left.2 fun α hx hy => ?_
  rcases le_total x.length y.length with h | h
  · exact hxy (prefix_of_isPrefix hx hy h)
  · exact hyx (prefix_of_isPrefix hy hx h)

/-- `I_{α₀⋯αₙ₋₁}` is Mathlib's cylinder `PiNat.cylinder α n`. -/
lemma I_take_eq_cylinder (α : CantorSpace) (n : ℕ) : I (take α n) = PiNat.cylinder α n := by
  ext β
  simp only [I, IsPrefix, take, List.length_ofFn, List.getElem_ofFn, PiNat.mem_cylinder_iff,
    mem_ofPred_eq]

/-- The intervals are exactly the cylinders. -/
lemma range_I : range I = {s | ∃ (α : CantorSpace) (n : ℕ), s = PiNat.cylinder α n} := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => x.getD i false, x.length, ?_⟩
    rw [← I_take_eq_cylinder]
    congr 1
    apply List.ext_getElem (by simp [take])
    intro i h1 h2
    simp [take]
  · rintro ⟨α, n, rfl⟩
    exact ⟨take α n, I_take_eq_cylinder α n⟩

/-- The intervals are a basis of the topology of `2^ω`. -/
theorem isTopologicalBasis_I : IsTopologicalBasis (range I) := by
  rw [range_I]
  exact PiNat.isTopologicalBasis_cylinders _

/-- The topology is generated by the basic open sets `I_x`. -/
theorem topology_eq_generateFrom_I :
    (inferInstance : TopologicalSpace CantorSpace) = generateFrom (range I) :=
  isTopologicalBasis_I.eq_generateFrom

theorem isOpen_I (x : List Bool) : IsOpen (I x) := isTopologicalBasis_I.isOpen ⟨x, rfl⟩

/-- The standard metric `d(α, β) = 2^{-n}`, where `n` is the length of the longest common
prefix of `α` and `β` (`PiNat.firstDiff α β`, see `firstDiff_spec`), or `0` if `α = β`. -/
noncomputable def d (α β : CantorSpace) : ℝ :=
  open Classical in if α = β then 0 else (1 / 2) ^ PiNat.firstDiff α β

/-- For `α ≠ β`, `PiNat.firstDiff α β` is the length of the longest common prefix. -/
theorem firstDiff_spec {α β : CantorSpace} (h : α ≠ β) :
    (∀ i < PiNat.firstDiff α β, α i = β i) ∧ α (PiNat.firstDiff α β) ≠ β (PiNat.firstDiff α β) :=
  ⟨fun _ hi => PiNat.apply_eq_of_lt_firstDiff hi, PiNat.apply_firstDiff_ne h⟩

/-- `2^ω` as a metric space with the standard metric. -/
noncomputable abbrev cantorMetric : MetricSpace CantorSpace :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ => bot_uniformity

/-- The distance of `cantorMetric` is `d`. -/
theorem dist_eq_d (α β : CantorSpace) : @dist _ cantorMetric.toDist α β = d α β := by
  by_cases h : α = β
  · subst h
    simp [d]
  · rw [d, ite_eq_right h]
    exact PiNat.dist_eq_of_ne h

/-- The topology is also generated by the standard metric. -/
theorem topology_eq_metric :
    cantorMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace CantorSpace) :=
  rfl

/-! ### §III, paragraph 2: Borel sets, the uniform measure, null sets -/

/-- The Borel sets `B`: the smallest σ-algebra containing the open sets. -/
noncomputable abbrev B : MeasurableSpace CantorSpace := borel CantorSpace

/-- `B` is the σ-algebra on `CantorSpace` that Mathlib's measure theory uses, the product
σ-algebra. -/
theorem B_eq : B = (inferInstance : MeasurableSpace CantorSpace) :=
  BorelSpace.measurable_eq.symm

/-- A fair coin, used to construct `Pr`. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by simp [coin]

/-- The uniform (Lebesgue) measure `Pr` on `(2^ω, B)`, constructed as the product of
countably many fair coins. -/
noncomputable def Pr : Measure CantorSpace := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure Pr := by unfold Pr; infer_instance

/-- `Pr` of a finite pattern of coins at distinct positions `g 0, …, g (n-1)`. -/
lemma pr_pattern (x : List Bool) (g : ℕ → ℕ) (hg : InjOn g (Iio x.length)) :
    Pr {α | ∀ i (h : i < x.length), α (g i) = x[i]} = 2⁻¹ ^ x.length := by
  classical
  set s : Finset ℕ := (Finset.range x.length).image g with hs
  let t : ℕ → Set Bool := fun j => {x.getD (Function.invFunOn g (Iio x.length) j) false}
  have hinv : ∀ i < x.length, Function.invFunOn g (Iio x.length) (g i) = i :=
    fun i hi => hg.leftInvOn_invFunOn hi
  have hset : {α : CantorSpace | ∀ i (h : i < x.length), α (g i) = x[i]} =
      Set.pi (s : Set ℕ) t := by
    ext α
    simp only [Set.mem_pi, hs, Finset.coe_image, Finset.coe_range, forall_mem_image, t,
      mem_singleton_iff, mem_Iio]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · rw [hinv i hi, h i hi, List.getD_eq_getElem]
    · rw [h hi, hinv i hi, List.getD_eq_getElem]
  rw [hset, Pr, Measure.infinitePi_pi (fun _ : ℕ => coin) (s := s) (t := t)
    (fun _ _ => measurableSet_singleton _)]
  simp only [t, coin_singleton, Finset.prod_const, hs]
  rw [Finset.card_image_of_injOn (by simpa using hg), Finset.card_range]

/-- `Pr({α | x ≺ α}) = 2^{-|x|}`. -/
lemma pr_I (x : List Bool) : Pr (I x) = 2⁻¹ ^ x.length :=
  pr_pattern x id (injOn_id _)

lemma pr_I_ne_zero (x : List Bool) : Pr (I x) ≠ 0 := by simp [pr_I]

lemma measurableSet_I (x : List Bool) : MeasurableSet (I x) := by
  have : I x = ⋂ i ∈ Finset.range x.length, {α : CantorSpace | α i = x.getD i false} := by
    ext α
    simp only [I, IsPrefix, mem_iInter, Finset.mem_range]
    refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact h hi
    · have := h hi; rwa [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const

lemma isPiSystem_I : IsPiSystem (range I) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨α, hαx, hαy⟩
  have sub : ∀ x y : List Bool, x.length ≤ y.length → α ∈ I x → α ∈ I y → I y ⊆ I x := by
    intro x y hle hx hy β hβ i hi
    rw [hβ i (by omega), ← hy i (by omega), hx i hi]
  rcases le_total x.length y.length with h | h
  · exact ⟨y, (inter_eq_right.2 (sub x y h hαx hαy)).symm⟩
  · exact ⟨x, (inter_eq_left.2 (sub y x h hαy hαx)).symm⟩

/-- The intervals generate the σ-algebra. -/
lemma generateFrom_I :
    (inferInstance : MeasurableSpace CantorSpace) = MeasurableSpace.generateFrom (range I) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine fun S _ => ?_
    have key : {α : CantorSpace | α i = true} =
        ⋃ x ∈ {x : List Bool | ∃ h : i < x.length, x[i] = true}, I x := by
      ext α
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun h => ⟨List.ofFn fun j : Fin (i + 1) => α j,
        ⟨by simp only [List.length_ofFn]; omega, by rw [List.getElem_ofFn]; exact h⟩,
        fun j hj => by rw [List.getElem_ofFn]⟩, ?_⟩
      rintro ⟨x, ⟨hi, hx⟩, hα⟩
      change α i = true
      rw [hα i hi, hx]
    have htrue : MeasurableSet[MeasurableSpace.generateFrom (range I)]
        {α : CantorSpace | α i = true} := by
      rw [key]
      exact MeasurableSet.biUnion (to_countable _) fun x _ =>
        MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
    have hm : Measurable[MeasurableSpace.generateFrom (range I)] (fun α : CantorSpace => α i) :=
      @measurable_to_bool _ (MeasurableSpace.generateFrom (range I)) _ htrue
    exact hm (Set.toFinite S).measurableSet
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_I x

/-- `Pr` is generated by its values on intervals: a finite measure with
`μ({α | x ≺ α}) = 2^{-|x|}` for every `x ∈ 2*` is `Pr`. -/
theorem pr_unique (μ : Measure CantorSpace) [IsFiniteMeasure μ]
    (h : ∀ x, μ (I x) = 2⁻¹ ^ x.length) : μ = Pr := by
  refine ext_of_generate_finite _ generateFrom_I isPiSystem_I ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [h, pr_I]
  · rw [← I_nil, h, pr_I]

/-- Drop the first `k` digits: `shift k α = αₖαₖ₊₁⋯`. -/
def shift (k : ℕ) (α : CantorSpace) : CantorSpace := fun i => α (i + k)

lemma measurable_shift (k : ℕ) : Measurable (shift k) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- `I_y ∩ shift_{|y|}⁻¹(I_z) = I_{yz}`. -/
lemma I_inter_shift (y z : List Bool) : I y ∩ shift y.length ⁻¹' I z = I (y ++ z) := by
  ext α
  simp only [mem_inter_iff, mem_preimage, I, mem_ofPred_eq, IsPrefix, shift,
    List.length_append]
  constructor
  · rintro ⟨hy, hz⟩ i hi
    by_cases h : i < y.length
    · rw [List.getElem_append_left h]; exact hy i h
    · rw [List.getElem_append_right (by omega)]
      have := hz (i - y.length) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  · intro h
    refine ⟨fun i hi => by rw [h i (by omega), List.getElem_append_left hi], fun i hi => ?_⟩
    rw [h (i + y.length) (by omega), List.getElem_append_right (by omega)]
    simp

/-- The digits from position `|y|` on are independent of the first `|y|` digits:
`Pr(I_y ∩ shift_{|y|}⁻¹(S)) = 2^{-|y|} Pr(S)` for measurable `S`. -/
lemma pr_I_inter_shift (y : List Bool) {S : Set CantorSpace} (hS : MeasurableSet S) :
    Pr (I y ∩ shift y.length ⁻¹' S) = 2⁻¹ ^ y.length * Pr S := by
  have hm := measurable_shift y.length
  have key : (Pr.restrict (I y)).map (shift y.length) = ((2⁻¹ : ENNReal) ^ y.length) • Pr := by
    refine ext_of_generate_finite _ generateFrom_I isPiSystem_I ?_ ?_
    · rintro _ ⟨z, rfl⟩
      rw [Measure.map_apply hm (measurableSet_I z),
        Measure.restrict_apply (hm (measurableSet_I z)), inter_comm, I_inter_shift, pr_I,
        smul_apply, pr_I, smul_eq_mul, List.length_append, pow_add]
    · rw [Measure.map_apply hm MeasurableSet.univ, Measure.restrict_apply (hm MeasurableSet.univ),
        preimage_univ, univ_inter, pr_I, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have := congrArg (fun μ : Measure CantorSpace => μ S) key
  simp only [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), smul_apply,
    smul_eq_mul] at this
  rwa [inter_comm] at this

/-- `∑_{k ≥ 0} 2^{-(k+2)} = 1/2`. -/
lemma tsum_pow_add_two : ∑' k : ℕ, (2⁻¹ : ENNReal) ^ (k + 2) = 2⁻¹ := by
  simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The Lebesgue measurable sets: the smallest σ-algebra containing the Borel sets and all
subsets of null sets, the completion of `B` under `Pr`. -/
def LebesgueMeasurable (s : Set CantorSpace) : Prop := NullMeasurableSet s Pr

/-- The set `𝒩` of null sets: the sets of outer measure 0. -/
def 𝒩 : Set (Set CantorSpace) := {s | Pr s = 0}

/-! ### §III, paragraph 3: tossing processes -/

/-- A tossing process is a measurable map `T : 2^ω → 2^ω` such that `T⁻¹` preserves
measure. -/
def IsTossingProcess (T : CantorSpace → CantorSpace) : Prop := MeasurePreserving T Pr Pr

/-- **Lemma 1.** A measurable `T` is a tossing process iff
`Pr({α | x ≺ T(α)}) = 2^{-|x|}` for every `x ∈ 2*`. -/
theorem lemma1 {T : CantorSpace → CantorSpace} (hT : Measurable T) :
    IsTossingProcess T ↔ ∀ x : List Bool, Pr {α | x ≺ T α} = 2⁻¹ ^ x.length := by
  refine ⟨fun h x => ?_, fun h => ⟨hT, ?_⟩⟩
  · rw [← pr_I x]
    exact h.measure_preimage (measurableSet_I x).nullMeasurableSet
  · refine ext_of_generate_finite _ generateFrom_I isPiSystem_I ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Measure.map_apply hT (measurableSet_I x), pr_I]
      exact h x
    · rw [Measure.map_apply hT MeasurableSet.univ]
      simp

/-- Selecting the coins at the positions `g 0, g 1, …` for an injective `g` is a
tossing process. -/
theorem isTossingProcess_comp {g : ℕ → ℕ} (hg : Function.Injective g) :
    IsTossingProcess (fun α n => α (g n)) :=
  (lemma1 (measurable_pi_iff.2 fun n => measurable_pi_apply (g n))).2
    fun x => pr_pattern x g hg.injOn

/-- `tl(α) = α₁α₂α₃⋯`. -/
def tl (α : CantorSpace) : CantorSpace := fun n => α (n + 1)

/-- `evens(α) = α₀α₂α₄⋯`. -/
def evens (α : CantorSpace) : CantorSpace := fun n => α (2 * n)

/-- `odds(α) = α₁α₃α₅⋯`. -/
def odds (α : CantorSpace) : CantorSpace := fun n => α (2 * n + 1)

theorem isTossingProcess_tl : IsTossingProcess tl :=
  isTossingProcess_comp (g := (· + 1)) fun _ _ h => by simpa using h

theorem isTossingProcess_evens : IsTossingProcess evens :=
  isTossingProcess_comp (g := (2 * ·)) fun _ _ h => by simpa using h

theorem isTossingProcess_odds : IsTossingProcess odds :=
  isTossingProcess_comp (g := (2 * · + 1)) fun _ _ h => by simpa using h

/-! ### §III.A Computable and continuous processes -/

/-- The paper's notion of computability for `f : 2^ω → 2^ω`: each output digit is
determined by finitely many input digits. -/
def FinitelyDetermined (T : CantorSpace → CantorSpace) : Prop :=
  ∀ α n, ∃ m, ∀ β, (∀ i < m, β i = α i) → T β n = T α n

/-- **Lemma 2**, first part. -/
theorem lemma2_continuous {T : CantorSpace → CantorSpace} (h : FinitelyDetermined T) :
    Continuous T := by
  refine continuous_pi fun n => continuous_def.2 fun s _ => isOpen_iff_forall_mem_open.2 ?_
  intro α hα
  obtain ⟨m, hm⟩ := h α n
  refine ⟨PiNat.cylinder α m, fun β hβ => ?_, PiNat.isOpen_cylinder _ α m,
    PiNat.self_mem_cylinder α m⟩
  change T β n ∈ s
  rw [hm β (PiNat.mem_cylinder_iff.1 hβ)]
  exact hα

/-- **Lemma 2**, second part (Heine–Cantor). `UniformContinuous` uses the product
uniformity on `ℕ → Bool`, which is the uniformity of the standard metric `d`
(`cantorMetric`). -/
theorem lemma2_uniformContinuous {T : CantorSpace → CantorSpace} (h : Continuous T) :
    UniformContinuous T :=
  CompactSpace.uniformContinuous_of_continuous h

/-- Uniform continuity on `s`, stated with prefixes. -/
theorem uniformContinuousOn_iff_prefix (T : CantorSpace → CantorSpace) (s : Set CantorSpace) :
    UniformContinuousOn T s ↔
      ∀ n, ∃ m, ∀ α ∈ s, ∀ β ∈ s, (∀ i < m, α i = β i) → ∀ i < n, T α i = T β i := by
  let _ : MetricSpace CantorSpace := cantorMetric
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro h n
    obtain ⟨δ, δpos, hδ⟩ := h ((1 / 2) ^ n) (by positivity)
    obtain ⟨m, hm⟩ : ∃ m, (1 / 2 : ℝ) ^ m < δ := exists_pow_lt_of_lt_one δpos (by norm_num)
    refine ⟨m, fun α hα β hβ hab i hi => ?_⟩
    have hd : dist α β < δ :=
      (PiNat.mem_cylinder_iff_dist_le.1 (PiNat.mem_cylinder_iff.2 hab)).trans_lt hm
    exact PiNat.apply_eq_of_dist_lt (hδ α hα β hβ hd) hi.le
  · intro h ε εpos
    obtain ⟨n, hn⟩ : ∃ n, (1 / 2 : ℝ) ^ n < ε := exists_pow_lt_of_lt_one εpos (by norm_num)
    obtain ⟨m, hm⟩ := h n
    refine ⟨(1 / 2) ^ m, by positivity, fun α hα β hβ hd => ?_⟩
    have hab : ∀ i < m, α i = β i := fun i hi => PiNat.apply_eq_of_dist_lt hd hi.le
    exact (PiNat.mem_cylinder_iff_dist_le.1
      (PiNat.mem_cylinder_iff.2 (hm α hα β hβ hab))).trans_lt hn

theorem uniformContinuous_iff_prefix (T : CantorSpace → CantorSpace) :
    UniformContinuous T ↔
      ∀ n, ∃ m, ∀ α β, (∀ i < m, α i = β i) → ∀ i < n, T α i = T β i := by
  rw [← uniformContinuousOn_univ, uniformContinuousOn_iff_prefix]
  simp

/-! ### Partial tossing processes -/

/-- A partial tossing process: a measure-preserving partial measurable function
`T : 2^ω ⇀ 2^ω`. The values of `toFun` outside `dom` are irrelevant; the preimage of
`A` is `dom ∩ toFun ⁻¹' A`. -/
structure PartialTossingProcess where
  /-- The domain of definition. -/
  dom : Set CantorSpace
  /-- The function, read only on `dom`. -/
  toFun : CantorSpace → CantorSpace
  measurableSet_preimage : ∀ A, MeasurableSet A → MeasurableSet (dom ∩ toFun ⁻¹' A)
  measure_preimage : ∀ A, MeasurableSet A → Pr (dom ∩ toFun ⁻¹' A) = Pr A

namespace PartialTossingProcess

/-- `dom T = T⁻¹(2^ω)` has measure 1, so `T` is defined almost everywhere. -/
theorem pr_dom (T : PartialTossingProcess) : Pr T.dom = 1 := by
  simpa using T.measure_preimage univ MeasurableSet.univ

lemma measurableSet_dom (T : PartialTossingProcess) : MeasurableSet T.dom := by
  simpa using T.measurableSet_preimage univ MeasurableSet.univ

lemma pr_compl_dom (T : PartialTossingProcess) : Pr T.domᶜ = 0 := by
  rw [measure_compl T.measurableSet_dom (measure_ne_top _ _), pr_dom, measure_univ, tsub_self]

/-- Intersecting with `dom T` does not change measure. -/
lemma pr_inter_dom (T : PartialTossingProcess) (s : Set CantorSpace) :
    Pr (s ∩ T.dom) = Pr s :=
  measure_inter_conull T.pr_compl_dom

/-- Continuity on `dom T` in terms of intervals: if `x ≺ T α` for `α ∈ dom T`, some prefix
`y ≺ α` has `x ≺ T β` for every `β ∈ I_y ∩ dom T`. -/
lemma exists_I_subset (T : PartialTossingProcess) (hc : ContinuousOn T.toFun T.dom)
    {α : CantorSpace} (hα : α ∈ T.dom) {x : List Bool} (hx : x ≺ T.toFun α) :
    ∃ y, y ≺ α ∧ I y ∩ T.dom ⊆ T.toFun ⁻¹' I x := by
  have hn : T.toFun ⁻¹' I x ∈ 𝓝[T.dom] α :=
    (hc α hα).preimage_mem_nhdsWithin ((isOpen_I x).mem_nhds hx)
  obtain ⟨u, hu, hαu, hsub⟩ := mem_nhdsWithin.1 hn
  obtain ⟨_, ⟨y, rfl⟩, hαy, hyu⟩ := isTopologicalBasis_I.exists_subset_of_mem_open hαu hu
  exact ⟨y, hαy, fun β hβ => hsub ⟨hyu hβ.1, hβ.2⟩⟩

/-- A total tossing process as a partial one. -/
def ofTotal (T : CantorSpace → CantorSpace) (h : IsTossingProcess T) : PartialTossingProcess where
  dom := univ
  toFun := T
  measurableSet_preimage A hA := by simpa using h.measurable hA
  measure_preimage A hA := by simpa using h.measure_preimage hA.nullMeasurableSet

/-- Computability (finite determination) of a partial process, on its domain. -/
def FinitelyDetermined (T : PartialTossingProcess) : Prop :=
  ∀ α ∈ T.dom, ∀ n, ∃ m, ∀ β ∈ T.dom, (∀ i < m, β i = α i) → T.toFun β n = T.toFun α n

end PartialTossingProcess

open PartialTossingProcess

/-- **Lemma 3**, first part: computable partial tossing processes are continuous. -/
theorem lemma3_continuousOn (T : PartialTossingProcess) (h : T.FinitelyDetermined) :
    ContinuousOn T.toFun T.dom := by
  intro α hα
  refine continuousWithinAt_pi.2 fun n => ?_
  obtain ⟨m, hm⟩ := h α hα n
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
  filter_upwards [(PiNat.isOpen_cylinder _ α m).mem_nhds (PiNat.self_mem_cylinder α m)]
    with β hβ hβdom using hm β hβdom (PiNat.mem_cylinder_iff.1 hβ)

/-! The process of Lemma 3: `T(0*10α) = 0 T(α)`, `T(0*11α) = 1 T(α)`. -/
namespace ZeroStar

/-- `(0*1)^ω`, the streams with infinitely many 1s. -/
def dom : Set CantorSpace := {α | ∀ n, ∃ k, n ≤ k ∧ α k = true}

open Classical in
/-- The position of the first 1 in `α`. -/
noncomputable def firstOne (α : CantorSpace) : ℕ :=
  if h : ∃ k, α k = true then Nat.find h else 0

/-- Consume `0*1b`. -/
noncomputable def step (α : CantorSpace) : CantorSpace := shift (firstOne α + 2) α

/-- `T(α)ₙ` is the digit after the `(n+1)`st consumed `0*1`. -/
noncomputable def T (α : CantorSpace) : CantorSpace :=
  fun n => (step^[n] α) (firstOne (step^[n] α) + 1)

lemma firstOne_spec {α : CantorSpace} (h : ∃ k, α k = true) :
    α (firstOne α) = true ∧ ∀ i < firstOne α, α i = false := by
  classical
  rw [firstOne, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun i hi => by simpa using Nat.find_min h hi⟩

lemma exists_of_mem_dom {α : CantorSpace} (h : α ∈ dom) : ∃ k, α k = true :=
  (h 0).imp fun _ hk => hk.2

lemma firstOne_eq {α β : CantorSpace} (h : ∃ k, α k = true)
    (hab : ∀ i < firstOne α + 1, β i = α i) : firstOne β = firstOne α := by
  classical
  obtain ⟨h1, h2⟩ := firstOne_spec h
  have hb : ∃ k, β k = true := ⟨firstOne α, by rw [hab _ (by omega), h1]⟩
  rw [firstOne, dite_eq_left hb, Nat.find_eq_iff]
  exact ⟨by rw [hab _ (by omega), h1], fun i hi => by rw [hab _ (by omega), h2 i hi]; simp⟩

lemma step_mem_dom {α : CantorSpace} (h : α ∈ dom) : step α ∈ dom := by
  intro n
  obtain ⟨k, hk, hαk⟩ := h (n + firstOne α + 2)
  exact ⟨k - (firstOne α + 2), by omega, by
    simp only [step, shift]; rw [Nat.sub_add_cancel (by omega)]; exact hαk⟩

lemma iterate_step_mem_dom {α : CantorSpace} (h : α ∈ dom) (n : ℕ) : step^[n] α ∈ dom := by
  induction n generalizing α with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (step_mem_dom h)

lemma agree_step {α β : CantorSpace} (h : ∃ k, α k = true) {m : ℕ}
    (hab : ∀ i < firstOne α + 2 + m, β i = α i) : ∀ i < m, step β i = step α i := by
  intro i hi
  have hf : firstOne β = firstOne α := firstOne_eq h fun j hj => hab j (by omega)
  simp only [step, shift, hf]
  exact hab _ (by omega)

lemma agree_iterate {α : CantorSpace} (h : α ∈ dom) (n m' : ℕ) :
    ∃ m, ∀ β, (∀ i < m, β i = α i) → ∀ i < m', (step^[n] β) i = (step^[n] α) i := by
  induction n generalizing α with
  | zero => exact ⟨m', fun β hb => hb⟩
  | succ n ih =>
    obtain ⟨m1, hm1⟩ := ih (step_mem_dom h)
    refine ⟨firstOne α + 2 + m1, fun β hb => ?_⟩
    simp only [Function.iterate_succ_apply]
    exact hm1 _ (agree_step (exists_of_mem_dom h) hb)

lemma finitelyDetermined (α : CantorSpace) (hα : α ∈ dom) (n : ℕ) :
    ∃ m, ∀ β, (∀ i < m, β i = α i) → T β n = T α n := by
  set γ := step^[n] α
  have hγ : ∃ k, γ k = true := exists_of_mem_dom (iterate_step_mem_dom hα n)
  obtain ⟨m, hm⟩ := agree_iterate hα n (firstOne γ + 2)
  refine ⟨m, fun β hb => ?_⟩
  have hag := hm β hb
  have hf : firstOne (step^[n] β) = firstOne γ := firstOne_eq hγ fun i hi => hag i (by omega)
  simp only [T, hf]
  exact hag _ (by omega)

/-- The two streams witnessing that `T` is not uniformly continuous. -/
def witness0 (m : ℕ) : CantorSpace :=
  fun i => if i < m then false else if i = m + 1 then false else true

/-- See `witness0`. -/
def witness1 (m : ℕ) : CantorSpace := fun i => if i < m then false else true

lemma witness0_mem (m : ℕ) : witness0 m ∈ dom := fun n =>
  ⟨n + m + 2, by omega, by simp only [witness0]; split_ifs <;> first | rfl | omega⟩

lemma witness1_mem (m : ℕ) : witness1 m ∈ dom := fun n =>
  ⟨n + m, by omega, by simp only [witness1]; split_ifs <;> first | rfl | omega⟩

lemma firstOne_witness0 (m : ℕ) : firstOne (witness0 m) = m := by
  classical
  have h : ∃ k, witness0 m k = true := ⟨m, by simp [witness0]⟩
  rw [firstOne, dite_eq_left h, Nat.find_eq_iff]
  exact ⟨by simp [witness0], fun i hi => by simp [witness0, hi]⟩

lemma firstOne_witness1 (m : ℕ) : firstOne (witness1 m) = m := by
  classical
  have h : ∃ k, witness1 m k = true := ⟨m, by simp [witness1]⟩
  rw [firstOne, dite_eq_left h, Nat.find_eq_iff]
  exact ⟨by simp [witness1], fun i hi => by simp [witness1, hi]⟩

lemma not_uniform (m : ℕ) : (∀ i < m, witness0 m i = witness1 m i) ∧
    T (witness0 m) 0 ≠ T (witness1 m) 0 := by
  refine ⟨fun i hi => by simp [witness0, witness1, hi], ?_⟩
  simp [T, firstOne_witness0, firstOne_witness1, witness0, witness1]

/-! Measure preservation of `T`. `T(0^k 1 b α) = b T(α)` and the digits after `0^k 1 b`
are independent of it, so `Pr(dom ∩ T⁻¹(I_{bx})) = ∑_k 2^{-(k+2)} Pr(dom ∩ T⁻¹(I_x))`. -/

lemma measurableSet_exists_true : MeasurableSet {α : CantorSpace | ∃ j, α j = true} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (measurable_pi_apply j) measurable_const

lemma firstOne_eq_iff {α : CantorSpace} (h : ∃ j, α j = true) (k : ℕ) :
    firstOne α = k ↔ α k = true ∧ ∀ i < k, α i = false := by
  classical
  rw [firstOne, dite_eq_left h, Nat.find_eq_iff]
  simp

lemma measurableSet_firstOne_eq (k : ℕ) : MeasurableSet {α : CantorSpace | firstOne α = k} := by
  classical
  have : {α : CantorSpace | firstOne α = k} =
      ({α | ∃ j, α j = true} ∩ ({α | α k = true} ∩ ⋂ i ∈ Iio k, {α | α i = false})) ∪
      ({α | ∃ j, α j = true}ᶜ ∩ {_α | k = 0}) := by
    ext α
    by_cases h : ∃ j, α j = true
    · simp only [mem_ofPred_eq, firstOne_eq_iff h, mem_union, mem_inter_iff, h, true_and,
        mem_iInter, mem_Iio, mem_compl_iff, not_true_eq_false, false_and, or_false]
    · have h0 : firstOne α = 0 := by rw [firstOne, dite_eq_right h]
      simp only [mem_ofPred_eq, h0, mem_union, mem_inter_iff, h, false_and, mem_compl_iff,
        not_false_eq_true, true_and, false_or]
      exact eq_comm
  rw [this]
  refine (measurableSet_exists_true.inter ((measurableSet_eq_fun (measurable_pi_apply k)
    measurable_const).inter (MeasurableSet.biInter (to_countable _) fun i _ =>
      measurableSet_eq_fun (measurable_pi_apply i) measurable_const))).union
    (measurableSet_exists_true.compl.inter ?_)
  by_cases hk : k = 0 <;> simp [hk]

lemma measurable_firstOne : Measurable firstOne :=
  measurable_to_countable' fun k => measurableSet_firstOne_eq k

lemma measurable_step : Measurable step := by
  have hf : Measurable fun p : CantorSpace × ℕ => shift (p.2 + 2) p.1 :=
    measurable_from_prod_countable_left fun n => measurable_shift (n + 2)
  exact hf.comp (measurable_id.prodMk measurable_firstOne)

lemma measurable_T : Measurable T := by
  have hg : Measurable fun p : CantorSpace × ℕ => p.1 (p.2 + 1) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply (n + 1)
  have hh : Measurable fun α : CantorSpace => α (firstOne α + 1) :=
    hg.comp (measurable_id.prodMk measurable_firstOne)
  exact measurable_pi_iff.2 fun n => hh.comp (measurable_step.iterate n)

lemma measurableSet_dom : MeasurableSet dom := by
  have : dom = ⋂ n, ⋃ k, {α : CantorSpace | n ≤ k ∧ α k = true} := by
    ext α; simp [dom]
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  by_cases h : n ≤ k
  · simpa [h] using measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  · simp [h]

/-- `(0*1)^ω` has measure 1: its complement, the streams that are eventually `0`, is null. -/
lemma pr_dom : Pr dom = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_dom]
  have hsub : domᶜ ⊆ ⋃ n, {α : CantorSpace | ∀ k, α (n + k) = false} := by
    intro α hα
    simp only [dom, mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, not_and] at hα
    obtain ⟨n, hn⟩ := hα
    exact mem_iUnion.2 ⟨n, fun k => by simpa using hn (n + k) (by omega)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2
    (by norm_num : (2⁻¹ : ENNReal) < 1)) fun m => ?_) bot_le
  calc Pr {α : CantorSpace | ∀ k, α (n + k) = false}
      ≤ Pr {α | ∀ i (h : i < (List.replicate m false).length),
          α ((n + ·) i) = (List.replicate m false)[i]} :=
        measure_mono fun α hα i _ => by simpa using hα i
    _ = 2⁻¹ ^ m := by
        rw [pr_pattern _ _ (fun a _ b _ h => by simpa using h), List.length_replicate]

lemma mem_dom_shift_iff {α : CantorSpace} (k : ℕ) : shift k α ∈ dom ↔ α ∈ dom := by
  simp only [dom, shift, mem_ofPred_eq]
  constructor
  · intro h n
    obtain ⟨j, hj, hαj⟩ := h n
    exact ⟨j + k, by omega, hαj⟩
  · intro h n
    obtain ⟨j, hj, hαj⟩ := h (n + k)
    exact ⟨j - k, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hαj⟩

lemma T_zero (α : CantorSpace) : T α 0 = α (firstOne α + 1) := rfl

lemma T_succ (α : CantorSpace) (n : ℕ) : T α (n + 1) = T (step α) n := by
  simp only [T, Function.iterate_succ_apply]

lemma cons_isPrefix_iff (b : Bool) (x : List Bool) (β : CantorSpace) :
    (b :: x) ≺ β ↔ β 0 = b ∧ x ≺ shift 1 β := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at this
    exact this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i => simpa [shift] using h i (by simp at hi; omega)

/-- The string `0^k 1 b`. -/
def pre (k : ℕ) (b : Bool) : List Bool := List.replicate k false ++ [true, b]

lemma length_pre (k : ℕ) (b : Bool) : (pre k b).length = k + 2 := by simp [pre]

lemma mem_I_pre_iff {α : CantorSpace} {k : ℕ} {b : Bool} :
    α ∈ I (pre k b) ↔ (∀ i < k, α i = false) ∧ α k = true ∧ α (k + 1) = b := by
  simp only [I, IsPrefix, mem_ofPred_eq, pre, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [h i (by omega), List.getElem_append_left (by simpa using hi)]; simp
    · rw [h k (by omega), List.getElem_append_right (by simp)]; simp
    · rw [h (k + 1) (by omega), List.getElem_append_right (by simp)]; simp
  · rintro ⟨h1, h2, h3⟩ i hi
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simpa using hik), h1 i hik]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      obtain rfl | rfl : i = k ∨ i = k + 1 := by omega
      · simpa using h2
      · simpa using h3

lemma firstOne_of_mem_I_pre {α : CantorSpace} {k : ℕ} {b : Bool} (h : α ∈ I (pre k b)) :
    firstOne α = k := by
  obtain ⟨h1, h2, -⟩ := mem_I_pre_iff.1 h
  exact (firstOne_eq_iff ⟨k, h2⟩ k).2 ⟨h2, h1⟩

lemma step_eq_shift {α : CantorSpace} {k : ℕ} {b : Bool} (h : α ∈ I (pre k b)) :
    step α = shift (k + 2) α := by
  rw [step, firstOne_of_mem_I_pre h]

/-- `dom ∩ T⁻¹(I_{bx}) = ⋃_k I_{0^k 1 b} ∩ shift_{k+2}⁻¹(dom ∩ T⁻¹(I_x))`. -/
lemma dom_inter_cons (b : Bool) (x : List Bool) :
    dom ∩ T ⁻¹' I (b :: x) = ⋃ k, I (pre k b) ∩ shift (k + 2) ⁻¹' (dom ∩ T ⁻¹' I x) := by
  ext α
  simp only [mem_inter_iff, mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨hα, hT⟩
    obtain ⟨hk1, hk2⟩ := firstOne_spec (exists_of_mem_dom hα)
    obtain ⟨h0, hx⟩ := (cons_isPrefix_iff b x (T α)).1 hT
    have hpre : α ∈ I (pre (firstOne α) b) :=
      mem_I_pre_iff.2 ⟨hk2, hk1, by rw [T_zero] at h0; exact h0⟩
    refine ⟨firstOne α, hpre, (mem_dom_shift_iff _).2 hα, ?_⟩
    rw [← step_eq_shift hpre]
    intro i hi
    rw [← T_succ]
    exact hx i hi
  · rintro ⟨k, hpre, hdom, hx⟩
    refine ⟨(mem_dom_shift_iff _).1 hdom, (cons_isPrefix_iff b x (T α)).2 ⟨?_, ?_⟩⟩
    · rw [T_zero, firstOne_of_mem_I_pre hpre]; exact (mem_I_pre_iff.1 hpre).2.2
    · intro i hi
      simp only [shift]
      rw [T_succ, step_eq_shift hpre]
      exact hx i hi

lemma measurableSet_dom_inter (x : List Bool) : MeasurableSet (dom ∩ T ⁻¹' I x) :=
  measurableSet_dom.inter (measurable_T (measurableSet_I x))

lemma pr_dom_inter (x : List Bool) : Pr (dom ∩ T ⁻¹' I x) = 2⁻¹ ^ x.length := by
  induction x with
  | nil => rw [I_nil, preimage_univ, inter_univ, pr_dom]; simp
  | cons b x ih =>
    rw [dom_inter_cons, measure_iUnion]
    · have : ∀ k, Pr (I (pre k b) ∩ shift (k + 2) ⁻¹' (dom ∩ T ⁻¹' I x)) =
          2⁻¹ ^ (k + 2) * 2⁻¹ ^ x.length := fun k => by
        have := pr_I_inter_shift (pre k b) (measurableSet_dom_inter x)
        rwa [length_pre, ih] at this
      simp only [this, ENNReal.tsum_mul_right, tsum_pow_add_two]
      rw [List.length_cons, pow_succ']
    · intro k k' hkk'
      refine Set.disjoint_left.2 fun α hα hα' => hkk' ?_
      rw [← firstOne_of_mem_I_pre hα.1, firstOne_of_mem_I_pre hα'.1]
    · exact fun k => (measurableSet_I _).inter (measurable_shift _ (measurableSet_dom_inter x))

/-- The process as a partial tossing process. -/
noncomputable def process : PartialTossingProcess where
  dom := dom
  toFun := T
  measurableSet_preimage A hA := measurableSet_dom.inter (measurable_T hA)
  measure_preimage A hA := by
    have key : (Pr.restrict dom).map T = Pr := by
      refine pr_unique _ fun x => ?_
      rw [Measure.map_apply measurable_T (measurableSet_I x),
        Measure.restrict_apply (measurable_T (measurableSet_I x)), inter_comm, pr_dom_inter]
    have := congrArg (fun μ : Measure CantorSpace => μ A) key
    simp only [Measure.map_apply measurable_T hA, Measure.restrict_apply (measurable_T hA)] at this
    rwa [inter_comm] at this

end ZeroStar

/-- **Lemma 3**, second part: a computable partial tossing process that is continuous
but not uniformly continuous. -/
theorem lemma3_counterexample : ∃ T : PartialTossingProcess,
    T.FinitelyDetermined ∧ ContinuousOn T.toFun T.dom ∧ ¬ UniformContinuousOn T.toFun T.dom := by
  have hfd : ZeroStar.process.FinitelyDetermined := fun α hα n =>
    (ZeroStar.finitelyDetermined α hα n).imp fun m hm β _ hb => hm β hb
  refine ⟨ZeroStar.process, hfd, lemma3_continuousOn _ hfd, fun hu => ?_⟩
  obtain ⟨m, hm⟩ := (uniformContinuousOn_iff_prefix _ _).1 hu 1
  obtain ⟨hag, hne⟩ := ZeroStar.not_uniform m
  exact hne (hm _ (ZeroStar.witness0_mem m) _ (ZeroStar.witness1_mem m) hag 0 one_pos)

/-- `T` and the partial `T'` agree outside a null set. -/
def EquivModNull (T : CantorSpace → CantorSpace) (T' : PartialTossingProcess) : Prop :=
  ∀ᵐ α ∂Pr, α ∈ T'.dom ∧ T'.toFun α = T α

/-! The process of Lemma 4. The paper's appendix builds a dense `G_δ` set `A` of measure
`1/2` and a process with `T⁻¹(I_0) = A`. The proof below uses a simpler process with the
property the argument needs: `T` flips the first digit iff the tail lies in `K`, a closed
nowhere dense set of positive measure. On `I_1`, `T⁻¹(I_0)` is `I_1 ∩ shift_1⁻¹(K)`, which
has positive measure but contains no interval up to a null set; a continuous `T'` would make
it contain one. -/

namespace Lemma4

/-- A surjection `ℕ → 2*`. -/
noncomputable def enum : ℕ → List Bool := Classical.choose (exists_surjective_nat (List Bool))

lemma enum_surjective : Function.Surjective enum :=
  Classical.choose_spec (exists_surjective_nat (List Bool))

/-- A dense open set of measure at most `1/2`: the union of the intervals
`I_{y_n 0^{n+2}}`, where `y_0, y_1, …` enumerates `2*`. -/
noncomputable def V : Set CantorSpace := ⋃ n, I (enum n ++ List.replicate (n + 2) false)

/-- `K = 2^ω \ V`, a closed nowhere dense set of positive measure. -/
noncomputable def K : Set CantorSpace := Vᶜ

lemma measurableSet_V : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_I _

lemma measurableSet_K : MeasurableSet K := measurableSet_V.compl

lemma pr_V_le : Pr V ≤ 2⁻¹ := by
  calc Pr V ≤ ∑' n, Pr (I (enum n ++ List.replicate (n + 2) false)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 2) := tsum_le_tsum fun n => by
        rw [pr_I, List.length_append, List.length_replicate]
        exact pow_le_pow_right_of_le_one' (by norm_num) (by omega)
    _ = 2⁻¹ := tsum_pow_add_two

lemma pr_K_ne_zero : Pr K ≠ 0 := by
  intro h
  rw [K, prob_compl_eq_zero_iff measurableSet_V] at h
  have := pr_V_le
  rw [h] at this
  exact absurd this (by norm_num)

/-- `K` is nowhere dense, in measure: every interval meets `2^ω \ K` in positive measure. -/
lemma pr_I_diff_K_ne_zero (z : List Bool) : Pr (I z ∩ Kᶜ) ≠ 0 := by
  obtain ⟨n, hn⟩ := enum_surjective z
  have hsub : I (enum n ++ List.replicate (n + 2) false) ⊆ I z ∩ Kᶜ := fun α hα =>
    ⟨I_subset_of_prefix (hn ▸ List.prefix_append _ _) hα, by
      rw [K, compl_compl]; exact mem_iUnion.2 ⟨n, hα⟩⟩
  exact fun h => pr_I_ne_zero _ (measure_mono_null hsub h)

open Classical in
/-- The first output digit: `α₀`, flipped when the tail `α₁α₂⋯` lies in `K`. -/
noncomputable def flipBit (α : CantorSpace) : Bool := if shift 1 α ∈ K then !α 0 else α 0

/-- `T(α) = flipBit(α) α₁α₂⋯`. -/
noncomputable def T (α : CantorSpace) : CantorSpace := fun n => if n = 0 then flipBit α else α n

lemma T_zero (α : CantorSpace) : T α 0 = flipBit α := rfl

lemma shift_T (α : CantorSpace) : shift 1 (T α) = shift 1 α := by
  funext i; simp [shift, T]

lemma measurable_T : Measurable T := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [T, ite_true]
    exact Measurable.ite (measurable_shift 1 measurableSet_K)
      (measurable_from_top.comp (measurable_pi_apply 0)) (measurable_pi_apply 0)
  · simp only [T, hn, ite_false]
    exact measurable_pi_apply n

lemma mem_I_singleton {α : CantorSpace} {b : Bool} : α ∈ I [b] ↔ α 0 = b := by
  simp [I, IsPrefix]

/-- `T` is a tossing process: given the tail, the first output digit is a fair coin. -/
lemma isTossingProcess_T : IsTossingProcess T := by
  refine (lemma1 measurable_T).2 fun x => ?_
  cases x with
  | nil => simp [IsPrefix]
  | cons b x =>
    have hset : {α | (b :: x) ≺ T α} =
        (I [b] ∩ shift 1 ⁻¹' (I x \ K)) ∪ (I [!b] ∩ shift 1 ⁻¹' (I x ∩ K)) := by
      ext α
      simp only [mem_ofPred_eq, ZeroStar.cons_isPrefix_iff, shift_T, T_zero, flipBit, mem_union,
        mem_inter_iff, mem_preimage, mem_I_singleton, Set.mem_sdiff]
      by_cases hK : shift 1 α ∈ K <;> cases h0 : α 0 <;> cases b <;> simp [hK, I]
    rw [hset, measure_union]
    · have h1 := pr_I_inter_shift [b] ((measurableSet_I x).diff measurableSet_K)
      have h2 := pr_I_inter_shift [!b] ((measurableSet_I x).inter measurableSet_K)
      simp only [List.length_singleton, pow_one] at h1 h2
      rw [h1, h2, ← mul_add, add_comm, measure_inter_add_sdiff _ measurableSet_K, pr_I,
        List.length_cons, pow_succ']
    · refine Set.disjoint_left.2 fun α h h' => ?_
      have := (mem_I_singleton.1 h.1).symm.trans (mem_I_singleton.1 h'.1)
      cases b <;> simp at this
    · exact (measurableSet_I _).inter
        (measurable_shift 1 ((measurableSet_I x).inter measurableSet_K))

lemma take_succ (α : CantorSpace) (n : ℕ) : take α (n + 1) = α 0 :: take (shift 1 α) n := by
  simp [take, List.ofFn_succ, shift]

end Lemma4

open Lemma4 in
/-- **Lemma 4.** There is a tossing process that is not equivalent modulo `𝒩` to any
continuous partial tossing process. The witness is `Lemma4.T`. -/
theorem lemma4 : ∃ T, IsTossingProcess T ∧
    ∀ T' : PartialTossingProcess, ContinuousOn T'.toFun T'.dom → ¬ EquivModNull T T' := by
  refine ⟨Lemma4.T, isTossingProcess_T, fun T' hc heq => ?_⟩
  set Bad := {α | ¬ (α ∈ T'.dom ∧ T'.toFun α = Lemma4.T α)}
  have hBad : Pr Bad = 0 := ae_iff.1 heq
  -- a point `α ∈ I_1 ∩ shift_1⁻¹(K)` where `T'` agrees with `T`; there `T α ∈ I_0`
  have hS1 : Pr ((I [true] ∩ shift 1 ⁻¹' K) \ Bad) ≠ 0 := by
    have := pr_I_inter_shift [true] measurableSet_K
    simp only [List.length_singleton] at this
    rw [measure_sdiff_null hBad, this]
    simpa using pr_K_ne_zero
  obtain ⟨α, ⟨hαI, hαK⟩, hαB⟩ := nonempty_of_measure_ne_zero hS1
  simp only [Bad, mem_ofPred_eq, not_not] at hαB
  have hα0 : α 0 = true := mem_I_singleton.1 hαI
  have hx : [false] ≺ T'.toFun α := by
    rw [hαB.2]
    exact mem_I_singleton.2 (by
      rw [T_zero, flipBit, ite_eq_left (show shift 1 α ∈ K from hαK), hα0]; rfl)
  -- continuity of `T'`: an interval `I_{1z}` around `α` maps into `I_0`
  obtain ⟨y, hyα, hy⟩ := T'.exists_I_subset hc hαB.1 hx
  set z := take (shift 1 α) y.length
  have hw : I (true :: z) ⊆ I y := I_subset_of_prefix (prefix_of_isPrefix hyα
    (by rw [← hα0, ← take_succ]; exact mem_I_take α _) (by simp [z, take]))
  -- but on `I_{1z} ∩ shift_1⁻¹(2^ω \ K)`, a set of positive measure, `T` maps into `I_1`
  have hS2 : Pr (I [true] ∩ shift 1 ⁻¹' (I z ∩ Kᶜ)) ≠ 0 := by
    have := pr_I_inter_shift [true] ((measurableSet_I z).inter measurableSet_K.compl)
    simp only [List.length_singleton] at this
    rw [this]
    simpa using pr_I_diff_K_ne_zero z
  refine hS2 (measure_mono_null (fun β hβ => ?_) hBad)
  intro hβ'
  have hβI : β ∈ I (true :: z) := by
    rw [← List.singleton_append, ← I_inter_shift]
    exact ⟨hβ.1, hβ.2.1⟩
  have h1 := hy ⟨hw hβI, hβ'.1⟩
  rw [mem_preimage, hβ'.2, mem_I_singleton, T_zero, flipBit,
    ite_eq_right (show shift 1 β ∉ K from hβ.2.2), mem_I_singleton.1 hβ.1] at h1
  exact absurd h1 (by decide)

lemma isClosed_I (x : List Bool) : IsClosed (I x) := by
  have : I x = ⋂ i ∈ Finset.range x.length, {α : CantorSpace | α i = x.getD i false} := by
    ext α
    simp only [I, IsPrefix, mem_iInter, Finset.mem_range]
    refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact h hi
    · have := h hi; rwa [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

/-- **Lemma 5**, for total processes: every continuous tossing process is surjective. -/
theorem lemma5 {T : CantorSpace → CantorSpace} (hT : IsTossingProcess T) (hc : Continuous T) :
    Function.Surjective T := by
  intro β
  let t : ℕ → Set CantorSpace := fun n => T ⁻¹' I (take β n)
  have hne : ∀ n, (t n).Nonempty := fun n => by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := Pr) ?_
    rw [hT.measure_preimage (measurableSet_I _).nullMeasurableSet, pr_I]
    simp
  have hcl : ∀ n, IsClosed (t n) := fun n => (isClosed_I _).preimage hc
  have hdec : ∀ n, t (n + 1) ⊆ t n := fun n α hα i hi => by
    have := hα i (by simp only [take, List.length_ofFn] at hi ⊢; omega)
    simp only [take, List.getElem_ofFn] at this ⊢
    exact this
  obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne
    (hcl 0).isCompact hcl
  refine ⟨α, funext fun i => ?_⟩
  have := (mem_iInter.1 hα (i + 1)) i (by simp only [take, List.length_ofFn]; omega)
  simp only [take, List.getElem_ofFn] at this
  exact this

lemma pr_singleton (z : CantorSpace) : Pr {z} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2
    (by norm_num : (2⁻¹ : ENNReal) < 1)) fun n => ?_) bot_le
  calc Pr {z} ≤ Pr (I (take z n)) :=
        measure_mono (singleton_subset_iff.2 (mem_I_take z n))
    _ = 2⁻¹ ^ n := by rw [pr_I]; simp [take]

/-- The identity on `2^ω` with the point `0^ω` removed from its domain. -/
noncomputable def puncturedId : PartialTossingProcess where
  dom := {fun _ => false}ᶜ
  toFun := id
  measurableSet_preimage A hA := (measurableSet_singleton _).compl.inter hA
  measure_preimage A hA := by
    rw [preimage_id, ← sdiff_eq_compl_inter, measure_sdiff_null (pr_singleton _)]

/-- **Lemma 5** does not hold for partial processes as stated: `puncturedId` is a
continuous partial tossing process whose image misses `0^ω`. -/
theorem lemma5_partial_false :
    ¬ ∀ T : PartialTossingProcess, ContinuousOn T.toFun T.dom → T.toFun '' T.dom = univ := by
  intro h
  have hz := (h puncturedId continuousOn_id).symm ▸ mem_univ (fun _ => false)
  obtain ⟨α, hα, hαz⟩ := hz
  exact hα hαz

/-- `s` is an `F_σ` set: a countable union of closed sets. -/
def IsFSigma (s : Set CantorSpace) : Prop :=
  ∃ t : ℕ → Set CantorSpace, (∀ n, IsClosed (t n)) ∧ s = ⋃ n, t n

/-- `T'` is almost continuous: every `T'⁻¹(I_x)` is `Δ⁰₂`, both `G_δ` and `F_σ`. -/
def PartialTossingProcess.AlmostContinuous (T : PartialTossingProcess) : Prop :=
  ∀ x, IsGδ (T.dom ∩ T.toFun ⁻¹' I x) ∧ IsFSigma (T.dom ∩ T.toFun ⁻¹' I x)

/-- Every tossing process is equivalent modulo `𝒩` to an almost continuous partial one.
Stated in the text before Theorem 6. Not proved, and probably false as stated:

* Taking `x = ε`, almost continuity requires `dom T'` itself to be both `G_δ` and `F_σ`.
  The paper deletes the null sets `G_x \ F_x` from the domain, which leaves an `F_σδ` set,
  not in general `Δ⁰₂`.
* Unverified sketch of a counterexample: let `T` flip the first digit iff the tail lies in a
  Borel set `B` with `0 < Pr(B ∩ I_z) < Pr(I_z)` for every `z` (the construction of
  Lemma 4 with `B` in place of `K`). The sets `E_b = dom T' ∩ T'⁻¹(I_b)` are disjoint
  `G_δ` sets whose union is dense. They are not both nowhere dense, and by the Baire
  category theorem they are not both dense in one interval, so one of them misses an
  interval `J` on which the other is dense. Then `T⁻¹(I_b)` or its complement is null on
  `J`, contradicting the choice of `B`. -/
theorem exists_almostContinuous {T : CantorSpace → CantorSpace} (hT : IsTossingProcess T) :
    ∃ T' : PartialTossingProcess, T'.AlmostContinuous ∧ EquivModNull T T' := sorry

/-! ### Prefix codes and Theorem 6 -/

/-- A binary prefix code: a nonempty set of pairwise prefix-incomparable finite strings. -/
def IsPrefixCode (P : Set (List Bool)) : Prop :=
  P.Nonempty ∧ ∀ x ∈ P, ∀ y ∈ P, x <+: y → x = y

/-- `P` is exhaustive if every `α ∈ 2^ω` has a prefix in `P`. -/
def Exhaustive (P : Set (List Bool)) : Prop := ∀ α, ∃ x ∈ P, x ≺ α

/-- `P ⪯ Q`: every element of `Q` extends some element of `P`. -/
def CodeLE (P Q : Set (List Bool)) : Prop := ∀ y ∈ Q, ∃ x ∈ P, x <+: y

/-- A coding function `x ↦ P_x`. -/
structure IsCodingFunction (P : List Bool → Set (List Bool)) : Prop where
  prefixCode : ∀ x, IsPrefixCode (P x)
  nil : P [] = {[]}
  disjoint : ∀ x y, ¬ x <+: y → ¬ y <+: x → Disjoint (P x) (P y)
  mono : ∀ x y, x <+: y → CodeLE (P x) (P y)

/-- A coding function is exhaustive if it maps exhaustive prefix codes to exhaustive
prefix codes, `P ↦ ⋃_{x ∈ P} P_x`. -/
def IsCodingFunction.Exhaustive (P : List Bool → Set (List Bool)) : Prop :=
  ∀ Q, IsPrefixCode Q → UnivSemSLC.Toss.Exhaustive Q → UnivSemSLC.Toss.Exhaustive (⋃ x ∈ Q, P x)

/-- `⋃_{y ∈ Q} I_y`. -/
def codeSet (Q : Set (List Bool)) : Set CantorSpace := ⋃ y ∈ Q, I y

/-- Condition (i) of Theorem 6, read on `dom T`: for `α ∈ dom T`, `x ≺ Tα` iff
`y ≺ α` for some `y ∈ Q`. -/
def Codes (T : PartialTossingProcess) (x : List Bool) (Q : Set (List Bool)) : Prop :=
  ∀ α ∈ T.dom, x ≺ T.toFun α ↔ α ∈ codeSet Q

/-- Read literally, (i) says `T⁻¹(I_x) = ⋃_{y ∈ P_x} I_y`. With `P_ε = {ε}` this forces
`dom T = 2^ω`, so the literal reading admits no properly partial `T`; `Codes` reads (i)
on `dom T` instead. -/
theorem theorem6_literal_forces_total (T : PartialTossingProcess)
    {P : List Bool → Set (List Bool)} (hP : IsCodingFunction P)
    (h : T.dom ∩ T.toFun ⁻¹' I [] = codeSet (P [])) : T.dom = univ := by
  have : codeSet (P []) = univ := by
    rw [hP.nil, codeSet, biUnion_singleton, I_nil]
  rw [this] at h
  exact eq_univ_of_forall fun α => (h.symm ▸ mem_univ α : α ∈ T.dom ∩ _).1

/-! The coding function of Theorem 6: `P_x` is the set of `≺`-minimal strings `y` such that
every `α ∈ dom T` with prefix `y` has `x ≺ T α` ("the set of ≺-minimal prefixes of input
streams that produce `x` as a prefix of the output", proof of Theorem 6 in the arXiv version
of the paper). -/

namespace PartialTossingProcess

variable (T : PartialTossingProcess)

/-- `y` is good for `x`: every `α ∈ I_y ∩ dom T` has `x ≺ T α`. -/
def Good (x y : List Bool) : Prop := I y ∩ T.dom ⊆ T.toFun ⁻¹' I x

/-- `P_x`: the `≺`-minimal strings good for `x`. -/
def minCode (x : List Bool) : Set (List Bool) :=
  {y | T.Good x y ∧ ∀ y', y' <+: y → T.Good x y' → y' = y}

variable {T}

lemma Good.of_prefix {x x' y : List Bool} (h : T.Good x' y) (hxx : x <+: x') : T.Good x y :=
  fun _ hα => I_subset_of_prefix hxx (h hα)

/-- Every good string extends a minimal good string. -/
lemma exists_minCode {x y : List Bool} (h : T.Good x y) : ∃ m, m <+: y ∧ m ∈ T.minCode x := by
  classical
  have hex : ∃ k, T.Good x (y.take k) := ⟨y.length, by rwa [List.take_length]⟩
  set k := Nat.find hex
  have hky : k ≤ y.length := Nat.find_min' hex (by rwa [List.take_length])
  refine ⟨y.take k, List.take_prefix _ _, Nat.find_spec hex, fun y' hy' hg => ?_⟩
  have hy'y : y' <+: y := hy'.trans (List.take_prefix _ _)
  have hlen : y'.length ≤ k := by
    have := hy'.length_le; simp at this; omega
  have hk' : k ≤ y'.length := Nat.find_min' hex (by rwa [← List.prefix_iff_eq_take.1 hy'y])
  rw [List.prefix_iff_eq_take.1 hy'y, show y'.length = k by omega]

lemma not_good_of_disjoint {x x' y : List Bool} (hd : Disjoint (I x) (I x'))
    (h : T.Good x y) (h' : T.Good x' y) : False := by
  have hne : (I y ∩ T.dom).Nonempty :=
    nonempty_of_measure_ne_zero (μ := Pr) (by rw [T.pr_inter_dom]; exact pr_I_ne_zero y)
  obtain ⟨α, hα⟩ := hne
  exact Set.disjoint_left.1 hd (h hα) (h' hα)

/-- (i) for `P_x`. -/
lemma codes_minCode (hc : ContinuousOn T.toFun T.dom) (x : List Bool) :
    Codes T x (T.minCode x) := by
  intro α hα
  constructor
  · intro hx
    obtain ⟨y, hyα, hg⟩ := T.exists_I_subset hc hα hx
    obtain ⟨m, hmy, hm⟩ := exists_minCode hg
    exact mem_biUnion hm (IsPrefix.of_prefix hmy hyα)
  · intro h
    obtain ⟨m, hm, hαm⟩ := mem_iUnion₂.1 h
    exact hm.1 ⟨hαm, hα⟩

lemma isCodingFunction_minCode (hc : ContinuousOn T.toFun T.dom) :
    IsCodingFunction T.minCode where
  prefixCode x := by
    refine ⟨?_, fun a ha b hb hab => hb.2 a hab ha.1⟩
    have hpos : Pr (T.dom ∩ T.toFun ⁻¹' I x) ≠ 0 := by
      rw [T.measure_preimage _ (measurableSet_I x)]
      exact pr_I_ne_zero x
    obtain ⟨α, hα⟩ := nonempty_of_measure_ne_zero hpos
    obtain ⟨y, -, hg⟩ := T.exists_I_subset hc hα.1 hα.2
    obtain ⟨m, -, hm⟩ := exists_minCode hg
    exact ⟨m, hm⟩
  nil := by
    have hg : T.Good [] [] := fun α _ => by rw [I_nil]; trivial
    ext m
    simp only [mem_singleton_iff]
    constructor
    · intro hm; exact (hm.2 [] List.nil_prefix hg).symm
    · rintro rfl; exact ⟨hg, fun y' hy' _ => List.prefix_nil.1 hy'⟩
  disjoint x y hxy hyx := Set.disjoint_left.2 fun z hzx hzy =>
    not_good_of_disjoint (disjoint_I hxy hyx) hzx.1 hzy.1
  mono x y hxy z hz := by
    obtain ⟨m, hmz, hm⟩ := exists_minCode (hz.1.of_prefix hxy)
    exact ⟨m, hm, hmz⟩

/-- (i) implies (iii). -/
lemma pr_codeSet_of_codes {x : List Bool} {Q : Set (List Bool)} (h : Codes T x Q) :
    Pr (codeSet Q) = 2⁻¹ ^ x.length := by
  have : codeSet Q ∩ T.dom = T.dom ∩ T.toFun ⁻¹' I x := by
    ext α
    exact ⟨fun hα => ⟨hα.2, (h α hα.2).2 hα.1⟩, fun hα => ⟨(h α hα.1).1 hα.2, hα.1⟩⟩
  rw [← T.pr_inter_dom, this, T.measure_preimage _ (measurableSet_I x), pr_I]

lemma good_of_codes {x : List Bool} {Q : Set (List Bool)} (h : Codes T x Q) {y : List Bool}
    (hy : y ∈ Q) : T.Good x y :=
  fun α hα => (h α hα.2).2 (mem_biUnion hy hα.1)

lemma minCode_le_of_codes {x : List Bool} {Q : Set (List Bool)} (h : Codes T x Q) :
    CodeLE (T.minCode x) Q := fun y hy => by
  obtain ⟨m, hmy, hm⟩ := exists_minCode (good_of_codes h hy)
  exact ⟨m, hm, hmy⟩

/-- (ii) for `P_x`. -/
lemma minCode_minimal (x : List Bool) {Q : Set (List Bool)} (hQ : IsPrefixCode Q)
    (h : Codes T x Q) (hle : CodeLE Q (T.minCode x)) : Q = T.minCode x := by
  have hsub : Q ⊆ T.minCode x := fun q hq => by
    obtain ⟨m, hmq, hm⟩ := exists_minCode (good_of_codes h hq)
    obtain ⟨q', hq', hq'm⟩ := hle m hm
    have := hQ.2 q' hq' q hq (hq'm.trans hmq)
    subst this
    rwa [hmq.eq_of_length (le_antisymm hmq.length_le hq'm.length_le)] at hm
  refine Subset.antisymm hsub fun m hm => ?_
  obtain ⟨q, hq, hqm⟩ := hle m hm
  rwa [(hm.2 q hqm (hsub hq).1)] at hq

end PartialTossingProcess

/-- **Theorem 6.** For every continuous partial tossing process `T` there is a unique
coding function satisfying (i) (on `dom T`), (ii) and (iii). The coding function is
`T.minCode`. -/
theorem theorem6 (T : PartialTossingProcess) (hT : ContinuousOn T.toFun T.dom) :
    ∃! P : List Bool → Set (List Bool), IsCodingFunction P ∧ ∀ x,
      Codes T x (P x) ∧
      (∀ Q, IsPrefixCode Q → Codes T x Q → CodeLE Q (P x) → Q = P x) ∧
      Pr (codeSet (P x)) = 2⁻¹ ^ x.length := by
  refine ⟨T.minCode, ⟨isCodingFunction_minCode hT, fun x => ⟨codes_minCode hT x,
    fun Q hQ h hle => minCode_minimal x hQ h hle, pr_codeSet_of_codes (codes_minCode hT x)⟩⟩,
    fun P ⟨_, hx⟩ => funext fun x => ?_⟩
  exact ((hx x).2.1 _ ((isCodingFunction_minCode hT).prefixCode x) (codes_minCode hT x)
    (minCode_le_of_codes (hx x).1)).symm

/-- **Theorem 6**, total case: the coding function of a continuous total tossing
process is exhaustive. The paper attributes this to uniform continuity; it follows from (i)
alone, so the hypotheses `_hc` and `_hP` are not used. -/
theorem theorem6_exhaustive {T : CantorSpace → CantorSpace} (hT : IsTossingProcess T)
    (_hc : Continuous T) {P : List Bool → Set (List Bool)} (_hP : IsCodingFunction P)
    (hi : ∀ x, Codes (PartialTossingProcess.ofTotal T hT) x (P x)) :
    IsCodingFunction.Exhaustive P := by
  intro Q _ hQ α
  obtain ⟨x, hxQ, hx⟩ := hQ (T α)
  obtain ⟨y, hy, hyα⟩ := mem_iUnion₂.1 (((hi x) α (mem_univ α)).1 hx)
  exact ⟨y, mem_biUnion hxQ hy, hyα⟩

/-! The converse part of Theorem 6 fails for the paper's definition of a coding function.
That definition requires `P_x ∩ P_y = ∅` for incomparable `x, y`, a condition on code
strings; the sets `⋃_{y ∈ P_x} I_y` and `⋃_{y ∈ P_y} I_y` can still overlap. `Converse.P`
has `⋃_{u ∈ P_0} I_u = ⋃_{u ∈ P_1} I_u = I_0`: it codes `0` by the strings of length 2
extending `0`, and `1` by the strings of length 3 extending `0`. -/

namespace Converse

/-- `P_{bz}` is the set of strings of length `2(|z| + 1) + b` that extend `0z`. -/
def P : List Bool → Set (List Bool)
  | [] => {[]}
  | b :: z => {u | u.length = 2 * (z.length + 1) + (if b then 1 else 0) ∧ (false :: z) <+: u}

lemma isCodingFunction : IsCodingFunction P where
  prefixCode x := by
    cases x with
    | nil => exact ⟨⟨[], rfl⟩, fun a ha b hb _ => by simp_all [P]⟩
    | cons b z =>
      refine ⟨⟨(false :: z) ++ List.replicate (z.length + 1 + (if b then 1 else 0)) false,
        by simp; omega, List.prefix_append _ _⟩, fun a ha c hc hac => ?_⟩
      exact hac.eq_of_length (ha.1.trans hc.1.symm)
  nil := rfl
  disjoint x y hxy hyx := by
    cases x with
    | nil => exact absurd List.nil_prefix hxy
    | cons b z =>
      cases y with
      | nil => exact absurd List.nil_prefix hyx
      | cons c w =>
        refine Set.disjoint_left.2 fun u hu hu' => hxy ?_
        obtain ⟨hl, hp⟩ := hu
        obtain ⟨hl', hp'⟩ := hu'
        have hll := hl.symm.trans hl'
        have hbc : b = c := by cases b <;> cases c <;> simp at hll ⊢ <;> omega
        have hzw : z.length = w.length := by subst hbc; cases b <;> simp at hll <;> omega
        have := List.prefix_of_prefix_length_le hp hp' (by simp [hzw])
        have := this.eq_of_length (by simp [hzw])
        simp only [List.cons.injEq, true_and] at this
        rw [hbc, this]
  mono x y hxy u hu := by
    cases x with
    | nil => exact ⟨[], rfl, List.nil_prefix⟩
    | cons b z =>
      obtain ⟨w, rfl⟩ := hxy
      rw [List.cons_append] at hu
      obtain ⟨hl, hp⟩ := hu
      rw [List.length_append] at hl
      refine ⟨u.take (2 * (z.length + 1) + (if b then 1 else 0)), ⟨?_, ?_⟩, List.take_prefix _ _⟩
      · simp only [List.length_take]; omega
      · refine List.prefix_of_prefix_length_le ((List.prefix_append (false :: z) w).trans hp)
          (List.take_prefix _ _) ?_
        simp only [List.length_take, List.length_cons]; omega

lemma codeSet_cons (b : Bool) (z : List Bool) : codeSet (P (b :: z)) = I (false :: z) := by
  ext α
  constructor
  · intro h
    obtain ⟨u, hu, hα⟩ := mem_iUnion₂.1 h
    exact IsPrefix.of_prefix hu.2 hα
  · intro hα
    refine mem_biUnion (x := take α (2 * (z.length + 1) + (if b then 1 else 0)))
      ⟨by simp [take], prefix_of_isPrefix hα (mem_I_take _ _) ?_⟩ (mem_I_take _ _)
    simp [take]; omega

/-- `P` satisfies (iii). -/
lemma pr_codeSet (x : List Bool) : Pr (codeSet (P x)) = 2⁻¹ ^ x.length := by
  cases x with
  | nil => simp [P, codeSet, pr_I]
  | cons b z => rw [codeSet_cons, pr_I]; rfl

end Converse

/-- **Theorem 6**, converse, is false as stated: `Converse.P` is a coding function satisfying
(iii), but no partial tossing process satisfies (i) for it. Every `α ∈ I_0 ∩ dom T` would
need both `0 ≺ T α` and `1 ≺ T α`, and `I_0 ∩ dom T` has measure `1/2`. -/
theorem theorem6_converse_false : ¬ ∀ P : List Bool → Set (List Bool), IsCodingFunction P →
    (∀ x, Pr (codeSet (P x)) = 2⁻¹ ^ x.length) →
    ∃ T : PartialTossingProcess, ContinuousOn T.toFun T.dom ∧ ∀ x, Codes T x (P x) := by
  intro h
  obtain ⟨T, -, hT⟩ := h Converse.P Converse.isCodingFunction Converse.pr_codeSet
  have hpos : Pr (I [false] ∩ T.dom) ≠ 0 := by
    rw [T.pr_inter_dom]; exact pr_I_ne_zero _
  obtain ⟨α, hαI, hα⟩ := nonempty_of_measure_ne_zero hpos
  have h0 := ((hT [false]) α hα).2 (by rw [Converse.codeSet_cons]; exact hαI)
  have h1 := ((hT [true]) α hα).2 (by rw [Converse.codeSet_cons]; exact hαI)
  have := (h0 0 (by simp)).symm.trans (h1 0 (by simp))
  simp at this

/-! ### §III.B Tree processes -/

/-- A labeled tree `t : 2* → ω` with no repetition of labels along any path. -/
structure LabeledTree where
  /-- The label of each node. -/
  label : List Bool → ℕ
  noRepeat : ∀ x y, x <+: y → x ≠ y → label x ≠ label y

namespace LabeledTree

variable (t : LabeledTree)

/-- `β₀β₁⋯βₙ₋₁`, the first `n` output bits on input `α`. -/
def outPrefix (α : CantorSpace) : ℕ → List Bool
  | 0 => []
  | n + 1 => outPrefix α n ++ [α (t.label (outPrefix α n))]

/-- The tree process: `T(α) = β₀β₁β₂⋯` with `βₙ = α_{t(β₀⋯βₙ₋₁)}`. -/
def process (α : CantorSpace) : CantorSpace := fun n => α (t.label (t.outPrefix α n))

lemma outPrefix_eq_take {x : List Bool} {α : CantorSpace} {i : ℕ} (hi : i ≤ x.length)
    (h : ∀ j (hj : j < i), t.process α j = x[j]'(by omega)) : t.outPrefix α i = x.take i := by
  induction i with
  | zero => simp [outPrefix]
  | succ i ih =>
    rw [outPrefix, ih (by omega) fun j hj => h j (by omega)]
    have := h i (by omega)
    rw [process, ih (by omega) fun j hj => h j (by omega)] at this
    rw [this, List.take_concat_get' x i (by omega)]

/-- `x ≺ T(α)` iff `α` has the bits of `x` at the nodes `t(x₀⋯xᵢ₋₁)`. -/
lemma prefix_process_iff (x : List Bool) (α : CantorSpace) :
    x ≺ t.process α ↔ ∀ i (h : i < x.length), α (t.label (x.take i)) = x[i] := by
  constructor
  · intro h i hi
    have := h i hi
    rwa [process, t.outPrefix_eq_take hi.le fun j hj => h j (by omega)] at this
  · intro h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [process, t.outPrefix_eq_take hi.le fun j hj => ih j hj (by omega)]
      exact h i hi

lemma injOn_label_take (x : List Bool) :
    InjOn (fun i => t.label (x.take i)) (Iio x.length) := by
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact t.noRepeat _ _ (List.take_prefix_take_left h.le)
      (fun he => by have := congrArg List.length he; simp at this hi hj; omega) hij
  · exact t.noRepeat _ _ (List.take_prefix_take_left h.le)
      (fun he => by have := congrArg List.length he; simp at this hi hj; omega) hij.symm

lemma length_outPrefix (α : CantorSpace) (n : ℕ) : (t.outPrefix α n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [outPrefix, ih]

/-- Tree processes are uniformly continuous: `T(α)` and `T(β)` agree on their length-`n`
prefixes when `α` and `β` agree below the largest label of depth less than `n`. -/
theorem uniformContinuous : UniformContinuous t.process := by
  classical
  rw [uniformContinuous_iff_prefix]
  intro n
  let S := (List.finite_length_lt Bool n).toFinset
  refine ⟨S.sup t.label + 1, fun α β hab => ?_⟩
  have hout : ∀ i ≤ n, t.outPrefix α i = t.outPrefix β i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hmem : t.outPrefix α i ∈ S := by simp [S, length_outPrefix]; omega
      have hle : t.label (t.outPrefix α i) ≤ S.sup t.label := Finset.le_sup hmem
      rw [outPrefix, outPrefix, ← ih (by omega), hab _ (by omega)]
  intro i hi
  simp only [process]
  rw [hout i hi.le, hab _ ?_]
  have hmem : t.outPrefix β i ∈ S := by simp [S, length_outPrefix]; omega
  have := Finset.le_sup (f := t.label) hmem
  omega

/-- Every tree process is a tossing process. -/
theorem isTossingProcess : IsTossingProcess t.process := by
  refine (lemma1 t.uniformContinuous.continuous.measurable).2 fun x => ?_
  have : {α | x ≺ t.process α} =
      {α | ∀ i (h : i < x.length), α (t.label (x.take i)) = x[i]} := by
    ext α; exact t.prefix_process_iff x α
  rw [this]
  exact pr_pattern x _ (t.injOn_label_take x)

end LabeledTree

end UnivSemSLC.Toss
