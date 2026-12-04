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

The Cantor space `2^ω` is `ℕ → Bool` with the product topology and the product
σ-algebra (the Borel sets). Finite strings `2*` are `List Bool`. `Pr` is the uniform
(Lebesgue) measure, the product of fair coins.

## Main results

* `lemma1`: a measurable `T` is a tossing process iff `Pr({α | x ≺ Tα}) = 2^{-|x|}`.
* `lemma2_continuous`, `lemma2_uniformContinuous`: Lemma 2.
* `lemma3_continuousOn`, `lemma3_counterexample`: Lemma 3.
* `lemma4`: Lemma 4 (statement only).
* `lemma5`: Lemma 5 for total processes; `lemma5_partial_false` refutes the partial case.
* `theorem6`, `theorem6_exhaustive`, `theorem6_converse`: Theorem 6 (statements only);
  `theorem6_literal_forces_total` shows the displayed form of (i) forces `T` total.
* `LabeledTree.isTossingProcess`, `LabeledTree.uniformContinuous`: tree processes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SLCL.Toss

/-- The Cantor space `2^ω` of infinite bitstreams. -/
abbrev Cantor := ℕ → Bool

/-- `x ≺ α`: the finite string `x` is a prefix of the stream `α`. -/
def IsPrefix (x : List Bool) (α : Cantor) : Prop := ∀ i (h : i < x.length), α i = x[i]

/-- The interval `I_x = {α ∈ 2^ω | x ≺ α}`, a basic open set. -/
def interval (x : List Bool) : Set Cantor := {α | IsPrefix x α}

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by simp [coin]

/-- The uniform (Lebesgue) measure `Pr` on the Borel sets of `2^ω`. -/
noncomputable def Pr : Measure Cantor := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure Pr := by unfold Pr; infer_instance

/-- The null sets `𝒩`: the sets of outer measure 0. -/
def nullSets : Set (Set Cantor) := {s | Pr s = 0}

/-- The Lebesgue measurable sets: the completion of the Borel sets under `Pr`. -/
def LebesgueMeasurable (s : Set Cantor) : Prop := NullMeasurableSet s Pr

/-- `Pr` of a finite pattern of coins at distinct positions `g 0, …, g (n-1)`. -/
lemma pr_pattern (x : List Bool) (g : ℕ → ℕ) (hg : InjOn g (Iio x.length)) :
    Pr {α | ∀ i (h : i < x.length), α (g i) = x[i]} = 2⁻¹ ^ x.length := by
  classical
  set s : Finset ℕ := (Finset.range x.length).image g with hs
  let t : ℕ → Set Bool := fun j => {x.getD (Function.invFunOn g (Iio x.length) j) false}
  have hinv : ∀ i < x.length, Function.invFunOn g (Iio x.length) (g i) = i :=
    fun i hi => hg.leftInvOn_invFunOn hi
  have hset : {α : Cantor | ∀ i (h : i < x.length), α (g i) = x[i]} = Set.pi (s : Set ℕ) t := by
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

lemma pr_interval (x : List Bool) : Pr (interval x) = 2⁻¹ ^ x.length :=
  pr_pattern x id (injOn_id _)

lemma measurableSet_interval (x : List Bool) : MeasurableSet (interval x) := by
  have : interval x = ⋂ i ∈ Finset.range x.length, {α : Cantor | α i = x.getD i false} := by
    ext α
    simp only [interval, IsPrefix, mem_iInter, Finset.mem_range]
    refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact h hi
    · have := h hi; rwa [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const


lemma isPiSystem_interval : IsPiSystem (range interval) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨α, hαx, hαy⟩
  have sub : ∀ x y : List Bool, x.length ≤ y.length → α ∈ interval x → α ∈ interval y →
      interval y ⊆ interval x := by
    intro x y hle hx hy β hβ i hi
    rw [hβ i (by omega), ← hy i (by omega), hx i hi]
  rcases le_total x.length y.length with h | h
  · exact ⟨y, (inter_eq_right.2 (sub x y h hαx hαy)).symm⟩
  · exact ⟨x, (inter_eq_left.2 (sub y x h hαy hαx)).symm⟩

lemma generateFrom_interval :
    (inferInstance : MeasurableSpace Cantor) = MeasurableSpace.generateFrom (range interval) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine fun S _ => ?_
    have key : {α : Cantor | α i = true} =
        ⋃ x ∈ {x : List Bool | ∃ h : i < x.length, x[i] = true}, interval x := by
      ext α
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun h => ⟨List.ofFn fun j : Fin (i + 1) => α j,
        ⟨by simp only [List.length_ofFn]; omega, by rw [List.getElem_ofFn]; exact h⟩,
        fun j hj => by rw [List.getElem_ofFn]⟩, ?_⟩
      rintro ⟨x, ⟨hi, hx⟩, hα⟩
      change α i = true
      rw [hα i hi, hx]
    have htrue : MeasurableSet[MeasurableSpace.generateFrom (range interval)]
        {α : Cantor | α i = true} := by
      rw [key]
      exact MeasurableSet.biUnion (to_countable _) fun x _ =>
        MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
    have hm : Measurable[MeasurableSpace.generateFrom (range interval)] (fun α : Cantor => α i) :=
      @measurable_to_bool _ (MeasurableSpace.generateFrom (range interval)) _ htrue
    exact hm (Set.toFinite S).measurableSet
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_interval x

/-- A tossing process is a measurable map `T : 2^ω → 2^ω` such that `T⁻¹` preserves measure. -/
def IsTossingProcess (T : Cantor → Cantor) : Prop := MeasurePreserving T Pr Pr

/-- **Lemma 1.** A measurable `T` is a tossing process iff
`Pr({α | x ≺ T(α)}) = 2^{-|x|}` for every `x ∈ 2*`. -/
theorem lemma1 {T : Cantor → Cantor} (hT : Measurable T) :
    IsTossingProcess T ↔ ∀ x : List Bool, Pr {α | IsPrefix x (T α)} = 2⁻¹ ^ x.length := by
  refine ⟨fun h x => ?_, fun h => ⟨hT, ?_⟩⟩
  · rw [← pr_interval x]
    exact h.measure_preimage (measurableSet_interval x).nullMeasurableSet
  · refine ext_of_generate_finite _ generateFrom_interval isPiSystem_interval ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Measure.map_apply hT (measurableSet_interval x), pr_interval]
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
def tl (α : Cantor) : Cantor := fun n => α (n + 1)

/-- `evens(α) = α₀α₂α₄⋯`. -/
def evens (α : Cantor) : Cantor := fun n => α (2 * n)

/-- `odds(α) = α₁α₃α₅⋯`. -/
def odds (α : Cantor) : Cantor := fun n => α (2 * n + 1)

theorem isTossingProcess_tl : IsTossingProcess tl :=
  isTossingProcess_comp (g := (· + 1)) fun _ _ h => by simpa using h

theorem isTossingProcess_evens : IsTossingProcess evens :=
  isTossingProcess_comp (g := (2 * ·)) fun _ _ h => by simpa using h

theorem isTossingProcess_odds : IsTossingProcess odds :=
  isTossingProcess_comp (g := (2 * · + 1)) fun _ _ h => by simpa using h

/-! ### §III.A Computable and continuous processes -/

/-- The paper's notion of computability for `f : 2^ω → 2^ω`: each output digit is
determined by finitely many input digits. -/
def FinitelyDetermined (T : Cantor → Cantor) : Prop :=
  ∀ α n, ∃ m, ∀ β, (∀ i < m, β i = α i) → T β n = T α n

/-- **Lemma 2**, first part. -/
theorem lemma2_continuous {T : Cantor → Cantor} (h : FinitelyDetermined T) : Continuous T := by
  refine continuous_pi fun n => continuous_def.2 fun s _ => isOpen_iff_forall_mem_open.2 ?_
  intro α hα
  obtain ⟨m, hm⟩ := h α n
  refine ⟨PiNat.cylinder α m, fun β hβ => ?_, PiNat.isOpen_cylinder _ α m,
    PiNat.self_mem_cylinder α m⟩
  change T β n ∈ s
  rw [hm β (PiNat.mem_cylinder_iff.1 hβ)]
  exact hα

/-- **Lemma 2**, second part (Heine–Cantor). `UniformContinuous` uses the product
uniformity on `ℕ → Bool`, which is the uniformity of the standard metric
`d(α, β) = 2^{-n}` (`PiNat.metricSpaceOfDiscreteUniformity`). -/
theorem lemma2_uniformContinuous {T : Cantor → Cantor} (h : Continuous T) :
    UniformContinuous T :=
  CompactSpace.uniformContinuous_of_continuous h

/-- The standard metric `d(α, β) = 2^{-n}`, `n` the length of the longest common
prefix; its uniformity is the product uniformity. -/
noncomputable abbrev cantorMetric : MetricSpace Cantor :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ => bot_uniformity

/-- Uniform continuity on `s`, stated with prefixes. -/
theorem uniformContinuousOn_iff_prefix (T : Cantor → Cantor) (s : Set Cantor) :
    UniformContinuousOn T s ↔
      ∀ n, ∃ m, ∀ α ∈ s, ∀ β ∈ s, (∀ i < m, α i = β i) → ∀ i < n, T α i = T β i := by
  let _ : MetricSpace Cantor := cantorMetric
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

theorem uniformContinuous_iff_prefix (T : Cantor → Cantor) :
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
  dom : Set Cantor
  /-- The function, read only on `dom`. -/
  toFun : Cantor → Cantor
  measurableSet_preimage : ∀ A, MeasurableSet A → MeasurableSet (dom ∩ toFun ⁻¹' A)
  measure_preimage : ∀ A, MeasurableSet A → Pr (dom ∩ toFun ⁻¹' A) = Pr A

namespace PartialTossingProcess

/-- `dom T = T⁻¹(2^ω)` has measure 1, so `T` is defined almost everywhere. -/
theorem pr_dom (T : PartialTossingProcess) : Pr T.dom = 1 := by
  simpa using T.measure_preimage univ MeasurableSet.univ

/-- A total tossing process as a partial one. -/
def ofTotal (T : Cantor → Cantor) (h : IsTossingProcess T) : PartialTossingProcess where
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
def dom : Set Cantor := {α | ∀ n, ∃ k, n ≤ k ∧ α k = true}

open Classical in
/-- The position of the first 1 in `α`. -/
noncomputable def firstOne (α : Cantor) : ℕ := if h : ∃ k, α k = true then Nat.find h else 0

/-- Drop the first `k` digits. -/
def shift (k : ℕ) (α : Cantor) : Cantor := fun i => α (i + k)

/-- Consume `0*1b`. -/
noncomputable def step (α : Cantor) : Cantor := shift (firstOne α + 2) α

/-- `T(α)ₙ` is the digit after the `(n+1)`st consumed `0*1`. -/
noncomputable def T (α : Cantor) : Cantor := fun n => (step^[n] α) (firstOne (step^[n] α) + 1)

lemma firstOne_spec {α : Cantor} (h : ∃ k, α k = true) :
    α (firstOne α) = true ∧ ∀ i < firstOne α, α i = false := by
  classical
  rw [firstOne, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun i hi => by simpa using Nat.find_min h hi⟩

lemma exists_of_mem_dom {α : Cantor} (h : α ∈ dom) : ∃ k, α k = true :=
  (h 0).imp fun _ hk => hk.2

lemma firstOne_eq {α β : Cantor} (h : ∃ k, α k = true)
    (hab : ∀ i < firstOne α + 1, β i = α i) : firstOne β = firstOne α := by
  classical
  obtain ⟨h1, h2⟩ := firstOne_spec h
  have hb : ∃ k, β k = true := ⟨firstOne α, by rw [hab _ (by omega), h1]⟩
  rw [firstOne, dite_eq_left hb, Nat.find_eq_iff]
  exact ⟨by rw [hab _ (by omega), h1], fun i hi => by rw [hab _ (by omega), h2 i hi]; simp⟩

lemma step_mem_dom {α : Cantor} (h : α ∈ dom) : step α ∈ dom := by
  intro n
  obtain ⟨k, hk, hαk⟩ := h (n + firstOne α + 2)
  exact ⟨k - (firstOne α + 2), by omega, by simp only [step, shift]; rw [Nat.sub_add_cancel (by omega)]; exact hαk⟩

lemma iterate_step_mem_dom {α : Cantor} (h : α ∈ dom) (n : ℕ) : step^[n] α ∈ dom := by
  induction n generalizing α with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (step_mem_dom h)

lemma agree_step {α β : Cantor} (h : ∃ k, α k = true) {m : ℕ}
    (hab : ∀ i < firstOne α + 2 + m, β i = α i) : ∀ i < m, step β i = step α i := by
  intro i hi
  have hf : firstOne β = firstOne α := firstOne_eq h fun j hj => hab j (by omega)
  simp only [step, shift, hf]
  exact hab _ (by omega)

lemma agree_iterate {α : Cantor} (h : α ∈ dom) (n m' : ℕ) :
    ∃ m, ∀ β, (∀ i < m, β i = α i) → ∀ i < m', (step^[n] β) i = (step^[n] α) i := by
  induction n generalizing α with
  | zero => exact ⟨m', fun β hb => hb⟩
  | succ n ih =>
    obtain ⟨m1, hm1⟩ := ih (step_mem_dom h)
    refine ⟨firstOne α + 2 + m1, fun β hb => ?_⟩
    simp only [Function.iterate_succ_apply]
    exact hm1 _ (agree_step (exists_of_mem_dom h) hb)

lemma finitelyDetermined (α : Cantor) (hα : α ∈ dom) (n : ℕ) :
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
def witness0 (m : ℕ) : Cantor := fun i => if i < m then false else if i = m + 1 then false else true

/-- See `witness0`. -/
def witness1 (m : ℕ) : Cantor := fun i => if i < m then false else true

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

/-- The process as a partial tossing process. Measure preservation is the paper's
claim; it is not proved here. -/
noncomputable def process : PartialTossingProcess where
  dom := dom
  toFun := T
  measurableSet_preimage := sorry
  measure_preimage := sorry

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
def EquivModNull (T : Cantor → Cantor) (T' : PartialTossingProcess) : Prop :=
  ∀ᵐ α ∂Pr, α ∈ T'.dom ∧ T'.toFun α = T α

/-- **Lemma 4.** There is a tossing process that is not equivalent modulo `𝒩` to any
continuous partial tossing process. The paper's proof is in its appendix; it is not
formalized here. -/
theorem lemma4 : ∃ T, IsTossingProcess T ∧
    ∀ T' : PartialTossingProcess, ContinuousOn T'.toFun T'.dom → ¬ EquivModNull T T' := sorry

lemma isClosed_interval (x : List Bool) : IsClosed (interval x) := by
  have : interval x = ⋂ i ∈ Finset.range x.length, {α : Cantor | α i = x.getD i false} := by
    ext α
    simp only [interval, IsPrefix, mem_iInter, Finset.mem_range]
    refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact h hi
    · have := h hi; rwa [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

/-- The prefix of length `n` of `α`. -/
def take (α : Cantor) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => α i

lemma mem_interval_take (α : Cantor) (n : ℕ) : α ∈ interval (take α n) :=
  fun i hi => by simp [take]

/-- **Lemma 5**, for total processes: every continuous tossing process is surjective. -/
theorem lemma5 {T : Cantor → Cantor} (hT : IsTossingProcess T) (hc : Continuous T) :
    Function.Surjective T := by
  intro β
  let t : ℕ → Set Cantor := fun n => T ⁻¹' interval (take β n)
  have hne : ∀ n, (t n).Nonempty := fun n => by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := Pr) ?_
    rw [hT.measure_preimage (measurableSet_interval _).nullMeasurableSet, pr_interval]
    simp
  have hcl : ∀ n, IsClosed (t n) := fun n => (isClosed_interval _).preimage hc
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

lemma pr_singleton (z : Cantor) : Pr {z} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2
    (by norm_num : (2⁻¹ : ENNReal) < 1)) fun n => ?_) bot_le
  calc Pr {z} ≤ Pr (interval (take z n)) :=
        measure_mono (singleton_subset_iff.2 (mem_interval_take z n))
    _ = 2⁻¹ ^ n := by rw [pr_interval]; simp [take]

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
def IsFSigma (s : Set Cantor) : Prop := ∃ t : ℕ → Set Cantor, (∀ n, IsClosed (t n)) ∧ s = ⋃ n, t n

/-- `T'` is almost continuous: every `T'⁻¹(I_x)` is `Δ⁰₂`, both `G_δ` and `F_σ`. -/
def PartialTossingProcess.AlmostContinuous (T : PartialTossingProcess) : Prop :=
  ∀ x, IsGδ (T.dom ∩ T.toFun ⁻¹' interval x) ∧ IsFSigma (T.dom ∩ T.toFun ⁻¹' interval x)

/-- Every tossing process is equivalent modulo `𝒩` to an almost continuous partial one.
Stated in the text before Theorem 6; not formalized here. -/
theorem exists_almostContinuous {T : Cantor → Cantor} (hT : IsTossingProcess T) :
    ∃ T' : PartialTossingProcess, T'.AlmostContinuous ∧ EquivModNull T T' := sorry


/-! ### Prefix codes and Theorem 6 -/

/-- A binary prefix code: a nonempty set of pairwise prefix-incomparable finite strings. -/
def IsPrefixCode (P : Set (List Bool)) : Prop :=
  P.Nonempty ∧ ∀ x ∈ P, ∀ y ∈ P, x <+: y → x = y

/-- `P` is exhaustive if every `α ∈ 2^ω` has a prefix in `P`. -/
def Exhaustive (P : Set (List Bool)) : Prop := ∀ α, ∃ x ∈ P, IsPrefix x α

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
  ∀ Q, IsPrefixCode Q → SLCL.Toss.Exhaustive Q → SLCL.Toss.Exhaustive (⋃ x ∈ Q, P x)

/-- `⋃_{y ∈ Q} I_y`. -/
def codeSet (Q : Set (List Bool)) : Set Cantor := ⋃ y ∈ Q, interval y

/-- Condition (i) of Theorem 6, read on `dom T`: for `α ∈ dom T`, `x ≺ Tα` iff
`y ≺ α` for some `y ∈ Q`. -/
def Codes (T : PartialTossingProcess) (x : List Bool) (Q : Set (List Bool)) : Prop :=
  ∀ α ∈ T.dom, IsPrefix x (T.toFun α) ↔ α ∈ codeSet Q

/-- Read literally, (i) says `T⁻¹(I_x) = ⋃_{y ∈ P_x} I_y`. With `P_ε = {ε}` this forces
`dom T = 2^ω`, so the literal reading admits no properly partial `T`; `Codes` reads (i)
on `dom T` instead. -/
theorem theorem6_literal_forces_total (T : PartialTossingProcess)
    {P : List Bool → Set (List Bool)} (hP : IsCodingFunction P)
    (h : T.dom ∩ T.toFun ⁻¹' interval [] = codeSet (P [])) : T.dom = univ := by
  have hI : ∀ α, α ∈ interval [] := fun α i hi => absurd hi (by simp)
  have : codeSet (P []) = univ := by
    rw [hP.nil]
    ext α
    simp only [codeSet, mem_singleton_iff, iUnion_iUnion_eq_left, mem_univ, iff_true]
    exact hI α
  rw [this] at h
  exact eq_univ_of_forall fun α => (h.symm ▸ mem_univ α : α ∈ T.dom ∩ _).1

/-- **Theorem 6.** For every continuous partial tossing process `T` there is a unique
coding function satisfying (i) (on `dom T`), (ii) and (iii). The paper's proof is in
its appendix; it is not formalized here. -/
theorem theorem6 (T : PartialTossingProcess) (hT : ContinuousOn T.toFun T.dom) :
    ∃! P : List Bool → Set (List Bool), IsCodingFunction P ∧ ∀ x,
      Codes T x (P x) ∧
      (∀ Q, IsPrefixCode Q → Codes T x Q → CodeLE Q (P x) → Q = P x) ∧
      Pr (codeSet (P x)) = 2⁻¹ ^ x.length := sorry

/-- **Theorem 6**, total case: the coding function of a continuous total tossing
process is exhaustive. -/
theorem theorem6_exhaustive {T : Cantor → Cantor} (hT : IsTossingProcess T) (hc : Continuous T)
    {P : List Bool → Set (List Bool)} (hP : IsCodingFunction P)
    (hi : ∀ x, Codes (PartialTossingProcess.ofTotal T hT) x (P x)) :
    IsCodingFunction.Exhaustive P := sorry

/-- **Theorem 6**, converse: every coding function satisfying (iii) arises from a
continuous partial or total tossing process. -/
theorem theorem6_converse {P : List Bool → Set (List Bool)} (hP : IsCodingFunction P)
    (h3 : ∀ x, Pr (codeSet (P x)) = 2⁻¹ ^ x.length) :
    ∃ T : PartialTossingProcess, ContinuousOn T.toFun T.dom ∧ ∀ x, Codes T x (P x) := sorry

/-! ### §III.B Tree processes -/

/-- A labeled tree `t : 2* → ω` with no repetition of labels along any path. -/
structure LabeledTree where
  /-- The label of each node. -/
  label : List Bool → ℕ
  noRepeat : ∀ x y, x <+: y → x ≠ y → label x ≠ label y

namespace LabeledTree

variable (t : LabeledTree)

/-- `β₀β₁⋯βₙ₋₁`, the first `n` output bits on input `α`. -/
def outPrefix (α : Cantor) : ℕ → List Bool
  | 0 => []
  | n + 1 => outPrefix α n ++ [α (t.label (outPrefix α n))]

/-- The tree process: `T(α) = β₀β₁β₂⋯` with `βₙ = α_{t(β₀⋯βₙ₋₁)}`. -/
def process (α : Cantor) : Cantor := fun n => α (t.label (t.outPrefix α n))

lemma outPrefix_eq_take {x : List Bool} {α : Cantor} {i : ℕ} (hi : i ≤ x.length)
    (h : ∀ j (hj : j < i), t.process α j = x[j]'(by omega)) : t.outPrefix α i = x.take i := by
  induction i with
  | zero => simp [outPrefix]
  | succ i ih =>
    rw [outPrefix, ih (by omega) fun j hj => h j (by omega)]
    have := h i (by omega)
    rw [process, ih (by omega) fun j hj => h j (by omega)] at this
    rw [this, List.take_concat_get' x i (by omega)]

/-- `x ≺ T(α)` iff `α` has the bits of `x` at the nodes `t(x₀⋯xᵢ₋₁)`. -/
lemma prefix_process_iff (x : List Bool) (α : Cantor) :
    IsPrefix x (t.process α) ↔ ∀ i (h : i < x.length), α (t.label (x.take i)) = x[i] := by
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

lemma length_outPrefix (α : Cantor) (n : ℕ) : (t.outPrefix α n).length = n := by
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
  have : {α | IsPrefix x (t.process α)} =
      {α | ∀ i (h : i < x.length), α (t.label (x.take i)) = x[i]} := by
    ext α; exact t.prefix_process_iff x α
  rw [this]
  exact pr_pattern x _ (t.injOn_label_take x)

end LabeledTree

end SLCL.Toss
