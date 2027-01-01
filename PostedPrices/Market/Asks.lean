/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF
public import PostedPrices.Market.Basic

/-!
# From individual asks to posted prices

Sellers of each good form the interval `[0, 1]` with Lebesgue measure. Let `F_j(y)` be
the mass asking at most `y`. For `0 < x ≤ 1`, the posted price `P_j(x)` is the least
admissible price `y` with `F_j(y) ≥ x`. The schedule has the same distribution as the
individual asks, as in equation (1). Changing asks on a null set leaves it unchanged.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- The sellers of one good, indexed by `[0, 1]` with Lebesgue measure. -/
abbrev Firm : Type := unitInterval

/-- An almost everywhere measurable ask profile with an admissible ask for every seller. -/
structure AskProfile (g : PriceBounds) where
  /-- The ask of each seller. -/
  toFun : Firm → ℝ
  aemeasurable' : AEMeasurable toFun volume
  mem' : ∀ i, toFun i ∈ g.A

variable {g : PriceBounds}

namespace AskProfile

instance : CoeFun (AskProfile g) fun _ ↦ Firm → ℝ := ⟨toFun⟩

@[ext] lemma ext {a a' : AskProfile g} (h : ∀ i, a i = a' i) : a = a' := by
  cases a; cases a'; congr; exact funext h

variable (a : AskProfile g)

lemma aemeasurable : AEMeasurable a volume := a.aemeasurable'
lemma mem (i : Firm) : a i ∈ g.A := a.mem' i

/-- All sellers ask the same price. -/
def const (p : ℝ) (hp : p ∈ g.A) : AskProfile g := ⟨fun _ ↦ p, aemeasurable_const, fun _ ↦ hp⟩

@[simp] lemma const_apply {p : ℝ} (hp : p ∈ g.A) (i : Firm) : const p hp i = p := rfl

/-- Supply `F_j(y)` computed from individual asks. Count the mass of firms whose ask is no
greater than `y`. -/
def supply (y : ℝ) : ℝ := volume.real {i : Firm | a i ≤ y}

/-- The distribution of asks. -/
def law : Measure ℝ := volume.map a

instance : IsProbabilityMeasure a.law :=
  (Measure.isProbabilityMeasure_map_iff a.aemeasurable).2 inferInstance

lemma law_real {s : Set ℝ} (hs : MeasurableSet s) : a.law.real s = volume.real (a ⁻¹' s) := by
  simp only [law, measureReal_def, Measure.map_apply_of_aemeasurable a.aemeasurable hs]

lemma supply_eq_cdf (y : ℝ) : a.supply y = ProbabilityTheory.cdf a.law y := by
  rw [ProbabilityTheory.cdf_eq_real, a.law_real measurableSet_Iic]; rfl

lemma supply_mono : Monotone a.supply := by
  intro x y h
  rw [supply_eq_cdf, supply_eq_cdf]
  exact ProbabilityTheory.monotone_cdf _ h

lemma supply_nonneg (y : ℝ) : 0 ≤ a.supply y := measureReal_nonneg
lemma supply_le_one (y : ℝ) : a.supply y ≤ 1 := measureReal_le_one

lemma supply_abar {y : ℝ} (hy : g.abar ≤ y) : a.supply y = 1 := by
  have : {i : Firm | a i ≤ y} = univ := eq_univ_of_forall fun i ↦ (a.mem i).2.trans hy
  rw [supply, this, probReal_univ]

lemma supply_eq_zero {y : ℝ} (hy : y < g.k) : a.supply y = 0 := by
  have : {i : Firm | a i ≤ y} = ∅ :=
    eq_empty_of_forall_notMem fun i hi ↦ absurd (hy.trans_le (a.mem i).1) (not_lt.2 hi)
  rw [supply, this, measureReal_empty]

lemma le_supply_of_forall_gt {z y : ℝ} (h : ∀ y' > y, z ≤ a.supply y') : z ≤ a.supply y := by
  have h1 : Tendsto a.supply (𝓝[>] y) (𝓝 (a.supply y)) := by
    have := (ProbabilityTheory.cdf a.law).right_continuous y
    have h2 := this.mono_left (nhdsWithin_mono y Ioi_subset_Ici_self)
    rw [supply_eq_cdf]
    exact h2.congr fun z ↦ (a.supply_eq_cdf z).symm
  exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with y' hy' using h y' hy')

/-- The quantile function of the asks, before bundling it as an element of `𝒫_j`. -/
def postedFun (x : ℝ) : ℝ := sInf {y : ℝ | y ∈ g.A ∧ min x 1 ≤ a.supply y}

lemma postedSet_nonempty (x : ℝ) : {y : ℝ | y ∈ g.A ∧ min x 1 ≤ a.supply y}.Nonempty :=
  ⟨g.abar, g.abar_mem, by rw [a.supply_abar le_rfl]; exact min_le_right _ _⟩

lemma postedSet_bddBelow (x : ℝ) : BddBelow {y : ℝ | y ∈ g.A ∧ min x 1 ≤ a.supply y} :=
  ⟨g.k, fun _ hy ↦ hy.1.1⟩

/-- The infimum in the definition of posted prices is a minimum. -/
lemma postedFun_mem (x : ℝ) : a.postedFun x ∈ {y : ℝ | y ∈ g.A ∧ min x 1 ≤ a.supply y} := by
  have hne := a.postedSet_nonempty x
  have hbd := a.postedSet_bddBelow x
  refine ⟨⟨le_csInf hne fun y hy ↦ hy.1.1,
    (csInf_le hbd ⟨g.abar_mem, by rw [a.supply_abar le_rfl]; exact min_le_right _ _⟩)⟩, ?_⟩
  refine a.le_supply_of_forall_gt fun y' hy' ↦ ?_
  obtain ⟨y, hy, hyy'⟩ := exists_lt_of_csInf_lt hne hy'
  exact hy.2.trans (a.supply_mono hyy'.le)

lemma postedFun_le_iff {x y : ℝ} (hy : y ∈ g.A) : a.postedFun x ≤ y ↔ min x 1 ≤ a.supply y :=
  ⟨fun h ↦ (a.postedFun_mem x).2.trans (a.supply_mono h),
    fun h ↦ csInf_le (a.postedSet_bddBelow x) ⟨hy, h⟩⟩

/-- The posted prices `P_j(x) = min {y ∈ A_j : F_j(y) ≥ x}` that belong to a profile of asks. -/
def posted : PostedPrice g where
  toFun := a.postedFun
  mono' := by
    intro x x' h
    rw [a.postedFun_le_iff (a.postedFun_mem x').1]
    exact (min_le_min_right 1 h).trans (a.postedFun_mem x').2
  leftCts' := by
    intro x
    have hmono : ∀ x' ≤ x, a.postedFun x' ≤ a.postedFun x := fun x' h ↦ by
      rw [a.postedFun_le_iff (a.postedFun_mem x).1]
      exact (min_le_min_right 1 h).trans (a.postedFun_mem x).2
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rcases lt_or_ge c g.k with hck | hck
      · exact Eventually.of_forall fun x' ↦ hck.trans_le (a.postedFun_mem x').1.1
      · have hcA : c ∈ g.A := ⟨hck, hc.le.trans (a.postedFun_mem x).1.2⟩
        have h1 : a.supply c < min x 1 := by
          rw [← not_le, ← a.postedFun_le_iff hcA, not_le]; exact hc
        have h2 : ∀ᶠ x' in 𝓝 x, a.supply c < min x' 1 :=
          (continuous_id.min continuous_const).continuousAt.eventually (lt_mem_nhds h1)
        filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with x' hx'
        rwa [← not_le, a.postedFun_le_iff hcA, not_le]
    · filter_upwards [self_mem_nhdsWithin] with x' hx' using (hmono x' hx').trans_lt hc
  mem' := fun x ↦ (a.postedFun_mem x).1
  eq_low' := by
    intro x hx
    refine le_antisymm ?_ (a.postedFun_mem x).1.1
    rw [a.postedFun_le_iff g.k_mem]
    exact ((min_le_left _ _).trans hx).trans (a.supply_nonneg _)
  eq_high' := by
    intro x hx
    simp only [postedFun, min_eq_right hx, min_self]

/-- The defining property of the quantile function: `P_j(x) ≤ y` if and only if `x ≤ F_j(y)`. -/
lemma posted_le_iff {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ g.A) :
    a.posted x ≤ y ↔ x ≤ a.supply y := by
  have := a.postedFun_le_iff (x := x) hy
  rwa [min_eq_left hx.2] at this

/-- The posted prices are the minimum in the paper's definition of `P_j`. -/
lemma posted_isLeast {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IsLeast {y : ℝ | y ∈ g.A ∧ x ≤ a.supply y} (a.posted x) := by
  have h := a.postedFun_mem x
  rw [min_eq_left hx.2] at h
  exact ⟨h, fun y hy ↦ (a.posted_le_iff hx hy.1).2 hy.2⟩

/-- The amounts on offer computed from asks and from posted prices agree. -/
lemma supply_posted (y : ℝ) : a.posted.supply y = a.supply y := by
  rcases lt_or_ge y g.k with h1 | h1
  · rw [a.supply_eq_zero h1, PostedPrice.supply]
    have : {x ∈ Ioc (0 : ℝ) 1 | a.posted x ≤ y} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        absurd (h1.trans_le (a.posted.k_le x)) (not_lt.2 hx.2)
    rw [this, measureReal_empty]
  rcases lt_or_ge g.abar y with h2 | h2
  · rw [a.supply_abar h2.le]
    refine le_antisymm (PostedPrice.supply_le_one _ _) ?_
    rw [PostedPrice.le_supply_iff _ ⟨one_pos, le_rfl⟩]
    exact (a.posted.le_abar 1).trans h2.le
  have key : ∀ z ∈ Ioc (0 : ℝ) 1, z ≤ a.posted.supply y ↔ z ≤ a.supply y := fun z hz ↦ by
    rw [PostedPrice.le_supply_iff _ hz, a.posted_le_iff hz ⟨h1, h2⟩]
  apply le_antisymm
  · rcases (a.posted.supply_nonneg y).eq_or_lt with h | h
    · rw [← h]; exact a.supply_nonneg y
    · exact (key _ ⟨h, a.posted.supply_le_one y⟩).1 le_rfl
  · rcases (a.supply_nonneg y).eq_or_lt with h | h
    · rw [← h]; exact a.posted.supply_nonneg y
    · exact (key _ ⟨h, a.supply_le_one y⟩).2 le_rfl

lemma map_posted : (volume.restrict (Ioc (0 : ℝ) 1)).map a.posted = a.law := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := volume.restrict (Ioc (0 : ℝ) 1))
    a.posted.measurable.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  have h1 := a.supply_posted y
  rw [Measure.map_apply a.posted.measurable measurableSet_Iic,
    Measure.restrict_apply (a.posted.measurable measurableSet_Iic), law,
    Measure.map_apply_of_aemeasurable a.aemeasurable measurableSet_Iic]
  have h2 : (a.posted ⁻¹' Iic y ∩ Ioc (0 : ℝ) 1) = {x ∈ Ioc (0 : ℝ) 1 | a.posted x ≤ y} := by
    ext x; exact and_comm
  rw [h2]
  have h3 : volume {x ∈ Ioc (0 : ℝ) 1 | a.posted x ≤ y} ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1)
  exact (ENNReal.toReal_eq_toReal_iff' h3 (measure_ne_top _ _)).1 h1

/-- Equation (1): posted prices have the same distribution as asks. -/
theorem integral_posted {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in Ioc (0 : ℝ) 1, f (a.posted x) = ∫ i : Firm, f (a i) := by
  rw [← integral_map a.posted.measurable.aemeasurable hf.aestronglyMeasurable, a.map_posted, law,
    integral_map a.aemeasurable hf.aestronglyMeasurable]

/-- The measure of the sellers that ask less than `y`. -/
lemma supplyBelow_posted (y : ℝ) : a.posted.supplyBelow y = volume.real {i : Firm | a i < y} := by
  have h1 := congrArg (fun μ ↦ μ.real (Iio y)) a.map_posted
  simp only [a.law_real measurableSet_Iio] at h1
  rw [measureReal_def, Measure.map_apply a.posted.measurable measurableSet_Iio,
    Measure.restrict_apply (a.posted.measurable measurableSet_Iio)] at h1
  rw [PostedPrice.supplyBelow, measureReal_def]
  have h2 : (a.posted ⁻¹' Iio y ∩ Ioc (0 : ℝ) 1) = {x ∈ Ioc (0 : ℝ) 1 | a.posted x < y} := by
    ext x; exact and_comm
  rw [h2] at h1
  exact h1

/-- If almost all sellers ask the same price, posted prices are uniform. -/
lemma posted_eq_uniform {p : ℝ} (hp : p ∈ g.A) (h : ∀ᵐ i : Firm, a i = p) :
    a.posted = PostedPrice.uniform p hp := by
  refine PostedPrice.ext_Ioc fun x hx ↦ ?_
  rw [PostedPrice.uniform_apply hp hx]
  have h1 : a.supply p = 1 := by
    rw [supply, ← probReal_univ (μ := (volume : Measure Firm))]
    refine measureReal_congr ?_
    filter_upwards [h] with i hi
    exact ⟨fun _ ↦ trivial, fun _ ↦ hi.le⟩
  refine le_antisymm ((a.posted_le_iff hx hp).2 (h1 ▸ hx.2)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h2 := (a.posted_le_iff hx (a.posted.mem x)).1 le_rfl
  have h3 : a.supply (a.posted x) = 0 := by
    rw [supply, ← measureReal_empty (μ := (volume : Measure Firm))]
    refine measureReal_congr ?_
    filter_upwards [h] with i hi
    refine ⟨fun h4 ↦ ?_, fun h4 ↦ absurd h4 (notMem_empty i)⟩
    have h5 : a i ≤ a.posted x := h4
    rw [hi] at h5
    exact absurd hlt (not_lt.2 h5)
  rw [h3] at h2
  exact absurd hx.1 (not_lt.2 h2)

/-- Conversely, if posted prices are uniform, almost all sellers ask the same price. -/
lemma ae_eq_of_posted_eq_uniform {p : ℝ} (hp : p ∈ g.A)
    (h : a.posted = PostedPrice.uniform p hp) : ∀ᵐ i : Firm, a i = p := by
  have h1 : volume.real {i : Firm | a i < p} = 0 := by
    rw [← supplyBelow_posted, h, supplyBelow_uniform hp le_rfl]
  have h2 : volume.real {i : Firm | a i ≤ p} = 1 := by
    have h3 := a.supply_posted p
    rw [h, supply_uniform_self] at h3
    exact h3.symm
  have h3 : ∀ᵐ i : Firm, ¬ a i < p :=
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1)
  have h4 : ∀ᵐ i : Firm, a i ≤ p := by
    refine (prob_compl_eq_zero_iff₀ (a.aemeasurable.nullMeasurableSet_preimage
      measurableSet_Iic)).2 ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact (congrArg ENNReal.ofReal h2).trans ENNReal.ofReal_one
  filter_upwards [h3, h4] with i h5 h6 using le_antisymm h6 (not_lt.1 h5)

lemma posted_const {p : ℝ} (hp : p ∈ g.A) : (const p hp).posted = PostedPrice.uniform p hp :=
  posted_eq_uniform _ hp (Eventually.of_forall fun _ ↦ rfl)

variable (v : ValueCurve)

lemma aemeasurable_share (P : PostedPrice g) (v : ValueCurve) :
    AEMeasurable (fun i ↦ share (a i) P v) volume :=
  (share_antitone P v).measurable.comp_aemeasurable a.aemeasurable

lemma integrable_share (P : PostedPrice g) (v : ValueCurve) :
    Integrable (fun i ↦ share (a i) P v) volume :=
  Integrable.of_bound (a.aemeasurable_share P v).aestronglyMeasurable 1
    (Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg _ _ _)]; exact share_le_one _ _ _)

/-- The shares that sellers sell add up to total sales. -/
theorem integral_share : ∫ i : Firm, share (a i) a.posted v = sales a.posted v := by
  set m := marginalValue a.posted v with hm
  have h1 : ∀ i, share (a i) a.posted v =
      (Iio m).indicator (fun _ ↦ (1 : ℝ)) (a i) +
        ({m} : Set ℝ).indicator (fun _ ↦ tieShare a.posted v) (a i) := by
    intro i
    rcases lt_trichotomy (a i) m with h | h | h
    · rw [share_of_lt h, indicator_of_mem (show a i ∈ Iio m from h),
        indicator_of_notMem (fun h' ↦ h.ne h'), add_zero]
    · rw [share_of_eq h, indicator_of_notMem (fun h' : a i < m ↦ h'.ne h),
        indicator_of_mem (show a i ∈ ({m} : Set ℝ) from h), zero_add]
    · rw [share_of_gt h, indicator_of_notMem (fun h' : a i < m ↦ h.not_gt h'),
        indicator_of_notMem (fun h' ↦ h.ne' h'), add_zero]
  have hf1 : Measurable ((Iio m).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iio
  have hf2 : Measurable (({m} : Set ℝ).indicator (fun _ ↦ tieShare a.posted v)) :=
    measurable_const.indicator (measurableSet_singleton m)
  have e1 : ∫ i, (Iio m).indicator (fun _ ↦ (1 : ℝ)) (a i) = a.posted.supplyBelow m := by
    rw [← integral_map (f := (Iio m).indicator (fun _ ↦ (1 : ℝ))) a.aemeasurable
      hf1.aestronglyMeasurable, integral_indicator_const _ measurableSet_Iio,
      supplyBelow_posted, smul_eq_mul, mul_one]
    exact a.law_real measurableSet_Iio
  have e2 : ∫ i, ({m} : Set ℝ).indicator (fun _ ↦ tieShare a.posted v) (a i) =
      tieShare a.posted v * (a.posted.supply m - a.posted.supplyBelow m) := by
    rw [← integral_map (f := ({m} : Set ℝ).indicator (fun _ ↦ tieShare a.posted v)) a.aemeasurable
      hf2.aestronglyMeasurable, integral_indicator_const _ (measurableSet_singleton m)]
    have h2 : (volume.map a).real {m} = a.posted.supply m - a.posted.supplyBelow m := by
      have h3 : a.law.real (Iic m) = a.law.real (Iio m) + a.law.real {m} := by
        rw [← measureReal_union (by simp) (measurableSet_singleton m), Iio_union_right]
      rw [a.law_real measurableSet_Iic, a.law_real measurableSet_Iio] at h3
      rw [supply_posted, supplyBelow_posted]
      change a.supply m = _ at h3
      change a.law.real {m} = _
      rw [h3]
      exact (add_sub_cancel_left _ _).symm
    rw [h2, smul_eq_mul, mul_comm]
  have hi1 : Integrable (fun i ↦ (Iio m).indicator (fun _ ↦ (1 : ℝ)) (a i)) volume :=
    Integrable.of_bound (hf1.comp_aemeasurable a.aemeasurable).aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ by
        unfold indicator; split_ifs <;> simp)
  have hi2 : Integrable (fun i ↦ ({m} : Set ℝ).indicator (fun _ ↦ tieShare a.posted v) (a i))
      volume :=
    Integrable.of_bound (hf2.comp_aemeasurable a.aemeasurable).aestronglyMeasurable
      |tieShare a.posted v| (Eventually.of_forall fun i ↦ by
        unfold indicator; split_ifs <;> simp)
  rw [integral_congr_ae (Eventually.of_forall h1), integral_add hi1 hi2, e1, e2]
  exact supplyBelow_add_tieShare_mul a.posted v

/-- The amount of the good that is left unsold is the integral of the shares left unsold. -/
lemma integral_one_sub_share :
    ∫ i : Firm, (1 - share (a i) a.posted v) = 1 - sales a.posted v := by
  rw [integral_sub (integrable_const _) (a.integrable_share _ _), integral_share]; simp

/-- Lemma 1(i), last part, in terms of asks. -/
theorem measure_lt_marginalValue_le :
    volume.real {i : Firm | a i < marginalValue a.posted v} ≤ sales a.posted v ∧
      sales a.posted v ≤ volume.real {i : Firm | a i ≤ marginalValue a.posted v} := by
  rw [← supplyBelow_posted]
  refine ⟨supplyBelow_marginalValue_le _ _, ?_⟩
  have := sales_le_supply_marginalValue a.posted v
  rwa [supply_posted] at this

end AskProfile

/-! ### Asks for given posted prices -/

/-- An ask profile inducing the given posted prices. Each seller indexed by `x > 0` asks the
price of unit `x`. -/
def AskProfile.ofPosted {g : PriceBounds} (P : PostedPrice g) : AskProfile g where
  toFun i := if (i : ℝ) = 0 then P 1 else P i
  aemeasurable' := (Measurable.ite (measurable_subtype_coe (measurableSet_singleton (0 : ℝ)))
    measurable_const (P.mono.measurable.comp measurable_subtype_coe)).aemeasurable
  mem' i := by split_ifs <;> exact P.mem _

lemma AskProfile.exists_ofPosted_eq {g : PriceBounds} (i : Firm) :
    ∃ x ∈ Ioc (0 : ℝ) 1, ∀ P : PostedPrice g, AskProfile.ofPosted P i = P x := by
  by_cases h : (i : ℝ) = 0
  · exact ⟨1, ⟨one_pos, le_rfl⟩, fun _ ↦ ite_eq_left h⟩
  · exact ⟨i, ⟨lt_of_le_of_ne i.2.1 (Ne.symm h), i.2.2⟩, fun _ ↦ ite_eq_right h⟩

lemma AskProfile.supply_ofPosted {g : PriceBounds} (P : PostedPrice g) (y : ℝ) :
    (AskProfile.ofPosted P).supply y = P.supply y := by
  have h0 : ∀ᵐ i : Firm, (i : ℝ) ≠ 0 := by
    have : ({0} : Set Firm)ᶜ ∈ ae (volume : Measure Firm) := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton _
    filter_upwards [this] with i hi h
    exact hi (Subtype.ext h)
  have h1 : (AskProfile.ofPosted P).supply y = volume.real {i : Firm | P i ≤ y} := by
    refine measureReal_congr ?_
    filter_upwards [h0] with i hi
    have h : AskProfile.ofPosted P i = P i := ite_eq_right hi
    change AskProfile.ofPosted P i ≤ y ↔ P i ≤ y
    rw [h]
  rw [h1, PostedPrice.supply]
  have hm : MeasurableSet {x : ℝ | P x ≤ y} := measurableSet_le P.mono.measurable measurable_const
  have h2 := (unitInterval.measurePreserving_coe).measureReal_preimage hm.nullMeasurableSet
  refine h2.trans ?_
  rw [measureReal_restrict_apply hm]
  refine measureReal_congr ?_
  have h3 : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h3] with x hx
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc]
  exact ⟨fun h ↦ ⟨⟨lt_of_le_of_ne h.2.1 (Ne.symm hx), h.2.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.1.le, h.1.2⟩⟩

@[simp] lemma AskProfile.posted_ofPosted {g : PriceBounds} (P : PostedPrice g) :
    (AskProfile.ofPosted P).posted = P := by
  refine PostedPrice.ext_Ioc fun x hx ↦ le_antisymm ?_ ?_
  · rw [AskProfile.posted_le_iff _ hx (P.mem x), AskProfile.supply_ofPosted, P.le_supply_iff hx]
  · have h := ((AskProfile.ofPosted P).posted_isLeast hx).1.2
    rwa [AskProfile.supply_ofPosted, P.le_supply_iff hx] at h

/-- Asks that agree for almost all sellers lead to the same posted prices. -/
lemma AskProfile.posted_congr {g : PriceBounds} {a a' : AskProfile g}
    (h : ∀ᵐ i : Firm, a i = a' i) : a.posted = a'.posted := by
  refine PostedPrice.ext_Ioc fun x hx ↦ ?_
  have h1 : a.supply = a'.supply := by
    funext y
    have : {i : Firm | a i ≤ y} =ᵐ[volume] {i : Firm | a' i ≤ y} := by
      refine eventuallyEqSet_iff.2 (h.mono fun i hi ↦ ?_)
      rw [mem_ofPred_eq, mem_ofPred_eq, hi]
    exact measureReal_congr this
  have h2 := a.posted_isLeast hx
  rw [h1] at h2
  exact h2.unique (a'.posted_isLeast hx)

end PostedPrices
