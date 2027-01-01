/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Problem

/-!
# Two-state beliefs and constant rules

`twoPoint ε x y` mixes point masses at `x` and `y` with weights `ε` and `1 - ε` for `ε ∈ [0, 1]`.
`RepeatedProblem.value_twoPoint` evaluates expected discounted profit under this belief.
`RepeatedProblem.isOptimal_const` gives a sufficient condition for a constant rule to be
optimal. The remaining bounds control discounted sums in examples.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Two states -/

section TwoPoint

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ε : ℝ}

/-- For `ε ∈ [0, 1]`, the mixture of point masses at `x` and `y` with weights `ε` and `1 - ε`. -/
def twoPoint (ε : ℝ) (x y : X) : Measure X :=
  ENNReal.ofReal ε • Measure.dirac x + ENNReal.ofReal (1 - ε) • Measure.dirac y

lemma isProbabilityMeasure_twoPoint (hε : ε ∈ Icc (0 : ℝ) 1) (x y : X) :
    IsProbabilityMeasure (twoPoint ε x y) := by
  refine ⟨?_⟩
  simp only [twoPoint, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hε.1 (sub_nonneg.2 hε.2), add_sub_cancel, ENNReal.ofReal_one]

lemma aemeasurable_twoPoint [MeasurableSingletonClass X] (f : X → Y) (x y : X) :
    AEMeasurable f (twoPoint ε x y) :=
  (aemeasurable_dirac.smul_measure _).add_measure (aemeasurable_dirac.smul_measure _)

lemma twoPoint_apply [MeasurableSingletonClass X] (x y : X) (s : Set X) : twoPoint ε x y s =
    ENNReal.ofReal ε * s.indicator 1 x + ENNReal.ofReal (1 - ε) * s.indicator 1 y := by
  simp [twoPoint, add_apply, smul_apply]

lemma twoPoint_real [MeasurableSingletonClass X] (hε : ε ∈ Icc (0 : ℝ) 1) (x y : X) (s : Set X) :
    (twoPoint ε x y).real s = ε * s.indicator 1 x + (1 - ε) * s.indicator 1 y := by
  have h : ∀ z, s.indicator (1 : X → ℝ≥0∞) z ≠ ⊤ := fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]
  have h' : ∀ z, (s.indicator (1 : X → ℝ≥0∞) z).toReal = s.indicator (1 : X → ℝ) z := fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]
  rw [measureReal_def, twoPoint_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε.1, ENNReal.toReal_ofReal (sub_nonneg.2 hε.2), h', h']

lemma map_twoPoint [MeasurableSingletonClass X] (f : X → Y) (x y : X) :
    (twoPoint ε x y).map f = twoPoint ε (f x) (f y) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_twoPoint f x y) hs, twoPoint_apply]
  simp only [twoPoint, add_apply, smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul]
  rfl

lemma integral_twoPoint (hε : ε ∈ Icc (0 : ℝ) 1) (x y : X) {f : X → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(twoPoint ε x y) = ε * f x + (1 - ε) * f y := by
  have hi : ∀ x, Integrable f (Measure.dirac x) := fun x ↦
    (integrable_dirac' hf.stronglyMeasurable (by simp))
  rw [twoPoint, integral_add_measure ((hi x).smul_measure ENNReal.ofReal_ne_top)
    ((hi y).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal hε.1, ENNReal.toReal_ofReal (sub_nonneg.2 hε.2), smul_eq_mul, smul_eq_mul]

lemma ae_twoPoint [MeasurableSingletonClass X] {p : X → Prop} {x y : X} (hx : p x) (hy : p y) :
    ∀ᵐ z ∂(twoPoint ε x y), p z := by
  rw [ae_iff, twoPoint_apply]
  simp [hx, hy]

lemma mem_or_mem_of_twoPoint_ne_zero [MeasurableSingletonClass X] {x y : X} {s : Set X}
    (h : twoPoint ε x y s ≠ 0) : x ∈ s ∨ y ∈ s := by
  by_contra hcon
  push Not at hcon
  exact h (by rw [twoPoint_apply, indicator_of_notMem hcon.1, indicator_of_notMem hcon.2]; simp)

end TwoPoint

namespace RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}
  {D : RepeatedProblem S Ω Obs} {β ε : ℝ}

/-- If both states in the mixture yield history `h`, the continuation value is the original
weighted average of the two discounted payoffs. -/
lemma value_twoPoint [MeasurableSingletonClass Ω] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε : ε ∈ Icc (0 : ℝ) 1) {φ : Rule S Obs} (ψ : Rule S Obs) {h : List (A × Obs)} {ω₀ ω₁ : Ω}
    (hω₀ : ω₀ ∈ D.event φ h) (hω₁ : ω₁ ∈ D.event φ h) :
    D.value (twoPoint ε ω₀ ω₁) β φ ψ h =
      ε * D.payoff β ψ h ω₀ + (1 - ε) * D.payoff β ψ h ω₁ := by
  have := isProbabilityMeasure_twoPoint hε ω₀ ω₁
  have h2 : ∀ᵐ ω ∂(twoPoint ε ω₀ ω₁), ω ∈ D.event φ h := ae_twoPoint hω₀ hω₁
  have h3 : twoPoint ε ω₀ ω₁ (D.event φ h) = 1 := by
    rw [measure_eq_measure_of_null_sdiff (subset_univ _), measure_univ]
    rw [← compl_eq_univ_sdiff]; exact ae_iff.1 h2
  rw [value, ProbabilityTheory.cond, h3, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem h2,
    integral_twoPoint hε _ _ (measurable_payoff hβ0 hβ1 ψ h)]

/-- To take the action `p` in every period is optimal if, in almost every state of the world, no
other action brings more in any period. -/
theorem isOptimal_const (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsFiniteMeasure μ] {p : A}
    (hp : p ∈ S) (h : ∀ᵐ ω ∂μ, ∀ t, ∀ a ∈ S, D.profit t a ω ≤ D.profit t p ω) :
    D.IsOptimal μ β (Rule.const p hp) := by
  intro l hl ψ
  have : IsProbabilityMeasure (μ[|D.event (Rule.const p hp) l]) := cond_isProbabilityMeasure hl
  refine integral_mono_ae (integrable_payoff hβ0 hβ1 _ ψ l) (integrable_payoff hβ0 hβ1 _ _ l) ?_
  filter_upwards [cond_absolutelyContinuous.ae_le h] with ω hω
  exact (summable_payoff hβ0 hβ1 ψ l ω).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (hω _ _ (ψ.mem _)) (pow_nonneg hβ0 n))
    (summable_payoff hβ0 hβ1 _ l ω)

end RepeatedProblem

/-! ### Discounted sums -/

section Sums

variable {β : ℝ} {u : ℕ → ℝ}

/-- A bounded sequence has a discounted sum. -/
lemma summable_pow_mul (hβ0 : 0 ≤ β) (hβ1 : β < 1) {C : ℝ} (hu : ∀ t, |u t| ≤ C) :
    Summable fun t ↦ β ^ t * u t := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 n)]
  exact mul_le_mul_of_nonneg_left (hu n) (pow_nonneg hβ0 n)

/-- If profit is at most `c` in period `τ` and nonpositive in all other periods, discounted
profit is at most `β^τ c`. -/
lemma tsum_pow_mul_le (hβ0 : 0 ≤ β) (hu : Summable fun t ↦ β ^ t * u t) {τ : ℕ} {c : ℝ}
    (hτ : u τ ≤ c) (h : ∀ t, t ≠ τ → u t ≤ 0) : ∑' t, β ^ t * u t ≤ β ^ τ * c := by
  have h1 : ∑' t, β ^ t * u t ≤ ∑' t, if t = τ then β ^ τ * c else 0 := by
    refine hu.tsum_le_tsum (fun t ↦ ?_) (hasSum_ite_eq τ _).summable
    split_ifs with ht
    · rw [ht]; exact mul_le_mul_of_nonneg_left hτ (pow_nonneg hβ0 τ)
    · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0 t) (h t ht)
  rwa [tsum_ite_eq] at h1

/-- If profit is nonpositive before `τ` and at most `c` thereafter, discounted profit is at most
`β^τ c / (1 - β)`. -/
lemma tsum_pow_mul_le_div (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : Summable fun t ↦ β ^ t * u t) {τ : ℕ}
    {c : ℝ} (h : ∀ t < τ, u t ≤ 0) (h' : ∀ t, τ ≤ t → u t ≤ c) :
    ∑' t, β ^ t * u t ≤ β ^ τ * (c / (1 - β)) := by
  have h1 : Summable fun t ↦ β ^ (t + τ) * u (t + τ) := (summable_nat_add_iff τ).2 hu
  rw [← hu.sum_add_tsum_nat_add τ]
  have h2 : ∑ t ∈ Finset.range τ, β ^ t * u t ≤ 0 := Finset.sum_nonpos fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0 t) (h t (Finset.mem_range.1 ht))
  have h3 : ∑' t, β ^ (t + τ) * u (t + τ) ≤ ∑' t, β ^ t * (β ^ τ * c) := by
    refine h1.tsum_le_tsum (fun t ↦ ?_) ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h' _ (Nat.le_add_left _ _))
      (pow_nonneg hβ0 τ)) (pow_nonneg hβ0 t)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1] at h3
  calc _ ≤ 0 + (1 - β)⁻¹ * (β ^ τ * c) := add_le_add h2 h3
    _ = _ := by rw [zero_add, div_eq_mul_inv]; ring

end Sums

end PostedPrices
