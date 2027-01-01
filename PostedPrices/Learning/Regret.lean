/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Surprise

/-!
# Regret revealed by an observation

Fix a history of positive probability and a feasible alternative action `z`. Suppose that in
every state yielding the realised observation under the prescribed action, that action earns at
most `u` and `z` would earn at least `w`. The observation under `z` can be arbitrary.

The bounds below relate the guaranteed gain `w - u` to the doubt `e` (the conditional probability
assigned to other observations), the profit spread `s` and the optimality tolerance `δ t`.
In particular, certainty rules out a guaranteed gain exceeding the tolerance.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}
  {D : RepeatedProblem S Ω Obs} {β : ℝ}

/-- Profits that lie between bounds on an event have expectations between the corresponding
averages. -/
lemma integral_profit_le_of_event {ν : Measure Ω} [IsProbabilityMeasure ν] {t : ℕ} {y : A}
    (hy : y ∈ S)
    {E : Set Ω} (hE : MeasurableSet E) {u : ℝ} (h : ∀ ω ∈ E, D.profit t y ω ≤ u) :
    ∫ ω, D.profit t y ω ∂ν ≤ ν.real E * u + (1 - ν.real E) * (D.low + D.spread) := by
  have h1 : ∀ ω, D.profit t y ω ≤
      E.indicator (fun _ ↦ u) ω + Eᶜ.indicator (fun _ ↦ D.low + D.spread) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp [hω, h ω hω]
    · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add]
      exact le_high hy t ω
  have i1 : Integrable (E.indicator fun _ ↦ u) ν := (integrable_const _).indicator hE
  have i2 : Integrable (Eᶜ.indicator fun _ ↦ D.low + D.spread) ν :=
    (integrable_const _).indicator hE.compl
  have h2 := integral_mono (integrable_profit (D := D) ν hy t) (i1.add i2) h1
  simp only [Pi.add_apply] at h2
  rwa [integral_add i1 i2, integral_indicator_const _ hE, integral_indicator_const _ hE.compl,
    probReal_compl_eq_one_sub hE, smul_eq_mul, smul_eq_mul] at h2

lemma le_integral_profit_of_event {ν : Measure Ω} [IsProbabilityMeasure ν] {t : ℕ} {z : A}
    (hz : z ∈ S)
    {E : Set Ω} (hE : MeasurableSet E) {w : ℝ} (h : ∀ ω ∈ E, w ≤ D.profit t z ω) :
    ν.real E * w + (1 - ν.real E) * D.low ≤ ∫ ω, D.profit t z ω ∂ν := by
  have h1 : ∀ ω, E.indicator (fun _ ↦ w) ω + Eᶜ.indicator (fun _ ↦ D.low) ω ≤ D.profit t z ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp [hω, h ω hω]
    · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add]
      exact low_le hz t ω
  have i1 : Integrable (E.indicator fun _ ↦ w) ν := (integrable_const _).indicator hE
  have i2 : Integrable (Eᶜ.indicator fun _ ↦ D.low) ν := (integrable_const _).indicator hE.compl
  have h2 := integral_mono (i1.add i2) (integrable_profit (D := D) ν hz t) h1
  simp only [Pi.add_apply] at h2
  rwa [integral_add i1 i2, integral_indicator_const _ hE, integral_indicator_const _ hE.compl,
    probReal_compl_eq_one_sub hE, smul_eq_mul, smul_eq_mul] at h2

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

omit [MeasurableSingletonClass A] in
/-- If the realised observation reveals both profit bounds, then `(1 - e) (w - u) ≤ s e / (1 -
β) + δ t`. -/
theorem one_sub_doubt_mul_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : Rule S Obs} (hφ : D.IsNearOptimal μ β δ φ) {ω₀ : Ω} {t : ℕ}
    (hh : μ (D.event φ (D.hist φ ω₀ t)) ≠ 0) {z : A} (hz : z ∈ S) {u w : ℝ}
    (hu : ∀ ω, D.see t (φ (D.hist φ ω₀ t)) ω = D.see t (φ (D.hist φ ω₀ t)) ω₀ →
      D.profit t (φ (D.hist φ ω₀ t)) ω ≤ u)
    (hw : ∀ ω, D.see t (φ (D.hist φ ω₀ t)) ω = D.see t (φ (D.hist φ ω₀ t)) ω₀ →
      w ≤ D.profit t z ω) :
    (1 - D.doubt μ φ ω₀ t) * (w - u) ≤ D.spread / (1 - β) * D.doubt μ φ ω₀ t + δ t := by
  set h := D.hist φ ω₀ t with hhd
  have hl : h.length = t := length_hist φ ω₀ t
  have : IsProbabilityMeasure (μ[|D.event φ h]) := cond_isProbabilityMeasure hh
  have hE : MeasurableSet {ω | D.see t (φ h) ω = D.see t (φ h) ω₀} := measurableSet_see_eq t _ _
  have heE : (μ[|D.event φ h]).real {ω | D.see t (φ h) ω = D.see t (φ h) ω₀} =
      1 - D.doubt μ φ ω₀ t := by
    unfold doubt; ring
  have h1 := deviation_general hβ0 hβ1 hφ hh hz (T := fun _ ↦ D.see t (φ h) ω₀) measurable_const
    (by rw [hl]; exact hE)
  rw [hl, heE] at h1
  have h2 := integral_profit_le_of_event (D := D) (ν := μ[|D.event φ h]) (φ.mem h) hE hu
  have h3 := le_integral_profit_of_event (D := D) (ν := μ[|D.event φ h]) hz hE hw
  rw [heE] at h2 h3
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have h4 : D.spread * D.doubt μ φ ω₀ t + β * D.spread / (1 - β) * D.doubt μ φ ω₀ t =
      D.spread / (1 - β) * D.doubt μ φ ω₀ t := by field_simp; ring
  linarith

omit [MeasurableSingletonClass A] in
/-- If the revealed gain `w - u` is at most the profit spread `s`, then `w - u ≤ 2 s e / (1 - β)
+ δ t`. -/
theorem regret_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : Rule S Obs} (hφ : D.IsNearOptimal μ β δ φ) {ω₀ : Ω} {t : ℕ}
    (hh : μ (D.event φ (D.hist φ ω₀ t)) ≠ 0) {z : A} (hz : z ∈ S) {u w : ℝ}
    (hu : ∀ ω, D.see t (φ (D.hist φ ω₀ t)) ω = D.see t (φ (D.hist φ ω₀ t)) ω₀ →
      D.profit t (φ (D.hist φ ω₀ t)) ω ≤ u)
    (hw : ∀ ω, D.see t (φ (D.hist φ ω₀ t)) ω = D.see t (φ (D.hist φ ω₀ t)) ω₀ →
      w ≤ D.profit t z ω) (hs : w - u ≤ D.spread) :
    w - u ≤ 2 * D.spread / (1 - β) * D.doubt μ φ ω₀ t + δ t := by
  have h1 := one_sub_doubt_mul_le hβ0 hβ1 hφ hh hz hu hw
  have he := doubt_nonneg (D := D) (μ := μ) φ ω₀ t
  have hs0 : 0 ≤ D.spread := by
    have h2 := (low_le (D := D) hz t ω₀).trans (le_high hz t ω₀); linarith
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have h2 : D.spread ≤ D.spread / (1 - β) := by
    rw [le_div_iff₀ hβ]; exact mul_le_of_le_one_right hs0 (by linarith)
  have h3 : D.doubt μ φ ω₀ t * (w - u) ≤ D.doubt μ φ ω₀ t * (D.spread / (1 - β)) :=
    mul_le_mul_of_nonneg_left (hs.trans h2) he
  have h4 : 2 * D.spread / (1 - β) * D.doubt μ φ ω₀ t = D.spread / (1 - β) * D.doubt μ φ ω₀ t +
      D.doubt μ φ ω₀ t * (D.spread / (1 - β)) := by ring
  linarith

end RepeatedProblem

end PostedPrices
