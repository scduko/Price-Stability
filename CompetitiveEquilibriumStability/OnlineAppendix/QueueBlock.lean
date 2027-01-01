/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-period profit after a price test (Online Appendix OA.4)

In the example of Proposition OA.3, a seller that charges `p` in a test learns which price it can
charge in the next period. This file compares this with a higher price `y`, which may hide the
information.

* `QueueInformation.next`: the price after a test in which the draw was `x`;
* `QueueInformation.integral_next`: its expected value is `7/4`;
* `QueueInformation.block_le`: no seller can expect more than `p + β 7/4` from a test and the next
  period.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace PostedPrices.QueueInformation

/-- The price in the period after a test: `2` if the draw is positive and `3/2` otherwise. -/
def next (x : ℝ) : ℝ := if 0 < x then 2 else 3 / 2

lemma next_mem (x : ℝ) : 3 / 2 ≤ next x ∧ next x ≤ 2 := by
  unfold next; split_ifs <;> norm_num

lemma measurable_next : Measurable next :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The midpoint of the unit interval. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

lemma next_eq (u : unitInterval) :
    next (2 * (u : ℝ) - 1) = 3 / 2 + (Ioc half 1).indicator (fun _ ↦ (1 / 2 : ℝ)) u := by
  by_cases h : 0 < 2 * (u : ℝ) - 1
  · have h1 : u ∈ Ioc half 1 := ⟨Subtype.coe_lt_coe.1 (by change (1 / 2 : ℝ) < u; linarith), u.2.2⟩
    rw [next, ite_eq_left h, indicator_of_mem h1]; norm_num
  · have h1 : u ∉ Ioc half 1 := fun h1 ↦ h (by
      have : (1 / 2 : ℝ) < u := h1.1
      linarith)
    rw [next, ite_eq_right h, indicator_of_notMem h1, add_zero]

lemma integrable_next : Integrable (fun u : unitInterval ↦ next (2 * (u : ℝ) - 1)) volume := by
  refine Integrable.of_bound (measurable_next.comp (by fun_prop)).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have h := next_mem (2 * (u : ℝ) - 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact h.2

/-- The expected price after a test. -/
lemma integral_next : ∫ u : unitInterval, next (2 * (u : ℝ) - 1) = 7 / 4 := by
  simp only [next_eq]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioc),
    integral_const, integral_indicator_const _ measurableSet_Ioc, measureReal_def, measureReal_def,
    unitInterval.volume_Ioc]
  norm_num [half]

/-- What a seller earns by charging `z`, if it can charge at most `r`. -/
lemma earn_le {z r : ℝ} (hr : 0 ≤ r) : z * (if z ≤ r then 1 else 0) ≤ r := by
  split_ifs with h <;> linarith

/-- **Two-period profit bound.** Let a seller charge `y` in a test with the price `p`, and let it
charge `z u` in the next period if the draw is `2 u - 1`. If `y > p`, it cannot distinguish the
draws with `ε |2 u - 1| ≤ y - p`. Then the seller earns no more in the two periods than if it
charges `p` and learns the price of the next period. -/
theorem block_le {β ε p y : ℝ} (hβ : 0 < β) (hε0 : 0 ≤ ε) (hε : ε ≤ β / 8) (hp : 0 ≤ p)
    {z : unitInterval → ℝ} (hz : Measurable z) (hz0 : ∀ u, 0 ≤ z u)
    (hconst : p < y → y ≤ p + β / 8 → ∃ z₀, ∀ u : unitInterval, |ε * (2 * u - 1)| ≤ y - p →
      z u = z₀) :
    y * (if y ≤ p + β / 8 then 1 else 0) +
      β * ∫ u : unitInterval, z u * (if z u ≤ next (2 * u - 1) then 1 else 0) ≤
        p + β * (7 / 4) := by
  set G : unitInterval → ℝ := fun u ↦ z u * (if z u ≤ next (2 * u - 1) then 1 else 0) with hG
  have hGn : ∀ u, G u ≤ next (2 * u - 1) := fun u ↦ earn_le (by linarith [(next_mem (2 * u - 1)).1])
  have hG0 : ∀ u, 0 ≤ G u := fun u ↦ mul_nonneg (hz0 u) (by split_ifs <;> norm_num)
  have mG : Measurable G := hz.mul (Measurable.ite
    (measurableSet_le hz (measurable_next.comp (by fun_prop))) measurable_const measurable_const)
  have iG : Integrable G volume := by
    refine Integrable.of_bound mG.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 u)]
    exact (hGn u).trans (next_mem _).2
  -- an upper bound for profits in the next period if they fall short on an event
  have key : ∀ I : Set unitInterval, MeasurableSet I →
      (∀ u ∈ I, G u ≤ next (2 * u - 1) - 1 / 2) → ∫ u, G u ≤ 7 / 4 - volume.real I * (1 / 2) := by
    intro I mI hI
    have h1 : ∫ u, G u ≤ ∫ u : unitInterval,
        (next (2 * (u : ℝ) - 1) - I.indicator (fun _ ↦ (1 / 2 : ℝ)) u) := by
      refine integral_mono iG (integrable_next.sub ((integrable_const _).indicator mI)) fun u ↦ ?_
      by_cases hu : u ∈ I
      · simp only [indicator_of_mem hu]; exact hI u hu
      · simp only [indicator_of_notMem hu, sub_zero]; exact hGn u
    rwa [integral_sub integrable_next ((integrable_const _).indicator mI), integral_next,
      integral_indicator_const _ mI, smul_eq_mul] at h1
  have h0 : ∫ u, G u ≤ 7 / 4 := by simpa using key ∅ MeasurableSet.empty (fun u hu ↦ hu.elim)
  have h0' : β * ∫ u, G u ≤ β * (7 / 4) := mul_le_mul_of_nonneg_left h0 hβ.le
  rcases le_or_gt y p with hyp | hyp
  · have : y * (if y ≤ p + β / 8 then (1 : ℝ) else 0) ≤ p := by
      split_ifs <;> linarith
    linarith
  by_cases hyd : y ≤ p + β / 8
  swap
  · rw [ite_eq_right hyd, mul_zero]; linarith
  rw [ite_eq_left hyd, mul_one]
  obtain ⟨z₀, hz₀⟩ := hconst hyp hyd
  set r : ℝ := (y - p) / (β / 8) / 2 with hr
  have hr0 : 0 < r := by have : 0 < y - p := by linarith
                         positivity
  have hr1 : r ≤ 1 / 2 := by
    have : (y - p) / (β / 8) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [hr]; linarith
  have hrw : 2 * r * (β / 8) = y - p := by rw [hr]; field_simp
  -- draws close to zero are not distinguished
  have hin : ∀ u : unitInterval, |(2 * u - 1 : ℝ)| ≤ 2 * r → z u = z₀ := fun u hu ↦ by
    refine hz₀ u ?_
    rw [abs_mul, abs_of_nonneg hε0, ← hrw, mul_comm]
    exact mul_le_mul hu hε hε0 (by positivity)
  obtain ⟨I, mI, hvI, hI⟩ : ∃ I : Set unitInterval, MeasurableSet I ∧ volume.real I = r ∧
      ∀ u ∈ I, G u ≤ next (2 * u - 1) - 1 / 2 := by
    rcases le_or_gt z₀ (3 / 2) with h | h
    · refine ⟨Ioc half ⟨1 / 2 + r, by linarith, by linarith⟩, measurableSet_Ioc, ?_, fun u hu ↦ ?_⟩
      · rw [measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal]
        · simp [half]
        · simp only [half]; linarith
      · have h1 : (1 / 2 : ℝ) < u := hu.1
        have h2 : (u : ℝ) ≤ 1 / 2 + r := hu.2
        have h3 : z u = z₀ := hin u (by rw [abs_of_nonneg (by linarith)]; linarith)
        have h4 : next (2 * u - 1) = 2 := ite_eq_left (by linarith)
        simp only [hG, h3, h4]
        rw [ite_eq_left (by linarith)]; linarith
    · refine ⟨Icc ⟨1 / 2 - r, by linarith, by linarith⟩ half, measurableSet_Icc, ?_, fun u hu ↦ ?_⟩
      · rw [measureReal_def, unitInterval.volume_Icc, ENNReal.toReal_ofReal]
        · simp [half]
        · simp only [half]; linarith
      · have h1 : (u : ℝ) ≤ 1 / 2 := hu.2
        have h2 : 1 / 2 - r ≤ (u : ℝ) := hu.1
        have h3 : z u = z₀ := hin u (by rw [abs_of_nonpos (by linarith)]; linarith)
        have h4 : next (2 * u - 1) = 3 / 2 := ite_eq_right (by linarith)
        simp only [hG, h3, h4]
        rw [ite_eq_right (by linarith)]; norm_num
  have h1 := mul_le_mul_of_nonneg_left (key I mI hI) hβ.le
  rw [hvI] at h1
  linarith

end PostedPrices.QueueInformation
