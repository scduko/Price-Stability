/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.MainResults

/-!
# Checks on sales, myopic optimality and monotone boxes
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open PostedPrices PostedPrices.Economy

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStabilityTest.Pricing

section

variable {J : Type*} {M : Market J} {X : J → Type*} [∀ j, MeasurableSpace (X j)]

/-- Firms that see posted prices and their own sales, as in (S), see their sales. -/
example (j : J) : (M.view (X := X j) ownS measurable_ownS j).SeesSales := Market.view_ownS_seesSales

end

section

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J}
  [MeasurableSingletonClass X] {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

/-- At `β = 0`, sequential optimality with a regular posterior rules out partial sales almost
surely. -/
example {κ : ℕ → (ℕ → M.Cond j X) → Measure (ℕ → M.Cond j X)}
    (h : (M.viewC j X).IsSequentiallyOptimal μ 0 φ κ) (n : ℕ) :
    ∀ᵐ ω ∂μ, (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 0 ∨
      (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1 :=
  CompetitiveEquilibriumStability.MainResults.lemma6_i_no_partial_sales
    le_rfl one_pos (h.isOptimalAE le_rfl one_pos) (Or.inl rfl) n

end

section

variable {J : Type*} [Fintype J] {M : Market J} {r : (J → ℝ) → J → ℝ}

/-- The upper inclusion also holds for an abstract monotone map. -/
example (hA : ∀ p ∈ M.A, r p ∈ M.A) (hcont : ContinuousOn r M.A)
    (hmono : ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → r p ≤ r q) {p₀ : J → ℝ}
    (huniq : ∀ p ∈ M.A, r p = p → p = p₀) : (⋂ n, boxes M r n) ⊆ {p₀} :=
  boxes_of_monotone hA hcont hmono huniq

end

end CompetitiveEquilibriumStabilityTest.Pricing
