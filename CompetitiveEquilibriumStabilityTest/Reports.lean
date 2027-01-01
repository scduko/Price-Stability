/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.UniformAsks
public import CompetitiveEquilibriumStability.Reports.FiniteReports
public import CompetitiveEquilibriumStability.Reports.Questions

/-!
# Checks on reports and myopic uniform pricing
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open PostedPrices PostedPrices.Economy

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStabilityTest.Reports

section

variable {J : Type*} {M : Market J} {R : ℕ → Finset ℝ}

/-- A fixed price code and a sequence of daily questions both satisfy the market's report
conditions. -/
example {O : Type*} [MeasurableSpace O] {code : M.Posted × ℝ × ℝ × ℝ → O}
    (hc : Measurable code) (j : J) :
    M.IsReport j (M.codedView hc j) ∧ M.IsReport j (M.viewQ R j) :=
  ⟨Market.codedView_isReport, Market.viewQ_isReport⟩

/-- A seller cannot learn future conditions through a report or face a different demand curve. -/
example {O : Type*} [MeasurableSpace O] {j : J} {V : View (M.good j) (ℕ → M.Cond j Unit) O}
    (h : M.IsReport j V) (t : ℕ) (x : ℝ) (ω ω' : ℕ → M.Cond j Unit) (he : ω t = ω' t) :
    V.see t x ω = V.see t x ω' ∧ V.cond t ω = ((ω t).1 j, (ω t).2.1) :=
  ⟨h.current t x ω ω' he, h.cond t ω⟩

end

/-- At zero discount, full sales yield uniform pricing without a demand identification
hypothesis. The optimality condition still applies at every date. -/
example {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
    {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
    {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ 0 φ a)
    (hopt : ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) 0 (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) (hfull : ∀ᵐ θ ∂Λ, ∀ t j, E.x j (a θ t).posted (θ t) = 1) :
    E.UniformPricing sig Λ 0 a fun θ t j ↦ (a θ t).posted j 1 :=
  IsNashAlong.uniformPricing_of_fullSales le_rfl zero_lt_one h (fun _ ↦ Or.inl rfl)
    (Or.inr hopt) hφ hfull

end CompetitiveEquilibriumStabilityTest.Reports
