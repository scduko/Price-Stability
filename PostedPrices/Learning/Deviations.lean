/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Problem
public import MathEconLib.GameTheory.Equilibrium.Problem

/-!
# Continuation choice as a deviation problem

Information sets here are positive-probability histories under the incumbent rule.
MathEconLib's deviation comparison permits the error tolerance to depend on history length.
-/

open Set Filter MeasureTheory Topology
open MathEconLib.GameTheory

@[expose] public noncomputable section

namespace PostedPrices.RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace Obs] {S : Set A} (D : RepeatedProblem S Ω Obs)
  (μ : Measure Ω) (β : ℝ) (φ : Rule S Obs)

/-- The incumbent rule determines the conditioning event even for alternative continuations. -/
def continuation : EquilibriumProblem (List (A × Obs)) (Rule S Obs) ℝ :=
  EquilibriumProblem.ofDeviation (fun h _ _ ↦ μ (D.event φ h) ≠ 0)
    (fun h ψ ↦ D.value μ β φ ψ h)

theorem isOptimal_iff_deviationOptimal :
    D.IsOptimal μ β φ ↔ (continuation D μ β φ).IsDeviationOptimal φ :=
  ⟨fun h l ψ hl ↦ h l hl ψ, fun h l hl ψ ↦ h l ψ hl⟩

theorem isNearOptimal_iff_deviationOptimalWith (δ : ℕ → ℝ) :
    D.IsNearOptimal μ β δ φ ↔
      (continuation D μ β φ).IsDeviationOptimalWith (fun h x y ↦ x ≤ y + δ h.length) φ :=
  ⟨fun h l ψ hl ↦ h l hl ψ, fun h l hl ψ ↦ h l ψ hl⟩

end PostedPrices.RepeatedProblem
