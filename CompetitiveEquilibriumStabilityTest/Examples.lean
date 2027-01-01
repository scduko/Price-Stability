/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.DiffusePrior
public import CompetitiveEquilibriumStability.DiffusePriors.Posterior
public import CompetitiveEquilibriumStability.Textbook.Adjustment
public import CompetitiveEquilibriumStabilityExamples.Examples.PricingErrors
public import CompetitiveEquilibriumStabilityExamples.Examples.RuleExamples

/-!
# Concrete cases of the pricing error and recovery results

The cubic example distinguishes summability of pricing errors from summability of distances.
The one-good example checks that the settlement and adjustment hypotheses can hold together.
-/

open MeasureTheory Set Filter Topology PostedPrices

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStabilityTest.Examples

open PostedPrices.CubicGood in
/-- The only competitive price is one. The same path has summable pricing errors and divergent
total distance to this price. -/
example :
    economy.W () = {fun _ ↦ 1} ∧
    (∀ t : ℕ, (fun _ ↦ 1 + 1 / ((t : ℝ) + 1)) ∈ market.A) ∧
      Summable (fun t : ℕ ↦ economy.Γ (market.uni fun _ ↦ 1 + 1 / ((t : ℝ) + 1)) ()) ∧
      ¬ Summable (fun t : ℕ ↦ |(1 + 1 / ((t : ℝ) + 1)) - 1|) :=
  ⟨W_eq, summable_Γ_not_summable_dist⟩

open PostedPrices.RuleExamples in
/-- The minimum rule can settle at every equilibrium. It fails to guarantee recovery at 5/4,
whereas adjustment to last period's demand reaches that price in one step from any start. -/
example :
    let θ : Param := ⟨5 / 4, by norm_num, by norm_num⟩
    (∀ z : Param, economy.CanSettle minRule z fun _ ↦ z.1) ∧
    ¬ economy.GuaranteesRecovery minRule θ (fun _ ↦ θ.1) ∧
    ∀ a₀ : market.Asks, ∃ a : ℕ → market.Asks, a 0 = a₀ ∧ economy.IsAdjustmentPath (fun _ ↦ θ) a ∧
      (a 1).posted = market.uni (fun _ ↦ θ.1) := by
  intro θ
  refine ⟨canSettle_minRule, ?_, ?_⟩
  · apply Economy.not_guaranteesRecovery_of_denseWithin (isRegularOrUnique θ)
    refine ⟨{p | p () ∈ Ioo (1 : ℝ) (3 / 2)}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · exact (isOpen_Ioo.preimage (continuous_apply ())).mem_nhds
        (by change (5 / 4 : ℝ) ∈ Ioo 1 (3 / 2); norm_num)
    · intro p hp
      change p () ∈ Ioo (1 : ℝ) (3 / 2) at hp
      exact subset_closure ⟨⟨p (), hp.1.le, hp.2.le⟩,
        canSettle_minRule ⟨p (), hp.1.le, hp.2.le⟩⟩
  · intro a₀
    obtain ⟨a, ha, hadj⟩ := economy.exists_isAdjustmentPath (fun _ ↦ θ) a₀
    refine ⟨a, ha, hadj, ?_⟩
    rw [hadj.posted_eq 0]
    congr 1
    funext j
    exact linearEconomy.c_eq _ _ _

open PostedPrices.TwoGoods in
/-- In the diffuse two-good example, every seller can satisfy the continuation inequalities
at zero discount even as average pricing error converges to a quarter. -/
example :
    ∃ (E : Economy market OpenUnit)
      (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (a : (ℕ → OpenUnit) → ℕ → market.Asks),
      E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) 0 (fun j _ ↦ φ j) a ∧
      (∀ j, (market.view (X := Unit) ownC measurable_ownC j).IsOptimalAE
        (E.belief noSignal (volume.map fun θ _ ↦ θ) a j) 0 (φ j)) ∧
      ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦
        (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ θ) t).posted θ) / T) atTop (𝓝 (1 / 4)) := by
  obtain ⟨E, -, -, -, ⟨φ, a, hn, hp, -, -, ht⟩, -⟩ := exists_diffuse_prior le_rfl one_pos
  refine ⟨E, φ, a, hn, fun j ↦ ?_, ht⟩
  obtain ⟨κ, hk, -⟩ := hp j
  exact hk.isOptimalAE le_rfl one_pos (hn.aemeasurable_truth j)

end CompetitiveEquilibriumStabilityTest.Examples
