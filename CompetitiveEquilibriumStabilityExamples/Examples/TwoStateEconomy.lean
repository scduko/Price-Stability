/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.MainResults
public import CompetitiveEquilibriumStability.OnlineAppendix
public import PostedPrices.Models.MeanMarket

/-!
# A one-good economy with two permanent states

There is one good, which costs nothing, and asks are between `0` and `4`. The clearing price is
`1 + p̄ / 4` in one economy and `2 + p̄ / 4` in the other one, where `p̄` is the average ask. Both
economies are equally likely.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open PostedPrices PostedPrices.Economy
open CompetitiveEquilibriumStability

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStabilityExamples.TwoStateEconomy

/-- One good that costs nothing, with asks between `0` and `4`. -/
def market : Market Unit := unitMarket Unit 4 (by norm_num)

/-- Clearing prices as a function of the average ask. -/
def clear (p : Unit → ℝ) (θ : Bool) (_ : Unit) : ℝ := (if θ then 2 else 1) + p () / 4

/-- Both clearing-price schedules stay within the feasible ask interval. -/
lemma feasible : market.Feasible clear := fun p hp θ _ ↦ by
  have h1 : 0 ≤ p () ∧ p () ≤ 4 := hp ()
  change 0 + 1 ≤ clear p θ () ∧ clear p θ () ≤ 4
  unfold clear
  cases θ <;> constructor <;> norm_num <;> linarith [h1.1, h1.2]

/-- The two economies. -/
def economy : Economy market Bool := meanEconomy market clear feasible

/-- Both economies are equally likely. -/
def prior : Measure Bool := twoPoint (1 / 2) true false

instance : IsProbabilityMeasure prior :=
  isProbabilityMeasure_twoPoint ⟨by norm_num, by norm_num⟩ _ _

/-- Each permanent state has prior probability one half. -/
lemma prior_real (θ : Bool) : prior.real {θ} = 1 / 2 := by
  rw [prior, twoPoint_real ⟨by norm_num, by norm_num⟩]
  cases θ <;> norm_num [indicator]

instance : IsProbabilityMeasure (prior.map fun θ (_ : ℕ) ↦ θ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Combining Lemma OA.2(ii) and Corollary 2(iii). Add the clearing price to report (C) after
trade. A Nash equilibrium exists for every discount factor, with cumulative pricing error at most
`K ln 2` in each of the two economies. -/
theorem exists_isNash_tsum_Γ_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (φ : ∀ j, Firm → PricingRule (market.good j) (market.Obs ℝ (ℝ × ℝ)))
      (a : (ℕ → Bool) → ℕ → market.Asks),
      economy.IsNash ownC measurable_ownC (fun j a θ ↦ economy.c j a.posted θ)
        (prior.map fun θ _ ↦ θ) β φ a ∧
      ∀ θ, Summable (fun t ↦ economy.Γ (a (fun _ ↦ θ) t).posted θ) ∧
        ∑' t, economy.Γ (a (fun _ ↦ θ) t).posted θ ≤ market.K β * Real.log 2 := by
  obtain ⟨φ, a, h, -⟩ := OnlineAppendix.lemma2_ii (E := economy) (own := ownC)
    (hown := measurable_ownC) (sig := fun j P θ ↦ economy.c j P θ) hβ0 hβ1
    (fun j θ x hx ↦ by
      simp only [economy, v_meanEconomy_apply j _ θ hx, clear]
      have h1 : Continuous fun P : market.Posted ↦ market.means P () :=
        (continuous_apply ()).comp market.continuous_means
      fun_prop)
    (fun j P θ θ' h ↦ by
      simp only [economy, c_meanEconomy] at h
      simp only [economy, meanEconomy, h])
    (prior.map fun θ _ ↦ θ)
  refine ⟨φ, a, h, fun θ ↦ ?_⟩
  have h1 := MainResults.corollary2_iii hβ0 hβ1 h.isAENash (θ := θ) (by rw [prior_real]; norm_num)
  rw [prior_real] at h1
  simpa using h1

end CompetitiveEquilibriumStabilityExamples.TwoStateEconomy
