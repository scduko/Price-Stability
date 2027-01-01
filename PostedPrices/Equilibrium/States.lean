/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Information
public import PostedPrices.Learning.Optimality

/-!
# Nash equilibria in terms of a random state

In the examples of the paper, the sequence of economies is a function `θ ω` of a random state `ω`.
This file expresses beliefs and the optimality of pricing rules in terms of the distribution `ν` of
`ω`.

* `Economy.isOptimal_belief_iff`: a rule is optimal in the equilibrium if and only if it is optimal
  in the decision problem with states `ω`;
* `Economy.isNash_of_state`: a way to show that pricing rules are a Nash equilibrium.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-- Every function is almost everywhere measurable for a distribution on countably many points. -/
lemma aemeasurable_map_of_countable {Ω α γ : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] (ν : Measure Ω) (θ : Ω → α) (f : α → γ) : AEMeasurable f (ν.map θ) := by
  have hθ : Measurable θ := measurable_of_countable θ
  rw [← Measure.sum_smul_dirac ν, Measure.map_sum hθ.aemeasurable]
  refine aemeasurable_sum_measure_iff.2 fun ω ↦ ?_
  rw [Measure.map_smul _ hθ.aemeasurable, Measure.map_dirac]
  exact aemeasurable_dirac.smul_measure _

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} {E : Economy M Θ} [MeasurableSpace Θ]
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {θ : Ω → ℕ → Θ}
  {a : (ℕ → Θ) → ℕ → M.Asks} {β : ℝ}

omit [Finite J] in
/-- The belief in terms of the state. -/
lemma belief_map (hθ : Measurable θ) {j : J}
    (hT : AEMeasurable (fun η ↦ E.truth j (sig j) (a η) η) (ν.map θ)) :
    E.belief sig (ν.map θ) a j =
      ν.map fun ω ↦ E.truth j (sig j) (a (θ ω)) (θ ω) :=
  AEMeasurable.map_map_of_aemeasurable hT hθ.aemeasurable

/-- A rule is optimal in the equilibrium if and only if it is optimal in the problem with states
`ω`. -/
lemma isOptimal_belief_iff [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
    [IsProbabilityMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ : Measurable θ) {j : J}
    (hT : AEMeasurable (fun η ↦ E.truth j (sig j) (a η) η) (ν.map θ))
    (hf : Measurable fun ω ↦ E.truth j (sig j) (a (θ ω)) (θ ω))
    {φ : PricingRule (M.good j) (M.Obs (X j) Y)} :
    (M.view own hown j).IsOptimal (E.belief sig (ν.map θ) a j) β φ ↔
      ((M.view own hown j).comap _ hf).IsOptimal ν β φ := by
  rw [belief_map hθ hT]
  exact View.isOptimal_map_iff hβ0 hβ1

/-- To show that pricing rules are a Nash equilibrium, it suffices to consider the decision problems
with states `ω`. -/
lemma isNash_of_state [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
    [IsProbabilityMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ : Measurable θ)
    (hT : ∀ j, AEMeasurable (fun η ↦ E.truth j (sig j) (a η) η) (ν.map θ))
    (hf : ∀ j, Measurable fun ω ↦ E.truth j (sig j) (a (θ ω)) (θ ω))
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    (hfol : ∀ᵐ η ∂(ν.map θ), E.Follows own hown sig φ ⊤ (a η) η)
    (hopt : ∀ j i, ((M.view own hown j).comap _ (hf j)).IsOptimal ν β (φ j i)) :
    E.IsNash own hown sig (ν.map θ) β φ a where
  aemeasurable j t := (measurable_pi_apply t).comp_aemeasurable (hT j)
  follows := hfol
  optimal j := Eventually.of_forall fun i ↦
    (isOptimal_belief_iff hβ0 hβ1 hθ (hT j) (hf j)).2 (hopt j i)

/-- For a countable underlying state space with measurable singletons the maps in
`isNash_of_state` satisfy the measurability requirements automatically. -/
lemma isNash_of_countable [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Θ] [Countable Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    (hfol : ∀ᵐ η ∂(ν.map θ), E.Follows own hown sig φ ⊤ (a η) η)
    (hopt : ∀ j i, ((M.view own hown j).comap
      (fun ω ↦ E.truth j (sig j) (a (θ ω)) (θ ω)) (measurable_of_countable _)).IsOptimal
        ν β (φ j i)) :
    E.IsNash own hown sig (ν.map θ) β φ a :=
  isNash_of_state hβ0 hβ1 (measurable_of_countable θ)
    (fun _ ↦ aemeasurable_map_of_countable ν θ _) (fun _ ↦ measurable_of_countable _) hfol hopt

end Economy

end PostedPrices
