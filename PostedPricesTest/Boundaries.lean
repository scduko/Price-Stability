/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Information
public import PostedPrices.Learning.Deviations

/-!
# Checks on prices, admissible signals, priors and continuation comparisons

Singleton changes have no effect on aggregate prices. An unrestricted signal can still
detect them, which is why the market predicate requires price invariance.
-/

open PostedPrices MeasureTheory Filter Set

@[expose] public noncomputable section

namespace PostedPricesTest

/-- A tie of mass zero sells in full at the marginal value. -/
example {g : PriceBounds} (P : PostedPrice g) (v : ValueCurve)
    (h : P.supply (marginalValue P v) = P.supplyBelow (marginalValue P v)) :
    share (marginalValue P v) P v = 1 := by
  simp [share, tieShare, h]

/-- Equal posted prices need not force equal signals when signals can inspect individual asks. -/
theorem individual_signal (g : PriceBounds) (i₀ : Firm) :
    ∃ a b : AskProfile g, (∀ᵐ i : Firm, a i = b i) ∧ a.posted = b.posted ∧ a i₀ ≠ b i₀ := by
  let a := AskProfile.const g.k g.k_mem
  let b : AskProfile g := {
    toFun := fun i ↦ if i = i₀ then g.abar else g.k
    aemeasurable' := (Measurable.ite (measurableSet_singleton i₀)
      measurable_const measurable_const).aemeasurable
    mem' := fun i ↦ by split_ifs <;> first | exact g.abar_mem | exact g.k_mem }
  have ha : ∀ᵐ i : Firm, a i = b i := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (show volume ({i₀} : Set Firm) = 0 from measure_singleton _)] with i hi
    exact (ite_eq_right (show i ≠ i₀ from hi)).symm
  refine ⟨a, b, ha, AskProfile.posted_congr ha, ?_⟩
  change g.k ≠ if i₀ = i₀ then g.abar else g.k
  rw [ite_eq_left rfl]
  exact g.k_lt_abar.ne

/-- Under the zero measure every pair of rules and ask profiles satisfies `IsNash` vacuously. -/
theorem zeroLaw_nash {J Θ : Type*} [MeasurableSpace Θ] {M : Market J}
    (E : Economy M Θ) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs Unit ℝ))
    (a : (ℕ → Θ) → ℕ → M.Asks) :
    E.IsNash ownS measurable_ownS noSignal 0 β φ a := by
  refine ⟨fun _ _ ↦ aemeasurable_zero_measure, by simp, fun j ↦ ?_⟩
  filter_upwards with i
  intro h hh
  simp [Economy.belief] at hh

/-- `IsMarketNash` requires a probability law, which excludes the zero measure. -/
example {J Θ : Type*} [Finite J] [MeasurableSpace Θ] {M : Market J}
    (E : Economy M Θ) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs Unit ℝ))
    (a : (ℕ → Θ) → ℕ → M.Asks) :
    ¬ E.IsMarketNash ⊤ ownS measurable_ownS noSignal 0 β φ a := by
  intro h
  have hu := h.probability.measure_univ
  simp at hu

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace Obs] {S : Set A} (D : RepeatedProblem S Ω Obs)
  (μ : Measure Ω) (β : ℝ) (φ : Rule S Obs)

example : D.IsOptimal μ β φ ↔ (D.continuation μ β φ).IsDeviationOptimal φ :=
  D.isOptimal_iff_deviationOptimal μ β φ

example (δ : ℕ → ℝ) : D.IsNearOptimal μ β δ φ ↔
    (D.continuation μ β φ).IsDeviationOptimalWith (fun h x y ↦ x ≤ y + δ h.length) φ :=
  D.isNearOptimal_iff_deviationOptimalWith μ β φ δ

example {J Θ : Type*} [Fintype J] {M : Market J} (E : Economy M Θ) (z : Θ)
    (P : M.Posted) : E.Γ P z = 0 ↔ P ∈ M.uni '' E.W z :=
  E.Γ_eq_zero_iff P z

/-- Raising a single ask leaves the full mass below the raised price. -/
example (g : PriceBounds) (i₀ : Firm) :
    ∃ a : AskProfile g, a i₀ = g.abar ∧ a.posted.supplyBelow g.abar = 1 := by
  let a : AskProfile g :=
    ⟨fun i ↦ if i = i₀ then g.abar else g.k,
      (Measurable.ite (measurableSet_singleton i₀) measurable_const measurable_const).aemeasurable,
      fun i ↦ by split_ifs <;> first | exact g.abar_mem | exact g.k_mem⟩
  have h : ∀ᵐ i : Firm, a i = g.k := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (show volume ({i₀} : Set Firm) = 0 from measure_singleton _)] with i hi
    exact ite_eq_right (show i ≠ i₀ from hi)
  refine ⟨a, ite_eq_left rfl, ?_⟩
  rw [a.posted_eq_uniform g.k_mem h, supplyBelow_uniform_of_lt g.k_mem g.k_lt_abar]

end PostedPricesTest
