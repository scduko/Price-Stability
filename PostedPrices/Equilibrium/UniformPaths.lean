/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.ConstantAsks

/-!
# Paths along which all sellers of a good ask the same price

* `Economy.MeasurableDemand`: demand at uniform prices is jointly measurable in prices and the
  economy;
* `Economy.measurable_truth_constAsks`: then market conditions along a path with uniform prices are
  random variables if prices are;
* `Economy.ae_const_of_permanent`: a permanent economy is the same in all periods.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices.Economy

variable {J : Type*} {M : Market J} {S : Type*} [MeasurableSpace S]

/-- Demand at uniform prices is jointly measurable in prices and the economy. -/
def MeasurableDemand (E : Economy M S) : Prop :=
  ∀ j, Measurable fun z : M.A × S ↦ E.v j (M.uni z.1) z.2

/-- Market conditions are random variables if posted prices are uniform and measurable. -/
lemma measurable_truth_constAsks [Finite J] {E : Economy M S} (hE : E.MeasurableDemand) {Ω : Type*}
    [MeasurableSpace Ω] {p : Ω → ℕ → J → ℝ} (hp : ∀ t, Measurable fun ω ↦ p ω t)
    (hpA : ∀ ω t, p ω t ∈ M.A) {θ : Ω → ℕ → S} (hθ : Measurable θ) (j : J) :
    Measurable fun ω ↦ E.truth j (noSignal j) (fun t ↦ M.constAsks (p ω t) (hpA ω t)) (θ ω) := by
  cases nonempty_fintype J
  refine measurable_pi_iff.2 fun t ↦ ?_
  have h0 : Measurable fun ω ↦ (⟨p ω t, hpA ω t⟩ : M.A) := (hp t).subtype_mk
  have h1 : Measurable fun ω ↦ M.uni (p ω t) := Market.continuous_uni.measurable.comp (hp t)
  have h2 : Measurable fun ω ↦ E.v j (M.uni (p ω t)) (θ ω t) :=
    (hE j).comp (h0.prodMk ((measurable_pi_apply t).comp hθ))
  simp only [truth, Market.posted_constAsks]
  exact h1.prodMk (h2.prodMk measurable_const)

/-- If the economy is drawn once, it is almost surely the same in all periods. -/
lemma ae_const_of_permanent [MeasurableEq S] (ν : Measure S) :
    ∀ᵐ η ∂(ν.map fun (s : S) (_ : ℕ) ↦ s), η = fun _ ↦ η 0 := by
  have h1 : Measurable fun (s : S) (_ : ℕ) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  have h2 : ∀ᵐ η ∂(ν.map fun (s : S) (_ : ℕ) ↦ s), ∀ t, η t = η 0 := by
    refine ae_all_iff.2 fun t ↦ (ae_map_iff h1.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply t) (measurable_pi_apply 0))).2 ?_
    exact Eventually.of_forall fun _ ↦ rfl
  exact h2.mono fun η h ↦ funext h

end PostedPrices.Economy
