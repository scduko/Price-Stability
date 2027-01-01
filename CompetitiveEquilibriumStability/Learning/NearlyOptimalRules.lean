/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.NearlyOptimal
public import PostedPrices.Learning.Optimality

/-!
# Nearly optimal pricing rules exist (Section 4.2 and OA.8)

An optimal pricing rule may fail to exist. But for all `δ_t > 0` there is a rule that comes within
`δ_t` of the highest expected discounted profit after every history of length `t` that has positive
probability (`View.exists_isNearOptimal`), for every belief and whatever the firm sees. This is a
special case of `RepeatedProblem.exists_isNearOptimal`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {β : ℝ}

/-- **Approximate optimality (Section 4.2 and OA.8).** For any positive sequence of tolerances
one rule meets the date-specific tolerance after each history to which it assigns positive
probability under the given belief. -/
theorem exists_isNearOptimal [MeasurableSingletonClass Obs] (V : View g Ω Obs) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {δ : ℕ → ℝ} (hδ : ∀ t, 0 < δ t) :
    ∃ φ : PricingRule g Obs, V.IsNearOptimal μ β δ φ :=
  RepeatedProblem.exists_isNearOptimal V.problem ⟨g.k, g.k_mem⟩ hβ0 hβ1 μ hδ

end View

end PostedPrices
