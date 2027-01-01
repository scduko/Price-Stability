/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Recovery.Rules

/-!
# Prices that never follow a rise in demand

Under (S), sellers cannot detect an increase in demand at a price where they already sell out.
For a prior on two permanent states, `Economy.isNash_const_iff` in
`PostedPrices.Equilibrium.ConstantAsks` characterises when testing a higher ask is unprofitable.

`Economy.IsRegularOrUnique.exists_rest` proves Theorem 2(iii). It locates prices satisfying
the incentive inequalities and strict excess demand simultaneously. Applying Theorem 2(ii)
also requires an old economy in which those prices clear.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}

/-- **Theorem 2(iii).** Under either local hypothesis of Theorem 1(ii), open sets of prices
satisfying `Rest` and strict excess demand in all markets occur arbitrarily close to `p'`. The
set may depend on the prior weight and discount factor. -/
theorem IsRegularOrUnique.exists_rest {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    (hβ1 : β < 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') :
    ∃ O ⊆ U ∩ M.A, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, E.Rest β ε p θ ∧ ∀ j, 0 < E.Z j p θ := by
  obtain ⟨O, hO, hOo, hOne, hZ⟩ := h.exists_small_gap hU
    (r := (1 - β) * ((1 - ε) / ε))
    (mul_pos (sub_pos.2 hβ1) (div_pos (sub_pos.2 hε.2) hε.1))
  exact ⟨O, hO, hOo, hOne, fun p hp ↦ ⟨fun j ↦ (hZ p hp j).2.le, fun j ↦ (hZ p hp j).1⟩⟩

end Economy

end PostedPrices
