/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Models.MeanMarket
public import CompetitiveEquilibriumStability.Recovery.Rules

/-!
# Regular equilibria if clearing prices depend on average prices

`meanEconomy_isRegular` gives a criterion for an equilibrium to be regular in the sense of
Definition 2, for economies in which clearing prices depend on the average prices of all goods.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

variable {J Θ : Type*} {M : Market J} {C : (J → ℝ) → Θ → J → ℝ} {hC : M.Feasible C}

/-- An equilibrium in the interior of `A` is regular if near it `C` is a continuously differentiable
function whose derivative does not have the eigenvalue one. -/
lemma meanEconomy_isRegular [Fintype J] {θ : Θ} {p : J → ℝ} (hp : p ∈ interior M.A)
    (hfix : C p θ = p) {G : (J → ℝ) → (J → ℝ)} (hG : ContDiff ℝ 1 G)
    (hCG : ∀ᶠ q in 𝓝 p, C q θ = G q) (hinj : ∀ v, fderiv ℝ G p v = v → v = 0) :
    (meanEconomy M C hC).IsRegular θ p := by
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 (hCG.and (isOpen_interior.mem_nhds hp))
  have hpA := interior_subset hp
  refine ⟨mem_W_meanEconomy.2 ⟨hpA, hfix⟩, hp, N, hNo, hpN, fun q hq ↦ interior_subset (hN q hq).2,
    G, hG.contDiffOn, (hN p hpN).1 ▸ hfix, ?_, fun q hq _ ↦ ?_⟩
  · set L := fderiv ℝ G p - ContinuousLinearMap.id ℝ (J → ℝ) with hL
    have hker : Function.Injective (L : (J → ℝ) →ₗ[ℝ] (J → ℝ)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      refine hinj v ?_
      have : fderiv ℝ G p v - v = 0 := hv
      exact sub_eq_zero.1 this
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hker).toContinuousLinearEquiv, by ext v; rfl⟩
  · rw [cu_meanEconomy (interior_subset (hN q hq).2)]; exact (hN q hq).1

end PostedPrices
