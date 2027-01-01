/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.ChangingEconomies.ChainAverages
public import PostedPrices.Shocks.Bound

/-!
# The long run with shocks that keep coming (remarks on Theorem 6(i))

* `Economy.ae_limsup_average_Γ_le`, a version of Theorem 6(i) for single paths, which is not in the
  paper: almost surely, the upper limit of the realised time average of `Γ` is at most
  `K J ∑_s π_s H(M_{s,·})`, where `π` is the stationary distribution of the economy;
* `Economy.exists_le_Γ_of_far` (footnote after Theorem 6): if clearing prices are continuous and
  there are finitely many economies, `Γ` is bounded away from zero at prices that are not close to
  an equilibrium;
* `Economy.eventually_average_far_lt` (the same footnote): so the expected share of periods in which
  prices are not close to an equilibrium also vanishes as shocks become rare.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {β α : ℝ} {R : ShockRates Θ} [R.IsIrreducible] {Λ : Measure (ℕ → Θ)}
  [IsProbabilityMeasure Λ] {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → Θ) → ℕ → M.Asks}

/-- **Theorem 6(i) for single paths.** For fixed `α`, the realised time average of the pricing
error is almost surely at most `K J ∑_s π_s H(M_{s,·})` in the long run, where `π` is the
stationary distribution. -/
theorem ae_eventually_average_Γ_lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 < α) (h1 : α ≤ 1)
    (hΛ : R.IsChain α Λ)
    {π : Θ → ℝ} (hπ : R.IsStationary α π)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) :
    ∀ᵐ θ ∂Λ, ∀ b, M.K β * Fintype.card J * R.entropyRate α π < b →
      ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T < b := by
  filter_upwards [hΛ.ae_tendsto_log_path h0 h1 hπ,
    ae_all_iff.2 fun T ↦ ae_sum_Γ_le_log_path hβ0 hβ1 hsig h T]
    with θ hθ hle b hb
  filter_upwards [(hθ.const_mul (M.K β * Fintype.card J)).eventually_lt_const hb] with T hT
  refine lt_of_le_of_lt ?_ hT
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hle T) (Nat.cast_nonneg _)

/-- The same bound for the upper limit. -/
theorem ae_limsup_average_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 < α) (h1 : α ≤ 1)
    (hΛ : R.IsChain α Λ)
    {π : Θ → ℝ} (hπ : R.IsStationary α π)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) :
    ∀ᵐ θ ∂Λ, limsup (fun T : ℕ ↦ (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T) atTop ≤
      M.K β * Fintype.card J * R.entropyRate α π := by
  filter_upwards [ae_eventually_average_Γ_lt hβ0 hβ1 h0 h1 hΛ hπ hsig h] with θ hθ
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  refine limsup_le_of_le ⟨0, fun c hc ↦ ?_⟩ ((hθ b hb).mono fun _ h ↦ h.le)
  obtain ⟨T, hT⟩ := (eventually_map.1 hc).exists
  exact (div_nonneg (Finset.sum_nonneg fun t _ ↦ E.Γ_nonneg _ _) (Nat.cast_nonneg T)).trans hT

omit [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype Θ] in
/-- **Footnote after Theorem 6.** With finitely many states and continuous clearing prices, the
pricing error `Γ` has a uniform positive lower bound wherever the distance from posted prices to
the equilibrium set is at least a given `δ > 0`. -/
theorem exists_le_Γ_of_far [Finite Θ] (E : Economy M Θ) (hc : ∀ θ, E.ContinuousClearing θ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η > 0, ∀ θ P, δ ≤ Metric.infDist P (M.uni '' E.W θ) → η ≤ E.Γ P θ := by
  cases nonempty_fintype Θ
  have h1 : ∀ θ, ∃ η > 0, ∀ P, δ ≤ Metric.infDist P (M.uni '' E.W θ) → η ≤ E.Γ P θ := by
    intro θ
    set F := {P : M.Posted | δ ≤ Metric.infDist P (M.uni '' E.W θ)} with hF
    have hFc : IsCompact F :=
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _)).isCompact
    rcases F.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun P hP ↦ absurd (show P ∈ F from hP) (he ▸ notMem_empty P)⟩
    · obtain ⟨P₀, hP₀, hmin⟩ := hFc.exists_isMinOn hne (hc θ).continuous_Γ.continuousOn
      refine ⟨E.Γ P₀ θ, (E.Γ_nonneg _ _).lt_of_ne fun h0 ↦ ?_, fun P hP ↦ isMinOn_iff.1 hmin P hP⟩
      have h2 : δ ≤ Metric.infDist P₀ (M.uni '' E.W θ) := hP₀
      rw [Metric.infDist_zero_of_mem ((E.Γ_eq_zero_iff P₀ θ).1 h0.symm)] at h2
      exact absurd h2 (not_le.2 hδ)
  choose η hη hle using h1
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact ⟨1, one_pos, fun θ ↦ isEmptyElim θ⟩
  · obtain ⟨θ₀, hθ₀⟩ := Finite.exists_min η
    exact ⟨η θ₀, hη θ₀, fun θ P hP ↦ (hθ₀ θ).trans (hle θ P hP)⟩

/-- **Footnote after Theorem 6.** For every threshold `δ > 0`, the expected share of periods in
which the distance of posted prices from the set of competitive equilibria is at least `δ` is
arbitrarily small in the long run, if shocks are rare. -/
theorem eventually_average_far_lt [Nontrivial Θ] (E : Economy M Θ)
    (hc : ∀ θ, E.ContinuousClearing θ)
    (R : ShockRates Θ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∃ α₀ > 0, ∀ α, 0 < α → α ≤ α₀ → α ≤ 1 → ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ],
      R.IsChain α Λ →
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))) (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownC measurable_ownC sig Λ β φ a →
        ∀ᶠ T : ℕ in atTop, 1 / T * ∑ t ∈ Finset.range T,
          Λ.real {θ | δ ≤ Metric.infDist (a θ t).posted (M.uni '' E.W (θ t))} < ε := by
  obtain ⟨η, hη, hle⟩ := E.exists_le_Γ_of_far hc hδ
  obtain ⟨α₀, hα₀, h1⟩ := eventually_average_Γ_lt E R hβ0 hβ1 hsig (mul_pos hε hη)
  refine ⟨α₀, hα₀, fun α h2 h3 h4 Λ _ hΛ φ a h ↦ ?_⟩
  filter_upwards [h1 α h2 h3 h4 Λ hΛ φ a h] with T hT
  have hreg : ∀ᵐ θ ∂Λ, θ ∈ E.regularPaths ownC measurable_ownC sig φ a := h.follows
  have hint : ∀ t, Integrable (fun θ ↦ E.Γ (a θ t).posted (θ t)) Λ :=
    fun t ↦ (knownAt_Γ hsig t).integrable hreg
  -- Markov's inequality
  have h5 : ∀ t, η * Λ.real {θ | δ ≤ Metric.infDist (a θ t).posted (M.uni '' E.W (θ t))} ≤
      ∫ θ, E.Γ (a θ t).posted (θ t) ∂Λ := fun t ↦
    (mul_le_mul_of_nonneg_left (measureReal_mono fun θ hθ ↦ hle _ _ hθ) hη.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun θ ↦ E.Γ_nonneg _ _) (hint t) η)
  rw [integral_finsetSum _ fun t _ ↦ hint t] at hT
  have h6 : η * (1 / T * ∑ t ∈ Finset.range T,
      Λ.real {θ | δ ≤ Metric.infDist (a θ t).posted (M.uni '' E.W (θ t))}) < η * ε := by
    calc _ = 1 / T * ∑ t ∈ Finset.range T,
          η * Λ.real {θ | δ ≤ Metric.infDist (a θ t).posted (M.uni '' E.W (θ t))} := by
            rw [← Finset.mul_sum]; ring
      _ ≤ 1 / T * ∑ t ∈ Finset.range T, ∫ θ, E.Γ (a θ t).posted (θ t) ∂Λ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ h5 t) (by positivity)
      _ < η * ε := by linarith
  exact lt_of_mul_lt_mul_left h6 hη.le

end Economy

end PostedPrices
