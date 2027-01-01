/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Shocks.Chain
public import PostedPrices.Equilibrium.Convergence

/-!
# Expected pricing error under rare shocks

Under (C) with price-invariant extra signals, the first `T` economies determine the first
`T` observations on paths of compliance. For a prefix of positive probability this bounds
each seller's surprise by the negative log probability of that prefix. Theorem 3 then
bounds cumulative pricing error almost surely. Integrating and applying the entropy
bound for the Markov chain gives Theorem 6(i) on the expected time average.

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
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j} {β α : ℝ}
  {R : ShockRates Θ} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {a : (ℕ → Θ) → ℕ → M.Asks}

variable (E) in
omit [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- Paths on which almost every seller of each good follows the prescribed pricing rule. -/
def regularPaths (own : ℝ × ℝ → Y) (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (a : (ℕ → Θ) → ℕ → M.Asks) :
    Set (ℕ → Θ) := {θ | E.Follows own hown sig φ (ae volume) (a θ) θ}

omit [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype J] in
/-- Along these paths the first `t` economies determine posted prices in period `t` under price
invariance. -/
lemma knownAt_posted [Finite J] (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (t : ℕ) :
    KnownAt (E.regularPaths own hown sig φ a) t fun θ ↦ (a θ t).posted := by
  cases nonempty_fintype J
  exact fun _ hω _ hω' h ↦ Follows.posted_eq hsig hω hω' h

omit [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype J] in
/-- Along these paths the first `t + 1` economies determine market conditions in period `t`
under price invariance. -/
lemma knownAt_truth [Finite J] (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (t : ℕ)
    (j : J) : KnownAt (E.regularPaths own hown sig φ a) (t + 1)
      fun θ ↦ E.truth j (sig j) (a θ) θ t := by
  cases nonempty_fintype J
  intro ω hω ω' hω' h
  have h1 :=
    knownAt_posted (E := E) hsig t ω hω ω' hω' fun s hs ↦ h s (hs.trans (Nat.lt_succ_self _))
  dsimp only at h1
  have h2 := hsig j _ _ (ω t) h1
  simp only [truth]
  rw [h1, h2, h t (Nat.lt_succ_self t)]

omit [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma knownAt_Γ (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ) (t : ℕ) :
    KnownAt (E.regularPaths own hown sig φ a) (t + 1) fun θ ↦ E.Γ (a θ t).posted (θ t) := by
  intro ω hω ω' hω' h
  have h1 :=
    knownAt_posted (E := E) hsig t ω hω ω' hω' fun s hs ↦ h s (hs.trans (Nat.lt_succ_self _))
  dsimp only at h1 ⊢
  rw [h1, h t (Nat.lt_succ_self t)]

omit [Fintype Θ] [DecidableEq Θ] [MeasurableSingletonClass Θ] [Fintype J] in
/-- For a regular path whose first `T` economies have positive joint probability, each seller's
surprise at `T` under the induced belief is at most the negative log of that probability. -/
lemma surprise_le_path [Finite J]
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash own hown sig Λ β φ a) {θ : ℕ → Θ}
    (hθ : θ ∈ E.regularPaths own hown sig φ a) {T : ℕ} (hpos : 0 < ShockRates.pathProb Λ T θ)
    (j : J) (i : Firm) :
    (M.view own hown j).surprise (E.belief sig Λ a j) (φ j i) (E.truth j (sig j) (a θ) θ) T ≤
      ENNReal.ofReal (-Real.log (ShockRates.pathProb Λ T θ)) := by
  refine RepeatedProblem.surprise_le_path (D := (M.view own hown j).problem)
    (h.aemeasurable_truth j) (φ j i) (Ω₀ := E.regularPaths own hown sig φ a)
    h.follows (fun z hz he s hsT b _ ↦ ?_) hpos
  have e := knownAt_truth hsig s j z hz θ hθ (fun r hr ↦ he r (by omega))
  change (M.view own hown j).see s b _ = (M.view own hown j).see s b _
  simp only [Market.view, e]

variable [∀ j, MeasurableSingletonClass (X j)]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}

omit [DecidableEq Θ] [Fintype Θ] in
/-- Almost surely, cumulative pricing error over the first `T` periods is at most `K J` times
the negative log probability of the first `T` economies. -/
theorem ae_sum_Γ_le_log_path [Finite Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (T : ℕ) :
    ∀ᵐ θ ∂Λ, ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t) ≤
      M.K β * Fintype.card J * -Real.log (ShockRates.pathProb Λ T θ) := by
  cases nonempty_fintype Θ
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have hreg : ∀ᵐ θ ∂Λ, θ ∈ E.regularPaths ownC measurable_ownC sig φ a := h.follows
  have hK := M.K_nonneg hβ1
  filter_upwards [hreg, ShockRates.ae_pathProb_pos Λ T] with θ hθ hpos
  have h2 := sum_Γ_le hβ0 hβ1 hθ (Q := fun j _ ↦ E.belief sig Λ a j) h.optimal T
  have hlog : 0 ≤ -Real.log (ShockRates.pathProb Λ T θ) :=
    neg_nonneg.2 (Real.log_nonpos hpos.le measureReal_le_one)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans ?_)
  have h3 : ∑ j, ∫⁻ i : Firm, (M.view ownC measurable_ownC j).surprise (E.belief sig Λ a j)
      (φ j i) (E.truth j (sig j) (a θ) θ) T ≤
      ∑ _j : J, ENNReal.ofReal (-Real.log (ShockRates.pathProb Λ T θ)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine (lintegral_mono fun i ↦ surprise_le_path hsig h hθ hpos j i).trans ?_
    simp
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Theorem 6(i)**. Under (C) with price-invariant extra signals, for any Nash equilibrium and
`T ≥ 1`, cumulative pricing error is integrable and `(1/T) E ∑_{t<T} Γ(P^t, θ_t) ≤ K J [ln
|Θ| / T + α (1 + ln ((|Θ| - 1) / α))]`. -/
theorem average_Γ_le [Nontrivial Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 < α) (h1 : α ≤ 1)
    (hΛ : R.IsChain α Λ) (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun θ ↦ ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) Λ ∧
    1 / T * ∫ θ, ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t) ∂Λ ≤
      M.K β * Fintype.card J * (Real.log (Fintype.card Θ) / T +
        α * (1 + Real.log ((Fintype.card Θ - 1) / α))) := by
  have hreg : ∀ᵐ θ ∂Λ, θ ∈ E.regularPaths ownC measurable_ownC sig φ a := h.follows
  have hint : Integrable (fun θ ↦ ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) Λ :=
    integrable_finsetSum _ fun t _ ↦ (knownAt_Γ hsig t).integrable hreg
  refine ⟨hint, ?_⟩
  have hK := M.K_nonneg hβ1
  exact ShockRates.IsChain.average_le h0 h1 hΛ hT hint (by positivity)
    (ae_sum_Γ_le_log_path hβ0 hβ1 hsig h T)

/-- The bound in Theorem 6(i) for the long-run average goes to zero as shocks become rare. -/
theorem tendsto_bound_zero (Θ : Type*) [Fintype Θ] [Nontrivial Θ] (C : ℝ) :
    Tendsto (fun α : ℝ ↦ C * (α * (1 + Real.log ((Fintype.card Θ - 1) / α)))) (𝓝[>] 0) (𝓝 0) := by
  have hN := ShockRates.one_le_card_sub_one (Θ := Θ)
  have h1 : Tendsto (fun α : ℝ ↦ α * (1 + Real.log (Fintype.card Θ - 1)) - Real.log α * α)
      (𝓝[>] 0) (𝓝 (0 * (1 + Real.log (Fintype.card Θ - 1)) - 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    · have := tendsto_log_mul_rpow_nhdsGT_zero one_pos
      simpa using this
  rw [zero_mul, sub_zero] at h1
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [Real.log_div (by linarith) (ne_of_gt hα)]; ring

/-- **Theorem 6(i)**. For any `ε > 0`, if `α > 0` is sufficiently small, every Nash equilibrium
under (C) with price-invariant extra signals has expected average pricing error below `ε`
for all sufficiently large horizons. -/
theorem eventually_average_Γ_lt [Nontrivial Θ] (E : Economy M Θ) (R : ShockRates Θ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ > 0, ∀ α, 0 < α → α ≤ α₀ → α ≤ 1 → ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ],
      R.IsChain α Λ →
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))) (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownC measurable_ownC sig Λ β φ a →
        ∀ᶠ T : ℕ in atTop,
          1 / T * ∫ θ, ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t) ∂Λ < ε := by
  have h1 := (tendsto_bound_zero Θ (M.K β * Fintype.card J)).eventually_lt_const (half_pos hε)
  obtain ⟨α₀, hα₀, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  refine ⟨α₀, hα₀, fun α h3 h4 h5 Λ _ hΛ φ a h ↦ ?_⟩
  have h6 : M.K β * Fintype.card J * (α * (1 + Real.log ((Fintype.card Θ - 1) / α))) < ε / 2 :=
    h2 ⟨h3, h4⟩
  have h7 : Tendsto (fun T : ℕ ↦ M.K β * Fintype.card J * (Real.log (Fintype.card Θ) / T))
      atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Fintype.card Θ))).const_mul
      (M.K β * Fintype.card J)
    rwa [mul_zero] at this
  filter_upwards [h7.eventually_lt_const (half_pos hε), eventually_ge_atTop 1] with T h8 hT
  have h9 := (average_Γ_le hβ0 hβ1 h3 h5 hΛ hsig h hT).2
  rw [mul_add] at h9
  linarith

end Economy

end PostedPrices
