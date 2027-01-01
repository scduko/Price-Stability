/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Extensions.ContinuumLearning

/-!
# Pricing error for a single good (Section 4.2)

Theorem 3 requires optimal rules only in the market whose error it bounds. This file shows how the
bound changes if some sellers in this market experiment or make mistakes. There can be any set of
goods.

* `Economy.ofReal_Γat_le_add`: from bounds for single firms to a bound for the market. The firms
  outside a set `G` can do anything, and each of them adds at most `V_j + B`.
* `Economy.Γat_le_of_group`: **extension of (16) to a group of sellers**,
  `Γ_j^t ≤ (V_j + B) α + K_j ∫_G e_i^t di + C_j (1 - α) δ_t`. The integral is the lower integral
  `∫⁻`, so the probabilities `e_i^t` need not be measurable in `i`.
* `Economy.tendsto_average_Γat`: if the surprise of almost every firm grows more slowly than time,
  the average error goes to zero.
* `Economy.eventually_Γat_lt_of_group`: `limsup Γ_j^t ≤ (V_j + B) α + C_j (1 - α) d` if `e_i^t → 0`
  on `G` and `δ_t → d`.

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

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ) {j : J}

/-- Bounds for the firms in `G` give a bound for the market. Nothing is supposed about other
firms. -/
theorem ofReal_Γat_le_add (a : M.Asks) (θ : Θ) {G : Set Firm} (hG : MeasurableSet G)
    {R : Firm → ℝ≥0∞}
    (h : ∀ᵐ i, i ∈ G → ENNReal.ofReal (E.contribution j a θ i) ≤ R i) :
    ENNReal.ofReal (E.Γat j a.posted θ) ≤
      ENNReal.ofReal (((M.good j).V + M.B) * volume.real Gᶜ) + ∫⁻ i in G, R i := by
  refine (ENNReal.ofReal_le_ofReal (E.Γat_le_integral_contribution a θ)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (E.integrable_contribution a θ)
    (Eventually.of_forall fun i ↦ E.contribution_nonneg a θ i),
      ← lintegral_add_compl _ hG, add_comm]
  have hV : 0 ≤ (M.good j).V + M.B := add_nonneg (M.good j).V_pos.le M.B_pos.le
  refine add_le_add ?_ (lintegral_mono_ae ((ae_restrict_iff' hG).2 h))
  calc ∫⁻ i in Gᶜ, ENNReal.ofReal (E.contribution j a θ i) ≤ ∫⁻ _ in Gᶜ,
         ENNReal.ofReal ((M.good j).V + M.B) :=
        lintegral_mono fun i ↦ ENNReal.ofReal_le_ofReal (E.contribution_le a θ i)
    _ = _ := by rw [setLIntegral_const, ENNReal.ofReal_mul hV, ofReal_measureReal]

/-- If each firm adds up its errors to at most `R i`, the errors of the market add up to at most the
integral of `R`. -/
theorem ofReal_sum_Γat_le (a : ℕ → M.Asks) (θ : ℕ → Θ) {T : ℕ} {R : Firm → ℝ≥0∞}
    (h : ∀ᵐ i, ENNReal.ofReal (∑ t ∈ Finset.range T, E.contribution j (a t) (θ t) i) ≤ R i) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤ ∫⁻ i, R i := by
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ ↦
    E.Γat_le_integral_contribution (a t) (θ t))).trans ?_
  have h1 := ofReal_sum_integral_le (K := 1) (fun t i ↦ E.contribution_nonneg (a t) (θ t) i)
    (fun t ↦ E.integrable_contribution (a t) (θ t)) (S := R) (T := T) (by simpa using h)
  simpa using h1

variable {E} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    [MeasurableSingletonClass Obs]
  {V : View (M.good j) Ω Obs} {β : ℝ} {μ : Firm → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {φ : Firm → PricingRule (M.good j) Obs} {ω₀ : Ω} {δ : ℕ → ℝ}

/-- **Extension of (16).** On a measurable group `G` of mass `1 - α`, almost every seller sees
its market's prices, its sales and its turnaway volume, assigns positive probability to its
history and follows a rule with tolerance `δ t`. The other sellers contribute at most
`(V_j + B) α` to the upper bound on market error. -/
theorem Γat_le_of_group (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales) (hP : V.SeesPrices)
    (hQ : V.SeesAway) {a : M.Asks} {θ : Θ} {t : ℕ}
    (hδ : 0 ≤ δ t) (hcond : V.cond t ω₀ = (a.posted j, E.v j a.posted θ)) {G : Set Firm}
    (hG : MeasurableSet G) (hfol : ∀ᵐ i, i ∈ G → a j i = φ i (V.hist (φ i) ω₀ t))
    (hopt : ∀ᵐ i, i ∈ G → V.IsNearOptimal (μ i) β δ (φ i))
    (hh : ∀ᵐ i, i ∈ G → μ i (V.event (φ i) (V.hist (φ i) ω₀ t)) ≠ 0) :
    ENNReal.ofReal (E.Γat j a.posted θ) ≤ ENNReal.ofReal (((M.good j).V + M.B) * volume.real Gᶜ) +
      ENNReal.ofReal ((M.good j).K β) * (∫⁻ i in G, ENNReal.ofReal (V.doubt (μ i) (φ i) ω₀ t)) +
        ENNReal.ofReal ((M.good j).C * volume.real G * δ t) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hC := (M.good j).C_pos
  have hK : 0 ≤ (M.good j).K β := div_nonneg (mul_nonneg hC.le (M.good j).V_pos.le) hβ.le
  refine (E.ofReal_Γat_le_add a θ hG (R := fun i ↦ ENNReal.ofReal ((M.good j).K β) *
    ENNReal.ofReal (V.doubt (μ i) (φ i) ω₀ t) +
    ENNReal.ofReal ((M.good j).C * δ t)) ?_).trans (le_of_eq ?_)
  · filter_upwards [hfol, hopt, hh] with i h1 h2 h3 hi
    rw [← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_add (mul_nonneg hK (View.doubt_nonneg _ _ _)) (mul_nonneg hC.le hδ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := View.abs_ask_sub_add_le hβ0 hβ1 (h2 hi) hS hP hQ hδ (h3 hi) (C := M.B) M.B_pos.le
    rw [← h1 hi] at h4
    unfold View.marginal View.sold at h4
    rw [hcond] at h4
    refine le_trans h4 (le_of_eq ?_)
    change (M.good j).C * _ = (M.good j).C * (M.good j).V / (1 - β) * _ + _
    ring
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const, add_assoc, mul_right_comm, ENNReal.ofReal_mul (mul_nonneg hC.le hδ),
        ofReal_measureReal]

/-- **The limit in Section 4.2.** If in addition `e_i^t → 0` for almost all firms in `G` and
`δ_t → d`, then `limsup Γ_j^t ≤ (V_j + B) α + C_j (1 - α) d`. -/
theorem eventually_Γat_lt_of_group (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales)
    (hP : V.SeesPrices) (hQ : V.SeesAway) {a : ℕ → M.Asks}
    {θ : ℕ → Θ} (hδ : ∀ t, 0 ≤ δ t) {d : ℝ} (hd : Tendsto δ atTop (𝓝 d))
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t))) {G : Set Firm}
    (hG : MeasurableSet G) (hfol : ∀ t, ∀ᵐ i, i ∈ G → a t j i = φ i (V.hist (φ i) ω₀ t))
    (hopt : ∀ᵐ i, i ∈ G → V.IsNearOptimal (μ i) β δ (φ i))
    (hfore : ∀ᵐ i, i ∈ G → V.Foresees (μ i) (φ i) ω₀) {ε : ℝ}
    (hε : ((M.good j).V + M.B) * volume.real Gᶜ + (M.good j).C * volume.real G * d < ε) :
    ∀ᶠ t in atTop, E.Γat j (a t).posted (θ t) < ε := by
  have hV : 0 ≤ (M.good j).V + M.B := add_nonneg (M.good j).V_pos.le M.B_pos.le
  have hd0 : 0 ≤ d := ge_of_tendsto' hd hδ
  have hCG : 0 ≤ (M.good j).C * volume.real G := mul_nonneg (M.good j).C_pos.le measureReal_nonneg
  have h1 : Tendsto (fun t ↦ ∫⁻ i in G, ENNReal.ofReal (V.doubt (μ i) (φ i) ω₀ t)) atTop (𝓝 0) := by
    refine tendsto_lintegral_zero_of_bounded ENNReal.one_ne_top (fun t i ↦ ?_) ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (View.doubt_le_one _ _ _)
    · refine (ae_restrict_iff' hG).2 (hfore.mono fun i hi hiG ↦ ?_)
      have := ENNReal.tendsto_ofReal (hi hiG)
      rwa [ENNReal.ofReal_zero] at this
  have h2 : Tendsto (fun t ↦ ENNReal.ofReal (((M.good j).V + M.B) * volume.real Gᶜ) +
      ENNReal.ofReal ((M.good j).K β) * (∫⁻ i in G, ENNReal.ofReal (V.doubt (μ i) (φ i) ω₀ t)) +
        ENNReal.ofReal ((M.good j).C * volume.real G * δ t)) atTop
      (𝓝 (ENNReal.ofReal (((M.good j).V + M.B) * volume.real Gᶜ) + 0 +
        ENNReal.ofReal ((M.good j).C * volume.real G * d))) := by
    refine (tendsto_const_nhds.add ?_).add (ENNReal.tendsto_ofReal (hd.const_mul _))
    have := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := (M.good j).K β)))
    rwa [mul_zero] at this
  rw [add_zero, ← ENNReal.ofReal_add (mul_nonneg hV measureReal_nonneg) (mul_nonneg hCG hd0)] at h2
  have hε0 : 0 < ε :=
    (add_nonneg (mul_nonneg hV measureReal_nonneg) (mul_nonneg hCG hd0)).trans_lt hε
  filter_upwards [h2.eventually (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hε0).2 hε))] with t ht
  refine (ENNReal.ofReal_lt_ofReal_iff hε0).1 (lt_of_le_of_lt ?_ ht)
  exact Γat_le_of_group hβ0 hβ1 hS hP hQ (hδ t) (hcond t) hG (hfol t) hopt
    (hfore.mono fun i hi hiG ↦ (hi hiG).ne_zero t)

/-- **Average errors.** Suppose that the rules of almost all firms of good `j` are optimal, and that
the surprise of almost every one of them grows more slowly than time: `S_i^T / T → 0`. No uniformity
across firms is needed. Then the average error of the market goes to zero. -/
theorem tendsto_average_Γat (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales) (hP : V.SeesPrices)
    (hQ : V.SeesAway) {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (hslow : ∀ᵐ i, Tendsto (fun T : ℕ ↦ V.surprise (μ i) (φ i) ω₀ T / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) / T) atTop (𝓝 0) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hC := (M.good j).C_pos
  have hK : 0 < (M.good j).K β := div_pos (mul_pos hC (M.good j).V_pos) hβ
  have hVB : 0 ≤ (M.good j).V + M.B := add_nonneg (M.good j).V_pos.le M.B_pos.le
  -- the average contribution of a firm
  let r : ℕ → Firm → ℝ := fun T i ↦ (∑ t ∈ Finset.range T, E.contribution j (a t) (θ t) i) / T
  have hr0 : ∀ T i, 0 ≤ r T i := fun T i ↦
    div_nonneg (Finset.sum_nonneg fun t _ ↦ E.contribution_nonneg _ _ i) (Nat.cast_nonneg _)
  have hrV : ∀ T i, r T i ≤ (M.good j).V + M.B := fun T i ↦ by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hVB ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ E.contribution_le (a t) (θ t) i).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  have hri : ∀ T, Integrable (r T) := fun T ↦
    (integrable_finsetSum _ fun t _ ↦ E.integrable_contribution (a t) (θ t)).div_const _
  have hlim : ∀ᵐ i, Tendsto (fun T ↦ r T i) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hfol, hopt, hslow] with i h1 h2 h3
    have h4 : ∀ T : ℕ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.contribution j (a t) (θ t) i) ≤
        ENNReal.ofReal ((M.good j).K β) * V.surprise (μ i) (φ i) ω₀ T := fun T ↦ by
      refine RepeatedProblem.sum_le_surprise (D := V.problem) hK (fun t ht ↦ ?_) T
      have h5 := View.abs_ask_sub_add_le hβ0 hβ1 h2.isNearOptimal hS hP hQ (le_refl (0 : ℝ))
        (show μ i (V.event (φ i) (V.hist (φ i) ω₀ t)) ≠ 0 from ht) (C := M.B) M.B_pos.le
      rw [← h1 t] at h5
      unfold View.marginal View.sold at h5
      rw [hcond, add_zero] at h5
      refine h5.trans (le_of_eq ?_)
      change (M.good j).C * _ = (M.good j).C * (M.good j).V / (1 - β) * V.doubt (μ i) (φ i) ω₀ t
      ring
    have h6 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofReal_ne_top (r := (M.good j).K β)))
    rw [mul_zero] at h6
    have h7 : Tendsto (fun T ↦ ENNReal.ofReal (r T i)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hT), ENNReal.ofReal_natCast, ← mul_div_assoc]
      exact ENNReal.div_le_div_right (h4 T) _
    have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h7
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hr0 _ i), ENNReal.toReal_zero] using h8
  have hint : Tendsto (fun T ↦ ∫ i, r T i) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Firm, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M.good j).V + M.B)
      (fun T ↦ (hri T).aestronglyMeasurable) (integrable_const _)
      (fun T ↦ Eventually.of_forall fun i ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_of_nonneg (hr0 T i)]; exact hrV T i
  refine squeeze_zero (fun T ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ E.Γat_nonneg _ _ _)
    (Nat.cast_nonneg _)) (fun T ↦ ?_) hint
  rw [show ∫ i, r T i = (∫ i, ∑ t ∈ Finset.range T, E.contribution j (a t) (θ t) i) / T from
    integral_div _ _, integral_finsetSum _ fun t _ ↦ E.integrable_contribution (a t) (θ t)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ ↦ E.Γat_le_integral_contribution (a t) (θ t)) (Nat.cast_nonneg _)

end Economy

end PostedPrices
