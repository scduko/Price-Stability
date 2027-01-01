/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.OptimalRules
public import PostedPrices.Shocks.Chain

/-!
# Learning in a population

Suppose a nonnegative quantity `r t i` is bounded by a constant times individual `i`'s doubt in
period `t` whenever the history has positive probability. Cumulative doubt is bounded by
surprise. Integrating gives the aggregate bound `RepeatedProblem.sum_integral_le`, with an
additive allowance for near-optimality in `sum_integral_le_add`. The pricing application bounds
the ask–marginal value gap and weighted unsold volume.

When the first `T` states determine the history, `RepeatedProblem.surprise_le_path` bounds
surprise under the induced belief by the negative log probability of that prefix.
`ShockRates.IsChain.average_le` turns this bound into an expected time average.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- Integrate individual bounds to control the sum of population totals. -/
lemma ofReal_sum_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf0 : ∀ t i, 0 ≤ f t i) (hfi : ∀ t, Integrable (f t) μ) {T : ℕ} {S : α → ℝ≥0∞} {K : ℝ}
    (h : ∀ᵐ i ∂μ, ENNReal.ofReal (∑ t ∈ Finset.range T, f t i) ≤ ENNReal.ofReal K * S i) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∫ i, f t i ∂μ) ≤ ENNReal.ofReal K * ∫⁻ i, S i ∂μ := by
  rw [← integral_finsetSum _ fun t _ ↦ hfi t,
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun t _ ↦ hfi t)
      (Eventually.of_forall fun i ↦ Finset.sum_nonneg fun t _ ↦ hf0 t i),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae h

/-- If numbers `Γ t ≥ 0` add up to at most `L < ∞`, there are at most `L / δ` periods in which they
exceed `δ`. -/
lemma card_periods_le' {Γ : ℕ → ℝ} (h0 : ∀ t, 0 ≤ Γ t) {L : ℝ} (hL : 0 ≤ L)
    (h : ∑' t, ENNReal.ofReal (Γ t) ≤ ENNReal.ofReal L) :
    Summable Γ ∧ ∑' t, Γ t ≤ L ∧
      ∀ δ > 0, {t | δ < Γ t}.Finite ∧ ({t | δ < Γ t}.ncard : ℝ) ≤ L / δ := by
  have hpart : ∀ s : Finset ℕ, ∑ t ∈ s, Γ t ≤ L := fun s ↦ by
    have h1 := (sum_le_tsum (f := fun t ↦ ENNReal.ofReal (Γ t)) s).trans h
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ h0 t] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hL).1 h1
  have hsum : Summable Γ := summable_of_sum_le h0 hpart
  refine ⟨hsum, hsum.tsum_le_of_sum_le hpart, fun δ hδ ↦ ?_⟩
  have hcard : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ {t | δ < Γ t} → (s.card : ℝ) ≤ L / δ := by
    intro s hs
    rw [le_div_iff₀ hδ, ← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum s Γ δ fun t ht ↦ (hs ht).le).trans (hpart s)
  have hfin : {t | δ < Γ t}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊L / δ⌋₊ + 1)
    have h1 := hcard s hs
    rw [hc] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one (L / δ)]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard _ (by simp)

namespace RepeatedProblem

variable {A : Type*} [MeasurableSpace A] {S : Set A} {Ω Obs : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Obs] {D : RepeatedProblem S Ω Obs} [MeasurableSingletonClass A]
  [MeasurableSingletonClass Obs]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- If two states give identical observations for all feasible actions before period `t`, then
each rule produces the same history at `t` in those states. -/
lemma hist_congr_of_see (φ : Rule S Obs) {ω ω' : Ω} {t : ℕ}
    (h : ∀ s < t, ∀ a ∈ S, D.see s a ω = D.see s a ω') : D.hist φ ω t = D.hist φ ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist_succ, hist_succ, ih fun s hs ↦ h s (hs.trans (Nat.lt_succ_self t)),
      h t (Nat.lt_succ_self t) _ (φ.mem _)]

/-- If an individual's loss is at most `K` times their doubt, their losses add up to at most `K`
times their surprise. -/
theorem sum_le_surprise {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} {ω₀ : Ω}
    {r : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ t, μ (D.event φ (D.hist φ ω₀ t)) ≠ 0 → r t ≤ K * D.doubt μ φ ω₀ t) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, r t) ≤ ENNReal.ofReal K * D.surprise μ φ ω₀ T := by
  by_cases hh : μ (D.event φ (D.hist φ ω₀ T)) = 0
  · rw [surprise, ite_eq_left hh, ENNReal.mul_top (by simpa using hK)]; exact le_top
  rw [surprise, ite_eq_right hh, ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_doubt_le_log _ _ _ _ hh) hK.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht ↦
    h t (measure_event_ne_zero_of_le (Finset.mem_range.1 ht).le hh)

variable {I : Type*} [MeasurableSpace I] {ν : Measure I} {μ : I → Measure Ω}
  [∀ i, IsProbabilityMeasure (μ i)] {φ : I → Rule S Obs} {ω₀ : Ω} {r : ℕ → I → ℝ} {K : ℝ}

/-- The losses of a population add up to at most `K` times its surprise. -/
theorem sum_integral_le (hK : 0 < K) (hr0 : ∀ t i, 0 ≤ r t i) (hri : ∀ t, Integrable (r t) ν)
    (h : ∀ᵐ i ∂ν, ∀ t, μ i (D.event (φ i) (D.hist (φ i) ω₀ t)) ≠ 0 →
      r t i ≤ K * D.doubt (μ i) (φ i) ω₀ t) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∫ i, r t i ∂ν) ≤
      ENNReal.ofReal K * ∫⁻ i, D.surprise (μ i) (φ i) ω₀ T ∂ν :=
  ofReal_sum_integral_le hr0 hri (h.mono fun _ hi ↦ sum_le_surprise hK hi T)

/-- A version of `sum_integral_le` in which each individual can lose `η t` more in period `t`,
for instance because their rule is only nearly optimal. -/
theorem sum_integral_le_add [IsProbabilityMeasure ν] (hK : 0 < K)
    (hri : ∀ t, Integrable (r t) ν) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (h : ∀ᵐ i ∂ν, ∀ t, μ i (D.event (φ i) (D.hist (φ i) ω₀ t)) ≠ 0 →
      r t i ≤ K * D.doubt (μ i) (φ i) ω₀ t + η t) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∫ i, r t i ∂ν) ≤
      ENNReal.ofReal K * ∫⁻ i, D.surprise (μ i) (φ i) ω₀ T ∂ν +
        ENNReal.ofReal (∑ t ∈ Finset.range T, η t) := by
  have h1 : ∀ t, Integrable (fun i ↦ max (r t i - η t) 0) ν := fun t ↦
    ((hri t).sub (integrable_const _)).sup (integrable_const _)
  have h2 :=
    sum_integral_le (D := D) (μ := μ) (φ := φ) (ω₀ := ω₀) (r := fun t i ↦ max (r t i - η t) 0)
    hK (fun _ _ ↦ le_max_right _ _) h1 (h.mono fun i hi t ht ↦ max_le (by linarith [hi t ht])
      (mul_nonneg hK.le (doubt_nonneg _ _ _))) T
  refine le_trans ?_ (add_le_add_left h2 _)
  have h3 : ∀ t, 0 ≤ ∫ i, max (r t i - η t) 0 ∂ν := fun t ↦ integral_nonneg fun _ ↦ le_max_right _ _
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun t _ ↦ h3 t) (Finset.sum_nonneg fun t _ ↦ hη t),
    ← Finset.sum_add_distrib]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ ↦ ?_)
  have h4 : ∫ i, r t i ∂ν ≤ ∫ i, (max (r t i - η t) 0 + η t) ∂ν :=
    integral_mono (hri t) ((h1 t).add (integrable_const _)) fun i ↦ by
      linarith [le_max_left (r t i - η t) 0]
  rwa [integral_add (h1 t) (integrable_const _), integral_const, probReal_univ, one_smul] at h4

/-- For a finite population measure, the integral of a uniformly bounded, nonnegative,
integrable quantity controlled by doubt tends to zero if almost every individual assigns
positive probability to the realised state. -/
theorem tendsto_integral [IsFiniteMeasure ν] {C : ℝ} (hr0 : ∀ t i, 0 ≤ r t i)
    (hri : ∀ t, Integrable (r t) ν) (hrC : ∀ t i, r t i ≤ C)
    (h : ∀ᵐ i ∂ν, ∀ t, μ i (D.event (φ i) (D.hist (φ i) ω₀ t)) ≠ 0 →
      r t i ≤ K * D.doubt (μ i) (φ i) ω₀ t) (htruth : ∀ᵐ i ∂ν, μ i {ω₀} ≠ 0) :
    Tendsto (fun t ↦ ∫ i, r t i ∂ν) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ : I, (0 : ℝ) ∂ν by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun t ↦ (hri t).aestronglyMeasurable) (integrable_const _)
    (fun t ↦ Eventually.of_forall fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (hr0 t i)]; exact hrC t i
  · filter_upwards [h, htruth] with i hi hti
    have h1 := summable_doubt (D := D) (μ := μ i) (φ := φ i) (ω := ω₀)
      (measure_alike_ne_zero hti)
    have h2 := h1.tendsto_atTop_zero.const_mul K
    rw [mul_zero] at h2
    refine squeeze_zero (fun t ↦ hr0 t i) (fun t ↦ hi t fun h0 ↦ ?_) h2
    exact hti (measure_mono_null (singleton_subset_iff.2 (mem_event_hist _ _ _)) h0)

/-! ### Beliefs that are right -/

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- Fix a path with a prefix of positive probability through the first `T` states. If almost
every path with this prefix gives the same observations up to `T` for every feasible action,
surprise under the induced belief is at most the negative log probability of the prefix. -/
theorem surprise_le_path {Θ : Type*} [MeasurableSpace Θ] {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ] {τ : (ℕ → Θ) → Ω} (hτ : AEMeasurable τ Λ) (φ : Rule S Obs)
    {Ω₀ : Set (ℕ → Θ)} (hΩ : ∀ᵐ θ ∂Λ, θ ∈ Ω₀) {θ : ℕ → Θ} {T : ℕ}
    (h : ∀ θ' ∈ Ω₀, (∀ s < T, θ' s = θ s) → ∀ s < T, ∀ a ∈ S,
      D.see s a (τ θ') = D.see s a (τ θ))
    (hpos : 0 < ShockRates.pathProb Λ T θ) :
    D.surprise (Λ.map τ) φ (τ θ) T ≤ ENNReal.ofReal (-Real.log (ShockRates.pathProb Λ T θ)) := by
  have := (Measure.isProbabilityMeasure_map_iff hτ).2 inferInstance
  set E := D.event φ (D.hist φ (τ θ) T) with hE
  have h1 : Λ {θ' | ∀ s < T, θ' s = θ s} ≤ Λ.map τ E := by
    refine le_trans ?_ (Measure.le_map_apply hτ E)
    refine measure_mono_ae (hΩ.mono fun θ' hθ' hs ↦ ?_)
    change D.hist _ _ _ = _
    rw [length_hist]
    exact hist_congr_of_see _ (h θ' hθ' hs)
  have h2 : ShockRates.pathProb Λ T θ ≤ (Λ.map τ).real E :=
    ENNReal.toReal_mono (measure_ne_top _ _) h1
  have h3 : 0 < (Λ.map τ).real E := hpos.trans_le h2
  unfold surprise
  rw [← hE, ite_eq_right (fun h0 ↦ by rw [measureReal_def, h0] at h3; simp at h3)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, Real.log_inv]
  exact neg_le_neg (Real.log_le_log hpos h2)

end RepeatedProblem

/-- If an integrable total `F` is almost surely at most `C` times the negative log probability
of the first `T` states of the Markov chain, then `E[F] / T ≤ C [ln |Θ| / T + α (1 + ln
((|Θ| - 1) / α))]`. -/
theorem ShockRates.IsChain.average_le {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Nontrivial Θ] {R : ShockRates Θ} {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ] {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hΛ : R.IsChain α Λ)
    {F : (ℕ → Θ) → ℝ} {T : ℕ} (hT : 1 ≤ T) (hF : Integrable F Λ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ θ ∂Λ, F θ ≤ C * -Real.log (ShockRates.pathProb Λ T θ)) :
    1 / T * ∫ θ, F θ ∂Λ ≤
      C * (Real.log (Fintype.card Θ) / T + α * (1 + Real.log ((Fintype.card Θ - 1) / α))) := by
  have h2 := integral_mono_ae hF ((ShockRates.integrable_log_pathProb T).const_mul _) h
  rw [integral_const_mul] at h2
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have h3 := hΛ.integral_log_path_le h0 h1 S
  have h4 := ShockRates.entropyBound_nonneg (Θ := Θ) h0 h1
  have hT0 : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
  have h5 : ∫ θ, -Real.log (ShockRates.pathProb Λ (S + 1) θ) ∂Λ ≤
      Real.log (Fintype.card Θ) + ((S + 1 : ℕ) : ℝ) * ShockRates.entropyBound Θ α := by
    push_cast; linarith
  calc _ ≤ 1 / ((S + 1 : ℕ) : ℝ) * (C * (Real.log (Fintype.card Θ) +
        ((S + 1 : ℕ) : ℝ) * ShockRates.entropyBound Θ α)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h5 hC)) (by positivity)
    _ = _ := by unfold ShockRates.entropyBound; field_simp

end PostedPrices
