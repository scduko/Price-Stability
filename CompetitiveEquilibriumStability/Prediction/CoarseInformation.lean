/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Shocks.Chain
public import PostedPrices.Equilibrium.GrainOfTruth

/-!
# A continuum of economies and coarse information

This file develops the prediction bounds of Section 4.4 for coarse observations. In a
Nash equilibrium, the economy is drawn from a common prior. Corollary 2(iii) and Theorem 6 of the
paper suppose that there are at most countably many economies. Here, economies are drawn from an
arbitrary distribution `Λ`, so that no single economy needs to have a positive probability. By
Proposition 2, prices can then fail to converge for ever. What matters is not how many economies
there are, but how much firms can see.

Firms do not have to share a prior either. Let `E.belief sig Λ a j` be the actual distribution of
the market conditions for good `j`. The belief `Q j i` of a firm only has to be such that

* (AC) what is impossible according to `Q j i` has probability zero, `E.belief sig Λ a j ≪ Q j i`.
  This is the absolute continuity of Kalai and Lehrer; or
* (G) `Q j i` gives every event at least `ε` times its actual probability.

In a Nash equilibrium, both hold, with `ε = 1`. Proposition 2 shows that (AC), and even (G), is not
enough for convergence by itself.

* `Economy.ae_tendsto_Γ_of_alike`: under (AC), for almost every sequence of economies `θ`, the
  pricing error goes to zero if the sequences that firms never tell apart from `θ` have
  a positive probability;
* `Economy.ae_tendsto_Γ_of_countable`: under (AC), if everything that firms can ever see takes only
  countably many values, then the pricing error goes to zero almost surely;
* `Economy.lintegral_sum_Γ_le`: under (G), if what firms see before date `T` takes at most `N`
  values, the expected pricing error adds up to at most `K J (ln N + ln (1/ε))` over the
  first `T` periods;
* `Economy.tendsto_average_lintegral_Γ`: under (G), if the logarithm of this number of values grows
  more slowly than time, the mean expected pricing error goes to zero;
* `Economy.IsNashAlong.ae_tendsto_Γ_of_countable`, `Economy.IsNashAlong.lintegral_sum_Γ_le` and
  `Economy.IsNashAlong.tendsto_average_lintegral_Γ`: the same for Nash equilibria.

In the equilibrium of Proposition 2 (`TwoGoods.exists_diffuse_prior`), the firms of good 1 see one
more binary digit of the parameter in every period. So what they see before date `T` takes about
`2 ^ T` values, whose logarithm grows linearly, and they are the ones whose forecasts never improve.
(The firms of good 2 see the parameter itself in period 0, and make no errors from then on.) In the
finite version (`TwoGoods.exists_finite_prior`), there are `2 ^ n + 1` economies, and the errors
that add up over `n` periods are of the order of `ln (2 ^ n + 1)`. So the order of the bound cannot
be improved.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- The entropy of a random variable with finitely many values is at most the logarithm of their
number. -/
lemma lintegral_neg_log_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → ι}
    (hs : Measurable s) :
    ∫⁻ ω, ENNReal.ofReal (Real.log (1 / μ.real (s ⁻¹' {s ω}))) ∂μ ≤
      ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  have : Nonempty ι := by
    obtain ⟨ω⟩ : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := μ)
      rw [univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    exact ⟨s ω⟩
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have : IsProbabilityMeasure (μ.map s) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2
    inferInstance
  have hreal : ∀ i, (μ.map s).real {i} = μ.real (s ⁻¹' {i}) := fun i ↦ by
    rw [measureReal_def, Measure.map_apply hs (measurableSet_singleton i)]; rfl
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.log (1 / μ.real (s ⁻¹' {s ω}))) ∂μ =
      ∑ i, ENNReal.ofReal (μ.real (s ⁻¹' {i}) * -Real.log (μ.real (s ⁻¹' {i}))) := by
    have hm : Measurable fun i ↦ ENNReal.ofReal (Real.log (1 / μ.real (s ⁻¹' {i}))) :=
      measurable_of_countable _
    rw [← lintegral_map (f := fun i ↦ ENNReal.ofReal (Real.log (1 / μ.real (s ⁻¹' {i})))) hm hs,
      lintegral_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul measureReal_nonneg, one_div, Real.log_inv, ← hreal,
      ofReal_measureReal (measure_ne_top _ _)]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg
    (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ i, μ.real (s ⁻¹' {i}) = 1 := by
    simp only [← hreal]
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ by simpa using hij)
      fun i _ ↦ measurableSet_singleton i]
    convert (probReal_univ (μ := μ.map s)) using 2
    ext i; simp
  calc ∑ i, μ.real (s ⁻¹' {i}) * -Real.log (μ.real (s ⁻¹' {i}))
      ≤ ∑ i, (μ.real (s ⁻¹' {i}) * -Real.log (1 / N) + 1 / N - μ.real (s ⁻¹' {i})) :=
        Finset.sum_le_sum fun i _ ↦ by
          have := ShockRates.entropy_term (measureReal_nonneg (μ := μ) (s := s ⁻¹' {i}))
            (one_div_pos.2 hN0)
          linarith
    _ = Real.log N := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, Real.log_inv, neg_neg,
          one_mul]
        rw [← hN, mul_inv_cancel₀ hN0.ne']; ring

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {β : ℝ} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

omit [Fintype J] [∀ j, MeasurableSingletonClass (X j)] [IsProbabilityMeasure Λ] in
/-- The distribution of market conditions gives a set at least the probability of all sequences of
economies that lead to it. -/
lemma le_belief_apply {j : J} (hae : AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    {A : Set (ℕ → Θ)} {S : Set (ℕ → M.Cond j (X j))}
    (hAS : ∀ θ ∈ A, E.truth j (sig j) (a θ) θ ∈ S) :
    Λ A ≤ E.belief sig Λ a j S :=
  (measure_mono fun θ hθ ↦ hAS θ hθ).trans (Measure.le_map_apply hae _)

/-- Almost surely, the value of a random variable with countably many values has a positive
probability. -/
lemma ae_ne_zero_of_countable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]
    (s : Ω → ι) : ∀ᵐ ω ∂μ, μ (s ⁻¹' {s ω}) ≠ 0 := by
  have h1 : {ω | ¬ μ (s ⁻¹' {s ω}) ≠ 0} = ⋃ i ∈ {i : ι | μ (s ⁻¹' {i}) = 0}, s ⁻¹' {i} := by
    ext ω; simp
  rw [ae_iff, h1]
  exact (measure_biUnion_null_iff (to_countable _)).2 fun i hi ↦ hi

omit [IsProbabilityMeasure Λ] in
/-- **A continuum of economies.** Suppose that for each good almost every seller prices optimally
and the true law of market conditions is absolutely continuous with respect to its belief. For
almost every path `θ`, the following implication holds. If, for each good and almost every seller,
the set of paths giving that seller the same history as `θ` at every date has positive
`Λ`-measure, the pricing error along `θ` tends to zero. -/
theorem ae_tendsto_Γ_of_alike (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hac : ∀ j, ∀ᵐ i, E.belief sig Λ a j ≪ Q j i) :
    ∀ᵐ θ ∂Λ, (∀ j, ∀ᵐ i, Λ {θ' | ∀ t,
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') t =
          (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t} ≠ 0) →
      Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [hfol] with θ hfol hpos
  refine tendsto_Γ_of_alike hβ0 hβ1 hfol hopt fun j ↦ ?_
  filter_upwards [hpos j, hac j] with i hi hac h0
  have h1 := le_belief_apply (E := E) (hae j) (S := (M.view ownC measurable_ownC j).alike (φ j i)
    (E.truth j (sig j) (a θ) θ)) fun θ' (hθ' : θ' ∈ {θ' | ∀ t,
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') t =
          (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t}) ↦
      View.mem_alike_iff.2 hθ'
  exact hi (le_antisymm (h1.trans (hac h0).le) zero_le)

omit [IsProbabilityMeasure Λ] in
/-- **Countably many joint histories.** Suppose that for each good almost every seller prices
optimally and the true law of market conditions is absolutely continuous with respect to its
belief. If one countable-valued function `s` determines all sellers' histories on a set of full
measure, the pricing error tends to zero almost surely. -/
theorem ae_tendsto_Γ_of_countable (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hac : ∀ j, ∀ᵐ i, E.belief sig Λ a j ≪ Q j i) {ι : Type*} [Countable ι] {s : (ℕ → Θ) → ι}
    {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i t,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') t =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t) :
    ∀ᵐ θ ∂Λ, Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_Γ_of_alike hβ0 hβ1 hae hfol hopt hac, ae_ne_zero_of_countable s, hR]
    with θ h1 h2 hθ
  refine h1 fun j ↦ Eventually.of_forall fun i h0 ↦ h2 ?_
  have h3 : s ⁻¹' {s θ} ⊆ {θ' | ∀ t,
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') t =
          (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t} ∪ Rᶜ := by
    intro θ' hθ'
    by_cases hθR : θ' ∈ R
    · exact Or.inl fun t ↦ hsee θ hθ θ' hθR hθ' j i t
    · exact Or.inr hθR
  exact measure_mono_null h3 (measure_union_null h0 (mem_ae_iff.1 hR))

/-- **The logarithm of what firms can see.** Let economies be drawn from `Λ`, let each firm price
optimally, and let each firm give every event at least `ε` times its actual probability.
Let `s` be a random variable with finitely many values, which determines what firms see before date
`T`. Then the expected pricing error adds up to at most `K J (ln N + ln (1/ε))` over the
first `T` periods, where `N` is the number of values of `s`. -/
theorem lintegral_sum_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {s : (ℕ → Θ) → ι}
    (hs : Measurable s) (T : ℕ) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') T =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β * Fintype.card J * (Real.log (Fintype.card ι) + Real.log (1 / ε))) := by
  have hKJ : 0 ≤ M.K β * Fintype.card J := mul_nonneg (M.K_nonneg hβ1) (Nat.cast_nonneg _)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have key : ∀ᵐ θ ∂Λ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β * Fintype.card J) *
        (ENNReal.ofReal (Real.log (1 / Λ.real (s ⁻¹' {s θ}))) +
          ENNReal.ofReal (Real.log (1 / ε))) := by
    filter_upwards [hfol, ae_ne_zero_of_countable s, hR] with θ hfol h2 hθ
    have hp : 0 < Λ.real (s ⁻¹' {s θ}) := ENNReal.toReal_pos h2 (measure_ne_top _ _)
    refine (sum_Γ_le hβ0 hβ1 hfol hopt T).trans ?_
    rw [ENNReal.ofReal_mul (M.K_nonneg hβ1), mul_assoc]
    gcongr
    rw [ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    rw [← ENNReal.ofReal_add (Real.log_nonneg ((one_le_div hp).2 measureReal_le_one)) hlogε,
      show Real.log (1 / Λ.real (s ⁻¹' {s θ})) + Real.log (1 / ε) =
        Real.log (1 / (ε * Λ.real (s ⁻¹' {s θ}))) by
          rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
            Real.log_mul hε.ne' hp.ne']; ring]
    calc _ ≤ ∫⁻ _ : Firm, ENNReal.ofReal (Real.log (1 / (ε * Λ.real (s ⁻¹' {s θ})))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ j] with i hi
          refine View.surprise_le_log_alike _ (mul_pos hε hp) T ?_
          have h4 : Λ (s ⁻¹' {s θ}) = Λ (s ⁻¹' {s θ} ∩ R) :=
            measure_congr (by
              filter_upwards [hR] with θ' hθ'
              exact ⟨fun h ↦ ⟨h, hθ'⟩, fun h ↦ h.1⟩)
          have h5 := le_belief_apply (E := E) (hae j) (A := s ⁻¹' {s θ} ∩ R)
            (S := (M.view ownC measurable_ownC j).event (φ j i)
              ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T))
            fun θ' hθ' ↦ by
              change (M.view ownC measurable_ownC j).hist _ _ _ = _
              rw [View.length_hist]
              exact hsee θ hθ θ' hθ'.2 hθ'.1 j i
          rw [← h4] at h5
          have h6 := (mul_le_mul_right h5 (ENNReal.ofReal ε)).trans (hi _)
          have h7 := ENNReal.toReal_mono (measure_ne_top _ _) h6
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h7
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hKJ,
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  gcongr
  rcases le_or_gt 0 (Real.log (Fintype.card ι)) with h | h
  · rw [ENNReal.ofReal_add h hlogε]
    gcongr
    exact lintegral_neg_log_le Λ hs
  · exact absurd (Real.log_natCast_nonneg _) (not_le.2 h)

/-- **Learning on average with a continuum of economies.** If the logarithm of the number of things
that firms can see before date `T` grows more slowly than `T`, the average expected pricing error
goes to zero. -/
theorem tendsto_average_lintegral_Γ (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {N : ℕ → ℕ} {s : ∀ T, (ℕ → Θ) → Fin (N T)} (hs : ∀ T, Measurable (s T)) {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') T =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
      (∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ) / T)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ ENNReal.ofReal
      (M.K β * Fintype.card J * (Real.log (N T) / T + Real.log (1 / ε) / T))) atTop (𝓝 0) := by
    have h2 := tendsto_const_nhds (x := Real.log (1 / ε)).div_atTop tendsto_natCast_atTop_atTop
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      ((hN.add h2).const_mul (M.K β * Fintype.card J))
    simpa only [add_zero, mul_zero, ENNReal.ofReal_zero, Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h2 := lintegral_sum_Γ_le hβ0 hβ1 hae hfol hopt hε hε1 hQ (hs T) T hR (hsee T)
  rw [Fintype.card_fin] at h2
  rw [← add_div, ← mul_div_assoc, ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right h2 _

/-! ### Nash equilibria -/

omit [∀ j i, IsProbabilityMeasure (Q j i)] in
/-- In a Nash equilibrium with an arbitrary common prior, the pricing error goes to zero
almost surely if everything that firms can ever see takes only countably many values. -/
theorem IsNashAlong.ae_tendsto_Γ_of_countable (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {ι : Type*} [Countable ι] {s : (ℕ → Θ) → ι}
    {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i t,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') t =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t) :
    ∀ᵐ θ ∂Λ, Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  exact Economy.ae_tendsto_Γ_of_countable (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal
    (fun j ↦ Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl) hR hsee

/-- In a Nash equilibrium with an arbitrary common prior, the expected pricing error
adds up to at most `K J ln N` over the first `T` periods if what firms see before date `T` takes at
most `N` values. -/
theorem IsNashAlong.lintegral_sum_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {s : (ℕ → Θ) → ι} (hs : Measurable s) (T : ℕ)
    {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') T =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β * Fintype.card J * Real.log (Fintype.card ι)) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have := Economy.lintegral_sum_Γ_le (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal one_pos le_rfl
    (fun j ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul]) hs T hR hsee
  simpa using this

/-- In a Nash equilibrium with an arbitrary common prior, the average expected pricing error
goes to zero if the logarithm of the number of things that firms can see before date `T`
grows more slowly than `T`. -/
theorem IsNashAlong.tendsto_average_lintegral_Γ (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {N : ℕ → ℕ} {s : ∀ T, (ℕ → Θ) → Fin (N T)}
    (hs : ∀ T, Measurable (s T)) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ') θ') T =
        (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
      (∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ) / T)
      atTop (𝓝 0) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  exact Economy.tendsto_average_lintegral_Γ (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal one_pos le_rfl
    (fun j ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul]) hs hR hsee hN

end Economy

end PostedPrices
