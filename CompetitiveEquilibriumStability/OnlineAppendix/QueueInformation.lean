/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.OnlineAppendix.QueueEquilibrium
public import CompetitiveEquilibriumStability.Prediction.ForecastSize

/-!
# Forecast errors from small changes in turnaways (Online Appendix OA.4)

Equation (OA.7) bounds pricing errors by the size of forecast errors if demand readings identify the
demand curve. **Proposition OA.3** shows that this is not true in general: there is an economy with
a unique and regular competitive equilibrium and a Nash equilibrium in which forecast errors are
summable, while the pricing error is the same positive number in every period.

* `QueueInformation.lintegral_meanDistance`: the size of forecast errors is `2 d 2⁻ⁿ / 9` for the
  sellers in the test `n`, and zero for all other sellers;
* `QueueInformation.tsum_forecast_errors`: the sum over all periods and goods is `8 d / 9`;
* `QueueInformation.Γ_eq`: the pricing errors add up to `d` in every period;
* `exists_summable_forecast_errors_with_posteriors`: **Proposition OA.3**, with sequential
  optimality under regular conditional distributions.

The paper defines the forecast errors for the conditional law of the statistic. Here this is any
jointly measurable version `ν` of this law (`IsForecast`), and it exists by `exists_isForecast`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace QueueInformation

/-- Two independent uniform draws differ by `1/3` on average. -/
lemma integral_abs_sub : ∫ u : unitInterval, ∫ u' : unitInterval, |(u : ℝ) - u'| = 1 / 3 := by
  have inner : ∀ u : unitInterval, ∫ u' : unitInterval, |(u : ℝ) - u'| =
      (u : ℝ) ^ 2 - u + 1 / 2 := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    have e1 : ∫ x in (0 : ℝ)..u, |(u : ℝ) - x| = ∫ x in (0 : ℝ)..u, ((u : ℝ) - x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le h0] at hx; exact abs_of_nonneg (sub_nonneg.2 hx.2)
    have e2 : ∫ x in (u : ℝ)..1, |(u : ℝ) - x| = ∫ x in (u : ℝ)..1, (x - (u : ℝ)) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le h1] at hx
        exact (abs_of_nonpos (sub_nonpos.2 hx.1)).trans (neg_sub _ _)
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ |(u : ℝ) - x|) volume a b := fun a b ↦
      (by fun_prop : Continuous fun x : ℝ ↦ |(u : ℝ) - x|).intervalIntegrable a b
    rw [integral_subtype measurableSet_Icc (fun x ↦ |(u : ℝ) - x|), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1), e1, e2,
      intervalIntegral.integral_sub (by simp) (by simp),
        intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  simp only [inner]
  rw [integral_subtype measurableSet_Icc (fun x : ℝ ↦ x ^ 2 - x + 1 / 2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - x).intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable _
      _) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, integral_pow, smul_eq_mul]
  norm_num

/-- The expected distance between two independent draws from a uniform distribution. -/
lemma meanDistance_map (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    meanDistance ((volume : Measure unitInterval).map fun u : unitInterval ↦ c + a * (u : ℝ)) =
      ENNReal.ofReal (a / 3) := by
  have m1 : Measurable fun u : unitInterval ↦ c + a * (u : ℝ) := by fun_prop
  have : IsProbabilityMeasure ((volume : Measure unitInterval).map fun u : unitInterval ↦ c +
      a * (u : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have hb : ∀ᵐ x ∂((volume : Measure unitInterval).map fun u : unitInterval ↦ c + a * (u : ℝ)),
      |x| ≤ |c| + a := by
    refine (ae_map_iff m1.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2
      (Eventually.of_forall fun u ↦ (abs_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [abs_of_nonneg (mul_nonneg ha u.2.1)]
    exact mul_le_of_le_one_right ha u.2.2
  rw [← ofReal_integral_abs_sub hb]
  congr 1
  have m2 : StronglyMeasurable fun p : ℝ × ℝ ↦ |p.1 - p.2| :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2|).stronglyMeasurable
  rw [integral_map m1.aemeasurable m2.integral_prod_right'.aestronglyMeasurable]
  have h1 : ∀ u : unitInterval, ∫ y, |c + a * (u : ℝ) - y| ∂((volume : Measure unitInterval).map
      fun u : unitInterval ↦ c + a * (u : ℝ)) = a * ∫ u' : unitInterval, |(u : ℝ) - u'| :=
        fun u ↦ by
    rw [integral_map m1.aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
    dsimp only
    rw [show c + a * (u : ℝ) - (c + a * (u' : ℝ)) = a * ((u : ℝ) - u') by ring, abs_mul,
      abs_of_nonneg ha]
  simp only [h1]
  rw [integral_const_mul, integral_abs_sub]
  ring

variable {t : ℕ} {j : Fin 2} {d β : ℝ} (hd : Admissible d)

/-! ### Forecast errors -/

/-- The statistic (OA.5) of the sellers that follow the rules. -/
lemma readingOf_eq (s : State) (t : ℕ) (j : Fin 2) : readingOf (rule d j) t (path hd j s) =
    if t % 2 = j then d + d * (1 / 2) ^ (t / 2) * draw s j (t / 2) / 3 else 0 := by
  have hp := price_mem s t
  have h1 : rule d j ((market.viewC j Unit).hist (rule d j) (path hd j s) t) = price s t j := by
    have := rule_hist hd j s t
    unfold problem at this
    rwa [View.comap_hist] at this
  have h2 : readingOf (rule d j) t (path hd j s) = reading (price s t j) (market.uni (price s t) j)
      ((economy hd).v j (market.uni (price s t)) s) := by
    rw [readingOf, h1]
    simp only [pricesOf, curvesOf, path_apply]
  have h3 :
      share (price s t j) (market.uni (price s t) j) ((economy hd).v j (market.uni (price s t)) s) =
        1 :=
    ((economy hd).uniform_sold hp ((Economy.Z_nonneg_iff _ hp).2 (price_le_cu hd s t j s))).2.2
  rw [h2, reading_eq, h3, sub_self, sub_zero]
  split_ifs with h
  · have h4 : |d * (1 / 2) ^ (t / 2) * draw s j (t / 2)| ≤ d := by
      have := abs_wiggle_draw_le hd s j (price s t j)
      rwa [wiggle_price, ite_eq_left h] at this
    rw [price_test h, demand_node hd h, max_eq_left (by linarith [(abs_le.1 h4).1, hd.pos])]
    ring
  · have h4 : (economy hd).Z j (price s t) s = 0 := (Economy.Z_eq_zero_iff _ hp).2 (cu_other hd h s)
    have h5 : ((economy hd).v j (market.uni (price s t)) s).demand (price s t j) - 1 = 0 := h4
    rw [h5, max_self]

/-- The distribution of the statistic in period `t`. -/
def law (d : ℝ) (j : Fin 2) (t : ℕ) : Measure ℝ :=
  if t % 2 = j then (volume : Measure unitInterval).map fun u : unitInterval ↦
    (d - d * (1 / 2) ^ (t / 2) / 3) + (2 * (d * (1 / 2) ^ (t / 2)) / 3) * (u : ℝ)
  else Measure.dirac 0

instance (d : ℝ) (j : Fin 2) (t : ℕ) : IsProbabilityMeasure (law d j t) := by
  unfold law
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  · infer_instance

/-- **What a seller has seen says nothing about the queue in the next test.** -/
lemma map_recs_readingOf (j : Fin 2) (t : ℕ) :
    (prior.map (path hd j)).map (fun ω ↦
        ((market.viewC j Unit).recs (rule d j) t ω, readingOf (rule d j) t ω)) =
      ((prior.map (path hd j)).map ((market.viewC j Unit).recs (rule d j) t)).prod (law d j t) := by
  classical
  have mP := measurable_path hd j
  have mR := View.measurable_recs (V := market.viewC j Unit) (rule d j) t
  have mX := measurable_readingOf (M := market) (j := j) (X := Unit) (rule d j) t
  rw [Measure.map_map (mR.prodMk mX) mP, Measure.map_map mR mP]
  by_cases h : t % 2 = j
  · -- replace the draw of this test
    set k : Fin 2 × ℕ := (j, t / 2) with hk
    set g : unitInterval → ℝ := fun u ↦
      (d - d * (1 / 2) ^ (t / 2) / 3) + (2 * (d * (1 / 2) ^ (t / 2)) / 3) * (u : ℝ) with hg
    have mg : Measurable g := by fun_prop
    have hU := measurable_update_prod (X := fun _ : Fin 2 × ℕ ↦ unitInterval) k
    have h1 : law d j t = (volume : Measure unitInterval).map g := ite_eq_left h
    have h2 : prior = (prior.prod (volume : Measure unitInterval)).map
        fun p ↦ Function.update p.1 k p.2 :=
      (Measure.infinitePi_map_update (fun _ : Fin 2 × ℕ ↦ (volume : Measure unitInterval)) k).symm
    have h3 :
        ((fun ω ↦ ((market.viewC j Unit).recs (rule d j) t ω, readingOf (rule d j) t ω)) ∘
          path hd j) ∘
        (fun p : State × unitInterval ↦ Function.update p.1 k p.2) =
        Prod.map ((market.viewC j Unit).recs (rule d j) t ∘ path hd j) g := by
      funext p
      have h4 : (market.viewC j Unit).hist (rule d j) (path hd j (Function.update p.1 k p.2)) t =
          (market.viewC j Unit).hist (rule d j) (path hd j p.1) t := by
        have := hist_update hd (rule d j) h p.1 p.2
        unfold problem at this
        rwa [View.comap_hist, View.comap_hist] at this
      refine Prod.ext ?_ ?_
      · refine List.ofFn_injective ?_
        simp only [Function.comp_apply, Prod.map_fst]
        rw [View.ofFn_recs, View.ofFn_recs, h4]
      · simp only [Function.comp_apply, Prod.map_snd]
        rw [readingOf_eq, ite_eq_left h, draw, Function.update_self]
        simp only [hg]; ring
    conv_lhs => rw [h2, Measure.map_map ((mR.prodMk mX).comp mP) hU, h3]
    rw [h1, Measure.map_prod_map _ _ (mR.comp mP) mg]
  · have h1 : law d j t = Measure.dirac 0 := ite_eq_right h
    rw [h1, Measure.prod_dirac, Measure.map_map (by fun_prop) (mR.comp mP)]
    congr 1
    funext s
    simp only [Function.comp_apply]
    rw [readingOf_eq, ite_eq_right h]

/-- The size of the forecast error in the test `n` is `2 d 2⁻ⁿ / 9`. All other sellers know what
they are going to see. -/
lemma meanDistance_law (hd0 : 0 ≤ d) (j : Fin 2) (t : ℕ) : meanDistance (law d j t) =
    if t % 2 = j then ENNReal.ofReal (2 * d / 9 * (1 / 2) ^ (t / 2)) else 0 := by
  unfold law
  split_ifs with h
  · rw [meanDistance_map _ (by positivity)]
    congr 1; ring
  · exact meanDistance_dirac 0

lemma belief_eq (j : Fin 2) :
    (economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j = prior.map (path hd j) :=
  Economy.belief_map (measurable_pi_iff.2 fun _ ↦ measurable_id)
    (measurable_truth hd j).aemeasurable

/-- The average size of the forecast errors of the sellers of good `j` in period `t`. -/
theorem lintegral_meanDistance {ν : Kernel (Firm × (Fin t → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ}
    [IsMarkovKernel ν]
    (hν : IsForecast ((economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j)
      (fun _ ↦ rule d j) t ν) :
    ∫⁻ i, ∫⁻ ω, meanDistance (ν (i, (market.viewC j Unit).recs (rule d j) t ω))
        ∂((economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j) =
      if t % 2 = j then ENNReal.ofReal (2 * d / 9 * (1 / 2) ^ (t / 2)) else 0 := by
  rw [belief_eq] at hν ⊢
  have : IsProbabilityMeasure (prior.map (path hd j)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_path hd j).aemeasurable).2 inferInstance
  have h1 : ∀ᵐ i : Firm, ∫⁻ ω, meanDistance (ν (i, (market.viewC j Unit).recs (rule d j) t ω))
      ∂(prior.map (path hd j)) = meanDistance (law d j t) := by
    filter_upwards [hν] with i hi
    have h2 := hi.ae_eq_of_indep (View.measurable_recs (rule d j) t) (map_recs_readingOf hd j t)
    calc _ = ∫⁻ _, meanDistance (law d j t) ∂(prior.map (path hd j)) := by
          refine lintegral_congr_ae (h2.mono fun ω hω ↦ ?_)
          dsimp only
          rw [← hω, Kernel.sectR_apply]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one, meanDistance_law hd.pos.le]

/-- **The forecast errors of all sellers in all periods add up to `8 d / 9`.** -/
theorem tsum_forecast_errors
    {ν : Fin 2 → ∀ t, Kernel (Firm × (Fin t → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ}
    [∀ j t, IsMarkovKernel (ν j t)]
    (hν : ∀ j t, IsForecast ((economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j)
      (fun _ ↦ rule d j) t (ν j t)) :
    ∑' t, ∑ j, ∫⁻ i, ∫⁻ ω, meanDistance (ν j t (i, (market.viewC j Unit).recs (rule d j) t ω))
        ∂((economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j) =
          ENNReal.ofReal (8 * d / 9) := by
  have hd0 := hd.pos.le
  have h1 : ∀ t, ∑ j, ∫⁻ i, ∫⁻ ω,
      meanDistance (ν j t (i, (market.viewC j Unit).recs (rule d j) t ω))
      ∂((economy hd).belief noSignal (prior.map fun s _ ↦ s) asks j) =
        ENNReal.ofReal (2 * d / 9 * (1 / 2) ^ (t / 2)) := fun t ↦ by
    simp only [fun j ↦ lintegral_meanDistance hd (hν j t)]
    rw [Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  simp only [h1]
  have h2 : HasSum (fun n : ℕ ↦ 2 * d / 9 * (1 / 2 : ℝ) ^ n) (4 * d / 9) := by
    have :=
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (2 * d / 9)
    convert this using 1; ring
  have h3 : HasSum (fun t : ℕ ↦ 2 * d / 9 * (1 / 2 : ℝ) ^ (t / 2)) (4 * d / 9 + 4 * d / 9) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert h2 using 3 with n; congr 1; omega
    · convert h2 using 3 with n; congr 1; omega
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ by positivity) h3.summable, h3.tsum_eq]
  congr 1; ring

/-! ### Pricing errors -/

/-- **The pricing errors of the two markets add up to `d` in every period.** -/
theorem Γ_eq (s : State) (t : ℕ) : (economy hd).Γ (market.uni (price s t)) s = d := by
  have key : ∀ j : Fin 2, |price s t j - (economy hd).cu (price s t) s j| = if t % 2 = j then
      d else 0 := by
    intro j
    split_ifs with h
    · rw [cu_test hd h, price_test h, sub_add_cancel_left, abs_neg, abs_of_pos hd.pos]
    · rw [cu_other hd h, sub_self, abs_zero]
  rw [Economy.Γ_uni _ (price_mem s t), Fin.sum_univ_two, key, key]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]

/-- All stock is sold in every period. -/
theorem sold (s : State) (t : ℕ) (j : Fin 2) :
    (economy hd).σ j (price s t j) (market.uni (price s t)) s = 1 :=
  ((economy hd).uniform_sold (price_mem s t)
    ((Economy.Z_nonneg_iff _ (price_mem s t)).2 (price_le_cu hd s t j s))).2.2

/-- The prior is diffuse. -/
lemma prior_singleton (s : State) : prior {s} = 0 := by
  have h1 : MeasurePreserving (Function.eval ((0 : Fin 2), 0)) prior volume :=
    measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℕ ↦ (volume : Measure unitInterval)) (0, 0)
  refine measure_mono_null (t := Function.eval ((0 : Fin 2), 0) ⁻¹' {s (0, 0)}) ?_ ?_
  · rintro _ rfl; rfl
  · rw [h1.measure_preimage (measurableSet_singleton _).nullMeasurableSet]; simp

lemma jointlyMeasurable (d : ℝ) (j : Fin 2) : JointlyMeasurable fun _ : Firm ↦ rule d j := fun n ↦
  ((rule d j).measurable' n).comp measurable_snd

end QueueInformation

open QueueInformation in
/-- The equilibrium and forecast error conclusions of Proposition OA.3. -/
def SummableForecastErrors (β : ℝ) (E : Economy market State) (φ : ∀ j, Firm →
    PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
    (p : State → ℕ → Fin 2 → ℝ) (hp : ∀ s t, p s t ∈ market.A) : Prop :=
  (∀ s, prior {s} = 0) ∧
  (∀ j x, 0 < x → Continuous fun z : market.Posted × State ↦ E.v j z.1 z.2 x) ∧
  (∀ s, E.W s = {fun _ ↦ 2} ∧ E.IsRegular s fun _ ↦ 2) ∧
  E.IsNash ownC measurable_ownC noSignal (prior.map fun s _ ↦ s) β φ
    (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) ∧
  (∀ s t j, E.σ j (p s t j) (market.uni (p s t)) s = 1) ∧
  (∀ j, JointlyMeasurable (φ j)) ∧
  (∀ ν : Fin 2 → ∀ t, Kernel (Firm × (Fin t → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ,
    (∀ j t, IsMarkovKernel (ν j t)) →
    (∀ j t, IsForecast (E.belief noSignal (prior.map fun s _ ↦ s)
      (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j) (φ j) t (ν j t)) →
    ∑' t, ∑ j, ∫⁻ i, ∫⁻ ω, meanDistance (ν j t (i, (market.viewC j Unit).recs (φ j i) t ω))
      ∂(E.belief noSignal (prior.map fun s _ ↦ s)
        (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j) = ENNReal.ofReal (β / 9)) ∧
  ∀ s t, E.Γ (market.uni (p s t)) s = β / 8

open QueueInformation in
/-- **Proposition OA.3.** The same regular competitive vector clears the two markets in every
state of the diffuse prior. For `0 < β < 1`, the constructed Nash equilibrium under (C) has
uniform prices and full sales. Integrated forecast dispersion sums to `β / 9` for any versions of
the conditional laws, whereas aggregate pricing error stays at `β / 8`. A common posterior kernel
works for every seller within each market. -/
theorem exists_summable_forecast_errors_with_posteriors {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (E : Economy market State) (φ : ∀ j, Firm →
      PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (p : State → ℕ → Fin 2 → ℝ) (hp : ∀ s t, p s t ∈ market.A),
      SummableForecastErrors β E φ p hp ∧
      ∀ j, ∃ κ, ∀ i, E.IsSequentiallyOptimal ownC measurable_ownC noSignal prior β
        (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j (φ j i) κ := by
  have hd : Admissible (β / 8) := ⟨by linarith, by linarith⟩
  refine ⟨economy hd, fun j _ ↦ rule (β / 8) j, price, price_mem, ?_, ?_⟩
  · refine ⟨prior_singleton,
      fun j x hx ↦ continuous_v hd j hx, fun s ↦ ⟨W_eq hd s, isRegular hd s⟩,
      isNash hd hβ0 hβ1 rfl, sold hd,
      jointlyMeasurable _, fun ν hν1 hν2 ↦ ?_, Γ_eq hd⟩
    have := hν1
    refine (tsum_forecast_errors hd hν2).trans ?_
    congr 1; ring
  · exact fun j ↦ ⟨posterior hd j, fun _ ↦
      ⟨measurable_path hd j, isSequentiallyOptimal_rule hd hβ0 hβ1 rfl j⟩⟩

open QueueInformation in
/-- The original equilibrium statement follows by forgetting the posterior witnesses. -/
theorem exists_summable_forecast_errors {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (E : Economy market State) (φ : ∀ j, Firm →
      PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (p : State → ℕ → Fin 2 → ℝ) (hp : ∀ s t, p s t ∈ market.A),
      SummableForecastErrors β E φ p hp := by
  obtain ⟨E, φ, p, hp, h, -⟩ := exists_summable_forecast_errors_with_posteriors hβ0 hβ1
  exact ⟨E, φ, p, hp, h⟩

end PostedPrices
