/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.OnlineAppendix.QueuePosterior
public import PostedPrices.Equilibrium.States

/-!
# A small difference in the queue: the equilibrium (Online Appendix OA.4)

The rules of `QueueInformation.rule` are a Nash equilibrium if `d = β / 8`. A higher price in a test
sells the unit and yields up to `d` more, but it hides which price the seller can charge in the next
period.

* `QueueInformation.value_block_le`: what a seller can earn in a test and in the next period;
* `QueueInformation.isSequentiallyOptimal_rule` proves optimality under regular posteriors.
* `QueueInformation.isOptimal_rule`, `QueueInformation.isNash`: the rules are optimal and a Nash
  equilibrium.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices.QueueInformation

variable {t : ℕ} {j : Fin 2} {d β : ℝ} (hd : Admissible d)

/-- Expected single-period profit under the prior or a posterior. -/
def valueUnder (ν : Measure State) (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
    (t : ℕ) : ℝ :=
  ∫ s, (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s ∂ν

/-- The expected profit in period `t` of a seller of good `j` that follows the rule `ψ`. -/
def value (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) (t : ℕ) : ℝ :=
  valueUnder hd prior ψ t

section Value

variable (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))

lemma measurable_earned (t : ℕ) :
    Measurable fun s ↦ (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s :=
  View.measurable_profit ((View.histMeas_hist ψ t).ask ψ) measurable_id t

lemma earned_mem (t : ℕ) (s : State) :
    0 ≤ (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s ∧
      (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s ≤ 3 := by
  refine ⟨View.profit_nonneg (ψ.mem _) t s, (View.profit_le_sub (ψ.mem _) t s).trans ?_⟩
  have h1 : ψ ((problem hd j).hist ψ s t) ≤ 3 := (ψ.mem _).2
  change _ - (0 : ℝ) ≤ 3
  linarith

lemma integrable_earned_under (ν : Measure State) [IsProbabilityMeasure ν] (t : ℕ) :
    Integrable (fun s ↦ (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s) ν := by
  refine Integrable.of_bound (measurable_earned hd ψ t).aestronglyMeasurable 3
    (Eventually.of_forall fun s ↦ ?_)
  have h := earned_mem hd ψ t s
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma integrable_earned (t : ℕ) :
    Integrable (fun s ↦ (problem hd j).profit t (ψ ((problem hd j).hist ψ s t)) s) prior :=
  integrable_earned_under hd ψ prior t

/-- What a seller that charges more than the test price sees in a test, if the draw is small. -/
lemma see_above (ht : t % 2 = j) (s s' : State) (hs : price s' t = price s t) {y : ℝ}
    (hy : node (t / 2) < y) (hyd : y ≤ node (t / 2) + d)
    (hw : |d * (1 / 2) ^ (t / 2) * draw s' j (t / 2)| ≤ y - node (t / 2)) :
    (problem hd j).see t y s' = (market.uni (price s t), (), (1, d - (y - node (t / 2)))) := by
  have h1 : (economy hd).σ j y (market.uni (price s t)) s' = 1 := by
    rw [sales_eq, cu_test hd ht, ite_eq_left hyd]
  have h2 : (economy hd).q j y (market.uni (price s t)) s' = d - (y - node (t / 2)) := by
    have hp : price s t j ∈ (market.good j).A := price_mem s t j
    have h3 : (market.uni (price s t) j).supply y = 1 := by
      rw [Market.uni_apply hp]
      exact supply_uniform_of_le hp ((price_test ht).le.trans hy.le)
    have h4 := demand_node_add hd ht s s' (w := y - node (t / 2)) (by linarith) hw
    rw [add_sub_cancel] at h4
    rw [Economy.q, turnedAway, h3, h4, max_eq_left (by linarith)]
    ring
  rw [problem_see, hs, h1, h2]

/-- **A test and the next period.** No rule yields more than the test price now and full information
in the next period. -/
theorem valueUnder_block_le {ν : Measure State} [IsProbabilityMeasure ν]
    (hfresh : Fresh ν (j, t / 2)) (hβ : 0 < β) (hβd : d = β / 8) (ht : t % 2 = j) :
    valueUnder hd ν ψ t + β * valueUnder hd ν ψ (t + 1) ≤ node (t / 2) + β * (7 / 4) := by
  classical
  set V := problem hd j with hV
  set n := t / 2 with hn
  set F : State → ℝ := fun s ↦ V.profit t (ψ (V.hist ψ s t)) s +
    β * V.profit (t + 1) (ψ (V.hist ψ s (t + 1))) s with hF
  have i1 := integrable_earned_under hd ψ ν t
  have i2 := (integrable_earned_under hd ψ ν (t + 1)).const_mul β
  have mF : Measurable F :=
    (measurable_earned hd ψ t).add ((measurable_earned hd ψ (t + 1)).const_mul β)
  have e : valueUnder hd ν ψ t + β * valueUnder hd ν ψ (t + 1) = ∫ s, F s ∂ν := by
    rw [valueUnder, valueUnder, ← integral_const_mul]; exact (integral_add i1 i2).symm
  have e2 : ∫ s, F s ∂ν = ∫ s, (∫ u : unitInterval, F (Function.update s (j, n) u)) ∂ν :=
    hfresh.integral mF (i1.add i2)
  have hF0 : ∀ s, 0 ≤ F s := fun s ↦ add_nonneg (earned_mem hd ψ t s).1
    (mul_nonneg hβ.le (earned_mem hd ψ (t + 1) s).1)
  have key : ∀ s, ∫ u, F (Function.update s (j, n) u) ≤ node n + β * (7 / 4) := by
    intro s
    set y := ψ (V.hist ψ s t) with hy
    set z : unitInterval → ℝ := fun u ↦ ψ (V.hist ψ (Function.update s (j, n) u) (t + 1)) with hz
    have hz3 : ∀ u, 0 ≤ z u ∧ z u ≤ 3 := fun u ↦ ψ.mem _
    have mz : Measurable z := ((View.histMeas_hist ψ (t + 1)).ask ψ).comp (measurable_update s)
    have hdraw : ∀ u : unitInterval, draw (Function.update s (j, n) u) j n = 2 * (u : ℝ) - 1 :=
      fun u ↦ by
      rw [draw, Function.update_self]
    have hprice : ∀ u, price (Function.update s (j, n) u) t = price s t := fun u ↦
      price_congr ht (fun k hk ↦ Function.update_of_ne hk _ _) le_rfl
    have hFu : ∀ u : unitInterval, F (Function.update s (j, n) u) =
        y * (if y ≤ node n + β / 8 then 1 else 0) +
          β * (z u * (if z u ≤ next (2 * u - 1) then 1 else 0)) := fun u ↦ by
      have h1 : ¬ (t + 1) % 2 = j := by omega
      simp only [hF]
      rw [problem_profit, problem_profit, cu_test hd ht, cu_other hd h1, price_next ht,
        hist_update hd ψ ht, hdraw, ← hβd]
    simp only [hFu]
    have mG : Measurable fun u : unitInterval ↦
        z u * (if z u ≤ next (2 * u - 1) then (1 : ℝ) else 0) :=
      mz.mul (Measurable.ite (measurableSet_le mz (measurable_next.comp (by fun_prop)))
        measurable_const measurable_const)
    have iG : Integrable (fun u : unitInterval ↦
        β * (z u * (if z u ≤ next (2 * u - 1) then (1 : ℝ) else 0))) volume := by
      refine (Integrable.of_bound mG.aestronglyMeasurable 3 (Eventually.of_forall fun u ↦
        ?_)).const_mul β
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hz3 u).1]
      split_ifs
      · rw [abs_one, mul_one]; exact (hz3 u).2
      · rw [abs_zero, mul_zero]; norm_num
    rw [integral_add (integrable_const _) iG, integral_const, probReal_univ, one_smul,
      integral_const_mul]
    have hpow : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine block_le (ε := d * (1 / 2) ^ n) hβ (mul_nonneg hd.pos.le (by positivity)) ?_
      (by linarith [(node_mem n).1]) mz (fun u ↦ (hz3 u).1) fun h1 h2 ↦ ?_
    · rw [← hβd]; exact mul_le_of_le_one_right hd.pos.le hpow
    refine ⟨ψ ((y, (market.uni (price s t), (), (1, d - (y - node n)))) :: V.hist ψ s t),
      fun u hu ↦ ?_⟩
    simp only [hz]
    rw [View.hist_succ, hist_update hd ψ ht, see_above hd ht s _ (hprice u) h1 (by rwa [hβd])
      (by rwa [hdraw])]
  rw [e, e2]
  calc ∫ s, (∫ u : unitInterval, F (Function.update s (j, n) u)) ∂ν ≤ ∫ _s,
         (node n + β * (7 / 4)) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun s ↦ integral_nonneg fun u ↦ hF0 _)
          (integrable_const _) (Eventually.of_forall key)
    _ = node n + β * (7 / 4) := by simp

/-- Before any observation, every test draw is fresh. -/
theorem value_block_le (hβ : 0 < β) (hβd : d = β / 8) (ht : t % 2 = j) :
    value hd ψ t + β * value hd ψ (t + 1) ≤ node (t / 2) + β * (7 / 4) :=
  valueUnder_block_le hd ψ (fresh_prior _) hβ hβd ht

/-- No seller can earn more than the clearing price. -/
lemma value_zero_le (hj : ¬ 0 % 2 = (j : ℕ)) : value hd ψ 0 ≤ 3 / 2 := by
  have h1 : ∀ s, (problem hd j).profit 0 (ψ ((problem hd j).hist ψ s 0)) s ≤ 3 / 2 := fun s ↦ by
    have h2 : price s 0 j = 3 / 2 := by rw [price, ite_eq_right hj, ite_eq_left rfl]
    rw [problem_profit, cu_other hd hj, h2]
    exact earn_le (by norm_num)
  calc value hd ψ 0 ≤ ∫ _s, (3 / 2 : ℝ) ∂prior :=
        integral_mono (integrable_earned hd ψ 0) (integrable_const _) h1
    _ = 3 / 2 := by simp

end Value

/-! ### The equilibrium -/

lemma valueUnder_rule (ν : Measure State) (j : Fin 2) (t : ℕ) :
    valueUnder hd ν (rule d j) t = ∫ s, price s t j ∂ν := by
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [rule_hist, problem_profit, ite_eq_left (price_le_cu hd s t j s), mul_one]

lemma value_rule (j : Fin 2) (t : ℕ) : value hd (rule d j) t = ∫ s, price s t j ∂prior :=
  valueUnder_rule hd prior j t

lemma value_rule_test (ht : t % 2 = j) : value hd (rule d j) t = node (t / 2) := by
  rw [value_rule]
  simp only [price_test ht]
  simp

lemma integral_next_draw (j : Fin 2) (n : ℕ) : ∫ s, next (draw s j n) ∂prior = 7 / 4 :=
  (fresh_prior (j, n)).integral_next_draw

lemma value_rule_next (ht : t % 2 = j) : value hd (rule d j) (t + 1) = 7 / 4 := by
  rw [value_rule]
  simp only [price_next ht]
  exact integral_next_draw j _

/-- **Proposition OA.3**. A seller maximises continuation value after almost every history.
At a test, the comparison uses the current and following periods together. If the history ends
in a test, the first period alone already attains the full-information profit. -/
theorem isSequentiallyOptimal_rule (hβ0 : 0 < β) (hβ1 : β < 1) (hβd : d = β / 8) (j : Fin 2) :
    (problem hd j).IsSequentiallyOptimal prior β (rule d j) (posterior hd j) := by
  refine ⟨isPosterior hd j, fun t ↦ ?_⟩
  filter_upwards [ae_posterior hd j t] with s hs ψ
  let V := problem hd j
  let φ := rule d j
  let H := V.hist φ s t
  let ν := posterior hd j t s
  have hν : IsProbabilityMeasure ν := (isPosterior hd j t).prob s
  let χ := View.splice φ ψ H
  let w (ρ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) (n : ℕ) :=
    ∫ y, V.laterProfit ρ H n y ∂ν
  have hlen : H.length = t := View.length_hist _ _ _
  have hw (n : ℕ) : w ψ n = valueUnder hd ν χ (t + n) := by
    refine integral_congr_ae ?_
    filter_upwards [hs.1] with y hy
    have hh : V.hist φ y H.length = H := by rw [hlen]; exact hy
    rw [View.laterProfit_eq_splice φ ψ hh n, hlen]
  have hφ (n : ℕ) : w φ n = ∫ y, price y (t + n) j ∂ν := by
    rw [← valueUnder_rule hd]
    refine integral_congr_ae ?_
    filter_upwards [hs.1] with y hy
    have hh : V.hist φ y t = H := hy
    change V.laterProfit φ H n y = V.profit (t + n) (φ (V.hist φ y (t + n))) y
    rw [View.laterProfit_eq, hlen, View.hist_add, hh]
  have block (n : ℕ) (ht : (t + n) % 2 = (j : ℕ)) :
      w ψ n + β * w ψ (n + 1) ≤ w φ n + β * w φ (n + 1) := by
    have hf : Fresh ν (j, (t + n) / 2) := hs.2 _ (Nat.le_add_right t n) ht
    rw [hw, hw, hφ, hφ, ← Nat.add_assoc]
    simp only [price_test ht, price_next ht, hf.integral_next_draw, integral_const,
      probReal_univ, one_smul]
    exact valueUnder_block_le hd χ hf hβ0 hβd ht
  have other (ht : ¬ t % 2 = (j : ℕ)) : w ψ 0 ≤ w φ 0 := by
    rw [hw, hφ, Nat.add_zero, ← valueUnder_rule hd]
    refine integral_mono (integrable_earned_under hd χ ν t)
      (integrable_earned_under hd φ ν t) fun y ↦ ?_
    simp only [rule_hist, problem_profit, cu_other hd ht, ite_eq_left (le_refl _), mul_one]
    exact earn_le (by linarith [(price_other (s := y) ht).1])
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℕ, (a = 0 ∨ a = 1 ∧ ¬ t % 2 = (j : ℕ)) ∧
      (t + a) % 2 = (j : ℕ) := by
    by_cases ht : t % 2 = (j : ℕ)
    · exact ⟨0, Or.inl rfl, ht⟩
    · exact ⟨1, Or.inr ⟨rfl, ht⟩, by omega⟩
  have key (m : ℕ) : ∑ n ∈ Finset.range (a + 2 * m), β ^ n * w ψ n ≤
      ∑ n ∈ Finset.range (a + 2 * m), β ^ n * w φ n := by
    induction m with
    | zero =>
      rcases ha with rfl | ⟨rfl, ht⟩
      · simp
      · simpa using other ht
    | succ m ih =>
      have b := mul_le_mul_of_nonneg_left (block (a + 2 * m) (by omega))
        (pow_nonneg hβ0.le (a + 2 * m))
      rw [show a + 2 * (m + 1) = a + 2 * m + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, pow_succ]
      linarith
  rw [View.integral_payoff hβ0.le hβ1, View.integral_payoff hβ0.le hβ1]
  refine le_of_tendsto_of_tendsto_of_frequently
    (View.summable_integral_laterProfit (V := V) hβ0.le hβ1 ν ψ H).hasSum.tendsto_sum_nat
    (View.summable_integral_laterProfit (V := V) hβ0.le hβ1 ν φ H).hasSum.tendsto_sum_nat ?_
  exact frequently_atTop.2 fun n ↦ ⟨a + 2 * n, by omega, key n⟩

/-- **The rules are optimal.** -/
theorem isOptimal_rule (hβ0 : 0 < β) (hβ1 : β < 1) (hβd : d = β / 8) (j : Fin 2) :
    (problem hd j).IsOptimal prior β (rule d j) :=
  (isSequentiallyOptimal_rule hd hβ0 hβ1 hβd j).isOptimal

/-- **The rules are a Nash equilibrium** under (C). The state is drawn once and never changes. -/
theorem isNash (hβ0 : 0 < β) (hβ1 : β < 1) (hβd : d = β / 8) :
    (economy hd).IsNash ownC measurable_ownC noSignal (prior.map fun s _ ↦ s) β (fun j _ ↦ rule d j)
      asks := by
  have hconst : Measurable fun (s : State) (_ : ℕ) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  refine Economy.isNash_of_state hβ0.le hβ1 hconst (fun j ↦ (measurable_truth hd j).aemeasurable)
    (fun j ↦ measurable_path hd j) ?_ fun j _ ↦ isOptimal_rule hd hβ0 hβ1 hβd j
  filter_upwards [Economy.ae_const_of_permanent prior] with η hη t j
  refine Eventually.of_forall fun i ↦ ?_
  have h1 := rule_hist hd j (η 0) t
  unfold problem at h1
  rw [View.comap_hist, path, ← hη] at h1
  exact h1.symm

end PostedPrices.QueueInformation
