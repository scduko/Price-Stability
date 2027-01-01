/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
public import CompetitiveEquilibriumStability.Prediction.ForecastSize

/-!
# Sharpness of the exponent in (OA.7) (Online Appendix OA.4)

Equation (OA.7) bounds the expected *square* of the pricing error by the size of forecast errors.
The last example of Section OA.4 shows that there is no such bound for the expected pricing error
itself, or for any power of it below two, even if demand readings identify the demand curve. There
is one good with inverse demand `2 + W - x`. With the probability `d`, the number `W` is uniform on
`[0, d]`, and otherwise it is uniform on `[d - d², d]`.

* `SquaredError.isNash`: all firms ask `1` in period `0` and `1 + W` from then on. The profile
  satisfies Nash optimality for all admissible discount factors;
* `SquaredError.Γ_eq`: the pricing error in period `0` is `W`;
* `SquaredError.le_integral_rpow`: `E (Γ⁰)^r ≥ (1 - d) (d - d²)^r`;
* `SquaredError.integral_abs_sub_le`: two independent draws of `W` differ by at most `3 d²` on
  average;
* `SquaredError.lintegral_meanDistance_le`: this bounds the size of forecast errors in period `0`;
* `SquaredError.exists_lt`: for `r < 2`, the ratio of the two is not bounded.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices.SquaredError

/-! ### The distribution of demand -/

/-- The numbers `d` between zero and one half. -/
abbrev Small : Type := Ioo (0 : ℝ) (1 / 2)

variable (d : Small)

/-- A point of `[0, d]`. -/
def wide (u : unitInterval) : unitInterval :=
  ⟨d * u, mul_nonneg d.2.1.le u.2.1,
  (mul_le_of_le_one_right d.2.1.le u.2.2).trans (by linarith [d.2.2])⟩

/-- A point of `[d - d², d]`. -/
def narrow (u : unitInterval) : unitInterval :=
  ⟨d - d ^ 2 + d ^ 2 * u, by
    have h1 := mul_nonneg (sq_nonneg (d : ℝ)) u.2.1
    have h2 := d.2.1
    nlinarith [d.2.2], by
    have h1 := mul_le_of_le_one_right (sq_nonneg (d : ℝ)) u.2.2
    linarith [d.2.2]⟩

lemma measurable_wide : Measurable (wide d) := by unfold wide; fun_prop

lemma measurable_narrow : Measurable (narrow d) := by unfold narrow; fun_prop

lemma wide_mem (u : unitInterval) : 0 ≤ (wide d u : ℝ) ∧ (wide d u : ℝ) ≤ d :=
  ⟨(wide d u).2.1, mul_le_of_le_one_right d.2.1.le u.2.2⟩

lemma narrow_mem (u : unitInterval) : (d : ℝ) - d ^ 2 ≤ narrow d u ∧ (narrow d u : ℝ) ≤ d := by
  have h1 := mul_nonneg (sq_nonneg (d : ℝ)) u.2.1
  have h2 := mul_le_of_le_one_right (sq_nonneg (d : ℝ)) u.2.2
  constructor <;> simp only [narrow] <;> linarith

/-- The distribution of `W`. -/
def prior : Measure unitInterval :=
  ENNReal.ofReal d • volume.map (wide d) + ENNReal.ofReal (1 - d) • volume.map (narrow d)

instance : IsProbabilityMeasure (prior d) where
  measure_univ := by
    simp only [prior, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_wide d) MeasurableSet.univ,
      Measure.map_apply (measurable_narrow d) MeasurableSet.univ, preimage_univ,
        measure_univ, mul_one]
    rw [← ENNReal.ofReal_add d.2.1.le (by linarith [d.2.2]), add_sub_cancel, ENNReal.ofReal_one]

/-- Expected values. -/
lemma integral_prior {f : unitInterval → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ w, |f w| ≤ C) :
    ∫ w, f w ∂(prior d) = d * (∫ u, f (wide d u)) + (1 - d) * ∫ u, f (narrow d u) := by
  have h1 : ∀ {g : unitInterval → unitInterval}, Measurable g → Integrable f (volume.map g) :=
    fun {g} hg ↦ by
    have : IsProbabilityMeasure ((volume : Measure unitInterval).map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [prior, integral_add_measure ((h1 (measurable_wide d)).smul_measure ENNReal.ofReal_ne_top)
    ((h1 (measurable_narrow d)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_map (measurable_wide d).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_narrow d).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal d.2.1.le, ENNReal.toReal_ofReal (by linarith [d.2.2]), smul_eq_mul,
      smul_eq_mul]

lemma integral_unit_le {f : unitInterval → ℝ} (hf : Measurable f) {C b : ℝ} (hC : ∀ w, |f w| ≤ C)
    (h : ∀ u, f u ≤ b) : ∫ u, f u ≤ b := by
  have h1 : Integrable f volume :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  calc ∫ u, f u ≤ ∫ _u : unitInterval, b := integral_mono h1 (integrable_const _) h
    _ = b := by simp

/-- An upper bound for expected values. -/
lemma integral_prior_le {f : unitInterval → ℝ} (hf : Measurable f) {C a b : ℝ} (hC : ∀ w, |f w| ≤ C)
    (ha : ∀ u, f (wide d u) ≤ a) (hb : ∀ u, f (narrow d u) ≤ b) :
    ∫ w, f w ∂(prior d) ≤ d * a + (1 - d) * b := by
  rw [integral_prior d hf hC]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ d.2.1.le)
    (mul_le_mul_of_nonneg_left ?_ (by linarith [d.2.2]))
  · exact integral_unit_le (hf.comp (measurable_wide d)) (fun u ↦ hC _) ha
  · exact integral_unit_le (hf.comp (measurable_narrow d)) (fun u ↦ hC _) hb

/-- **Two independent draws of `W` differ by at most `3 d²` on average.** -/
theorem integral_abs_sub_le : ∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d) ≤
    3 * (d : ℝ) ^ 2 := by
  have h0 := d.2.1
  have h1 := d.2.2
  have hb : ∀ w w' : unitInterval, |(w : ℝ) - w'| ≤ 1 := fun w w' ↦
    abs_sub_le_iff.2 ⟨by linarith [w.2.2, w'.2.1], by linarith [w'.2.2, w.2.1]⟩
  have hb' : ∀ w w' : unitInterval, |(|(w : ℝ) - w'|)| ≤ 1 := fun w w' ↦ by
    rw [abs_abs]; exact hb w w'
  have m1 : ∀ w : unitInterval, Measurable fun w' : unitInterval ↦ |(w : ℝ) - w'| :=
    fun w ↦ by fun_prop
  -- all draws are at most `d` apart, and those from the narrow interval at most `d²`
  have near : ∀ x y : ℝ, 0 ≤ x → x ≤ d → 0 ≤ y → y ≤ d → |x - y| ≤ d := fun x y h2 h3 h4 h5 ↦
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hn0 : ∀ u, 0 ≤ (narrow d u : ℝ) := fun u ↦ (narrow d u).2.1
  have i1 : ∀ u, ∫ w', |(wide d u : ℝ) - w'| ∂(prior d) ≤ d := fun u ↦ by
    have h2 := wide_mem d u
    refine (integral_prior_le d (m1 _) (hb' _)
      (fun u' ↦ near _ _ h2.1 h2.2 (wide_mem d u').1 (wide_mem d u').2)
      (fun u' ↦ near _ _ h2.1 h2.2 (hn0 u') (narrow_mem d u').2)).trans_eq ?_
    ring
  have i2 : ∀ u, ∫ w', |(narrow d u : ℝ) - w'| ∂(prior d) ≤ 2 * (d : ℝ) ^ 2 := fun u ↦ by
    have h2 := narrow_mem d u
    refine (integral_prior_le d (m1 _) (hb' _)
      (fun u' ↦ near _ _ (hn0 u) h2.2 (wide_mem d u').1 (wide_mem d u').2)
      (b := (d : ℝ) ^ 2) (fun u' ↦ ?_)).trans ?_
    · have h3 := narrow_mem d u'
      exact abs_sub_le_iff.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
    · nlinarith [mul_nonneg h0.le (sq_nonneg (d : ℝ))]
  have m2 : Measurable fun w : unitInterval ↦ ∫ w', |(w : ℝ) - w'| ∂(prior d) := by
    have h : Continuous fun p : unitInterval × unitInterval ↦ |(p.1 : ℝ) - p.2| := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  refine (integral_prior_le d m2 (C := 1) (fun w ↦ ?_) i1 i2).trans ?_
  · have :=
      norm_integral_le_of_norm_le_const (μ := prior d) (f := fun w' : unitInterval ↦
        |(w : ℝ) - w'|) (C := 1)
      (Eventually.of_forall fun w' ↦ hb' w w')
    simpa using this
  · nlinarith [mul_nonneg h0.le (sq_nonneg (d : ℝ))]

/-- **A lower bound for the moments of `W`.** -/
theorem le_integral_rpow {r : ℝ} (hr : 0 ≤ r) :
    (1 - (d : ℝ)) * ((d : ℝ) - d ^ 2) ^ r ≤ ∫ w : unitInterval, (w : ℝ) ^ r ∂(prior d) := by
  have h0 := d.2.1
  have h1 := d.2.2
  have hd : 0 ≤ (d : ℝ) - d ^ 2 := by nlinarith
  have mf : Measurable fun w : unitInterval ↦ -(w : ℝ) ^ r := by fun_prop
  have hb : ∀ w : unitInterval, |(-(w : ℝ) ^ r)| ≤ 1 := fun w ↦ by
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg w.2.1 r)]
    exact Real.rpow_le_one w.2.1 w.2.2 hr
  have h2 := integral_prior_le d mf hb (a := 0) (b := -((d : ℝ) - d ^ 2) ^ r)
    (fun u ↦ neg_nonpos.2 (Real.rpow_nonneg (wide d u).2.1 r))
    (fun u ↦ neg_le_neg (Real.rpow_le_rpow hd (narrow_mem d u).1 hr))
  rw [integral_neg] at h2
  linarith

/-- For small `d`, these moments are arbitrarily large in comparison with `d²`. -/
theorem exists_lt {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2) (K : ℝ) :
    ∃ d : Small, K * ∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d) <
      ∫ w : unitInterval, (w : ℝ) ^ r ∂(prior d) := by
  set K' : ℝ := max K 1 with hK'
  have hK0 : 0 < K' := lt_max_of_lt_right one_pos
  have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos two_pos r
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (2 - r)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (2 - r) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : 0 < 1 / (6 * K' * 2 ^ r) := by positivity
  obtain ⟨x, hx, hx1⟩ := ((h1.eventually_lt_const h2).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨⟨x, hx1⟩, ?_⟩
  set d : Small := ⟨x, hx1⟩ with hd
  have hx0 : 0 < x := hx1.1
  have h3 : 0 ≤ ∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d) :=
    integral_nonneg fun w ↦ integral_nonneg fun w' ↦ abs_nonneg _
  have h4 : K * ∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d) ≤ K' * (3 * x ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left K 1) h3).trans
      (mul_le_mul_of_nonneg_left (integral_abs_sub_le d) hK0.le)
  refine h4.trans_lt (lt_of_lt_of_le ?_ (le_integral_rpow d hr0))
  change K' * (3 * x ^ 2) < (1 - x) * (x - x ^ 2) ^ r
  have h5 : x ^ r / 2 ^ r ≤ (x - x ^ 2) ^ r := by
    rw [← Real.div_rpow hx0.le two_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hx1.2]) hr0
  have h6 : x ^ (2 : ℝ) = x ^ (2 - r) * x ^ r := by rw [← Real.rpow_add hx0]; congr 1; ring
  have h7 : 0 < x ^ r := Real.rpow_pos_of_pos hx0 r
  have h8 : x ^ (2 - r) * (6 * K' * 2 ^ r) < 1 := (lt_div_iff₀ (by positivity)).1 hx
  have h9 : K' * (3 * x ^ 2) * (2 * 2 ^ r) < x ^ r := by
    rw [← Real.rpow_two, h6]
    calc _ = x ^ (2 - r) * (6 * K' * 2 ^ r) * x ^ r := by ring
      _ < 1 * x ^ r := mul_lt_mul_of_pos_right h8 h7
      _ = _ := one_mul _
  calc K' * (3 * x ^ 2) < x ^ r / (2 * 2 ^ r) := (lt_div_iff₀ (by positivity)).2 h9
    _ = 1 / 2 * (x ^ r / 2 ^ r) := by field_simp
    _ ≤ (1 - x) * (x - x ^ 2) ^ r :=
        mul_le_mul (by linarith [hx1.2]) h5 (by positivity) (by linarith [hx1.2])

/-! ### The economy -/

/-- One good with `k = 0`, asks in `[0,2]`, and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 (by norm_num)

/-- The clearing price is `1 + W`, whatever firms ask. -/
def clear (_ : Unit → ℝ) (w : unitInterval) (_ : Unit) : ℝ := 1 + (w : ℝ)

lemma feasible : market.Feasible clear := fun p _ w j ↦ by
  change 0 + 1 ≤ 1 + (w : ℝ) ∧ 1 + (w : ℝ) ≤ 2
  constructor <;> linarith [w.2.1, w.2.2]

/-- Inverse demand is `2 + W - x`. The constants `κ`, `b` and `B` do not depend on `d`. -/
def economy : Economy market unitInterval := meanEconomy market clear feasible

lemma demand_apply (P : market.Posted) (w : unitInterval) (j : Unit) {x : ℝ} (hx : 0 < x) :
    economy.v j P w x = 2 + (w : ℝ) - x := by
  unfold economy
  rw [v_meanEconomy_apply j P w hx]
  change 1 + (w : ℝ) + 1 * (1 - x) = _
  ring

lemma price_mem {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2) : (fun _ : Unit ↦ y) ∈ market.A :=
  fun _ ↦ ⟨h0, h2⟩

lemma one_mem : (fun _ : Unit ↦ (1 : ℝ)) ∈ market.A := price_mem zero_le_one (by norm_num)

lemma add_mem (w : unitInterval) : (fun _ : Unit ↦ 1 + (w : ℝ)) ∈ market.A :=
  price_mem (by linarith [w.2.1]) (by linarith [w.2.2])

lemma cu_eq {p : Unit → ℝ} (hp : p ∈ market.A) (w : unitInterval) : economy.cu p w = fun _ ↦
    1 + (w : ℝ) :=
  cu_meanEconomy hp w

/-- Demand readings identify the demand curve. -/
lemma demandIdentified (j : Unit) : economy.DemandIdentified j :=
  Economy.demandIdentified_linear (s := 1) ⟨le_rfl, le_rfl⟩ fun P s _ hx ↦ by
    unfold economy
    rw [v_meanEconomy_apply j P s hx, c_meanEconomy]; rfl

/-- **The pricing error in period `0` is `W`.** -/
theorem Γ_eq (w : unitInterval) : economy.Γ (market.uni fun _ ↦ 1) w = w := by
  rw [Economy.Γ_uni _ one_mem, cu_eq one_mem]
  simp [abs_of_nonneg w.2.1]

/-! ### The equilibrium -/

/-- Firms ask `1` in period `0`. The unmet demand shows them `W`, and they ask `1 + W` from then
on. -/
def plan : Plan market where
  p0 _ := 1
  p0_mem := one_mem
  F _ _ q := 1 + max 0 (min 1 q)
  F_mem _ _ q := by
    have h1 : 0 ≤ max 0 (min 1 q) := le_max_left _ _
    have h2 : max 0 (min 1 q) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨show (0 : ℝ) ≤ _ by linarith, show _ ≤ (2 : ℝ) by linarith⟩
  measurable_F _ _ := by fun_prop

lemma report (j : Unit) (w : unitInterval) : plan.report economy j w = w := by
  refine (q_meanEconomy (hC := feasible) one_mem (θ := w) (j := j) ?_).trans ?_
  · change (1 : ℝ) ≤ 1 + w; linarith [w.2.1]
  · change (1 + (w : ℝ) - 1) / 1 = w; ring

lemma price_of_pos (w : unitInterval) {t : ℕ} (ht : 1 ≤ t) :
    plan.price economy w t = fun _ ↦ 1 + (w : ℝ) := by
  funext j
  rw [Plan.price_of_pos _ _ _ ht, report]
  change 1 + max 0 (min 1 (w : ℝ)) = _
  rw [min_eq_right w.2.2, max_eq_right w.2.1]

lemma measurableDemand : economy.MeasurableDemand := fun _ ↦
  measurable_v_meanEconomy (by unfold clear; fun_prop) (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2) measurable_snd

/-- A firm sells its unit if and only if it asks at most `1 + W`, provided that the others do not
ask more. -/
lemma share_eq {p : ℝ} (h0 : 0 ≤ p) (w : unitInterval) (hp : p ≤ 1 + w) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ p) w = if y ≤ 1 + (w : ℝ) then 1 else 0 := by
  have h1 : (fun _ : Unit ↦ p) ∈ market.A := price_mem h0 (by linarith [w.2.2])
  rw [Economy.sales_uni_of_Z_nonneg _ h1, cu_eq h1]
  rw [Economy.Z_nonneg_iff _ h1, cu_eq h1]
  exact hp

/-- **No price brings more than `1` in period `0`.** -/
theorem expected_profit_le {y : ℝ} (hy : 0 ≤ y) :
    ∫ w : unitInterval, y * (if y ≤ 1 + (w : ℝ) then 1 else 0) ∂(prior d) ≤ 1 := by
  have h0 := d.2.1
  have h1 := d.2.2
  have mf : Measurable fun w : unitInterval ↦ y * (if y ≤ 1 + (w : ℝ) then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const).const_mul y
  have hf : ∀ w : unitInterval, y * (if y ≤ 1 + (w : ℝ) then (1 : ℝ) else 0) ≤ y := fun w ↦ by
    split_ifs <;> simp [hy]
  have hb : ∀ w : unitInterval, |y * (if y ≤ 1 + (w : ℝ) then (1 : ℝ) else 0)| ≤ y := fun w ↦ by
    rw [abs_of_nonneg (mul_nonneg hy (by split_ifs <;> norm_num))]; exact hf w
  rcases le_or_gt y 1 with h | h
  · refine (integral_prior_le d mf hb (fun u ↦ hf _) (fun u ↦ hf _)).trans ?_
    linarith
  by_cases hyd : y ≤ 1 + d
  swap
  · refine (integral_prior_le d mf hb (a := 0) (b := 0) (fun u ↦ ?_) (fun u ↦ ?_)).trans (by simp)
    · rw [ite_eq_right (by linarith [(wide_mem d u).2]), mul_zero]
    · rw [ite_eq_right (by linarith [(narrow_mem d u).2]), mul_zero]
  -- the ask is above `W` with at least the probability `y - 1`
  have hr0 : 0 ≤ (y - 1) / d := div_nonneg (by linarith) h0.le
  have hr1 : (y - 1) / d ≤ 1 := (div_le_one h0).2 (by linarith)
  have h2 : ∫ u : unitInterval, y * (if y ≤ 1 + (wide d u : ℝ) then (1 : ℝ) else 0) =
      y * (1 - (y - 1) / d) := by
    have h3 : ∀ u : unitInterval, y * (if y ≤ 1 + (wide d u : ℝ) then (1 : ℝ) else 0) =
        (Ici (⟨(y - 1) / d, hr0, hr1⟩ : unitInterval)).indicator (fun _ ↦ y) u := fun u ↦ by
      have h4 : y ≤ 1 + (wide d u : ℝ) ↔ u ∈ Ici (⟨(y - 1) / d, hr0, hr1⟩ : unitInterval) := by
        rw [mem_Ici, ← Subtype.coe_le_coe]
        change y ≤ 1 + d * (u : ℝ) ↔ (y - 1) / d ≤ u
        rw [div_le_iff₀ h0, mul_comm (u : ℝ)]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp only [indicator, h4]
      split_ifs <;> simp
    simp only [h3]
    rw [integral_indicator_const _ measurableSet_Ici, measureReal_def, unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have h3 : ∫ u : unitInterval, y * (if y ≤ 1 + (narrow d u : ℝ) then (1 : ℝ) else 0) ≤ y :=
    integral_unit_le (mf.comp (measurable_narrow d)) (fun u ↦ hb _) fun u ↦ hf _
  rw [integral_prior d mf hb, h2]
  have h4 : (d : ℝ) * (y * (1 - (y - 1) / d)) = y * (d - (y - 1)) := by field_simp
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - d)
  nlinarith [sq_nonneg (y - 1)]

/-- The rule of the plan is optimal for every firm. -/
lemma isOptimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : Unit) :
    (plan.problem measurableDemand j).IsOptimal (prior d) β (plan.rule j) := by
  refine View.isOptimal_of_first_period hβ0 hβ1 (fun y hy ↦ ?_)
    (Eventually.of_forall fun w t ht y hy ↦ ?_)
  · have h1 : ∀ z : ℝ, ∀ w, (plan.problem measurableDemand j).profit 0 z w =
        z * (if z ≤ 1 + (w : ℝ) then 1 else 0) := fun z w ↦ by
      rw [Plan.problem_profit, Plan.price_zero]
      change (z - 0) * economy.σ j z (market.uni fun _ ↦ 1) w = _
      rw [sub_zero, share_eq zero_le_one w (by linarith [w.2.1])]
    simp only [h1]
    refine (expected_profit_le d hy.1).trans_eq ?_
    change 1 = ∫ w : unitInterval, (1 : ℝ) * (if (1 : ℝ) ≤ 1 + (w : ℝ) then 1 else 0) ∂(prior d)
    have h2 : ∀ w : unitInterval, (1 : ℝ) * (if (1 : ℝ) ≤ 1 + (w : ℝ) then 1 else 0) = 1 :=
      fun w ↦ by
      rw [ite_eq_left (by linarith [w.2.1]), mul_one]
    simp only [h2]; simp
  · have h0 : 0 ≤ 1 + (w : ℝ) := by linarith [w.2.1]
    have hy0 : 0 ≤ y := hy.1
    rw [Plan.rule_hist, Plan.problem_profit, Plan.problem_profit, price_of_pos w ht,
      share_eq h0 w le_rfl, share_eq h0 w le_rfl, ite_eq_left le_rfl, show market.k j = 0 from rfl]
    split_ifs <;> linarith

/-- **The plan is a Nash equilibrium** for every discount factor. -/
theorem isNash {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    economy.IsNash ownC measurable_ownC noSignal ((prior d).map fun w _ ↦ w) β
      (fun j _ ↦ plan.rule j)
      (plan.asks economy) :=
  plan.isNash (hE := measurableDemand) hβ0 hβ1 (isOptimal d hβ0 hβ1)

/-! ### Forecast errors in period `0` -/

/-- The statistic (OA.5) in period `0` is `W`. -/
lemma readingOf_eq (j : Unit) (w : unitInterval) : readingOf (plan.rule j) 0
    (plan.path economy j w) = w := by
  have h2 : readingOf (plan.rule j) 0 (plan.path economy j w) = reading 1 (market.uni (fun _ ↦ 1) j)
      (economy.v j (market.uni fun _ ↦ 1) w) := by
    simp only [readingOf, pricesOf, curvesOf, Plan.path_apply, Plan.price_zero]
    rfl
  have h3 : share 1 (market.uni (fun _ ↦ 1) j) (economy.v j (market.uni fun _ ↦ 1) w) = 1 :=
    (share_eq zero_le_one w (by linarith [w.2.1]) j 1).trans (ite_eq_left (by linarith [w.2.1]))
  have h4 : (economy.v j (market.uni fun _ ↦ 1) w).demand 1 = 1 + w := by
    refine DemandCurve.demand_eq_of_apply _ (by linarith [w.2.1]) (one_mem j) ?_
    rw [demand_apply _ _ _ (by linarith [w.2.1])]; ring
  rw [h2, reading_eq, h3, h4, add_sub_cancel_left, max_eq_left w.2.1]
  ring

/-- **The size of the forecast errors in period `0`** is the expected distance between two draws of
`W`. -/
theorem lintegral_meanDistance {ν : Kernel (Firm × (Fin 0 → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ}
    [IsMarkovKernel ν] {j : Unit}
    (hν : IsForecast (economy.belief noSignal ((prior d).map fun w _ ↦ w)
      (plan.asks economy) j) (fun _ ↦ plan.rule j) 0 ν) :
    ∫⁻ i, ∫⁻ ω, meanDistance (ν (i, (market.viewC j Unit).recs (plan.rule j) 0 ω))
        ∂(economy.belief noSignal ((prior d).map fun w _ ↦ w) (plan.asks economy) j) =
      ENNReal.ofReal (∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d)) := by
  have mP := plan.measurable_path measurableDemand j
  have hb : economy.belief noSignal ((prior d).map fun w _ ↦ w) (plan.asks economy) j =
      (prior d).map (plan.path economy j) :=
    Economy.belief_map (measurable_pi_iff.2 fun _ ↦ measurable_id)
      (plan.measurable_truth_asks measurableDemand j).aemeasurable
  rw [hb] at hν ⊢
  have : IsProbabilityMeasure ((prior d).map (plan.path economy j)) :=
    (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  have mX := measurable_readingOf (M := market) (j := j) (X := Unit) (plan.rule j) 0
  have mR := View.measurable_recs (V := market.viewC j Unit) (plan.rule j) 0
  have mW : Measurable fun w : unitInterval ↦ (w : ℝ) := measurable_subtype_coe
  have : IsProbabilityMeasure ((prior d).map fun w : unitInterval ↦ (w : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff mW.aemeasurable).2 inferInstance
  have hX : readingOf (plan.rule j) 0 ∘ plan.path economy j = fun w : unitInterval ↦ (w : ℝ) :=
    funext (readingOf_eq j)
  -- before period `0`, nobody has seen anything
  have hR : (market.viewC j Unit).recs (plan.rule j) 0 = fun _ ↦ Fin.elim0 :=
    funext fun ω ↦ funext fun i ↦ i.elim0
  have hindep : ((prior d).map (plan.path economy j)).map (fun ω ↦
      ((market.viewC j Unit).recs (plan.rule j) 0 ω, readingOf (plan.rule j) 0 ω)) =
        (((prior d).map (plan.path economy j)).map
          ((market.viewC j Unit).recs (plan.rule j) 0)).prod
          ((prior d).map fun w : unitInterval ↦ (w : ℝ)) := by
    rw [hR, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod,
      Measure.map_map (by fun_prop) mP, Measure.map_map (by fun_prop) mW]
    congr 1
    funext w
    simp only [Function.comp_apply]
    rw [readingOf_eq]
  have hdist : meanDistance ((prior d).map fun w : unitInterval ↦ (w : ℝ)) =
      ENNReal.ofReal (∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d)) := by
    have h1 : ∀ᵐ x ∂((prior d).map fun w : unitInterval ↦ (w : ℝ)), |x| ≤ 1 :=
      (ae_map_iff mW.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2
        (Eventually.of_forall fun w ↦ by rw [abs_of_nonneg w.2.1]; exact w.2.2)
    rw [← ofReal_integral_abs_sub h1]
    congr 1
    have m2 : StronglyMeasurable fun p : ℝ × ℝ ↦ |p.1 - p.2| :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2|).stronglyMeasurable
    rw [integral_map mW.aemeasurable m2.integral_prod_right'.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact integral_map mW.aemeasurable (by fun_prop)
  have h1 : ∀ᵐ i : Firm, ∫⁻ ω, meanDistance (ν (i, (market.viewC j Unit).recs (plan.rule j) 0 ω))
      ∂((prior d).map (plan.path economy j)) =
        meanDistance ((prior d).map fun w : unitInterval ↦ (w : ℝ)) := by
    filter_upwards [hν] with i hi
    have h2 := hi.ae_eq_of_indep mR hindep
    calc _ = ∫⁻ _, meanDistance ((prior d).map fun w : unitInterval ↦ (w : ℝ))
          ∂((prior d).map (plan.path economy j)) := by
          refine lintegral_congr_ae (h2.mono fun ω hω ↦ ?_)
          dsimp only
          rw [← hω, Kernel.sectR_apply]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one, hdist]

/-- **The size of the forecast errors in period `0`** is at most `3 d²`. -/
theorem lintegral_meanDistance_le {ν : Kernel (Firm × (Fin 0 → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ}
    [IsMarkovKernel ν] {j : Unit}
    (hν : IsForecast (economy.belief noSignal ((prior d).map fun w _ ↦ w)
      (plan.asks economy) j) (fun _ ↦ plan.rule j) 0 ν) :
    ∫⁻ i, ∫⁻ ω, meanDistance (ν (i, (market.viewC j Unit).recs (plan.rule j) 0 ω))
        ∂(economy.belief noSignal ((prior d).map fun w _ ↦ w) (plan.asks economy) j) ≤
      ENNReal.ofReal (3 * (d : ℝ) ^ 2) :=
  (lintegral_meanDistance d hν).trans_le (ENNReal.ofReal_le_ofReal (integral_abs_sub_le d))

/-- **There is no bound like equation (OA.7) for a lower power of the pricing error.** Let
`0 ≤ r < 2`. For every number `K`, there is a distribution of economies with the same constants `κ`,
`b` and `B`, and with demand curves that demand readings identify, and a Nash equilibrium for every
discount factor in which the expected value of `(Γ⁰)^r` is larger than `K` times the size of
forecast errors in period `0`. -/
theorem exists_isNash_lt {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2) (K : ℝ) (hK : 0 ≤ K) :
    ∃ d : Small, (∀ β, 0 ≤ β → β < 1 → economy.IsNash ownC measurable_ownC noSignal
        ((prior d).map fun w _ ↦ w) β (fun j _ ↦ plan.rule j) (plan.asks economy)) ∧
      ∀ ν : Kernel (Firm × (Fin 0 → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ, IsMarkovKernel ν →
        IsForecast (economy.belief noSignal ((prior d).map fun w _ ↦ w) (plan.asks economy) ())
          (fun _ ↦ plan.rule ()) 0 ν →
        ENNReal.ofReal K * ∫⁻ i, ∫⁻ ω,
          meanDistance (ν (i, (market.viewC () Unit).recs (plan.rule ()) 0 ω))
          ∂(economy.belief noSignal ((prior d).map fun w _ ↦ w) (plan.asks economy) ()) <
        ENNReal.ofReal (∫ w, economy.Γ (market.uni fun _ ↦ 1) w ^ r ∂(prior d)) := by
  obtain ⟨d, hd⟩ := exists_lt hr0 hr K
  refine ⟨d, fun β hβ0 hβ1 ↦ isNash d hβ0 hβ1, fun ν hν1 hν2 ↦ ?_⟩
  have := hν1
  have h0 : 0 ≤ ∫ w, ∫ w', |(w : ℝ) - w'| ∂(prior d) ∂(prior d) :=
    integral_nonneg fun w ↦ integral_nonneg fun w' ↦ abs_nonneg _
  rw [lintegral_meanDistance d hν2, ← ENNReal.ofReal_mul hK]
  simp only [Γ_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_nonneg hK h0).trans_lt hd)).2 hd

end PostedPrices.SquaredError
