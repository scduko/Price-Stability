/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import CompetitiveEquilibriumStability.DiffusePriors.FiniteDigits
public import PostedPrices.Equilibrium.Posterior

/-!
# Surprise in the economies of Proposition 2

This file proves the remarks at the end of the construction for Proposition 2(i), and the remark
that part
(ii) makes the logarithmic order of Corollary 2(iii) sharp.

* `TwoGoods.surprise_first`: in the Nash equilibrium of part (i), a seller of the first good has
  surprise `(T - 1) ln 2` before period `T ≥ 1`;
* `TwoGoods.surprise_second`: the surprise of a seller of the second good is infinite from period
  `1` on;
* `TwoGoods.price_path_null`, `TwoGoods.finite_price_path_pos`: the realised path of prices has
  prior probability zero, although every finite path of prices has positive probability;
* `TwoGoods.exists_finite_prior_sharp`: in part (ii) cumulative errors are of the order of
  `ln (N + 1)`, both in expectation and in one of the `N + 1` economies.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Ω' Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Obs]

/-- Surprise does not change if we describe the state of a firm's problem by a function of another
state. -/
lemma comap_surprise [MeasurableSingletonClass Obs] (V : View g Ω Obs) {f : Ω' → Ω}
    (hf : Measurable f)
    (μ : Measure Ω') (φ : PricingRule g Obs) (ω : Ω') (T : ℕ) :
    (V.comap f hf).surprise μ φ ω T = V.surprise (μ.map f) φ (f ω) T := by
  have h : μ ((V.comap f hf).event φ ((V.comap f hf).hist φ ω T)) =
      μ.map f (V.event φ (V.hist φ (f ω) T)) := by
    rw [comap_event, comap_hist, Measure.map_apply hf (measurableSet_event _ _)]
  simp only [surprise_eq, measureReal_def, h]

end View

namespace TwoGoods

/-- The Nash equilibrium of Proposition 2(i): sellers of the second good use the digits of the
parameter. -/
abbrev digitPlan : Plan market := plan digit measurable_digit

lemma measurableDemand_diffuse : diffuseEconomy.MeasurableDemand :=
  measurableDemand measurable_subtype_coe

/-- What sellers of good `j` believe: the distribution of market conditions if the parameter is
uniform. -/
abbrev digitBelief (j : Fin 2) : Measure (ℕ → market.Cond j Unit) :=
  diffuseEconomy.belief noSignal ((volume : Measure OpenUnit).map fun θ _ ↦ θ)
    (digitPlan.asks diffuseEconomy) j

lemma digitBelief_eq (j : Fin 2) :
    digitBelief j = (volume : Measure OpenUnit).map (digitPlan.path diffuseEconomy j) := by
  have h1 : Measurable fun (s : OpenUnit) (_ : ℕ) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  unfold digitBelief Economy.belief
  rw [Measure.map_map (digitPlan.measurable_truth_asks measurableDemand_diffuse j) h1]
  rfl

lemma volume_singleton (θ : OpenUnit) : volume ({θ} : Set OpenUnit) = 0 := by
  have h :=
    (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comap_apply
    volume {θ}
  rw [image_singleton, Real.volume_singleton] at h
  exact h

/-- Prices before period `T` show the first `T - 1` digits and nothing else. -/
lemma price_eq_iff (θ θ' : OpenUnit) {T : ℕ} (hT : 1 ≤ T) :
    (∀ u < T, digitPlan.price diffuseEconomy θ u = digitPlan.price diffuseEconomy θ' u) ↔
      block (T - 1) (θ : ℝ) = block (T - 1) (θ' : ℝ) := by
  have hne : ∀ θ : OpenUnit, (θ : ℝ) ≠ 0 := fun θ ↦ θ.2.1.ne'
  constructor
  · intro h
    have key : ∀ n ≤ T - 1, block n (θ : ℝ) = block n (θ' : ℝ) := by
      intro n
      induction n with
      | zero => intro _; rw [block_zero, block_zero]
      | succ n ih =>
        intro hn
        have h1 := congrFun (h (n + 1) (by omega)) 1
        rw [price_eq θ (by omega), price_eq θ' (by omega)] at h1
        have h2 : price₂ digit (n + 1) (θ : ℝ) = price₂ digit (n + 1) (θ' : ℝ) := h1
        have h3 : digit (n + 1) (θ : ℝ) = 1 ↔ digit (n + 1) (θ' : ℝ) = 1 := by
          have e1 := price₂_eq_two_iff (bit := digit) (t := n + 1) (u := (θ : ℝ))
          have e2 := price₂_eq_two_iff (bit := digit) (t := n + 1) (u := (θ' : ℝ))
          simp only [ne_eq, hne, not_false_eq_true, true_and] at e1 e2
          rw [← e1, ← e2, h2]
        rw [block_succ, block_succ, ih (by omega)]
        rcases digit_eq (n + 1) (θ : ℝ) with h4 | h4 <;>
          rcases digit_eq (n + 1) (θ' : ℝ) with h5 | h5 <;> simp [h4, h5] at h3 ⊢
    exact key _ le_rfl
  · intro h u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rw [price_zero, price_zero]
    · rw [price_eq θ hu0, price_eq θ' hu0]
      simp only [price₂, hne, ite_false, digit_congr (Nat.le_sub_one_of_lt hu) h]

/-- Two parameters give a firm the same history only if prices are the same. -/
lemma price_eq_of_hist (j : Fin 2) {θ θ' : OpenUnit} {T : ℕ}
    (h : (digitPlan.problem measurableDemand_diffuse j).hist (digitPlan.rule j) θ T =
      (digitPlan.problem measurableDemand_diffuse j).hist (digitPlan.rule j) θ' T) :
    ∀ u < T, digitPlan.price diffuseEconomy θ u = digitPlan.price diffuseEconomy θ' u := by
  intro u hu
  have h1 := congrFun (View.hist_eq_iff.1 h) ⟨u, hu⟩
  rw [Plan.observed_apply, Plan.observed_apply] at h1
  have h2 := congrArg Prod.fst h1
  funext l
  have h3 := congrFun (congrArg Market.means h2) l
  rwa [Market.means_uni (digitPlan.price_mem _ _ _),
    Market.means_uni (digitPlan.price_mem _ _ _)] at h3

/-- **Remark on Proposition 2(i).** A seller of the first good gives probability `2 ^ (-(T - 1))` to
what it sees in the first `T ≥ 1` periods. So its surprise is `(T - 1) ln 2`. -/
theorem surprise_first (θ : OpenUnit) {T : ℕ} (hT : 1 ≤ T) :
    (market.view ownC measurable_ownC 0).surprise (digitBelief 0) (digitPlan.rule 0)
        (diffuseEconomy.truth 0 (noSignal 0) (digitPlan.asks diffuseEconomy fun _ ↦ θ) fun _ ↦ θ)
          T =
      ENNReal.ofReal ((T - 1) * Real.log 2) := by
  rw [digitBelief_eq]
  refine (View.comap_surprise (market.view ownC measurable_ownC 0)
    (digitPlan.measurable_path measurableDemand_diffuse 0) volume (digitPlan.rule 0) θ T).symm.trans
      ?_
  change (digitPlan.problem measurableDemand_diffuse 0).surprise volume (digitPlan.rule 0) θ T = _
  have hev : (digitPlan.problem measurableDemand_diffuse 0).event (digitPlan.rule 0)
      ((digitPlan.problem measurableDemand_diffuse 0).hist (digitPlan.rule 0) θ T) =
      {θ' : OpenUnit | block (T - 1) (θ' : ℝ) = block (T - 1) (θ : ℝ)} := by
    ext θ'
    rw [View.event_eq, mem_ofPred_eq, View.length_hist, mem_ofPred_eq, ← price_eq_iff θ' θ hT]
    refine ⟨price_eq_of_hist 0, fun h ↦ digitPlan.hist_congr _ fun u hu ↦ ⟨h u hu, ?_⟩⟩
    rw [h u hu]; exact v_zero_congr _ _ _
  have hvol := volume_block (block_lt (T - 1) θ)
  have hpos : (0 : ℝ) < (1 / 2) ^ (T - 1) := by positivity
  simp only [View.surprise_eq]
  rw [hev, ite_eq_right (volume_block_ne_zero _ θ), measureReal_def, hvol,
    ENNReal.toReal_ofReal hpos.le]
  congr 1
  rw [one_div, ← inv_pow, one_div, inv_inv, Real.log_pow, Nat.cast_sub hT, Nat.cast_one]

/-- **Remark on Proposition 2(i).** A seller of the second good sees an unmet demand in period `0`
that has a continuous distribution. So the surprise of what it sees is infinite. -/
theorem surprise_second (θ : OpenUnit) {T : ℕ} (hT : 1 ≤ T) :
    (market.view ownC measurable_ownC 1).surprise (digitBelief 1) (digitPlan.rule 1)
        (diffuseEconomy.truth 1 (noSignal 1) (digitPlan.asks diffuseEconomy fun _ ↦ θ) fun _ ↦ θ)
          T = ⊤ := by
  rw [digitBelief_eq]
  refine (View.comap_surprise (market.view ownC measurable_ownC 1)
    (digitPlan.measurable_path measurableDemand_diffuse 1) volume (digitPlan.rule 1) θ T).symm.trans
      ?_
  change (digitPlan.problem measurableDemand_diffuse 1).surprise volume (digitPlan.rule 1) θ T = _
  simp only [View.surprise_eq]
  refine ite_eq_left (measure_mono_null (t := {θ}) (fun θ' h ↦ ?_) ?_)
  · rw [View.event_eq, mem_ofPred_eq, View.length_hist] at h
    have h1 := congrFun (View.hist_eq_iff.1 h) ⟨0, hT⟩
    rw [Plan.observed_apply, Plan.observed_apply] at h1
    have h2 : digitPlan.report diffuseEconomy 1 θ' = digitPlan.report diffuseEconomy 1 θ := by
      have := congrArg (fun o ↦ o.2.2.2) h1
      simp only [price_zero] at this
      exact this
    rw [report_one, report_one] at h2
    exact Subtype.ext (by linarith)
  · exact volume_singleton θ

/-- **Remark on Proposition 2(i).** The path of prices that occurs has probability zero under the
prior. -/
theorem price_path_null (θ : OpenUnit) :
    volume {θ' : OpenUnit | ∀ t, digitPlan.price diffuseEconomy θ' t =
      digitPlan.price diffuseEconomy θ t} = 0 := by
  refine measure_mono_null (t := {θ}) (fun θ' h ↦ ?_) (volume_singleton θ)
  -- two parameters with the same digits are equal
  refine Subtype.ext
    (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (abs_nonneg _))))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  have h1 := (price_eq_iff θ' θ (Nat.le_add_left 1 n)).1 fun u _ ↦ h u
  rw [Nat.add_sub_cancel] at h1
  rw [zero_add]
  exact (abs_sub_lt_of_block θ'.2.1.le θ.2.1.le h1).trans hn

/-- Every finite path of prices has positive probability, namely `2 ^ (-(T - 1))` for the first `T`
periods. -/
theorem finite_price_path_pos (θ : OpenUnit) {T : ℕ} (hT : 1 ≤ T) :
    volume {θ' : OpenUnit | ∀ t < T,
      digitPlan.price diffuseEconomy θ' t = digitPlan.price diffuseEconomy θ t} =
        ENNReal.ofReal ((1 / 2) ^ (T - 1)) := by
  rw [← volume_block (block_lt (T - 1) θ)]
  congr 1
  ext θ'
  exact price_eq_iff θ' θ hT

/-! ### The logarithmic order -/

/-- `n` is of the order of `ln (2 ^ n + 1)`. -/
lemma log_two_pow_bounds {n : ℕ} (hn : 1 ≤ n) :
    n * Real.log 2 ≤ Real.log (2 ^ n + 1) ∧ Real.log (2 ^ n + 1) ≤ 2 * n * Real.log 2 := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  constructor
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith)
  · have : 2 * (n : ℝ) * Real.log 2 = Real.log (2 ^ (2 * n)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [this]
    refine Real.log_le_log (by positivity) ?_
    rw [two_mul, pow_add]; nlinarith

/-- **The logarithmic order of Corollary 2(iii) is sharp**, even with a common prior in Nash
equilibrium. For every `N = 2 ^ n` there are a uniform prior on `N + 1` permanent economies and a
Nash equilibrium under (C) in which cumulative errors have an expectation of at least
`ln (N + 1) / 9`, and are at least `ln (N + 1) / 3` in an economy with prior probability
`1 / (N + 1)`. All constants of the economies are independent of `n`. -/
theorem exists_finite_prior_sharp {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : Economy market (Fin (2 ^ n + 1)),
      (∀ θ, ∃ p, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → Fin (2 ^ n + 1)) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal ((uniformOn univ).map fun θ _ ↦ θ) β
          (fun j _ ↦ φ j) a ∧
        (Real.log (2 ^ n + 1) / 9 ≤
            ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) ∧
          ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) ≤
            Real.log (2 ^ n + 1) / 2) ∧
        ∃ θ, (uniformOn univ : Measure (Fin (2 ^ n + 1))).real {θ} = 1 / (2 ^ n + 1) ∧
          Real.log (2 ^ n + 1) / 3 ≤ ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ := by
  obtain ⟨E, -, -, hW, φ, a, hN, hint, -, hmax, -⟩ := exists_finite_prior hβ0 hβ1 n
  obtain ⟨hl, hu⟩ := log_two_pow_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have hfrac : (2 : ℝ) / 3 ≤ 2 ^ n / (2 ^ n + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hfrac' : (2 : ℝ) ^ n / (2 ^ n + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨E, hW, φ, a, hN, ⟨?_, ?_⟩, ?_⟩
  · rw [hint]; nlinarith
  · rw [hint]; nlinarith
  · obtain ⟨θ, hθ⟩ := hmax.1
    refine ⟨θ, ?_, ?_⟩
    · have := unif_real {θ}
      simpa using this
    · change ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ = _ at hθ
      rw [hθ]; nlinarith

end TwoGoods

end PostedPrices
