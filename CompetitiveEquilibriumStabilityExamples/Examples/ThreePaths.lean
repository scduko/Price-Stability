/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.PSeries
public import CompetitiveEquilibriumStability.Learning.Path
public import PostedPrices.Models.MeanMarket

/-!
# One demand curve, three paths

This file formalizes the example after Proposition 1 and the remark on coin tosses.

Consider one good with inverse demand `v(x) = 3 - x` and the report (C). For any sequence
`d_t ∈ [0, 1]`, `ThreePaths.isOptimal_rule` constructs beliefs supporting the asks `2 - d_t`
for every discount factor. The error is `d_t` and the probability assigned to an observation
other than the realised one is `d_t / 2`.

* `ThreePaths.slow` uses harmonic errors. Prices converge despite unbounded cumulative error.
* `ThreePaths.rare` sets the error to one at powers of two and zero elsewhere. The price
  repeatedly drops to `1`, yet the realised history has probability at least `1 / (2 T)`
  at each positive horizon `T`.
* `ThreePaths.always` keeps the price at `1`. The probability of the realised history halves
  at each date.

`View.one_sub_doubt_mul_le_of_queue` bounds what an optimal forecast can be if there is a queue. For
a firm that does not care about the future, it shows that the forecasts of the example put as much
probability on what is seen as optimality permits (`ThreePaths.one_sub_doubt_le`).

`Economy.exists_belief_coin`: if firms also see an independent toss of a fair coin in every period,
their surprise grows by `ln 2` per period even if the market always clears.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Forecasts of firms with a queue -/

/-- If all firms ask `p` and a queue of `q > 0` remains, the clearing price is at least
`p + b q`. -/
lemma add_mul_turnedAway_le_clearing {g : Good} (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A)
    (hq : 0 < turnedAway p (PostedPrice.uniform p hp) v) :
    p + g.b * turnedAway p (PostedPrice.uniform p hp) v ≤ v.clearing := by
  rw [turnedAway_uniform _ hp] at hq ⊢
  have h1 : 0 < v.demand p - 1 := by
    rcases lt_max_iff.1 hq with h | h
    exacts [h, absurd h (lt_irrefl _)]
  rw [max_eq_left h1.le]
  have h2 : v (v.demand p) = p := v.apply_demand hp.1 (by linarith)
  have h3 := (v.slope one_pos (by linarith : 1 ≤ v.demand p) v.one_mem_A (by rwa [h2])).1
  rw [h2] at h3
  change _ ≤ v 1
  linarith

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  [MeasurableSingletonClass Obs] {V : View g Ω Obs} {β : ℝ}

/-- **What an optimal forecast can be.** Suppose that a firm sees at its ask `y` that it could have
charged any price below `w` and still have sold its unit. If its rule is optimal and it gave the
probability `e` to seeing something else, `(1 - e) (w - k) ≤ y - k + β V e / (1 - β)`. -/
theorem one_sub_doubt_mul_le_of_safe (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) {ω₀ : Ω} {t : ℕ}
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {w : ℝ} (hw : g.k < w)
    (hsafe : ∀ ω, V.see t (φ (V.hist φ ω₀ t)) ω = V.see t (φ (V.hist φ ω₀ t)) ω₀ →
      w ≤ V.marginal t ω) :
    (1 - V.doubt μ φ ω₀ t) * (w - g.k) ≤
      φ (V.hist φ ω₀ t) - g.k + β * g.V / (1 - β) * V.doubt μ φ ω₀ t := by
  set h := V.hist φ ω₀ t with hhd
  have hl : h.length = t := length_hist φ ω₀ t
  set y := φ h with hyd
  have hy : y ∈ g.A := φ.mem h
  set ν := μ[|V.event φ h] with hν
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hh
  set E := {ω | V.see t y ω = V.see t y ω₀} with hEd
  have hE : MeasurableSet E := measurableSet_see_eq t y _
  set e := V.doubt μ φ ω₀ t with hed
  have heE : ν.real E = 1 - e := by
    change ν.real E = 1 - (1 - ν.real E); ring
  have he1 : 0 ≤ 1 - e := by rw [← heE]; exact measureReal_nonneg
  have hwa : w ≤ g.abar := (hsafe ω₀ rfl).trans (marginalValue_le_abar _ _)
  -- the bound on asks at which the firm would have sold
  have hz : ∀ z ∈ Ioo g.k w, (1 - e) * (z - g.k) ≤ y - g.k + β * g.V / (1 - β) * e := by
    intro z hz
    have hzA : z ∈ g.A := ⟨hz.1.le, hz.2.le.trans hwa⟩
    have h1 := deviation (z := z) (e := e) hβ0 hβ1 hφ.isNearOptimal hh (V.see t y ω₀)
      (by rw [hl]; exact heE) hzA
    rw [hl] at h1
    have h2 := mul_le_integral_profit (V := V) (ν := ν) (t := t) hzA hE
      fun ω hω ↦ share_of_lt (hz.2.trans_le (hsafe ω hω))
    have h3 : ∫ ω, (y - g.k) * V.sold t y ω ∂ν ≤ y - g.k := by
      have := integral_mono (integrable_profit (V := V) ν hy t) (integrable_const (y - g.k))
        fun ω ↦ profit_le_sub (V := V) hy t ω
      rwa [integral_const, probReal_univ, one_smul] at this
    rw [heE] at h2
    linarith
  have hlim : Tendsto (fun z ↦ (1 - e) * (z - g.k)) (𝓝[<] w) (𝓝 ((1 - e) * (w - g.k))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto w).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hw) hz)

/-- **What a queue says about an optimal forecast.** Suppose that all firms ask `p`, and that a firm
sees prices, its sales, and a queue of length `q > 0`. It then knows that it could have charged
almost `p + b q`. So if its rule is optimal, it cannot have been too sure of seeing this queue: if
it gave the probability `e` to seeing something else,
`(1 - e) (p + b q - k) ≤ p - k + β V e / (1 - β)`. -/
theorem one_sub_doubt_mul_le_of_queue (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) (hP : V.SeesPrices)
    (hA : V.SeesAway) {ω₀ : Ω} {t : ℕ} (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {p : ℝ}
    (hp : p ∈ g.A) (hask : φ (V.hist φ ω₀ t) = p)
    (hu : (V.cond t ω₀).1 = PostedPrice.uniform p hp) (hq : 0 < V.away t p ω₀) :
    (1 - V.doubt μ φ ω₀ t) * (p + g.b * V.away t p ω₀ - g.k) ≤
      p - g.k + β * g.V / (1 - β) * V.doubt μ φ ω₀ t := by
  have h := one_sub_doubt_mul_le_of_safe hβ0 hβ1 hφ hh (w := p + g.b * V.away t p ω₀)
    (by have := mul_pos g.b_pos hq; linarith [hp.1]) fun ω hω ↦ ?_
  · rwa [hask] at h
  · rw [hask] at hω
    have h1 : (V.cond t ω).1 = PostedPrice.uniform p hp := (hP t p hp ω ω₀ hω).trans hu
    have h2 := hA t p hp ω ω₀ hω
    rw [← h2] at hq ⊢
    unfold away at hq ⊢
    rw [h1] at hq ⊢
    exact (add_mul_turnedAway_le_clearing _ hp hq).trans (clearing_le_marginalValue _ _)

end View

/-! ### The example -/

namespace ThreePaths

/-- One good that has no value if unsold, with asks in `[0, 2]` and `κ = b = B = 1`. -/
def market : Market Unit := unitMarket Unit 2 one_le_two

/-- The clearing price is `2`, whatever posted prices are. -/
lemma feasible : market.Feasible fun _ (_ : Unit) _ ↦ 2 := by
  intro p _ θ j
  change (0 : ℝ) + 1 ≤ 2 ∧ (2 : ℝ) ≤ 2
  norm_num

/-- Demand is `v(x) = 3 - x` for ever, whatever posted prices are. -/
def economy : Economy market Unit := meanEconomy market _ feasible

lemma economy_v (P : market.Posted) {x : ℝ} (hx : 0 < x) : economy.v () P () x = 3 - x := by
  rw [economy, v_meanEconomy_apply _ _ _ hx]
  change (2 : ℝ) + 1 * (1 - x) = _; ring

variable {d : ℕ → ℝ} (hd : ∀ t, d t ∈ Icc (0 : ℝ) 1)

/-- The price `2 - d_t` in period `t`. -/
def price (d : ℕ → ℝ) (t : ℕ) : Unit → ℝ := fun _ ↦ 2 - d t

include hd in
lemma price_mem (t : ℕ) : price d t ∈ market.A := fun _ ↦ by
  change (0 : ℝ) ≤ 2 - d t ∧ 2 - d t ≤ 2
  constructor <;> linarith [(hd t).1, (hd t).2]

include hd in
lemma cu_price (t : ℕ) (θ : Unit) : economy.cu (price d t) θ = fun _ ↦ 2 :=
  cu_meanEconomy (price_mem hd t) θ

include hd in
lemma margin_le_price (t : ℕ) (j : Unit) : market.k j + market.κ ≤ price d t j := by
  change (0 : ℝ) + 1 ≤ 2 - d t; linarith [(hd t).2]

include hd in
lemma price_le_cu (t : ℕ) (j θ : Unit) : price d t j ≤ economy.cu (price d t) θ j := by
  rw [cu_price hd]; change 2 - d t ≤ 2; linarith [(hd t).1]

include hd in
/-- The pricing error in period `t` is `d_t`. -/
theorem Γ_price (t : ℕ) (θ : Unit) : economy.Γ (market.uni (price d t)) θ = d t := by
  rw [Economy.Γ_uni _ (price_mem hd t), cu_price hd]
  simp [price, abs_of_nonneg (hd t).1]

/-- The asks: all firms ask `2 - d_t` in period `t`. -/
def asks (t : ℕ) : market.Asks := market.constAsks (price d t) (price_mem hd t)

/-- The belief of every firm: in every period, independently, demand just clears the market at the
price `2 - d_t` with probability `d_t / 2`, and is the actual demand otherwise. -/
def belief : Measure (ℕ → market.Cond () Unit) :=
  Economy.pathBelief (E := economy) (θ := fun _ ↦ ()) (Economy.sustainable_uniform (price_mem hd)
    (margin_le_price hd) fun t j ↦ price_le_cu hd t j ()) noSignal () ⟨0, by simp⟩

/-- The rule of every firm: ask `2 - d_t` in period `t`. -/
def rule : PricingRule (market.good ()) (market.Obs Unit (ℝ × ℝ)) :=
  PricingRule.timed (fun t ↦ 2 - d t) fun t ↦ price_mem hd t ()

/-- What happens to the firms if all of them follow the rule. -/
def truth : ℕ → market.Cond () Unit := economy.truth () (noSignal ()) (asks hd) fun _ ↦ ()

/-- The view under (C) includes the volume of the queue at the seller's ask. -/
abbrev view : View (market.good ()) (ℕ → market.Cond () Unit) (market.Obs Unit (ℝ × ℝ)) :=
  market.view ownC measurable_ownC ()

instance : IsProbabilityMeasure (belief hd) := by unfold belief; infer_instance

/-- It is optimal to ask `2 - d_t` in period `t`, for every discount factor. -/
theorem isOptimal_rule {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    view.IsOptimal (belief hd) β (rule hd) :=
  Economy.isOptimal_pathRules (E := economy) (θ := fun _ ↦ ()) noSignal _ hβ0 hβ1 () _

/-- A firm gives what it sees before period `T` the probability `∏_{t < T} (1 - d_t / 2)`. -/
theorem belief_event (T : ℕ) :
    (belief hd).real (view.event (rule hd) (view.hist (rule hd) (truth hd) T)) =
      ∏ t ∈ Finset.range T, (1 - d t / 2) := by
  refine (Economy.pathBelief_event (E := economy) (θ := fun _ ↦ ()) noSignal (price_mem hd)
    (margin_le_price hd) (fun t j ↦ price_le_cu hd t j ()) () _ T).trans ?_
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [cu_price hd]
  change (2 - d t - 0) / (2 - 0) = _
  ring

/-- A firm gives the probability `d_t / 2` to seeing something other than what it sees in period
`t`. -/
theorem doubt_eq (t : ℕ) : view.doubt (belief hd) (rule hd) (truth hd) t = d t / 2 := by
  refine (Economy.doubt_pathBelief (E := economy) (θ := fun _ ↦ ()) noSignal (price_mem hd)
    (margin_le_price hd) (fun t j ↦ price_le_cu hd t j ()) () _ t).trans ?_
  rw [cu_price hd]
  change (2 - (2 - d t)) / (2 - 0) = _
  ring

/-- **The forecasts put as much probability on what is seen as optimality permits.** Suppose that
all firms ask `2 - d_t` in period `t`. Whatever a firm believes, if its rule is optimal and it does
not care about the future, it can give what it sees in period `t` at most the probability
`1 - d_t / 2`. -/
theorem one_sub_doubt_le {μ : Measure (ℕ → market.Cond () Unit)} [IsProbabilityMeasure μ]
    {φ : PricingRule (market.good ()) (market.Obs Unit (ℝ × ℝ))} (hφ : view.IsOptimal μ 0 φ) {t : ℕ}
    (hh : μ (view.event φ (view.hist φ (truth hd) t)) ≠ 0)
    (hask : φ (view.hist φ (truth hd) t) = 2 - d t) :
    2 * (1 - view.doubt μ φ (truth hd) t) ≤ 2 - d t := by
  rcases (hd t).1.eq_or_lt with h0 | h0
  · have := View.doubt_nonneg (V := view) (μ := μ) φ (truth hd) t
    rw [← h0]; linarith
  have hp : 2 - d t ∈ (market.good ()).A := price_mem hd t ()
  have hposted : (asks hd t).posted = market.uni (price d t) := Market.posted_constAsks _
  have hu : (view.cond t (truth hd)).1 = PostedPrice.uniform (2 - d t) hp := by
    change (asks hd t).posted () = _
    rw [hposted]; exact Market.uni_apply (price_mem hd t ())
  have hq : view.away t (2 - d t) (truth hd) = d t := by
    have h1 := q_meanEconomy (hC := feasible) (price_mem hd t) (θ := ()) (j := ())
      (by change 2 - d t ≤ 2; linarith)
    change turnedAway (2 - d t) ((asks hd t).posted ()) (economy.v () (asks hd t).posted ()) = _
    rw [hposted]
    refine Eq.trans h1 ?_
    change (2 - (2 - d t)) / 1 = _; ring
  have h := View.one_sub_doubt_mul_le_of_queue le_rfl zero_lt_one hφ Market.view_seesPrices
    Market.view_ownC_seesAway hh hp hask hu (by rw [hq]; exact h0)
  rw [hq] at h
  change (1 - _) * (2 - d t + 1 * d t - 0) ≤ 2 - d t - 0 + 0 * _ / _ * _ at h
  rw [zero_mul, zero_div, zero_mul] at h
  linarith

/-! ### Three sequences -/

/-- **Prices converge, but errors have an infinite sum**: `d_t = 1 / (t + 1)`. -/
theorem slow : (∀ t : ℕ, 1 / ((t : ℝ) + 1) ∈ Icc (0 : ℝ) 1) ∧
    Tendsto (fun t : ℕ ↦ price (fun t ↦ 1 / ((t : ℝ) + 1)) t ()) atTop (𝓝 2) ∧
    Tendsto (fun t : ℕ ↦ economy.Γ (market.uni (price (fun t ↦ 1 / ((t : ℝ) + 1)) t)) ()) atTop
      (𝓝 0) ∧
    ¬ Summable fun t : ℕ ↦ economy.Γ (market.uni (price (fun t ↦ 1 / ((t : ℝ) + 1)) t)) () := by
  have hd : ∀ t : ℕ, 1 / ((t : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    have h : (0 : ℝ) < t + 1 := by positivity
    exact ⟨by positivity, (div_le_one h).2 (by linarith [Nat.cast_nonneg (α := ℝ) t])⟩
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨hd, by simpa [price] using h0.const_sub 2, ?_, ?_⟩
  · simpa only [Γ_price hd] using h0
  · simp only [Γ_price hd]
    exact fun h ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h))

open Classical in
/-- `1` at the powers of two and `0` otherwise. -/
def atPowers (t : ℕ) : ℝ := if ∃ n, t = 2 ^ n then 1 else 0

lemma atPowers_mem (t : ℕ) : atPowers t ∈ Icc (0 : ℝ) 1 := by
  unfold atPowers; split_ifs <;> simp

/-- There are `⌈log₂ T⌉` powers of two below `T`. -/
lemma sum_atPowers (T : ℕ) : ∑ t ∈ Finset.range T, atPowers t = Nat.clog 2 T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, atPowers]
    split_ifs with h
    · obtain ⟨n, rfl⟩ := h
      have h1 : Nat.clog 2 (2 ^ n + 1) = n + 1 := by
        refine le_antisymm ?_ ?_
        · refine Nat.clog_le_of_le_pow ?_
          have := Nat.one_le_two_pow (n := n); rw [pow_succ]; omega
        · exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (Nat.lt_succ_self _)
      rw [Nat.clog_pow 2 n one_lt_two, h1]; push_cast; ring
    · rw [add_zero]
      congr 1
      refine le_antisymm (Nat.clog_mono_right 2 (Nat.le_succ T)) (Nat.clog_le_of_le_pow ?_)
      exact Nat.succ_le_of_lt ((Nat.le_pow_clog one_lt_two T).lt_of_ne fun h' ↦ h ⟨_, h'⟩)

/-- **Errors vanish on average, but the price falls to `1` again and again**: `d_t = 1` at the
powers of two. A firm gives what it sees before period `T` at least the probability `1 / (2 T)`. -/
theorem rare : (∀ T : ℕ, 1 ≤ T → 1 / (2 * (T : ℝ)) ≤ (belief atPowers_mem).real
      (view.event (rule atPowers_mem) (view.hist (rule atPowers_mem) (truth atPowers_mem) T))) ∧
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, economy.Γ (market.uni (price atPowers t)) ()) / T)
      atTop (𝓝 0) ∧
    ∃ᶠ t in atTop, price atPowers t = fun _ ↦ 1 := by
  have h2 : ∀ T : ℕ, 1 ≤ T → 2 ^ Nat.clog 2 T ≤ 2 * T := fun T hT ↦ by
    rcases hT.eq_or_lt with rfl | hT
    · simp
    · have h3 := Nat.pow_pred_clog_lt_self (b := 2) hT
      have h4 : 0 < Nat.clog 2 T := Nat.clog_pos one_lt_two hT
      calc 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T).pred := by
            rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h4).symm
        _ ≤ 2 * T := Nat.mul_le_mul_left 2 h3.le
  refine ⟨fun T hT ↦ ?_, ?_, ?_⟩
  · have h1 : ∀ T : ℕ, ∏ t ∈ Finset.range T, (1 - atPowers t / 2) = (1 / 2 : ℝ) ^ Nat.clog 2 T := by
      intro T
      have h3 : ∀ t, 1 - atPowers t / 2 = (1 / 2 : ℝ) ^ atPowers t := fun t ↦ by
        unfold atPowers; split_ifs <;> norm_num
      simp only [h3]
      rw [← Real.rpow_sum_of_pos (by norm_num), sum_atPowers, Real.rpow_natCast]
    rw [belief_event, h1, one_div_pow]
    have h3 : (2 : ℝ) ^ Nat.clog 2 T ≤ 2 * T := by exact_mod_cast h2 T hT
    exact one_div_le_one_div_of_le (by positivity) h3
  · simp only [Γ_price atPowers_mem, sum_atPowers]
    have h3 : Tendsto (fun T : ℕ ↦ (Real.log 2 + Real.log T) / (Real.log 2 * T)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun T : ℕ ↦ Real.log T / T) atTop (𝓝 0) := by
        have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
        exact this
      have h5 : Tendsto (fun T : ℕ ↦ Real.log 2 / (T : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h6 := (h5.add h4).div_const (Real.log 2)
      rw [add_zero, zero_div] at h6
      refine h6.congr fun T ↦ ?_
      rw [← add_div, div_div, mul_comm]
    refine squeeze_zero' (Eventually.of_forall fun T ↦ by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h4 : (2 : ℝ) ^ Nat.clog 2 T ≤ 2 * T := by exact_mod_cast h2 T hT
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Real.log_mul two_ne_zero hT0.ne'] at h5
    rw [div_le_div_iff₀ hT0 (mul_pos hl hT0)]
    calc (Nat.clog 2 T : ℝ) * (Real.log 2 * T) = (Nat.clog 2 T * Real.log 2) * T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hT0.le
  · refine frequently_atTop.2 fun N ↦ ⟨2 ^ N, Nat.lt_two_pow_self.le, ?_⟩
    funext _
    rw [price, atPowers, ite_eq_left ⟨N, rfl⟩]; norm_num

/-- **A shortage that never ends**: `d_t = 1` for ever. All firms ask `1`, the clearing price is
`2`, and a firm gives what it sees before period `T` the probability `2 ^ (-T)`. -/
theorem always (hd : ∀ _ : ℕ, (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    (∀ t, economy.Γ (market.uni (price (fun _ ↦ 1) t)) () = 1) ∧
    ∀ T : ℕ, (belief hd).real (view.event (rule hd) (view.hist (rule hd) (truth hd) T)) =
      (1 / 2) ^ T := by
  refine ⟨fun t ↦ Γ_price hd t (), fun T ↦ ?_⟩
  rw [belief_event, Finset.prod_const, Finset.card_range]; norm_num

end ThreePaths

/-! ### Coin tosses -/

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-- What happens to the firms of good `j` if all firms always ask `p`, the economy is always `η`,
and firms also see the coin tosses `b`. -/
def withCoins (p : J → ℝ) (η : Θ) (j : J) (b : ℕ → Bool) (t : ℕ) : M.Cond j Bool :=
  (M.uni p, E.v j (M.uni p) η, b t)

/-- The belief of a firm that expects the prices `p` and the economy `η` for ever, and independent
tosses of a fair coin. -/
def coinBelief (p : J → ℝ) (η : Θ) (j : J) : Measure (ℕ → M.Cond j Bool) :=
  (switches fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩).map (E.withCoins p η j)

omit [Finite J] in
lemma withCoins_eq_mix (p : J → ℝ) (η : Θ) (j : J) : E.withCoins p η j =
    mix (fun _ ↦ (M.uni p, E.v j (M.uni p) η, true))
      (fun _ ↦ (M.uni p, E.v j (M.uni p) η, false)) := by
  funext b t
  cases h : b t <;> simp [withCoins, mix, h]

instance (p : J → ℝ) (η : Θ) (j : J) : IsProbabilityMeasure (E.coinBelief p η j) := by
  unfold coinBelief
  rw [withCoins_eq_mix]
  exact (Measure.isProbabilityMeasure_map_iff measurable_mix.aemeasurable).2 inferInstance

variable {E}

/-- **Surprise need not come from errors.** Let `p` be an equilibrium of the economy `η`, which
never changes. Suppose that firms correctly expect all this, and also see an independent toss of a
fair coin in every period. Then it is optimal to ask `p` for ever, for every discount factor, and
the market always clears. But whatever tosses occur, the surprise of every firm grows by `ln 2` per
period. -/
theorem exists_belief_coin {p : J → ℝ} {η : Θ} (hp : p ∈ E.W η) (j : J) :
    (∀ β, 0 ≤ β → β < 1 → (M.view ownC measurable_ownC j).IsOptimal (E.coinBelief p η j) β
      (PricingRule.const (p j) (hp.1 j))) ∧
    ∀ (b : ℕ → Bool) (T : ℕ), (M.view ownC measurable_ownC j).surprise (E.coinBelief p η j)
      (PricingRule.const (p j) (hp.1 j)) (E.withCoins p η j b) T =
        ENNReal.ofReal (T * Real.log 2) := by
  constructor
  · intro β hβ0 hβ1
    rw [coinBelief, withCoins_eq_mix]
    refine isOptimal_switches hβ0 hβ1 (a := fun _ ↦ p j) (fun _ ↦ hp.1 j) fun t y hy ↦ ?_
    have hc : (E.v j (M.uni p) η).clearing = p j := hp.2 j
    have hs : ∀ y, share y (M.uni p j) (E.v j (M.uni p) η) = if y ≤ p j then 1 else 0 := fun y ↦ by
      rw [Market.uni_apply (hp.1 j), share_uniform_of_le _ (hp.1 j) hc.ge y, hc]
    have hle : (y - M.k j) * share y (M.uni p j) (E.v j (M.uni p) η) ≤
        (p j - M.k j) * share (p j) (M.uni p j) (E.v j (M.uni p) η) := by
      rw [hs, hs, ite_eq_left le_rfl, mul_one]
      split_ifs with h
      · linarith
      · rw [mul_zero]; exact sub_nonneg.2 (hp.1 j).1
    dsimp only
    linarith
  · intro b T
    have hev : (E.coinBelief p η j).real ((M.view ownC measurable_ownC j).event
        (PricingRule.const (p j) (hp.1 j)) ((M.view ownC measurable_ownC j).hist
          (PricingRule.const (p j) (hp.1 j)) (E.withCoins p η j b) T)) = (1 / 2) ^ T := by
      have hm : Measurable (E.withCoins p η j) := by rw [withCoins_eq_mix]; exact measurable_mix
      rw [coinBelief, map_measureReal_apply hm (View.measurableSet_event _ _)]
      have h1 : E.withCoins p η j ⁻¹' (M.view ownC measurable_ownC j).event
          (PricingRule.const (p j) (hp.1 j)) ((M.view ownC measurable_ownC j).hist
            (PricingRule.const (p j) (hp.1 j)) (E.withCoins p η j b) T) =
          {b' | ∀ t ∈ Finset.range T, b' t ∈ ({b t} : Set Bool)} := by
        ext b'
        simp only [mem_preimage, View.event_eq, mem_ofPred_eq, View.length_hist, Finset.mem_range,
          mem_singleton_iff]
        refine (View.hist_timed_eq_iff (a := fun _ ↦ p j) fun _ ↦ hp.1 j).trans ?_
        refine forall₂_congr fun t _ ↦ ?_
        simp [Market.view, withCoins]
      rw [h1, switches_pi]
      calc _ = ∏ _t ∈ Finset.range T, (1 / 2 : ℝ) := by
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            classical
            cases b t <;> rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)] <;>
              norm_num
        _ = _ := by rw [Finset.prod_const, Finset.card_range]
    simp only [View.surprise_eq]
    rw [ite_eq_right, hev, one_div_pow, one_div_one_div, Real.log_pow]
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hev
    exact (pow_pos one_half_pos T).ne hev

end Economy

end PostedPrices
