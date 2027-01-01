/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import CompetitiveEquilibriumStabilityExamples.Examples.DispersedAsks
public import CompetitiveEquilibriumStability.Recovery.TestingRule

/-!
# Failure of the testing rule with equal steps (Online Appendix, Section OA.1.1)

If firms that sell out raise their asks by as much as the others lower theirs, the limiting ask
can be uniform even though aggregate supply exceeds demand. The demand curve is `v(x) = 2 - x`, so
that the
clearing price is `1`. Half of the firms start at `3/2 - √2/8` and half at `3/2 + √2/8`, and all
steps of period `t` are `1 / (t + 3)`.

* `EqualSteps.gap`: the signed distance of the asks from `3/2`;
* `EqualSteps.half_unsold`: every ask tends to `3/2` while unsold volume stays at one half in every
  period.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace EqualSteps

/-- A good with zero resale value, feasible asks in `[0,3]` and inverse demand slope `-1`. -/
def good : Good where
  k := 0
  abar := 3
  κ := 1
  b := 1
  B := 1
  k_nonneg := le_rfl
  κ_pos := one_pos
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar := by norm_num

lemma mem_good {y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 3) : y ∈ good.A := ⟨h0, h3⟩

/-- The demand curve `v(x) = 2 - x`. -/
def curve : DemandCurve good := DemandCurve.linear 1 1 (by simp [good]) (by simp [good])

lemma curve_apply {x : ℝ} (hx : 0 < x) : curve x = 2 - x := by
  unfold curve; rw [DemandCurve.linear_apply hx]; ring

lemma curve_clearing : curve.clearing = 1 := by
  change curve 1 = 1; rw [curve_apply one_pos]; norm_num

/-- If half of the firms ask at most `3/2` and the others ask more, half the stock is sold, and the
marginal value is `3/2`. -/
lemma sales_eq {a : AskProfile good} (h : a.supply (3 / 2) = 1 / 2) :
    sales a.posted curve = 1 / 2 ∧ marginalValue a.posted curve = 3 / 2 := by
  have h1 : (1 / 2 : ℝ) ≤ sales a.posted curve := by
    rw [le_sales_iff ⟨by norm_num, by norm_num⟩, curve_apply (by norm_num),
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      a.posted_le_iff ⟨by norm_num, by norm_num⟩ (mem_good (by norm_num) (by norm_num)), h]
  have h2 : sales a.posted curve = 1 / 2 := by
    refine le_antisymm (not_lt.1 fun h2 ↦ ?_) h1
    set x := sales a.posted curve with hx
    have hx1 : x ≤ 1 := sales_le_one _ _
    have h3 : x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hx1⟩
    have h4 := (le_sales_iff h3).1 hx.le
    rw [curve_apply h3.1, a.posted_le_iff h3 (mem_good (by linarith) (by linarith))] at h4
    have h5 := a.supply_mono (show 2 - x ≤ 3 / 2 by linarith)
    linarith
  exact ⟨h2, by rw [marginalValue_eq_of_pos (by rw [h2]; norm_num), h2, curve_apply (by norm_num)]
                norm_num⟩

/-- The number `1/2` as a firm. -/
def half : Firm := ⟨1 / 2, by norm_num, by norm_num⟩

open Classical in
/-- The firms `i ≤ 1/2` ask `3/2 - e` and the others ask `3/2 + e`. The number `e` can be
negative. -/
def IsSplit (a : AskProfile good) (e : ℝ) : Prop :=
  ∀ i : Firm, a i = if i ≤ half then 3 / 2 - e else 3 / 2 + e

lemma IsSplit.supply_eq {a : AskProfile good} {e : ℝ} (h : IsSplit a e) (he : e ≠ 0) :
    a.supply (3 / 2) = 1 / 2 := by
  unfold AskProfile.supply
  rcases he.lt_or_gt with h1 | h1
  · have h2 : {i : Firm | a i ≤ 3 / 2} = Ioi half := by
      ext i
      rw [mem_ofPred_eq, h i, mem_Ioi]
      split_ifs with h3
      · exact iff_of_false (by linarith) (not_lt.2 h3)
      · exact iff_of_true (by linarith) (not_le.1 h3)
    rw [h2, measureReal_def, unitInterval.volume_Ioi, ENNReal.toReal_ofReal] <;>
      norm_num [half]
  · have h2 : {i : Firm | a i ≤ 3 / 2} = Iic half := by
      ext i
      rw [mem_ofPred_eq, h i, mem_Iic]
      split_ifs with h3
      · exact iff_of_true (by linarith) h3
      · exact iff_of_false (by linarith) h3
    rw [h2, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal] <;>
      norm_num [half]

/-- One step: the cheaper half raises its ask, and the other half lowers it. -/
lemma IsSplit.testStep {a : AskProfile good} {e η : ℝ} (h : IsSplit a e) (he : e ≠ 0)
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 3) :
    IsSplit (a.testStep curve η η) (if 0 < e then e - η else e + η) := by
  have hm := (sales_eq (h.supply_eq he)).2
  have hk : ∀ i, 0 ≤ a i := fun i ↦ (a.mem i).1
  have hq : ∀ i, a i ≤ 3 := fun i ↦ (a.mem i).2
  have h2 : ∀ i, a i < 3 / 2 → a.testStep curve η η i = a i + η := fun i hi ↦ by
    rw [AskProfile.testStep_sold (share_of_lt (by rw [hm]; exact hi)), Good.clamp_eq]
    exact mem_good (by linarith [hk i]) (by linarith)
  have h3 : ∀ i, 3 / 2 < a i → a.testStep curve η η i = a i - η := fun i hi ↦ by
    rw [AskProfile.testStep_unsold (by rw [share_of_gt (by rw [hm]; exact hi)]; exact zero_ne_one),
      Good.clamp_eq]
    exact mem_good (by linarith) (by linarith [hq i])
  intro i
  rcases he.lt_or_gt with h4 | h4
  · rw [ite_eq_right h4.not_gt]
    by_cases h5 : i ≤ half
    · have h6 : a i = 3 / 2 - e := by rw [h i, ite_eq_left h5]
      rw [h3 i (by linarith), h6, ite_eq_left h5]; ring
    · have h6 : a i = 3 / 2 + e := by rw [h i, ite_eq_right h5]
      rw [h2 i (by linarith), h6, ite_eq_right h5]; ring
  · rw [ite_eq_left h4]
    by_cases h5 : i ≤ half
    · have h6 : a i = 3 / 2 - e := by rw [h i, ite_eq_left h5]
      rw [h2 i (by linarith), h6, ite_eq_left h5]; ring
    · have h6 : a i = 3 / 2 + e := by rw [h i, ite_eq_right h5]
      rw [h3 i (by linarith), h6, ite_eq_right h5]; ring

open Classical in
/-- The signed distance of the asks from `3/2`. -/
def gap : ℕ → ℝ
  | 0 => √2 / 8
  | t + 1 => if 0 < gap t then gap t - 1 / ((t : ℝ) + 3) else gap t + 1 / ((t : ℝ) + 3)

/-- The distance is irrational and hence never zero. -/
lemma irrational_gap (t : ℕ) : Irrational (gap t) := by
  induction t with
  | zero => exact_mod_cast irrational_sqrt_two.div_natCast (m := 8) (by norm_num)
  | succ t ih =>
    rw [gap]
    split_ifs
    · have := ih.sub_ratCast (1 / ((t : ℚ) + 3))
      push_cast at this; exact this
    · have := ih.add_ratCast (1 / ((t : ℚ) + 3))
      push_cast at this; exact this

/-- The next absolute gap is the absolute difference between the current absolute gap and the step
size. The signed gap changes sign when its magnitude is smaller than the step. -/
lemma abs_gap_succ (t : ℕ) : |gap (t + 1)| = |(|gap t| - 1 / ((t : ℝ) + 3))| := by
  rw [gap]
  split_ifs with h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.1 h), ← abs_neg]; congr 1; ring

lemma step_le (t : ℕ) : 1 / ((t : ℝ) + 3) ≤ 1 / 3 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])

lemma abs_gap_le (t : ℕ) : |gap t| ≤ 1 / 2 := by
  induction t with
  | zero =>
    have h1 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [gap, abs_of_nonneg (by positivity)]; linarith
  | succ t ih =>
    have h1 := step_le t
    have h2 : 0 < 1 / ((t : ℝ) + 3) := by positivity
    rw [abs_gap_succ, abs_le]
    constructor <;> linarith [abs_nonneg (gap t)]

/-- Steps vanish and sum to infinity, so the distance tends to zero. -/
lemma tendsto_gap : Tendsto (fun t ↦ |gap t|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 3)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, 1 / ((t : ℝ) + 3)) atTop atTop := by
    have h4 := tendsto_atTop_add_const_right atTop (-(1 + 1 / 2))
      ((tendsto_add_atTop_iff_nat 2).2 Real.tendsto_sum_range_one_div_nat_succ_atTop)
    refine h4.congr fun n ↦ ?_
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    push_cast
    norm_num [add_assoc]
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually_lt_const (half_pos hε))
  obtain ⟨T', hT', hsum⟩ := exists_sum_Ico_gt h3 (1 / 2 - 0) T
  refine ⟨T', fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  refine lt_of_le_of_lt (le_of_steps (x := fun t ↦ |gap t|) (s := fun t ↦ 1 / ((t : ℝ) + 3))
    (K := ε / 2) (fun t ↦ by positivity) hsum (abs_gap_le T) (fun t ↦ abs_nonneg _)
    (fun t ht ↦ ?_) hT' ht.le) (by linarith)
  have h5 := hT t ht
  rw [abs_gap_succ]
  refine abs_le'.2 ⟨le_max_right _ _, le_max_of_le_left ?_⟩
  linarith [abs_nonneg (gap t)]

/-- **Steps of equal size**, Section OA.1.1. The demand curve is `v(x) = 2 - x`, with the clearing
price `1`. Half of the firms start at `3/2 - √2/8` and the others at `3/2 + √2/8`. All firms follow
the rule (OA.1) with rises and cuts of `1 / (t + 3)`. Then all asks converge to `3/2` uniformly, and
half the stock remains unsold in every period. -/
theorem half_unsold : curve.clearing = 1 ∧ ∃ a : ℕ → AskProfile good, IsSplit (a 0) (√2 / 8) ∧
    (∀ t, a (t + 1) = (a t).testStep curve (1 / ((t : ℝ) + 3)) (1 / ((t : ℝ) + 3))) ∧
    TendstoUniformly (fun t i ↦ a t i) (fun _ ↦ 3 / 2) atTop ∧
    ∀ t, sales (a t).posted curve = 1 / 2 := by
  have h0 := abs_le.1 (abs_gap_le 0)
  change _ ≤ √2 / 8 ∧ √2 / 8 ≤ _ at h0
  set a : ℕ → AskProfile good := fun t ↦ Nat.rec
    (TwoAsks.profile (3 / 2 - √2 / 8) (3 / 2 + √2 / 8) (mem_good (by linarith) (by linarith))
      (mem_good (by linarith) (by linarith)) half)
    (fun t a ↦ a.testStep curve (1 / ((t : ℝ) + 3)) (1 / ((t : ℝ) + 3))) t
  have ha : ∀ t, a (t + 1) = (a t).testStep curve (1 / ((t : ℝ) + 3)) (1 / ((t : ℝ) + 3)) :=
    fun t ↦ rfl
  have h1 : ∀ t, IsSplit (a t) (gap t) := by
    intro t
    induction t with
    | zero => exact fun i ↦ TwoAsks.profile_apply i
    | succ t ih =>
      rw [ha t, gap]
      exact ih.testStep (irrational_gap t).ne_zero (by positivity) (step_le t)
  refine ⟨curve_clearing, a, h1 0, ha, ?_, fun t ↦
    (sales_eq ((h1 t).supply_eq (irrational_gap t).ne_zero)).1⟩
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [tendsto_gap.eventually_lt_const hε] with t ht i
  have h2 := abs_lt.1 ht
  rw [Real.dist_eq, h1 t i, abs_lt]
  split_ifs <;> constructor <;> linarith

end EqualSteps

end PostedPrices
