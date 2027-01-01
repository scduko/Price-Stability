/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.PSeries
public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices

/-!
# Repeated price tests based on sales (Online Appendix OA.1.1)

A firm that sells its whole unit raises its ask by `u t`, and any other firm lowers its ask by
`d t`. Its only inputs are the seller's own ask and its own sales. Demand can be any function that
satisfies the bounds of Assumption 1. Both the posted schedule and the date may affect demand.

* `AskProfile.testStep`: the rule, equation (OA.1);
* `AskProfile.excess_le_sqrt`: equation (OA.2), a bound on the average amount by which asks exceed a
  price `C` in terms of the contribution of sellers with unsold stock;
* `Testing.bounds`: **Proposition OA.1**, all asks end up between the lower and the upper limit of
  clearing prices, uniformly across firms, if the steps vanish, rises sum to infinity and rises
  become small relative to cuts;
* `Testing.tendsto`: if clearing prices converge, all asks converge to their limit uniformly and
  everything is sold in the limit;
* `Testing.rates`: the steps `1 / (t + 2)` and `1 / √(t + 2)` satisfy the assumptions;
* `Testing.tendsto_of_boxes`: several goods, under the conditions of Theorem 5 on the economy.

`CompetitiveEquilibriumStabilityExamples.Recovery.EqualSteps` explains the asymmetric step sizes.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Sequences that move in steps -/

/-- A sequence that falls by at least `s t` or to at most `K` in each period is at most `K` as soon
as the steps have covered its range. -/
lemma le_of_steps {x s : ℕ → ℝ} {K L U : ℝ} {T T' : ℕ} (hs : ∀ t, 0 ≤ s t)
    (hsum : U - L < ∑ t ∈ Finset.Ico T T', s t) (hU : x T ≤ U) (hL : ∀ t, L ≤ x t)
    (hstep : ∀ t ≥ T, x (t + 1) ≤ max K (x t - s t)) {t : ℕ} (hT : T ≤ T') (ht : T' ≤ t) :
    x t ≤ K := by
  have h1 : ∀ t ≥ T, x t ≤ max K (U - ∑ r ∈ Finset.Ico T t, s r) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simpa using Or.inr hU
    | succ t ht ih =>
      refine (hstep t ht).trans (max_le (le_max_left _ _) ?_)
      rw [Finset.sum_Ico_succ_top ht]
      rcases le_max_iff.1 ih with h | h
      · exact le_max_of_le_left (by linarith [hs t])
      · exact le_max_of_le_right (by linarith)
  have h2 : ∑ r ∈ Finset.Ico T T', s r ≤ ∑ r ∈ Finset.Ico T t, s r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right ht) fun r _ _ ↦ hs r
  rcases le_max_iff.1 (h1 t (hT.trans ht)) with h | h
  · exact h
  · linarith [hL t]

/-- Steps that sum to infinity cover every range, from every date on. -/
lemma exists_sum_Ico_gt {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, s t) atTop atTop)
    (R : ℝ) (T : ℕ) : ∃ T' ≥ T, R < ∑ t ∈ Finset.Ico T T', s t := by
  obtain ⟨T', h1, h2⟩ := ((hs.eventually_gt_atTop (R + ∑ t ∈ Finset.range T, s t)).and
    (eventually_ge_atTop T)).exists
  refine ⟨T', h2, ?_⟩
  rw [Finset.sum_Ico_eq_sub _ h2]
  linarith

/-! ### The rule -/

variable {g : Good}

/-- The price in `[k, ā]` that is closest to `z`, `Π(z)` in the paper. -/
def Good.clamp (g : Good) (z : ℝ) : ℝ := max g.k (min z g.abar)

lemma Good.clamp_mem (z : ℝ) : g.clamp z ∈ g.A :=
  ⟨le_max_left _ _, max_le g.k_lt_abar.le (min_le_right _ _)⟩

lemma Good.clamp_eq {z : ℝ} (hz : z ∈ g.A) : g.clamp z = z := by
  unfold clamp; rw [min_eq_left hz.2, max_eq_right hz.1]

lemma Good.continuous_clamp : Continuous g.clamp := by unfold clamp; fun_prop

namespace AskProfile

open Classical in
/-- **The rule (OA.1)**. The demand curve is `v`. A firm that sells its whole unit raises its ask by
`u`, and any other firm lowers its ask by `d`, as far as prices are feasible. -/
def testStep (a : AskProfile g) (v : ValueCurve) (u d : ℝ) : AskProfile g where
  toFun i := g.clamp (a i + if share (a i) a.posted v = 1 then u else -d)
  aemeasurable' := by
    refine g.continuous_clamp.measurable.comp_aemeasurable (a.aemeasurable.add ?_)
    have h1 : Measurable fun y ↦ share y a.posted v := (share_antitone a.posted v).measurable
    have h2 : Measurable fun y ↦ if share y a.posted v = 1 then u else -d :=
      Measurable.ite (h1 (measurableSet_singleton 1)) measurable_const measurable_const
    exact h2.comp_aemeasurable a.aemeasurable
  mem' i := g.clamp_mem _

variable {a : AskProfile g} {v : DemandCurve g} {u d : ℝ} {i : Firm}

lemma testStep_sold (h : share (a i) a.posted v = 1) : a.testStep v u d i = g.clamp (a i + u) := by
  change g.clamp _ = _; rw [ite_eq_left h]

lemma testStep_unsold (h : share (a i) a.posted v ≠ 1) :
    a.testStep v u d i = g.clamp (a i - d) := by
  change g.clamp _ = _; rw [ite_eq_right h, sub_eq_add_neg]

lemma testStep_le (hd : 0 ≤ d) (hu : 0 ≤ u) : a.testStep v u d i ≤ a i + u := by
  by_cases h : share (a i) a.posted v = 1
  · rw [testStep_sold h]
    exact max_le (by linarith [(a.mem i).1]) (min_le_left _ _)
  · rw [testStep_unsold h]
    exact max_le (by linarith [(a.mem i).1]) ((min_le_left _ _).trans (by linarith))

lemma le_testStep (hd : 0 ≤ d) (hu : 0 ≤ u) : a i - d ≤ a.testStep v u d i := by
  by_cases h : share (a i) a.posted v = 1
  · rw [testStep_sold h]
    exact le_max_of_le_right (le_min (by linarith) (by linarith [(a.mem i).2]))
  · rw [testStep_unsold h]
    exact le_max_of_le_right (le_min le_rfl (by linarith [(a.mem i).2]))

/-- The amount by which asks exceed `C`, on average, `Γ⁺` in the paper. -/
def excess (a : AskProfile g) (C : ℝ) : ℝ := ∫ i : Firm, max (a i - C) 0

open Classical in
/-- The contribution to `a.excess C` from sellers with unsold stock (quantity `R`). -/
def unsoldExcess (a : AskProfile g) (v : ValueCurve) (C : ℝ) : ℝ :=
  ∫ i : Firm, if share (a i) a.posted v = 1 then 0 else max (a i - C) 0

variable {C : ℝ}

lemma excess_mem (hC : C ∈ g.A) (i : Firm) : max (a i - C) 0 ∈ Icc 0 g.V :=
  ⟨le_max_right _ _, max_le (by unfold Good.V; linarith [(a.mem i).2, hC.1]) g.V_pos.le⟩

lemma integrable_excess (hC : C ∈ g.A) : Integrable fun i : Firm ↦ max (a i - C) 0 :=
  Integrable.of_mem_Icc 0 g.V ((a.aemeasurable.sub_const C).max aemeasurable_const)
    (Eventually.of_forall (excess_mem hC))

open Classical in
lemma integrable_unsoldExcess (hC : C ∈ g.A) :
    Integrable fun i : Firm ↦ if share (a i) a.posted v = 1 then 0 else max (a i - C) 0 := by
  refine Integrable.of_mem_Icc 0 g.V ?_ (Eventually.of_forall fun i ↦ ?_)
  · have h1 : Measurable fun y ↦ share y a.posted v := (share_antitone a.posted v).measurable
    have h2 : Measurable fun y ↦ if share y a.posted v = 1 then 0 else max (y - C) 0 :=
      Measurable.ite (h1 (measurableSet_singleton 1)) measurable_const (by fun_prop)
    exact h2.comp_aemeasurable a.aemeasurable
  · split_ifs
    exacts [⟨le_rfl, g.V_pos.le⟩, excess_mem hC i]

lemma excess_nonneg : 0 ≤ a.excess C := integral_nonneg fun _ ↦ le_max_right _ _

lemma unsoldExcess_nonneg : 0 ≤ a.unsoldExcess v C := by
  refine integral_nonneg fun i ↦ ?_
  dsimp only
  split_ifs
  exacts [le_rfl, le_max_right _ _]

lemma unsoldExcess_le (hC : C ∈ g.A) : a.unsoldExcess v C ≤ a.excess C := by
  refine integral_mono (integrable_unsoldExcess hC) (integrable_excess hC) fun i ↦ ?_
  dsimp only
  split_ifs
  exacts [le_max_right _ _, le_rfl]

lemma excess_le_V (hC : C ∈ g.A) : a.excess C ≤ g.V := by
  refine (integral_mono (integrable_excess hC) (integrable_const g.V)
    fun i ↦ (excess_mem hC i).2).trans (by simp)

/-- If the clearing price is at most `C`, the marginal value exceeds `C` by at most the square root
of `B R`. -/
lemma sub_sq_le (hC : C ∈ g.A) (hc : v.clearing ≤ C) (hm : C ≤ marginalValue a.posted v) :
    (marginalValue a.posted v - C) ^ 2 ≤ g.B * a.unsoldExcess v C := by
  set m := marginalValue a.posted v
  have h1 : (1 - sales a.posted v) * (m - C) ≤ a.unsoldExcess v C := by
    rw [← a.integral_one_sub_share v, ← integral_mul_const]
    refine integral_mono (((integrable_const _).sub (a.integrable_share _ _)).mul_const _)
      (integrable_unsoldExcess hC) fun i ↦ ?_
    dsimp only
    split_ifs with h
    · rw [h, sub_self, zero_mul]
    · have h2 : m ≤ a i := not_lt.1 fun h3 ↦ h (share_of_lt h3)
      have h3 := share_nonneg a.posted v (a i)
      calc (1 - share (a i) a.posted v) * (m - C) ≤ 1 * (m - C) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ max (a i - C) 0 := le_max_of_le_left (by linarith)
  have h2 := marginalValue_sub_clearing_le a.posted v
  have h3 : m - C ≤ g.B * (1 - sales a.posted v) := by linarith
  calc (m - C) ^ 2 = (m - C) * (m - C) := sq _
    _ ≤ g.B * (1 - sales a.posted v) * (m - C) := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = g.B * ((1 - sales a.posted v) * (m - C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 g.B_pos.le

/-- **Equation (OA.2)**. If the clearing price is at most `C`, the average amount by which asks
exceed `C` is at most `(√V + √B) √R`. -/
theorem excess_le_sqrt (hC : C ∈ g.A) (hc : v.clearing ≤ C) :
    a.excess C ≤ (√g.V + √g.B) * √(a.unsoldExcess v C) := by
  set R := a.unsoldExcess v C with hR
  have hR0 : 0 ≤ R := unsoldExcess_nonneg
  have hRV : R ≤ √g.V * √R := by
    calc R = √R * √R := (Real.mul_self_sqrt hR0).symm
      _ ≤ √g.V * √R := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ((unsoldExcess_le hC).trans (excess_le_V hC))) (Real.sqrt_nonneg _)
  -- firms that sell out ask at most the marginal value
  have h1 : a.excess C ≤ R + max (marginalValue a.posted v - C) 0 := by
    have h2 : a.excess C - R ≤ ∫ _ : Firm, max (marginalValue a.posted v - C) 0 := by
      rw [hR, excess, unsoldExcess,
        ← integral_sub (integrable_excess hC) (integrable_unsoldExcess hC)]
      refine integral_mono ((integrable_excess hC).sub (integrable_unsoldExcess hC))
        (integrable_const _) fun i ↦ ?_
      dsimp only
      split_ifs with h
      · rw [sub_zero]
        exact max_le_max_right 0
          (sub_le_sub_right (le_marginalValue_of_share_pos (by rw [h]; exact one_pos)) C)
      · rw [sub_self]; exact le_max_right _ _
    rw [integral_const] at h2
    simp only [probReal_univ, one_smul] at h2
    linarith
  have h2 : max (marginalValue a.posted v - C) 0 ≤ √g.B * √R := by
    refine max_le ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rcases le_total (marginalValue a.posted v) C with h | h
    · exact (sub_nonpos.2 h).trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [← Real.sqrt_mul g.B_pos.le]
      exact Real.le_sqrt_of_sq_le (sub_sq_le hC hc h)
  linarith

/-- The change of `a.excess C` from one period to the next. -/
lemma excess_testStep_le (hC : C ∈ g.A) (hu : 0 ≤ u) (hd : 0 ≤ d) (hdV : d ≤ g.V) :
    (a.testStep v u d).excess C ≤ a.excess C + u - d / g.V * a.unsoldExcess v C := by
  classical
  have hV := g.V_pos
  have h1 : ∀ i, max (a.testStep v u d i - C) 0 ≤ max (a i - C) 0 + u -
      d / g.V * if share (a i) a.posted v = 1 then 0 else max (a i - C) 0 := by
    intro i
    have h2 := excess_mem (a := a) hC i
    split_ifs with h
    · rw [mul_zero, sub_zero]
      refine max_le ?_ (add_nonneg h2.1 hu)
      linarith [testStep_le (a := a) (v := v) (i := i) hd hu, le_max_left (a i - C) 0]
    · have h3 : d / g.V * max (a i - C) 0 ≤ d := by
        calc d / g.V * max (a i - C) 0 ≤ d / g.V * g.V :=
              mul_le_mul_of_nonneg_left h2.2 (div_nonneg hd hV.le)
          _ = d := div_mul_cancel₀ _ hV.ne'
      have h4 : d / g.V * max (a i - C) 0 ≤ max (a i - C) 0 :=
        mul_le_of_le_one_left h2.1 ((div_le_one hV).2 hdV)
      refine max_le ?_ (by linarith)
      rw [testStep_unsold h, Good.clamp, sub_le_iff_le_add]
      refine max_le (by linarith [hC.1]) ((min_le_left _ _).trans ?_)
      linarith [le_max_left (a i - C) 0]
  have h2 : Integrable fun i : Firm ↦ max (a i - C) 0 + u :=
    (integrable_excess hC).add (integrable_const u)
  have h3 := (integrable_unsoldExcess (a := a) (v := v) hC).const_mul (d / g.V)
  calc (a.testStep v u d).excess C ≤ ∫ i : Firm, (max (a i - C) 0 + u -
        d / g.V * if share (a i) a.posted v = 1 then 0 else max (a i - C) 0) :=
        integral_mono (integrable_excess hC) (h2.sub h3) h1
    _ = _ := by
        rw [integral_sub h2 h3, integral_add (integrable_excess hC) (integrable_const u),
          integral_const_mul]
        simp [excess, unsoldExcess]

end AskProfile

/-! ### Proposition OA.1 -/

/-- The assumptions of Proposition OA.1 on the steps `u` and `d`. -/
structure TestSteps (u d : ℕ → ℝ) : Prop where
  rise_pos : ∀ t, 0 < u t
  cut_pos : ∀ t, 0 < d t
  rise_tendsto : Tendsto u atTop (𝓝 0)
  cut_tendsto : Tendsto d atTop (𝓝 0)
  rise_sum : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, u t) atTop atTop
  ratio : Tendsto (fun t ↦ u t / d t) atTop (𝓝 0)

/-- Cuts sum to infinity as well. -/
lemma TestSteps.cut_sum {u d : ℕ → ℝ} (h : TestSteps u d) :
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n, d t) atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.ratio.eventually_lt_const one_pos)
  have h1 : ∀ t ≥ T, u t ≤ d t := fun t ht ↦ ((div_lt_one (h.cut_pos t)).1 (hT t ht)).le
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-∑ t ∈ Finset.range T, u t) h.rise_sum)
  filter_upwards [eventually_ge_atTop T] with n hn
  have h2 := Finset.sum_Ico_eq_sub u hn
  have h3 := Finset.sum_Ico_eq_sub d hn
  have h4 : ∑ t ∈ Finset.Ico T n, u t ≤ ∑ t ∈ Finset.Ico T n, d t :=
    Finset.sum_le_sum fun t ht ↦ h1 t (Finset.mem_Ico.1 ht).1
  have h5 : 0 ≤ ∑ t ∈ Finset.range T, d t := Finset.sum_nonneg fun t _ ↦ (h.cut_pos t).le
  linarith

namespace Testing

variable {u d : ℕ → ℝ} {v : ℕ → DemandCurve g} {a : ℕ → AskProfile g}

/-- Lower bound: if clearing prices exceed `z` from some period on, all asks end up above
`z - ε`. -/
theorem eventually_ge (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t))
    {z : ℝ} (hz : ∀ᶠ t in atTop, z < (v t).clearing) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i, z - ε ≤ a t i := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hz.and (hs.cut_tendsto.eventually_lt_const hε))
  obtain ⟨T', hT', hsum⟩ := exists_sum_Ico_gt hs.rise_sum (g.abar - g.k) T
  filter_upwards [eventually_ge_atTop T'] with t ht i
  have h1 := le_of_steps (x := fun t ↦ -a t i) (s := u) (K := -(z - ε)) (L := -g.abar) (U := -g.k)
    (fun t ↦ (hs.rise_pos t).le) (by linarith) (by linarith [((a T).mem i).1])
    (fun t ↦ by linarith [((a t).mem i).2]) (fun t ht ↦ ?_) hT' ht
  · linarith
  · obtain ⟨h2, h3⟩ := hT t ht
    rw [ha t]
    rcases le_or_gt (a t i) z with h | h
    · have h4 : share (a t i) (a t).posted (v t) = 1 :=
        share_of_lt (h.trans_lt (h2.trans_le (clearing_le_marginalValue _ _)))
      rw [AskProfile.testStep_sold h4, Good.clamp]
      have h5 : min (a t i + u t) g.abar ≤ max g.k (min (a t i + u t) g.abar) := le_max_right _ _
      rcases min_choice (a t i + u t) g.abar with h6 | h6 <;> rw [h6] at h5 ⊢
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith [(v t).one_mem_A.2, show (v t).clearing = v t 1 from
          rfl])
    · refine le_max_of_le_left ?_
      linarith [(a t).le_testStep (v := v t) (i := i) (hs.cut_pos t).le (hs.rise_pos t).le]

/-- The average amount by which asks exceed `C` tends to zero if clearing prices are at most `C`
from some period on. -/
theorem tendsto_excess (hs : TestSteps u d)
    (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t)) {C : ℝ} (hC : C ∈ g.A)
    (hc : ∀ᶠ t in atTop, (v t).clearing ≤ C) :
    Tendsto (fun t ↦ (a t).excess C) atTop (𝓝 0) := by
  set G : ℝ := √g.V + √g.B with hG
  have hG0 : 0 < G := add_pos (Real.sqrt_pos.2 g.V_pos) (Real.sqrt_pos.2 g.B_pos)
  have hV := g.V_pos
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set η := δ ^ 2 / (2 * (g.V * G ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.and ((hs.rise_tendsto.eventually_lt_const hδ0).and
    ((hs.cut_tendsto.eventually_lt_const hV).and (hs.ratio.eventually_lt_const hη0))))
  obtain ⟨T', hT', hsum⟩ := exists_sum_Ico_gt (s := fun t ↦ η * d t)
    (by simp_rw [← Finset.mul_sum]; exact hs.cut_sum.const_mul_atTop hη0) (g.V - 0) T
  refine ⟨T', fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg AskProfile.excess_nonneg]
  refine lt_of_le_of_lt (le_of_steps (x := fun t ↦ (a t).excess C) (s := fun t ↦ η * d t)
    (K := 2 * δ) (fun t ↦ mul_nonneg hη0.le (hs.cut_pos t).le) hsum (AskProfile.excess_le_V hC)
    (fun t ↦ AskProfile.excess_nonneg) (fun t ht ↦ ?_) hT' ht.le) (by linarith)
  obtain ⟨h1, h2, h3, h4⟩ := hT t ht
  have hd := hs.cut_pos t
  have h5 := (a t).excess_testStep_le (v := v t) hC (hs.rise_pos t).le hd.le h3.le
  rw [← ha t] at h5
  have h6 : 0 ≤ (a t).unsoldExcess (v t) C := AskProfile.unsoldExcess_nonneg
  have h7 : 0 ≤ d t / g.V := by positivity
  rcases le_or_gt δ ((a t).excess C) with h | h
  · refine le_max_of_le_right (h5.trans ?_)
    -- unsold goods account for enough of the excess
    have h8 : δ ^ 2 ≤ G ^ 2 * (a t).unsoldExcess (v t) C := by
      have h9 := h.trans ((a t).excess_le_sqrt hC h1)
      calc δ ^ 2 ≤ (G * √((a t).unsoldExcess (v t) C)) ^ 2 := pow_le_pow_left₀ hδ0.le h9 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt h6]
    have h9 : 2 * η ≤ (a t).unsoldExcess (v t) C / g.V := by
      rw [hη, le_div_iff₀ hV]
      calc 2 * (δ ^ 2 / (2 * (g.V * G ^ 2))) * g.V = δ ^ 2 / G ^ 2 := by field_simp
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
    have h10 : u t ≤ η * d t := ((div_lt_iff₀ hd).1 h4).le
    have h11 : 2 * η * d t ≤ d t / g.V * (a t).unsoldExcess (v t) C := by
      calc 2 * η * d t ≤ (a t).unsoldExcess (v t) C / g.V * d t :=
            mul_le_mul_of_nonneg_right h9 hd.le
        _ = _ := by ring
    linarith
  · exact le_max_of_le_left (by linarith [mul_nonneg h7 h6])

/-- The marginal value is at most `C + ε` in the end if clearing prices are at most `C` from some
period on. -/
theorem eventually_marginalValue_le (hs : TestSteps u d)
    (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t)) {C : ℝ} (hC : C ∈ g.A)
    (hc : ∀ᶠ t in atTop, (v t).clearing ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, marginalValue (a t).posted (v t) ≤ C + ε := by
  have h1 : 0 < ε ^ 2 / g.B := by have := g.B_pos; positivity
  filter_upwards [hc, (tendsto_excess hs ha hC hc).eventually_lt_const h1] with t h2 h3
  by_contra hcon
  have hcon := not_le.1 hcon
  have h4 := (a t).sub_sq_le (v := v t) hC h2 (by linarith)
  have h5 := (AskProfile.unsoldExcess_le (a := a t) (v := v t) hC).trans_lt h3
  rw [lt_div_iff₀' g.B_pos] at h5
  nlinarith

/-- Upper bound: if clearing prices are at most `C` from some period on, all asks end up below
`C + ε`. -/
theorem eventually_le (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t))
    {C : ℝ} (hc : ∀ᶠ t in atTop, (v t).clearing ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i, a t i ≤ C + ε := by
  rcases le_or_gt g.abar C with hCa | hCa
  · exact Eventually.of_forall fun t i ↦ by linarith [((a t).mem i).2]
  have hkC : g.k ≤ C := by
    obtain ⟨t, ht⟩ := hc.exists
    exact (v t).one_mem_A.1.trans ht
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_marginalValue_le hs ha ⟨hkC, hCa.le⟩ hc
    (half_pos hε2)).and (hs.rise_tendsto.eventually_lt_const hε2))
  obtain ⟨T', hT', hsum⟩ := exists_sum_Ico_gt hs.cut_sum (g.abar - g.k) T
  filter_upwards [eventually_ge_atTop T'] with t ht i
  refine le_of_steps (x := fun t ↦ a t i) (s := d) (fun t ↦ (hs.cut_pos t).le) hsum
    ((a T).mem i).2 (fun t ↦ ((a t).mem i).1) (fun t ht ↦ ?_) hT' ht
  obtain ⟨h1, h2⟩ := hT t ht
  rw [ha t]
  rcases le_or_gt (a t i) (C + ε / 2) with h | h
  · refine le_max_of_le_left ?_
    linarith [(a t).testStep_le (v := v t) (i := i) (hs.cut_pos t).le (hs.rise_pos t).le]
  · have h4 : share (a t i) (a t).posted (v t) ≠ 1 := by
      rw [share_of_gt (by linarith)]; exact zero_ne_one
    rw [AskProfile.testStep_unsold h4, Good.clamp]
    exact max_le (le_max_of_le_left (by linarith)) ((min_le_left _ _).trans (le_max_right _ _))

/-- **Proposition OA.1**. All firms follow the rule (OA.1). The demand curves `v t` are arbitrary,
and so are initial asks. If the steps vanish, rises sum to infinity and rises become small relative
to cuts, all asks end up between the lower and the upper limit of clearing prices, uniformly across
firms. -/
theorem bounds (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t)) :
    liminf (fun t ↦ (v t).clearing) atTop ≤ liminf (fun t ↦ ⨅ i, a t i) atTop ∧
      liminf (fun t ↦ ⨅ i, a t i) atTop ≤ limsup (fun t ↦ ⨆ i, a t i) atTop ∧
      limsup (fun t ↦ ⨆ i, a t i) atTop ≤ limsup (fun t ↦ (v t).clearing) atTop := by
  have hb1 : ∀ t, BddBelow (range (a t)) := fun t ↦
    ⟨g.k, by rintro _ ⟨i, rfl⟩; exact ((a t).mem i).1⟩
  have hb2 : ∀ t, BddAbove (range (a t)) := fun t ↦
    ⟨g.abar, by rintro _ ⟨i, rfl⟩; exact ((a t).mem i).2⟩
  have i1 : ∀ t, (⨅ i, a t i) ∈ g.A := fun t ↦
    ⟨le_ciInf fun i ↦ ((a t).mem i).1, (ciInf_le (hb1 t) 0).trans ((a t).mem 0).2⟩
  have i2 : ∀ t, (⨆ i, a t i) ∈ g.A := fun t ↦
    ⟨((a t).mem 0).1.trans (le_ciSup (hb2 t) 0), ciSup_le fun i ↦ ((a t).mem i).2⟩
  have hle : ∀ {x : ℕ → ℝ}, (∀ t, x t ∈ g.A) → IsBoundedUnder (· ≤ ·) atTop x := fun h ↦
    isBoundedUnder_of ⟨_, fun t ↦ (h t).2⟩
  have hge : ∀ {x : ℕ → ℝ}, (∀ t, x t ∈ g.A) → IsBoundedUnder (· ≥ ·) atTop x := fun h ↦
    isBoundedUnder_of ⟨_, fun t ↦ (h t).1⟩
  have hc : ∀ t, (v t).clearing ∈ g.A := fun t ↦ (v t).one_mem_A
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := eventually_lt_of_lt_liminf
      (show liminf (fun t ↦ (v t).clearing) atTop - ε / 2 < _ by linarith) (hge hc)
    have h2 := eventually_ge hs ha h1 (half_pos hε)
    have h3 := le_liminf_of_le (hle i1).isCoboundedUnder_ge (h2.mono fun t ht ↦ le_ciInf ht)
    linarith
  · exact (liminf_le_liminf (Eventually.of_forall fun t ↦ (ciInf_le (hb1 t) 0).trans
      (le_ciSup (hb2 t) 0)) (hge i1) (hle i2).isCoboundedUnder_ge).trans
      (liminf_le_limsup (hle i2) (hge i2))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := eventually_lt_of_limsup_lt
      (show _ < limsup (fun t ↦ (v t).clearing) atTop + ε / 2 by linarith) (hle hc)
    have h2 := eventually_le hs ha (h1.mono fun t ht ↦ ht.le) (half_pos hε)
    have h3 := limsup_le_of_le (hge i2).isCoboundedUnder_le (h2.mono fun t ht ↦ ciSup_le ht)
    linarith

/-- **Proposition OA.1.** Convergence of the clearing price implies uniform convergence of
sellers' asks to that limit and convergence of aggregate sales to one. -/
theorem tendsto (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t))
    {c : ℝ} (hc : Tendsto (fun t ↦ (v t).clearing) atTop (𝓝 c)) :
    TendstoUniformly (fun t i ↦ a t i) (fun _ ↦ c) atTop ∧
      Tendsto (fun t ↦ sales (a t).posted (v t)) atTop (𝓝 1) := by
  constructor
  · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have h1 := eventually_ge hs ha (hc.eventually_const_lt (show c - ε / 3 < c by linarith))
      (show 0 < ε / 3 by positivity)
    have h2 := eventually_le hs ha
      ((hc.eventually_lt_const (show c < c + ε / 3 by linarith)).mono fun t ht ↦ ht.le)
      (show 0 < ε / 3 by positivity)
    filter_upwards [h1, h2] with t h3 h4 i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h3 i, h4 i]
  · have h1 : ∀ ε > 0, ∀ᶠ t in atTop, marginalValue (a t).posted (v t) - (v t).clearing ≤ ε := by
      intro ε hε
      have h2 := hc.eventually_const_lt (show c - ε / 3 < c by linarith)
      rcases le_or_gt g.abar (c + ε / 3) with h | h
      · filter_upwards [h2] with t ht
        linarith [marginalValue_le_abar (a t).posted (v t)]
      · have hcA : c ∈ g.A := isClosed_Icc.mem_of_tendsto hc
          (Eventually.of_forall fun t ↦ (v t).one_mem_A)
        filter_upwards [h2, eventually_marginalValue_le hs ha
          (show c + ε / 3 ∈ g.A from ⟨by linarith [hcA.1], h.le⟩)
          ((hc.eventually_lt_const (show c < c + ε / 3 by linarith)).mono fun t ht ↦ ht.le)
          (show 0 < ε / 3 by positivity)] with t h3 h4
        linarith
    refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
    have hb := g.b_pos
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h1 (g.b * (ε / 2)) (by positivity))
    refine ⟨T, fun t ht ↦ ?_⟩
    have h2 := (le_marginalValue_sub_clearing (a t).posted (v t)).trans (hT t ht.le)
    have h3 := le_of_mul_le_mul_left h2 hb
    have h4 := sales_le_one (a t).posted (v t)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The example in Proposition OA.1: rises of `1 / (t + 2)` and cuts of `1 / √(t + 2)`. -/
theorem rates : TestSteps (fun t ↦ 1 / ((t : ℝ) + 2)) fun t ↦ 1 / √((t : ℝ) + 2) := by
  have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun t : ℕ ↦ 1 / √((t : ℝ) + 2)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
  refine ⟨fun t ↦ by positivity, fun t ↦ by positivity, ?_, h2, ?_, ?_⟩
  · simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp h1
  · have h3 := tendsto_atTop_add_const_right atTop (-1)
      ((tendsto_add_atTop_iff_nat 1).2 Real.tendsto_sum_range_one_div_nat_succ_atTop)
    refine h3.congr fun n ↦ ?_
    rw [Finset.sum_range_succ']
    push_cast
    norm_num [add_assoc]
  · refine h2.congr fun t ↦ ?_
    have h3 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have h4 := Real.sqrt_pos.2 h3
    rw [div_div_eq_mul_div, div_one, one_div_mul_eq_div, div_eq_div_iff h4.ne' h3.ne', one_mul,
      Real.mul_self_sqrt h3.le]

/-- **Several goods.** Apply the testing rule in each market. In the eventual state assume
continuous clearing prices, unique conditional roots, (22) and shrinking boxes. Within each
market asks converge uniformly to the competitive price, and sales tend to one. -/
theorem tendsto_of_boxes {J : Type*} [Finite J] [DecidableEq J] {M : Market J} {Θ : Type*}
    {E : Economy M Θ} {θ : ℕ → Θ} {θ₀ : Θ} {a : ℕ → M.Asks} (hs : TestSteps u d)
    (ha : ∀ t j, a (t + 1) j = (a t j).testStep (E.v j (a t).posted (θ t)) (u t) (d t))
    (hθ : ∀ᶠ t in atTop, θ t = θ₀) (hc : E.ContinuousClearing θ₀)
    (hcomp : E.DispersedComparison θ₀) {r : (J → ℝ) → J → ℝ} (hr : E.IsRoot θ₀ r) {p₀ : J → ℝ}
    (hp₀ : (⋂ n, Economy.boxes M r n) = {p₀}) :
    p₀ ∈ E.W θ₀ ∧ ∀ j, TendstoUniformly (fun t i ↦ a t j i) (fun _ ↦ p₀ j) atTop ∧
      Tendsto (fun t ↦ E.x j (a t).posted (θ t)) atTop (𝓝 1) := by
  cases nonempty_fintype J
  have ha' : ∀ j t, a (t + 1) j = (a t j).testStep (E.v j (a t).posted (θ t)) (u t) (d t) :=
    fun j t ↦ ha t j
  have hcθ : ∀ j, ∀ᶠ t in atTop, (E.v j (a t).posted (θ t)).clearing = E.c j (a t).posted θ₀ :=
    fun j ↦ hθ.mono fun t ht ↦ by rw [ht]; rfl
  have hlim : ∀ j i, LimitsBetween (fun t ↦ E.c j (a t).posted θ₀) (fun t ↦ a t j i) := by
    refine fun j i C ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · filter_upwards [eventually_ge (a := fun t ↦ a t j) hs (ha' j) (z := (z + C) / 2) (by
        filter_upwards [h, hcθ j] with t h5 h6
        rw [h6]; linarith) (show 0 < (C - z) / 2 by linarith)] with t ht
      linarith [ht i]
    · filter_upwards [eventually_le (a := fun t ↦ a t j) hs (ha' j) (C := C) (by
        filter_upwards [h, hcθ j] with t h5 h6
        rw [h6]; exact h5) (sub_pos.2 hz)] with t ht
      linarith [ht i]
  obtain ⟨ℓ, hℓ, w, hw, hℓw, h2, h3, h4⟩ := Economy.exists_limit_box hc
    (P := fun t ↦ (a t).posted) (y := fun j i t ↦ a t j i)
    (fun j t ↦ ⟨a t j, rfl, Eventually.of_forall fun i ↦ rfl⟩)
    fun j ↦ Eventually.of_forall (hlim j)
  obtain ⟨h6, h7⟩ := Economy.eq_of_limit_box hc hcomp hr hp₀ hℓ hw hℓw h2 h3
  subst h6
  rw [h7] at h2 h4
  obtain ⟨h8, h9, -, -⟩ := Economy.tendsto_of_limit_box hc hℓ h2 (fun j ↦ (h3 j).1) h4
  refine ⟨h8, fun j ↦ tendsto hs (ha' j) ?_⟩
  have h10 := ((hc j).tendsto _).comp h9
  rw [h8.2 j] at h10
  exact h10.congr' ((hcθ j).mono fun t ht ↦ ht.symm)

end Testing

end PostedPrices
