/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Market.PriceSpace

/-!
# The market for one good if the demand curve is one of finitely many

This file formalizes Steps 1 and 2 of the proof of Lemma OA.2. The firms of one good consider
finitely many demand curves `v i` possible, with probabilities `w i > 0`.

* `sched w v`: the posted prices `P` of the paper. For each quantity, the schedule takes the least
  ask achieving the optimal expected profit available on the last unit.
* `share_sched`: all units tied at a given ask have the same binary sales outcome.
* `profit_sched`, `profit_le`: each unit brings the expected profit `ustar w v`, and no ask brings
  more.
* `continuous_sched`: these prices depend continuously on the demand curves.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace OneMarket

variable {g : Good} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The nonempty sets of curves. -/
abbrev Curves (ι : Type*) : Type _ := {S : Finset ι // S.Nonempty}

omit [Fintype ι] in
instance : Nonempty (Curves ι) := ⟨⟨{Classical.arbitrary ι}, Finset.singleton_nonempty _⟩⟩

/-- The probability of a set of curves. -/
def pr (w : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, w i

/-- The highest expected profit `u*` that the last unit can bring. -/
def ustar (w : ι → ℝ) (v : ι → DemandCurve g) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun S : Curves ι ↦
    (S.1.inf' S.2 (fun i ↦ v i 1) - g.k) * pr w S.1

/-- The price at which a unit that is sold for the curves in `S` brings `u*`. -/
def price (w : ι → ℝ) (v : ι → DemandCurve g) (S : Curves ι) : ℝ := g.k + ustar w v / pr w S.1

/-- The `x`th unit is sold at this price for all curves in `S`. -/
def Feas (w : ι → ℝ) (v : ι → DemandCurve g) (x : ℝ) (S : Curves ι) : Prop :=
  ∀ i ∈ S.1, price w v S ≤ v i x

/-- The price of the `x`th unit. -/
def schedFun (w : ι → ℝ) (v : ι → DemandCurve g) (x : ℝ) : ℝ :=
  sInf (price w v '' {S | Feas w v x S})

variable {w : ι → ℝ} {v : ι → DemandCurve g} {x x' : ℝ}

section basics

variable (hw : ∀ i, 0 < w i)
include hw

omit [Fintype ι] [Nonempty ι] in
lemma pr_pos (S : Curves ι) : 0 < pr w S.1 := Finset.sum_pos (fun i _ ↦ hw i) S.2

omit [Fintype ι] [Nonempty ι] in
lemma pr_mono {S S' : Finset ι} (h : S ⊆ S') : pr w S ≤ pr w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ (hw i).le

/-- No set of curves makes the last unit more profitable. -/
lemma le_ustar (S : Curves ι) {y : ℝ} (h : ∀ i ∈ S.1, y ≤ v i 1) : (y - g.k) * pr w S.1 ≤
    ustar w v := by
  refine le_trans ?_ (Finset.le_sup' (fun S : Curves ι ↦
    (S.1.inf' S.2 (fun i ↦ v i 1) - g.k) * pr w S.1) (Finset.mem_univ S))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Finset.le_inf' _ _ h) _) (pr_pos hw S).le

lemma le_apply_of_price {S : Curves ι} {y : ℝ} (h : ustar w v < (y - g.k) * pr w S.1) :
    price w v S < y := by
  have := (div_lt_iff₀ (pr_pos hw S)).2 h
  unfold price; linarith

variable (hw1 : ∑ i, w i = 1)
include hw1

lemma κ_le_ustar : g.κ ≤ ustar w v := by
  have h := le_ustar (v := v) hw ⟨Finset.univ, Finset.univ_nonempty⟩ (y := g.k + g.κ)
    fun i _ ↦ (v i).one_mem.1
  rw [pr, hw1] at h
  linarith

lemma ustar_pos : 0 < ustar w v := g.κ_pos.trans_le (κ_le_ustar hw hw1)

lemma k_lt_price (S : Curves ι) : g.k < price w v S := by
  have := div_pos (ustar_pos (v := v) hw hw1) (pr_pos hw S)
  unfold price; linarith

omit hw1 in
/-- Some set of curves attains `u*`. It is feasible for all units. -/
lemma exists_feas : ∃ S : Curves ι, price w v S ≤ g.abar ∧ ∀ x, 0 < x → x ≤ 1 → Feas w v x S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Curves ι))
    fun S : Curves ι ↦ (S.1.inf' S.2 (fun i ↦ v i 1) - g.k) * pr w S.1
  have h1 : price w v S = S.1.inf' S.2 fun i ↦ v i 1 := by
    have h2 : ustar w v = (S.1.inf' S.2 (fun i ↦ v i 1) - g.k) * pr w S.1 := hS
    unfold price
    rw [h2, mul_div_cancel_right₀ _ (pr_pos hw S).ne']; ring
  refine ⟨S, ?_, fun x hx hx1 i hi ↦ ?_⟩
  · obtain ⟨i, hi⟩ := S.2
    rw [h1]
    exact (Finset.inf'_le _ hi).trans (v i).one_mem.2
  · rw [h1]
    exact (Finset.inf'_le (fun i ↦ v i 1) hi).trans ((v i).le_of_le hx hx1)

omit hw hw1 in
lemma schedFun_le {S : Curves ι} (h : Feas w v x S) : schedFun w v x ≤ price w v S :=
  csInf_le (Set.toFinite _).bddBelow ⟨S, h, rfl⟩

omit hw1 in
lemma exists_schedFun_eq (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃ S : Curves ι, Feas w v x S ∧ schedFun w v x = price w v S := by
  obtain ⟨S, -, hS⟩ := exists_feas (v := v) hw
  obtain ⟨S', h1, h2⟩ := (Set.Nonempty.csInf_mem (s := price w v '' {S | Feas w v x S})
    ⟨_, S, hS x hx.1 hx.2, rfl⟩ (Set.toFinite _))
  exact ⟨S', h1, h2.symm⟩

lemma schedFun_mem (hx : x ∈ Ioc (0 : ℝ) 1) : schedFun w v x ∈ g.A := by
  obtain ⟨S, h1, hS⟩ := exists_feas (v := v) hw
  obtain ⟨S', -, h2⟩ := exists_schedFun_eq (v := v) hw hx
  exact ⟨h2 ▸ (k_lt_price hw hw1 S').le, (schedFun_le (hS x hx.1 hx.2)).trans h1⟩

omit hw1 in
lemma schedFun_mono (hx : x ∈ Ioc (0 : ℝ) 1) (hx' : x' ∈ Ioc (0 : ℝ) 1) (h : x ≤ x') :
    schedFun w v x ≤ schedFun w v x' := by
  obtain ⟨S, h1, h2⟩ := exists_schedFun_eq (v := v) hw hx'
  rw [h2]
  exact schedFun_le fun i hi ↦ (h1 i hi).trans ((v i).le_of_le hx.1 h)

omit hw1 in
/-- To the left of each unit, the price is constant for a while. -/
lemma eventually_schedFun_eq (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∀ᶠ x' in 𝓝[Ioc 0 x] x, schedFun w v x' = schedFun w v x := by
  have h1 : ∀ᶠ x' in 𝓝 x, ∀ S : Curves ι, Feas w v x' S → Feas w v x S := by
    refine eventually_all.2 fun S ↦ ?_
    by_cases h : Feas w v x S
    · exact Eventually.of_forall fun _ _ ↦ h
    · simp only [Feas, not_forall, not_le] at h
      obtain ⟨i, hi, h2⟩ := h
      filter_upwards [((v i).continuousAt hx.1).eventually (gt_mem_nhds h2)] with x' hx' h3
      exact absurd (h3 i hi) (not_le.2 hx')
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x' h2 h3
  have hx' : x' ∈ Ioc (0 : ℝ) 1 := ⟨h3.1, h3.2.trans hx.2⟩
  refine le_antisymm (schedFun_mono hw hx' hx h3.2) ?_
  obtain ⟨S, h4, h5⟩ := exists_schedFun_eq (v := v) hw hx'
  rw [h5]; exact schedFun_le (h2 S h4)

variable (v) in
/-- The posted prices that the paper constructs in Step 1. -/
def sched : PostedPrice g :=
  PostedPrice.ofIoc (schedFun w v) (fun _ hx _ hx' h ↦ schedFun_mono hw hx hx' h)
    (fun _ hx ↦ (continuousWithinAt_const (b := schedFun w v _)).congr_of_eventuallyEq
      (eventually_schedFun_eq hw hx) rfl)
    fun _ hx ↦ schedFun_mem hw hw1 hx

lemma sched_apply (hx : x ∈ Ioc (0 : ℝ) 1) : sched v hw hw1 x = schedFun w v x :=
  PostedPrice.ofIoc_apply hx

open Classical in
/-- Each unit brings the same expected profit `u*`. -/
lemma equal_profit (hx : x ∈ Ioc (0 : ℝ) 1) : (sched v hw hw1 x - g.k) *
    pr w (Finset.univ.filter fun i ↦ sched v hw hw1 x ≤ v i x) = ustar w v := by
  obtain ⟨S, h1, h2⟩ := exists_schedFun_eq (v := v) hw hx
  rw [sched_apply hw hw1 hx]
  set W := Finset.univ.filter fun i ↦ schedFun w v x ≤ v i x with hW
  have h3 : S.1 ⊆ W := fun i hi ↦ by
    rw [hW, Finset.mem_filter]; exact ⟨Finset.mem_univ i, h2 ▸ h1 i hi⟩
  have hWne : W.Nonempty := S.2.mono h3
  have h4 : 0 < schedFun w v x - g.k := by rw [h2]; linarith [k_lt_price (v := v) hw hw1 S]
  refine le_antisymm ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    have h5 := le_apply_of_price hw (S := ⟨W, hWne⟩) hcon
    refine absurd (schedFun_le (S := ⟨W, hWne⟩) fun i hi ↦ ?_) (not_le.2 h5)
    exact h5.le.trans (Finset.mem_filter.1 hi).2
  · calc ustar w v = (schedFun w v x - g.k) * pr w S.1 := by
          rw [h2, price, add_sub_cancel_left, div_mul_cancel₀ _ (pr_pos hw S).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pr_mono hw h3) h4.le

/-- Units with the same price are sold for the same curves. -/
lemma sold_congr (hx : x ∈ Ioc (0 : ℝ) 1) (hx' : x' ∈ Ioc (0 : ℝ) 1)
    (h : sched v hw hw1 x = sched v hw hw1 x') (i : ι) :
    sched v hw hw1 x ≤ v i x ↔ sched v hw hw1 x' ≤ v i x' := by
  classical
  wlog hxx : x ≤ x' generalizing x x'
  · exact (this hx' hx h.symm (le_of_not_ge hxx)).symm
  have h1 := equal_profit (v := v) hw hw1 hx
  have h2 := equal_profit (v := v) hw hw1 hx'
  rw [h] at h1
  have hpos : 0 < sched v hw hw1 x' - g.k := by
    obtain ⟨S, -, h3⟩ := exists_schedFun_eq (v := v) hw hx'
    rw [sched_apply hw hw1 hx', h3]; linarith [k_lt_price (v := v) hw hw1 S]
  have h3 := mul_left_cancel₀ hpos.ne' (h1.trans h2.symm)
  have h4 : (Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x') ⊆
      Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans ((v i).le_of_le hx.1 hxx)⟩
  have h5 : (Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x') =
      Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x := by
    by_contra hne
    obtain ⟨l, hl, hl'⟩ := Finset.exists_of_ssubset (h4.ssubset_of_ne hne)
    refine absurd h3 (ne_of_gt ?_)
    exact Finset.sum_lt_sum_of_subset h4 hl hl' (hw l) fun _ _ _ ↦ (hw _).le
  have h6 : i ∈ (Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x') ↔
      i ∈ Finset.univ.filter fun i ↦ sched v hw hw1 x' ≤ v i x := by rw [h5]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h6
  rw [h]; exact h6.symm

open Classical in
/-- **What is sold.** Sales have size zero or one, and the unit `x` is sold at the price
`P x` if and only if its value to buyers is at least `P x`. -/
theorem share_sched (hx : x ∈ Ioc (0 : ℝ) 1) (i : ι) :
    share (sched v hw hw1 x) (sched v hw hw1) (v i) = if sched v hw hw1 x ≤ v i x then
      1 else 0 := by
  set P := sched v hw hw1 with hP
  -- the units with this price form an interval of positive length
  obtain ⟨z, hz0, hzx, hz⟩ : ∃ z, 0 ≤ z ∧ z < x ∧ ∀ u ∈ Ioc z x, P u = P x := by
    have h1 := eventually_schedFun_eq (v := v) hw hx
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ε, hε, h2⟩ := h1
    refine ⟨max 0 (x - ε / 2), le_max_left _ _, max_lt hx.1 (by linarith), fun u hu ↦ ?_⟩
    have hu0 : 0 < u := (le_max_left _ _).trans_lt hu.1
    have hu1 : x - ε / 2 < u := (le_max_right _ _).trans_lt hu.1
    rw [hP, sched_apply hw hw1 hx, sched_apply hw hw1 ⟨hu0, hu.2.trans hx.2⟩]
    refine h2 ?_ ⟨hu0, hu.2⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]
  split_ifs with h
  · -- all units that cost at most `P x` are sold
    have h1 : P.supply (P x) ≤ sales P (v i) := by
      rcases (P.supply_nonneg (P x)).eq_or_lt with h0 | h0
      · rw [← h0]; exact sales_nonneg _ _
      have hs : P.supply (P x) ∈ Ioc (0 : ℝ) 1 := ⟨h0, P.supply_le_one _⟩
      have h2 : P (P.supply (P x)) ≤ P x := (P.le_supply_iff hs).1 le_rfl
      have h3 : x ≤ P.supply (P x) := (P.le_supply_iff hx).2 le_rfl
      have h4 : P x = P (P.supply (P x)) := le_antisymm (P.mono h3) h2
      exact (le_sales_iff hs).2 ((sold_congr hw hw1 hx hs h4 i).1 h)
    have hxs : x ≤ sales P (v i) := (le_sales_iff hx).2 h
    have hm : P x ≤ marginalValue P (v i) := by
      by_contra hcon
      rw [not_le] at hcon
      have h2 := sales_le_supply_marginalValue P (v i)
      have h3 := (P.le_supply_iff hx).1 (hxs.trans h2)
      exact absurd h3 (not_le.2 hcon)
    rcases hm.lt_or_eq with h2 | h2
    · exact share_of_lt h2
    · rw [share_of_eq h2]
      have h3 : sales P (v i) = P.supply (marginalValue P (v i)) :=
        le_antisymm (sales_le_supply_marginalValue _ _) (h2 ▸ h1)
      unfold tieShare
      split_ifs with h4
      · rfl
      · rw [← h3] at h4 ⊢; exact div_self h4
  · -- all units that are sold cost less than `P x`
    have hxs : sales P (v i) < x := (sales_lt_iff hx).2 (not_le.1 h)
    have hm : marginalValue P (v i) ≤ P x := by
      by_contra hcon
      rw [not_le] at hcon
      have h2 := supply_le_sales P (v i) hcon
      have h3 : x ≤ P.supply (P x) := (P.le_supply_iff hx).2 le_rfl
      linarith
    rcases hm.lt_or_eq with h2 | h2
    · exact share_of_gt h2
    · rw [share_of_eq h2.symm]
      have h3 : sales P (v i) ≤ P.supplyBelow (P x) := by
        refine P.le_supplyBelow (sales_le_one _ _) fun u hu ↦ ?_
        have hu1 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans (sales_le_one _ _)⟩
        have h4 : P u ≤ v i u := (le_sales_iff hu1).1 hu.2.le
        refine lt_of_le_of_ne (P.mono (hu.2.trans hxs).le) fun h5 ↦ h ?_
        exact (sold_congr hw hw1 hu1 hx h5 i).1 h4
      have h4 : P.supplyBelow (P x) ≤ z := by
        refine P.supplyBelow_le hz0 fun u hu ↦ ?_
        rcases le_or_gt u x with h5 | h5
        · exact (hz u ⟨hu.1, h5⟩).ge
        · exact P.mono h5.le
      have h5 : x ≤ P.supply (P x) := (P.le_supply_iff hx).2 le_rfl
      unfold tieShare
      rw [h2, ite_eq_right (by linarith),
        le_antisymm h3 (h2 ▸ supplyBelow_marginalValue_le P (v i)), sub_self, zero_div]

/-- Each unit brings the expected profit `u*`. -/
theorem profit_sched (hx : x ∈ Ioc (0 : ℝ) 1) : (sched v hw hw1 x - g.k) *
    ∑ i, w i * share (sched v hw hw1 x) (sched v hw hw1) (v i) = ustar w v := by
  classical
  rw [← equal_profit (v := v) hw hw1 hx, pr, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [share_sched hw hw1 hx]
  split_ifs <;> simp

/-- **No ask brings more** than `u*`. -/
theorem profit_le {y : ℝ} (hy : g.k ≤ y) :
    (y - g.k) * ∑ i, w i * share y (sched v hw hw1) (v i) ≤ ustar w v := by
  classical
  set P := sched v hw hw1 with hP
  set G := Finset.univ.filter fun i ↦ y ≤ marginalValue P (v i) with hG
  have h1 : ∑ i, w i * share y P (v i) ≤ pr w G := by
    rw [pr, hG, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · exact mul_le_of_le_one_right (hw i).le (share_le_one _ _ _)
    · rw [share_of_gt (not_le.1 h), mul_zero]
  refine (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hy)).trans ?_
  by_contra hcon
  rw [not_le] at hcon
  have hGne : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h0
    rw [h0, pr, Finset.sum_empty, mul_zero] at hcon
    exact absurd (ustar_pos (v := v) hw hw1) (not_lt.2 hcon.le)
  have hlt : price w v ⟨G, hGne⟩ < y := le_apply_of_price hw (S := ⟨G, hGne⟩) hcon
  -- some units beyond those that cost less than `y` have a value above this price for all curves in
  -- `G`
  obtain ⟨z, hz, hz1⟩ : ∃ z, P.supplyBelow y < z ∧ ∀ i ∈ G, price w v ⟨G, hGne⟩ < v i z := by
    have h2 : ∀ i ∈ G, ∃ z, P.supplyBelow y < z ∧ price w v ⟨G, hGne⟩ < v i z := by
      intro i hi
      have h3 : y ≤ marginalValue P (v i) := (Finset.mem_filter.1 hi).2
      obtain ⟨z, h4, -, h5⟩ := exists_gt_of_lt_marginalValue (hlt.trans_le h3) (lt_add_one _)
      exact ⟨z, ((P.supplyBelow_mono h3).trans (supplyBelow_marginalValue_le _ _)).trans_lt h4, h5⟩
    choose! z hz using h2
    refine ⟨G.inf' hGne z, (Finset.lt_inf'_iff _).2 fun i hi ↦ (hz i hi).1, fun i hi ↦ ?_⟩
    have h3 : 0 < G.inf' hGne z :=
      (P.supplyBelow_nonneg y).trans_lt ((Finset.lt_inf'_iff _).2 fun i hi ↦ (hz i hi).1)
    exact (hz i hi).2.trans_le ((v i).le_of_le h3 (Finset.inf'_le z hi))
  have hz0 : 0 < z := (P.supplyBelow_nonneg y).trans_lt hz
  rcases le_or_gt 1 z with h2 | h2
  · -- the last unit would bring more than `u*`
    have h3 : ∀ i ∈ G, price w v ⟨G, hGne⟩ < v i 1 := fun i hi ↦
      (hz1 i hi).trans_le ((v i).le_of_le one_pos h2)
    have h4 := le_ustar hw ⟨G, hGne⟩ (y := G.inf' hGne fun i ↦ v i 1) fun i hi ↦ Finset.inf'_le _ hi
    have h5 : price w v ⟨G, hGne⟩ < G.inf' hGne fun i ↦ v i 1 := (Finset.lt_inf'_iff _).2 h3
    have h6 : ustar w v = (price w v ⟨G, hGne⟩ - g.k) * pr w G := by
      rw [price, add_sub_cancel_left, div_mul_cancel₀ _ (pr_pos hw ⟨G, hGne⟩).ne']
    have h7 := mul_lt_mul_of_pos_right (sub_lt_sub_right h5 g.k) (pr_pos hw ⟨G, hGne⟩)
    change (_ - g.k) * pr w G ≤ _ at h4
    linarith
  · -- the unit `z` would be offered at less than `y`
    have hzI : z ∈ Ioc (0 : ℝ) 1 := ⟨hz0, h2.le⟩
    have h3 : P z ≤ price w v ⟨G, hGne⟩ := by
      rw [hP, sched_apply hw hw1 hzI]
      exact schedFun_le fun i hi ↦ (hz1 i hi).le
    have h4 : z ≤ P.supplyBelow y := P.le_supplyBelow h2.le fun u hu ↦
      ((P.mono hu.2.le).trans h3).trans_lt hlt
    exact absurd hz (not_lt.2 h4)

end basics

/-! ### Continuity -/

section continuity

variable {T : Type*} [TopologicalSpace T] {V : T → ι → DemandCurve g}
  (hV : ∀ i x, 0 < x → Continuous fun τ ↦ V τ i x)
include hV

lemma continuous_ustar : Continuous fun τ ↦ ustar w (V τ) := by
  unfold ustar
  refine Continuous.finset_sup'_apply _ fun S _ ↦ ?_
  exact ((Continuous.finset_inf'_apply S.2 fun i _ ↦ hV i 1 one_pos).sub continuous_const).mul
    continuous_const

lemma continuous_price (S : Curves ι) : Continuous fun τ ↦ price w (V τ) S :=
  continuous_const.add ((continuous_ustar hV).div_const _)

variable (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

omit hw1 in
/-- Prices do not jump down. -/
lemma eventually_lt_schedFun (τ₀ : T) (hx : x ∈ Ioc (0 : ℝ) 1) {c : ℝ}
    (hc : c < schedFun w (V τ₀) x) : ∀ᶠ τ in 𝓝 τ₀, c < schedFun w (V τ) x := by
  have h1 : ∀ᶠ τ in 𝓝 τ₀, ∀ S : Curves ι, Feas w (V τ) x S → c < price w (V τ) S := by
    refine eventually_all.2 fun S ↦ ?_
    by_cases h : Feas w (V τ₀) x S
    · have h2 := hc.trans_le (schedFun_le h)
      exact ((continuous_price hV S).continuousAt.eventually (lt_mem_nhds h2)).mono fun τ h _ ↦ h
    · simp only [Feas, not_forall, not_le] at h
      obtain ⟨i, hi, h2⟩ := h
      have h3 : 0 < price w (V τ₀) S - V τ₀ i x := sub_pos.2 h2
      filter_upwards [((continuous_price hV S).sub (hV i x hx.1)).continuousAt.eventually
        (lt_mem_nhds h3)] with τ h4 h5
      exact absurd (h5 i hi) (not_le.2 (sub_pos.1 h4))
  filter_upwards [h1] with τ hτ
  obtain ⟨S, h2, h3⟩ := exists_schedFun_eq (v := V τ) hw hx
  rw [h3]; exact hτ S h2

/-- Prices do not jump up, except perhaps where they jump along the schedule. -/
lemma eventually_schedFun_lt (τ₀ : T) (hx : 0 < x) (hxx : x < x') (hx' : x' ≤ 1) {c : ℝ}
    (hc : schedFun w (V τ₀) x' < c) : ∀ᶠ τ in 𝓝 τ₀, schedFun w (V τ) x < c := by
  have hxI' : x' ∈ Ioc (0 : ℝ) 1 := ⟨hx.trans hxx, hx'⟩
  obtain ⟨S, h1, h2⟩ := exists_schedFun_eq (v := V τ₀) hw hxI'
  have hA : price w (V τ₀) S ∈ g.A := h2 ▸ schedFun_mem hw hw1 hxI'
  -- the curves in `S` are strictly above this price at `x`
  have h3 : ∀ i ∈ S.1, price w (V τ₀) S < V τ₀ i x := by
    intro i hi
    refine lt_of_le_of_ne ((h1 i hi).trans ((V τ₀ i).le_of_le hx hxx.le)) fun h4 ↦ ?_
    have h5 : V τ₀ i x' = price w (V τ₀) S :=
      le_antisymm (h4 ▸ (V τ₀ i).le_of_le hx hxx.le) (h1 i hi)
    have h6 := ((V τ₀ i).slope hx hxx.le (h4 ▸ hA) (h5 ▸ hA)).1
    rw [← h4, h5, sub_self] at h6
    exact absurd h6 (not_le.2 (mul_pos g.b_pos (sub_pos.2 hxx)))
  have h4 : ∀ᶠ τ in 𝓝 τ₀, ∀ i ∈ S.1, price w (V τ) S < V τ i x :=
    (eventually_all_finset S.1).2 fun i hi ↦ by
      have h5 : 0 < V τ₀ i x - price w (V τ₀) S := sub_pos.2 (h3 i hi)
      filter_upwards [((hV i x hx).sub (continuous_price hV S)).continuousAt.eventually
        (lt_mem_nhds h5)] with τ h6 using sub_pos.1 h6
  filter_upwards [h4, (continuous_price hV S).continuousAt.eventually
    (gt_mem_nhds (h2 ▸ hc))] with τ h5 h6
  exact (schedFun_le fun i hi ↦ (h5 i hi).le).trans_lt h6

/-- **Step 2.** Prices depend continuously on the demand curves. -/
theorem continuous_sched [FirstCountableTopology T] : Continuous fun τ ↦ sched (V τ) hw hw1 := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [PostedPrice.dist_def]
  have h0 : ∫ x in Ioc (0 : ℝ) 1, (0 : ℝ) = 0 := by simp
  suffices h :
      Tendsto (fun τ ↦ ∫ x in Ioc (0 : ℝ) 1, |sched (V τ) hw hw1 x - sched (V τ₀) hw hw1 x|)
      (𝓝 τ₀) (𝓝 (∫ x in Ioc (0 : ℝ) 1, (0 : ℝ))) by rwa [h0] at h
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 τ₀) (fun _ ↦ g.V)
    (Eventually.of_forall fun τ ↦ (PostedPrice.integrableOn_sub _ _).aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ Eventually.of_forall fun x ↦ ?_) (integrable_const _) ?_
  · rw [Real.norm_eq_abs, abs_abs]; exact PostedPrice.abs_sub_le_V _ _ _
  -- convergence at each point at which the limit is continuous
  have hcount := (sched (V τ₀) hw hw1).mono.countable_not_continuousAt
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 ∧
      ContinuousAt (sched (V τ₀) hw hw1) x := by
    have h2 : ∀ᵐ x : ℝ, x ∉ {x | ¬ ContinuousAt (sched (V τ₀) hw hw1) x} ∪ {1} :=
      measure_eq_zero_iff_ae_notMem.1 ((hcount.union (countable_singleton 1)).measure_zero volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h2] with x h3 h4
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or, not_not] at h4
    exact ⟨⟨h3.1, lt_of_le_of_ne h3.2 h4.2⟩, h4.1⟩
  filter_upwards [h1] with x ⟨hx, hc⟩
  have hxI : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have h2 : Tendsto (fun τ ↦ sched (V τ) hw hw1 x) (𝓝 τ₀) (𝓝 (sched (V τ₀) hw hw1 x)) := by
    simp only [sched_apply hw hw1 hxI]
    refine tendsto_order.2 ⟨fun c h ↦ eventually_lt_schedFun hV hw τ₀ hxI h, fun c h ↦ ?_⟩
    rw [← sched_apply hw hw1 hxI] at h
    obtain ⟨x', h3, h4⟩ : ∃ x', x < x' ∧ x' ≤ 1 ∧ sched (V τ₀) hw hw1 x' < c := by
      have h5 : ∀ᶠ x' in 𝓝[>] x, sched (V τ₀) hw hw1 x' < c :=
        (hc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
      obtain ⟨x', h6, h7, h8⟩ := (h5.and (Ioo_mem_nhdsGT hx.2)).exists
      exact ⟨x', h7, h8.le, h6⟩
    rw [sched_apply hw hw1 ⟨hx.1.trans h3, h4.1⟩] at h4
    exact eventually_schedFun_lt hV hw hw1 τ₀ hx.1 h3 h4.1 h4.2
  have h3 := (h2.sub_const (sched (V τ₀) hw hw1 x)).abs
  rwa [sub_self, abs_zero] at h3

end continuity

end OneMarket

end PostedPrices
