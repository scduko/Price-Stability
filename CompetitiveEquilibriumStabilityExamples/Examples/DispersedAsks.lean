/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Models.Linear

/-!
# Two examples with dispersed asks

With dispersed asks, the marginal value `m` can differ from the clearing price `c`. The volume of
turnaways alone need not tell a seller how much more it could have asked. The paper illustrates
both points using the demand curve `v(x) = 2 - x`.

* `TwoAsks.half_half` (Section 2.3). Equal masses of sellers charge `1.20` and `1.30`.
  Sales total `0.70`, so the marginal value is `1.30` and the clearing price is `1`.
  The queue at the lower ask has volume `0.30`, including `0.20` subsequently served
  at the higher ask.
* `TwoAsks.many_turned_away` (after Lemma 5): a share `1/2 + ε` of firms asks `1 - ε` and the rest
  ask `1`. Each cheaper firm turns away `1/2` whatever `ε` is, but could have asked only `ε` more.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace TwoAsks

variable {g : Good} {lo hi : ℝ}

open Classical in
/-- The firms `i ≤ l` ask `lo` and all others ask `hi`. -/
def profile (lo hi : ℝ) (hlo : lo ∈ g.A) (hhi : hi ∈ g.A) (l : unitInterval) : AskProfile g where
  toFun i := if i ≤ l then lo else hi
  aemeasurable' := (Measurable.ite measurableSet_Iic measurable_const measurable_const).aemeasurable
  mem' i := by split_ifs; exacts [hlo, hhi]

variable {hlo : lo ∈ g.A} {hhi : hi ∈ g.A} {l : unitInterval}

lemma profile_apply (i : Firm) : profile lo hi hlo hhi l i = if i ≤ l then lo else hi := rfl

lemma supply_of_lt {y : ℝ} (h : lo < hi) (hy : y < lo) :
    (profile lo hi hlo hhi l).supply y = 0 := by
  have : {i : Firm | profile lo hi hlo hhi l i ≤ y} = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi' ↦ ?_
    have h1 : profile lo hi hlo hhi l i ≤ y := hi'
    rw [profile_apply] at h1
    split_ifs at h1 <;> linarith
  unfold AskProfile.supply; rw [this]; simp

lemma supply_of_mem {y : ℝ} (h1 : lo ≤ y) (h2 : y < hi) :
    (profile lo hi hlo hhi l).supply y = l := by
  have : {i : Firm | profile lo hi hlo hhi l i ≤ y} = Iic l := by
    ext i
    change profile lo hi hlo hhi l i ≤ y ↔ i ≤ l
    rw [profile_apply]
    split_ifs with h <;> simp [h, h1, h2]
  unfold AskProfile.supply
  rw [this, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal l.2.1]

lemma supply_of_le {y : ℝ} (h : lo < hi) (hy : hi ≤ y) :
    (profile lo hi hlo hhi l).supply y = 1 := by
  have : {i : Firm | profile lo hi hlo hhi l i ≤ y} = univ := by
    ext i
    change profile lo hi hlo hhi l i ≤ y ↔ True
    rw [profile_apply, iff_true]
    split_ifs <;> linarith
  unfold AskProfile.supply; rw [this]; simp [measureReal_def]

/-- The price of the unit `x`. -/
lemma posted_apply (h : lo < hi) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (profile lo hi hlo hhi l).posted x = if x ≤ l then lo else hi := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (profile lo hi hlo hhi l).posted_isLeast hx
  split_ifs with hxl
  · refine le_antisymm (h3 ⟨hlo, by rwa [supply_of_mem le_rfl h]⟩) (not_lt.1 fun h4 ↦ ?_)
    rw [supply_of_lt h h4] at h2
    exact absurd h2 (not_le.2 hx.1)
  · refine le_antisymm (h3 ⟨hhi, by rw [supply_of_le h le_rfl]; exact hx.2⟩) (not_lt.1 fun h4 ↦ ?_)
    refine hxl (h2.trans ?_)
    rw [← supply_of_mem (hlo := hlo) (hhi := hhi) (l := l) le_rfl h]
    rcases le_total ((profile lo hi hlo hhi l).posted x) lo with h5 | h5
    · exact (profile lo hi hlo hhi l).supply_mono h5
    · rw [supply_of_mem h5 h4, supply_of_mem le_rfl h]

/-- A good with zero resale value, feasible asks in `[0,2]` and inverse demand slope `-1`. -/
def good : Good where
  k := 0
  abar := 2
  κ := 1
  b := 1
  B := 1
  k_nonneg := le_rfl
  κ_pos := one_pos
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar := by norm_num

lemma mem_good {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2) : y ∈ good.A := ⟨h0, h2⟩

/-- The demand curve `v(x) = 2 - x`. -/
def curve : DemandCurve good := DemandCurve.linear 1 1 (by simp [good]) (by simp [good])

lemma curve_apply {x : ℝ} (hx : 0 < x) : curve x = 2 - x := by
  unfold curve; rw [DemandCurve.linear_apply hx]; ring

lemma curve_clearing : curve.clearing = 1 := by
  change curve 1 = 1; rw [curve_apply one_pos]; norm_num

lemma curve_demand {y : ℝ} (h0 : 0 ≤ y) (h2 : y < 2) : curve.demand y = 2 - y := by
  unfold curve
  rw [DemandCurve.demand_linear (show good.k ≤ y from h0) (by linarith)]
  ring

/-- **Section 2.3.** For equal masses at `1.20` and `1.30`, the lower ask sells in full and has a
queue of volume `0.30`. Sellers at the upper ask sell two fifths of a unit apiece, accounting for
the remaining `0.20` units traded. Their queue is empty. -/
theorem half_half (a : AskProfile good)
    (ha : a = profile 1.2 1.3 (mem_good (by norm_num) (by norm_num))
      (mem_good (by norm_num) (by norm_num)) ⟨1 / 2, by norm_num, by norm_num⟩) :
    curve.clearing = 1 ∧ marginalValue a.posted curve = 1.3 ∧ sales a.posted curve = 0.7 ∧
      share 1.2 a.posted curve = 1 ∧ turnedAway 1.2 a.posted curve = 0.3 ∧
      sales a.posted curve - a.posted.supply 1.2 = 0.2 ∧
      share 1.3 a.posted curve = 2 / 5 ∧ turnedAway 1.3 a.posted curve = 0 := by
  have hlt : (1.2 : ℝ) < 1.3 := by norm_num
  have hP : ∀ x ∈ Ioc (0 : ℝ) 1, a.posted x = if x ≤ 1 / 2 then 1.2 else 1.3 := fun x hx ↦ by
    rw [ha]; exact posted_apply hlt hx
  have hs1 : a.posted.supply 1.2 = 1 / 2 := by
    rw [a.supply_posted, ha]; exact supply_of_mem le_rfl hlt
  have hs2 : a.posted.supply 1.3 = 1 := by
    rw [a.supply_posted, ha]; exact supply_of_le hlt le_rfl
  have hs3 : a.posted.supplyBelow 1.3 = 1 / 2 := by
    refine le_antisymm (a.posted.supplyBelow_le (by norm_num) fun x hx ↦ ?_) ?_
    · rw [hP x ⟨by linarith [hx.1], hx.2⟩, ite_eq_right (not_le.2 hx.1)]
    · rw [← hs1]; exact a.posted.supply_le_supplyBelow hlt
  have hsales : sales a.posted curve = 0.7 := by
    have h1 : (0.7 : ℝ) ≤ sales a.posted curve := by
      rw [le_sales_iff ⟨by norm_num, by norm_num⟩, hP _ ⟨by norm_num, by norm_num⟩,
        curve_apply (by norm_num)]
      norm_num
    refine le_antisymm ?_ h1
    have h2 : sales a.posted curve ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, sales_le_one _ _⟩
    have h3 := (le_sales_iff h2).1 le_rfl
    rw [hP _ h2, curve_apply h2.1, ite_eq_right (by norm_num; linarith)] at h3
    linarith
  have hm : marginalValue a.posted curve = 1.3 := by
    rw [marginalValue_eq_of_pos (by rw [hsales]; norm_num), hsales, curve_apply (by norm_num)]
    norm_num
  refine ⟨curve_clearing, hm, hsales, share_of_lt (by rw [hm]; exact hlt), ?_, ?_, ?_, ?_⟩
  · unfold turnedAway
    rw [curve_demand (by norm_num) (by norm_num), hs1]; norm_num
  · rw [hsales, hs1]; norm_num
  · rw [share_of_eq hm.symm]
    unfold tieShare
    rw [hm, hs2, hs3, hsales]; norm_num
  · unfold turnedAway
    rw [curve_demand (by norm_num) (by norm_num), hs2]; norm_num

/-- **The example after Lemma 5**. The demand curve is `v(x) = 2 - x`. A share `1/2 + ε` of firms
asks `1 - ε`, where `0 < ε < 1/2`, and the rest ask `1`. Each cheaper firm turns away `1/2` whatever
`ε` is. All units are sold, and the marginal value is `1`, so that the cheaper firms could have
asked only `ε` more. -/
theorem many_turned_away {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (a : AskProfile good)
    (ha : a = profile (1 - ε) 1 (mem_good (by linarith [hε.2]) (by linarith [hε.1]))
      (mem_good (by norm_num) (by norm_num)) ⟨1 / 2 + ε, by linarith [hε.1], by linarith [hε.2]⟩) :
    turnedAway (1 - ε) a.posted curve = 1 / 2 ∧ sales a.posted curve = 1 ∧
      marginalValue a.posted curve = 1 ∧
      ∀ y, share y a.posted curve = if y ≤ (1 - ε) + ε then 1 else 0 := by
  have hlt : 1 - ε < 1 := by linarith [hε.1]
  have hP : ∀ x ∈ Ioc (0 : ℝ) 1, a.posted x = if x ≤ 1 / 2 + ε then 1 - ε else 1 := fun x hx ↦ by
    rw [ha]; exact posted_apply hlt hx
  have hs1 : a.posted.supply (1 - ε) = 1 / 2 + ε := by
    rw [a.supply_posted, ha]; exact supply_of_mem le_rfl hlt
  have hsales : sales a.posted curve = 1 := by
    refine le_antisymm (sales_le_one _ _) ?_
    rw [le_sales_iff ⟨one_pos, le_rfl⟩, hP _ ⟨one_pos, le_rfl⟩, curve_apply one_pos,
      ite_eq_right (by linarith [hε.2])]
    norm_num
  refine ⟨?_, hsales, by rw [marginalValue_eq_clearing hsales, curve_clearing], fun y ↦ ?_⟩
  · unfold turnedAway
    rw [curve_demand (by linarith [hε.2]) (by linarith [hε.1]), hs1, max_eq_left] <;> linarith
  · rw [share_of_sales_eq_one _ _ hsales, curve_clearing, sub_add_cancel]

end TwoAsks

end PostedPrices
