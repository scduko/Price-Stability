/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Convergence

/-!
# Predicting a sale or a shortage: the statistic of Online Appendix OA.3

A seller of good `j` can try to predict two quantities: demand beyond the entire stock at its price,
and the share of the unit left with the seller. They cannot both be positive.

* `reading`: their difference `X = (F(y) + q - 1)⁺ - (1 - σ)`, **equation (OA.5)**.
* `reading_eq`: the first term is `(D(y) - 1)⁺`.
* `reading_cases`: what the statistic says on the sale, the queue and the clearing price.
* `charge`: what a seller adds to the bound for the pricing error, `(c - y)⁺ + (V + B) (1 - σ)`.
* `AskProfile.integral_abs_sub_clearing_le`: **equation (OA.8)**, the pricing error of a market is
  at most the average charge.
* `charge_eq_zero`: the charge is zero if the statistic is zero.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

/-- **Equation (OA.5)**: demand beyond the entire stock at the price `y`, minus the fraction of the
seller's unit that remains unsold, in terms of what the seller sees. -/
def reading (y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : ℝ :=
  max (P.supply y + turnedAway y P v - 1) 0 - (1 - share y P v)

/-- What a seller adds to the bound for the pricing error of its market. -/
def charge (y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : ℝ :=
  max (v.clearing - y) 0 + (g.V + g.B) * (1 - share y P v)

section Reading

variable (y : ℝ) (P : PostedPrice g) (v : DemandCurve g)

/-- The first term of the statistic is demand beyond the entire stock. -/
lemma reading_eq : reading y P v = max (v.demand y - 1) 0 - (1 - share y P v) := by
  have h1 := P.supply_le_one y
  have h2 : max (P.supply y + turnedAway y P v - 1) 0 = max (v.demand y - 1) 0 := by
    unfold turnedAway
    rcases max_cases (v.demand y - P.supply y) 0 with h | h <;> rw [h.1]
    · congr 1; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  unfold reading
  rw [h2]

variable {y} (hy : y ∈ g.A)
include hy

/-- If demand exceeds the entire stock, the seller sells its unit. The two quantities in the
statistic cannot both be positive. -/
lemma share_eq_one_of_one_lt_demand (h : 1 < v.demand y) : share y P v = 1 :=
  share_of_lt (((demand_sub_one_pos_iff v hy).1 (by linarith)).trans_le
    (clearing_le_marginalValue P v))

lemma clearing_le_of_demand_le_one (h : v.demand y ≤ 1) : v.clearing ≤ y := by
  by_contra hcon
  have := (demand_sub_one_pos_iff v hy).2 (not_le.1 hcon)
  linarith

/-- What the statistic says. If it is positive, the unit is sold and the statistic is demand beyond
the entire stock. If it is negative, minus the statistic is the fraction unsold and nobody is turned
away. If it is zero, the unit is sold and the clearing price does not exceed the ask. -/
theorem reading_cases :
    (0 < reading y P v ∧ share y P v = 1 ∧ v.demand y = 1 + reading y P v ∧
        turnedAway y P v = 1 + reading y P v - P.supply y) ∨
      (reading y P v < 0 ∧ share y P v = 1 + reading y P v ∧ turnedAway y P v = 0 ∧
        v.clearing ≤ y ∧ marginalValue P v ≤ y) ∨
      (reading y P v = 0 ∧ share y P v = 1 ∧ v.clearing ≤ y) := by
  have h1 := P.supply_le_one y
  have h2 := share_le_one P v y
  rw [reading_eq]
  rcases lt_or_ge 1 (v.demand y) with h | h
  · left
    have h3 := share_eq_one_of_one_lt_demand P v hy h
    rw [h3, max_eq_left (by linarith)]
    refine ⟨by linarith, rfl, by ring, ?_⟩
    unfold turnedAway
    rw [max_eq_left (by linarith)]; ring
  · right
    have h3 := clearing_le_of_demand_le_one v hy h
    rw [max_eq_right (by linarith)]
    rcases h2.lt_or_eq with h4 | h4
    · have h5 : marginalValue P v ≤ y := by
        by_contra hcon
        exact h4.ne (share_of_lt (not_le.1 hcon))
      exact Or.inl ⟨by linarith, by ring, (turnedAway_eq_zero_iff P v hy).2 h5, h3, h5⟩
    · exact Or.inr ⟨by linarith, h4, h3⟩

omit hy in
lemma neg_one_le_reading : -1 ≤ reading y P v := by
  rw [reading_eq]
  linarith [le_max_right (v.demand y - 1) 0, share_nonneg P v y]

lemma reading_le : reading y P v ≤ g.V / g.b := by
  rw [reading_eq]
  have h1 := v.demand_le hy.1
  have h2 : 0 ≤ g.V / g.b := div_nonneg g.V_pos.le g.b_pos.le
  have h3 : max (v.demand y - 1) 0 ≤ g.V / g.b := max_le (by linarith) h2
  linarith [share_le_one P v y]

lemma abs_reading_le : |reading y P v| ≤ 1 + g.V / g.b := by
  have h1 := neg_one_le_reading P v (y := y)
  have h2 := reading_le P v hy
  have h3 : 0 ≤ g.V / g.b := div_nonneg g.V_pos.le g.b_pos.le
  rw [abs_le]
  constructor <;> linarith

omit hy in
lemma charge_nonneg : 0 ≤ charge y P v :=
  add_nonneg (le_max_right _ _)
    (mul_nonneg (add_nonneg g.V_pos.le g.B_pos.le) (sub_nonneg.2 (share_le_one _ _ _)))

/-- The charge vanishes if the statistic does. -/
lemma charge_eq_zero (h : reading y P v = 0) : charge y P v = 0 := by
  rcases reading_cases P v hy with h1 | h1 | h1
  · exact absurd h h1.1.ne'
  · exact absurd h h1.1.ne
  · unfold charge
    rw [h1.2.1, max_eq_right (by linarith [h1.2.2])]; ring

lemma clearing_sub_le_V : v.clearing - y ≤ g.V := by
  have := v.clearing_mem_A.2
  unfold Good.V
  linarith [hy.1]

lemma charge_le : charge y P v ≤ 2 * g.V + g.B := by
  have h1 : max (v.clearing - y) 0 ≤ g.V := max_le (clearing_sub_le_V v hy) g.V_pos.le
  have h2 : (g.V + g.B) * (1 - share y P v) ≤ (g.V + g.B) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [share_nonneg P v y])
      (add_nonneg g.V_pos.le g.B_pos.le)
  unfold charge
  linarith

end Reading

section Measurability

variable {α : Type*} [MeasurableSpace α] {y : α → ℝ} {P : α → PostedPrice g} {v : α → DemandCurve g}

lemma measurable_reading (hy : Measurable y) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ reading (y a) (P a) (v a) :=
  (((measurable_supply hP hy).add (measurable_turnedAway hy hP hv)).sub_const 1).max
    measurable_const
    |>.sub (measurable_const.sub (measurable_share hy hP hv))

lemma measurable_charge (hy : Measurable y) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ charge (y a) (P a) (v a) :=
  ((((DemandCurve.measurable_eval 1).comp hv).sub hy).max measurable_const).add
    ((measurable_const.sub (measurable_share hy hP hv)).const_mul _)

end Measurability

namespace AskProfile

variable (a : AskProfile g) (v : DemandCurve g)

lemma integrable_charge : Integrable (fun i ↦ charge (a i) a.posted v) volume := by
  have h1 : AEMeasurable (fun i ↦ charge (a i) a.posted v) volume :=
    (((measurable_const.sub measurable_id).max measurable_const).add ((measurable_const.sub
      (measurable_share measurable_id (measurable_const (a := a.posted))
        (measurable_const (a := v)))).const_mul (g.V + g.B))).comp_aemeasurable a.aemeasurable
  refine Integrable.of_bound h1.aestronglyMeasurable (2 * g.V + g.B)
    (Eventually.of_forall fun i ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (charge_nonneg _ _)]
  exact charge_le _ _ (a.mem i)

/-- **Equation (OA.8)**: the pricing error of a market is at most the average charge of its
sellers. -/
theorem integral_abs_sub_clearing_le :
    ∫ x in Ioc (0 : ℝ) 1, |a.posted x - v.clearing| ≤ ∫ i : Firm, charge (a i) a.posted v := by
  rw [a.integral_posted (f := fun y ↦ |y - v.clearing|) (by fun_prop)]
  set m := marginalValue a.posted v with hm
  have hσ := a.integrable_share a.posted v
  have h1 : v.clearing ≤ m := clearing_le_marginalValue _ _
  have h2 : m - v.clearing ≤ g.B * (1 - sales a.posted v) := marginalValue_sub_clearing_le _ _
  have h3 : ∀ i, |a i - v.clearing| ≤ max (v.clearing - a i) 0 +
      g.V * (1 - share (a i) a.posted v) + (m - v.clearing) := by
    intro i
    have h4 := share_le_one a.posted v (a i)
    have h5 := mul_nonneg g.V_pos.le (sub_nonneg.2 h4)
    rcases le_or_gt (a i) v.clearing with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      rcases le_or_gt (a i) m with h6 | h6
      · linarith
      · rw [share_of_gt h6]
        have h7 := (a.mem i).2
        have h8 := (marginalValue_mem_A a.posted v).1
        have h9 : a i - m ≤ g.V := by unfold Good.V; rw [hm]; linarith
        linarith
  have i1 : Integrable (fun i ↦ max (v.clearing - a i) 0) volume := by
    refine Integrable.of_bound (((measurable_const.sub measurable_id).max
      measurable_const).comp_aemeasurable a.aemeasurable).aestronglyMeasurable g.V
      (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (clearing_sub_le_V v (a.mem i)) g.V_pos.le
  have i2 : Integrable (fun i ↦ g.V * (1 - share (a i) a.posted v)) volume :=
    ((integrable_const 1).sub hσ).const_mul _
  have i12 : Integrable (fun i ↦ max (v.clearing - a i) 0 +
      g.V * (1 - share (a i) a.posted v)) volume := i1.add i2
  have i4 : Integrable (fun i ↦ (g.V + g.B) * (1 - share (a i) a.posted v)) volume :=
    ((integrable_const 1).sub hσ).const_mul _
  have i3 : Integrable (fun i ↦ |a i - v.clearing|) volume := by
    refine Integrable.of_bound (((measurable_id.sub measurable_const).abs).comp_aemeasurable
      a.aemeasurable).aestronglyMeasurable g.V (Eventually.of_forall fun i ↦ ?_)
    have h4 := v.clearing_mem_A
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_le]
    unfold Good.V
    constructor <;> linarith [(a.mem i).1, (a.mem i).2, h4.1, h4.2]
  calc ∫ i, |a i - v.clearing| ≤ ∫ i, (max (v.clearing - a i) 0 +
        g.V * (1 - share (a i) a.posted v) + (m - v.clearing)) :=
      integral_mono i3 (i12.add (integrable_const _)) h3
    _ = (∫ i, max (v.clearing - a i) 0) + g.V * (1 - sales a.posted v) + (m - v.clearing) := by
      rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
        integral_sub (integrable_const _) hσ, a.integral_share]
      simp
    _ ≤ (∫ i, max (v.clearing - a i) 0) + (g.V + g.B) * (1 - sales a.posted v) := by linarith
    _ = ∫ i, charge (a i) a.posted v := by
      unfold charge
      rw [integral_add i1 i4, integral_const_mul,
        integral_sub (integrable_const _) hσ, a.integral_share]
      simp

end AskProfile

end PostedPrices
