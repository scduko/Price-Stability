/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Errors

/-!
# Bounding a safe price increase from the observed queue (Section 4.1)

The bound on a profitable price increase accounts for two changes in the queue. A higher ask
reduces demand and moves competing offers ahead of the seller in the order of service.

* `safeIncrease y P v`: the number `L(y)` of equation (14) of the paper, the least upper bound of
  the increases `r` of the ask `y` for which the queue covers both deductions, with `r / b` for the
  fall in demand. It depends on the demand curve only through the queue (`safeIncrease_congr`), so a
  firm can compute it.
* **Lemma 4.** `mul_sub_le_safeIncrease` and `safeIncrease_le` bound `L(y)` from below by
  `(b / B) (m - y)⁺` and from above by `(m - y)⁺`. By `share_add_eq_one`, raising the ask by
  a positive amount strictly below this threshold preserves a full sale.
* `sub_le_of_turnedAway_eq`: if two demand curves lead to an identical positive turnaway volume
  under a common posted schedule, the larger gain is bounded above by `B / b` times the
  smaller.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

/-- The increases `r` of the ask `y` that pass the test: the queue at `y` exceeds the units on offer
at prices in `(y, y + r]` plus the most by which demand can fall if the price rises by `r`. -/
def safeSet (y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : Set ℝ :=
  {r | 0 < r ∧ y + r ∈ g.A ∧ P.supply (y + r) - P.supply y + r / g.b < turnedAway y P v}

/-- The least upper bound `L(y)` of the increases of the ask `y` that a firm knows to be safe. It is
zero if there are none. -/
def safeIncrease (y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : ℝ := sSup (safeSet y P v)

/-- A firm that sees posted prices and its queue can compute `L(y)`. -/
lemma safeIncrease_congr {y : ℝ} {P : PostedPrice g} {v w : DemandCurve g}
    (h : turnedAway y P v = turnedAway y P w) :
    safeIncrease y P v = safeIncrease y P w := by
  unfold safeIncrease safeSet; rw [h]

/-- The test becomes stricter as `r` increases. -/
lemma mem_safeSet_of_le {y r r' : ℝ} (hy : y ∈ g.A) {P : PostedPrice g} {v : DemandCurve g}
    (h : r ∈ safeSet y P v) (h0 : 0 < r')
    (hr : r' ≤ r) : r' ∈ safeSet y P v := by
  obtain ⟨_, h2, h3⟩ := h
  refine ⟨h0, ⟨by linarith [hy.1], by linarith [h2.2]⟩, lt_of_le_of_lt ?_ h3⟩
  have h4 := P.supply_mono (show y + r' ≤ y + r by linarith)
  have h5 := div_le_div_of_nonneg_right hr g.b_pos.le
  linarith

variable {y : ℝ} {P : PostedPrice g} {v : DemandCurve g}

private lemma turnedAway_eq_of_lt (h : P.supply y < v.demand y) :
    turnedAway y P v = v.demand y - P.supply y :=
  max_eq_left (sub_pos.2 h).le

/-- No increase to the marginal value or beyond it passes the test. -/
lemma lt_of_mem_safeSet (hy : y ∈ g.A) {r : ℝ} (hr : r ∈ safeSet y P v) :
    r < marginalValue P v - y := by
  obtain ⟨h1, h2, h3⟩ := hr
  have hq : 0 < turnedAway y P v := by
    have h4 := P.supply_mono (show y ≤ y + r by linarith)
    have h5 := div_pos h1 g.b_pos
    linarith
  obtain ⟨hx, hF, hl, _⟩ := sub_mem_Icc_of_lt_marginalValue hy ((turnedAway_pos_iff P v hy).1 hq)
  by_contra hcon
  have hcon := not_lt.1 hcon
  rw [turnedAway_eq_of_lt hF] at h3
  have h4 : sales P v ≤ P.supply (y + r) :=
    (sales_le_supply_marginalValue P v).trans (P.supply_mono (by linarith))
  have h5 : v.demand y - sales P v ≤ r / g.b := (le_div_iff₀' g.b_pos).2 (hl.trans hcon)
  linarith

/-- Every increase by less than `(b / B) (m - y)` passes the test. -/
lemma mem_safeSet_of_lt (hy : y ∈ g.A) {r : ℝ} (h0 : 0 < r)
    (hr : r < g.b / g.B * (marginalValue P v - y)) : r ∈ safeSet y P v := by
  have hbB : 0 < g.b / g.B := div_pos g.b_pos g.B_pos
  have hm : 0 < marginalValue P v - y := (mul_pos_iff_of_pos_left hbB).1 (h0.trans hr)
  obtain ⟨hx, hF, _, hu⟩ := sub_mem_Icc_of_lt_marginalValue hy (sub_pos.1 hm)
  have hr1 : r < marginalValue P v - y :=
    hr.trans_le (mul_le_of_le_one_left hm.le ((div_le_one g.B_pos).2 g.b_le_B))
  refine ⟨h0, ⟨by linarith [hy.1], by linarith [marginalValue_le_abar P v]⟩, ?_⟩
  rw [turnedAway_eq_of_lt hF]
  have h1 : P.supply (y + r) ≤ sales P v := supply_le_sales P v (by linarith)
  have h2 : r / g.b < v.demand y - sales P v := by
    rw [div_lt_iff₀' g.b_pos]
    refine hr.trans_le ((mul_le_mul_of_nonneg_left hu hbB.le).trans (le_of_eq ?_))
    field_simp [g.B_pos.ne']
  linarith

lemma bddAbove_safeSet (hy : y ∈ g.A) : BddAbove (safeSet y P v) :=
  ⟨_, fun _ hr ↦ (lt_of_mem_safeSet hy hr).le⟩

lemma safeIncrease_nonneg : 0 ≤ safeIncrease y P v := Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- **Lemma 4**, upper bound: `L(y) ≤ (m - y)⁺`. -/
theorem safeIncrease_le (hy : y ∈ g.A) : safeIncrease y P v ≤ max (marginalValue P v - y) 0 :=
  Real.sSup_le (fun _ hr ↦ (lt_of_mem_safeSet hy hr).le.trans (le_max_left _ _)) (le_max_right _ _)

/-- **Lemma 4**, lower bound: `(b / B) (m - y)⁺ ≤ L(y)`. -/
theorem mul_sub_le_safeIncrease (hy : y ∈ g.A) : g.b / g.B * max (marginalValue P v - y) 0 ≤
    safeIncrease y P v := by
  rcases le_or_gt (marginalValue P v - y) 0 with h | h
  · rw [max_eq_right h, mul_zero]; exact safeIncrease_nonneg
  · rw [max_eq_left h.le]
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases le_or_gt r 0 with h0 | h0
    · exact h0.trans safeIncrease_nonneg
    · exact le_csSup (bddAbove_safeSet hy) (mem_safeSet_of_lt hy h0 hr)

/-- Every increase that is smaller than `L(y)` passes the test. -/
lemma mem_safeSet_of_lt_safeIncrease (hy : y ∈ g.A) {r : ℝ} (h0 : 0 < r)
    (hr : r < safeIncrease y P v) : r ∈ safeSet y P v := by
  have hne : (safeSet y P v).Nonempty := by
    by_contra h
    rw [safeIncrease, not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hr
    exact absurd h0 hr.not_gt
  obtain ⟨r', hr', h1⟩ := exists_lt_of_lt_csSup hne hr
  exact mem_safeSet_of_le hy hr' h0 h1.le

/-- **Lemma 4.** At any strictly positive increment below `L(y)`, the new ask still sells a full
unit. -/
theorem share_add_eq_one (hy : y ∈ g.A) {r : ℝ} (h0 : 0 < r) (hr : r < safeIncrease y P v) :
    share (y + r) P v = 1 := by
  have h := lt_of_mem_safeSet hy (mem_safeSet_of_lt_safeIncrease hy h0 hr)
  exact share_of_lt (by linarith)

/-- There is a safe increase if and only if the firm turns somebody away. -/
theorem safeIncrease_pos_iff (hy : y ∈ g.A) : 0 < safeIncrease y P v ↔ 0 < turnedAway y P v := by
  rw [turnedAway_pos_iff P v hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.trans_le (safeIncrease_le hy)
    rcases lt_max_iff.1 h1 with h2 | h2
    exacts [sub_pos.1 h2, absurd h2 (lt_irrefl _)]
  · refine lt_of_lt_of_le ?_ (mul_sub_le_safeIncrease hy)
    exact mul_pos (div_pos g.b_pos g.B_pos) (lt_max_of_lt_left (sub_pos.2 h))

/-- If two demand curves lead to the same queue at the same posted prices, the possible gains
`m - y` differ at most by the factor `B / b`. -/
theorem sub_le_of_turnedAway_eq (hy : y ∈ g.A) {w : DemandCurve g}
    (h : turnedAway y P v = turnedAway y P w) :
    max (marginalValue P v - y) 0 ≤ g.B / g.b * max (marginalValue P w - y) 0 := by
  have h1 := (mul_sub_le_safeIncrease (P := P) (v := v) hy).trans
    ((safeIncrease_congr h).le.trans (safeIncrease_le (P := P) (v := w) hy))
  rw [div_mul_eq_mul_div, div_le_iff₀ g.B_pos] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ g.b_pos]
  linarith

end PostedPrices
