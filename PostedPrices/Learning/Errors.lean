/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Firm
public import PostedPrices.Learning.Regret

/-!
# A seller's ask, marginal value and unsold quantity

The deviation bound (Lemma 2) controls the unsold fraction (Lemma 3) and the gap between
the ask and marginal value when the whole unit sells (Lemma 5). With observed posted prices
and turnaways, `marginalValue_sub_le` compares marginal values across states that yield the
same observation. Lemma 4 is in `CompetitiveEquilibriumStability.Reports.SafeIncrease`.

Theorem 3(i) bounds the cumulative absolute gap between a seller's ask and marginal value by
a constant times the seller's surprise. The aggregate pricing error `Γ` instead uses the
market-clearing price. For a near-optimal rule the bounds also account for the tolerance
`δ t` after histories of length `t`. Exact optimality corresponds to `δ = 0`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

/-! ### Demand curves through one point -/

/-- If a seller asks less than the marginal value `m`, demand `d` at its ask exceeds sales `x`,
and `b (d - x) ≤ m - y ≤ B (d - x)`. -/
lemma sub_mem_Icc_of_lt_marginalValue {y : ℝ} (hy : y ∈ g.A) {P : PostedPrice g} {v : DemandCurve g}
    (hm : y < marginalValue P v) :
    sales P v < v.demand y ∧ P.supply y < v.demand y ∧
      marginalValue P v - y ∈ Icc (g.b * (v.demand y - sales P v))
      (g.B * (v.demand y - sales P v)) := by
  set d := v.demand y with hd
  have hF : P.supply y < d := by
    have h := (turnedAway_pos_iff P v hy).2 hm
    unfold turnedAway at h
    rcases lt_max_iff.1 h with h | h
    exacts [sub_pos.1 h, absurd h (lt_irrefl _)]
  have hd0 : 0 < d := (P.supply_nonneg y).trans_lt hF
  have hvd : v d = y := v.apply_demand hy.1 hd0
  have hx : sales P v < d := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    rw [marginalValue_eq_of_pos (hd0.trans_le hcon)] at hm
    exact absurd (v.le_of_le hd0 hcon) (by rw [hvd]; exact not_le.2 hm)
  have hA : ∀ x, sales P v < x → x < d → v x ∈ g.A := fun x hx1 hx2 ↦
    ⟨hy.1.trans (hvd ▸ v.le_of_le ((sales_nonneg P v).trans_lt hx1) hx2.le),
      (apply_le_marginalValue hx1).trans (marginalValue_le_abar P v)⟩
  refine ⟨hx, hF, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx1, hx2⟩ :=
      exists_between
        (lt_min hx (show sales P v < sales P v + ε / g.b by linarith [div_pos hε g.b_pos]))
    have hx3 := hx2.trans_le (min_le_left _ _)
    have h := (v.slope ((sales_nonneg P v).trans_lt hx1) hx3.le (hA x hx1 hx3) (hvd ▸ hy)).1
    have h3 := apply_le_marginalValue (v := (v : ValueCurve)) hx1
    have h4 := mul_le_mul_of_nonneg_left (hx2.trans_le (min_le_right _ _)).le g.b_pos.le
    rw [mul_add, mul_div_cancel₀ _ g.b_pos.ne'] at h4
    rw [hvd] at h
    linarith
  · have : marginalValue P v ≤ y + g.B * (d - sales P v) := by
      refine marginalValue_le_of_forall hx fun x hx1 hx2 ↦ ?_
      have h := (v.slope ((sales_nonneg P v).trans_lt hx1) hx2.le (hA x hx1 hx2) (hvd ▸ hy)).2
      have h' := mul_le_mul_of_nonneg_left (sub_le_sub_left hx1.le d) g.B_pos.le
      rw [hvd] at h; linarith
    linarith

/-- If two demand curves have the same demand at the price `y`, and this demand exceeds the supply
at prices up to `y`, then the distances of the marginal values from `y` differ at most by the factor
`B / b`. -/
theorem marginalValue_sub_le (P : PostedPrice g) (v w : DemandCurve g) {y : ℝ} (hy : y ∈ g.A)
    (hd : v.demand y = w.demand y) (hF : P.supply y < v.demand y) :
    0 < marginalValue P v - y ∧
      marginalValue P v - y ≤ g.B / g.b * (marginalValue P w - y) := by
  have hv : y < marginalValue P v := by
    rw [← turnedAway_pos_iff P v hy]; exact lt_max_of_lt_left (sub_pos.2 hF)
  have hw : y < marginalValue P w := by
    rw [← turnedAway_pos_iff P w hy]; exact lt_max_of_lt_left (sub_pos.2 (hd ▸ hF))
  refine ⟨sub_pos.2 hv, ?_⟩
  rcases le_or_gt (marginalValue P v) (marginalValue P w) with hle | hlt
  · calc marginalValue P v - y ≤ 1 * (marginalValue P w - y) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right g.one_le_B_div_b (by linarith)
  -- the curve with the higher marginal value has the higher sales
  have hx : sales P w ≤ sales P v := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have hw0 : 0 < sales P w := (sales_nonneg P v).trans_lt hcon
    refine absurd (marginalValue_le_of_forall hcon fun x hx1 hx2 ↦ ?_) (not_le.2 hlt)
    have hx0 : 0 < x := (sales_nonneg P v).trans_lt hx1
    have hx3 : x ≤ 1 := hx2.le.trans (sales_le_one P w)
    calc v x ≤ P x := ((sales_lt_iff ⟨hx0, hx3⟩).1 hx1).le
      _ ≤ P (sales P w) := P.mono hx2.le
      _ ≤ w (sales P w) := (le_sales_iff ⟨hw0, sales_le_one P w⟩).1 le_rfl
      _ = marginalValue P w := (marginalValue_eq_of_pos hw0).symm
  have h1 := (sub_mem_Icc_of_lt_marginalValue hy hv).2.2.2
  have h2 := (sub_mem_Icc_of_lt_marginalValue hy hw).2.2.1
  rw [← hd] at h2
  calc marginalValue P v - y ≤ g.B * (v.demand y - sales P v) := h1
    _ ≤ g.B * (v.demand y - sales P w) := mul_le_mul_of_nonneg_left (by linarith) g.B_pos.le
    _ = g.B / g.b * (g.b * (v.demand y - sales P w)) := by field_simp [g.b_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_pos g.B_pos g.b_pos).le

namespace View

variable {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {V : View g Ω Obs} {β : ℝ}

/-! ### What the observations show -/

variable (V)

/-- The fraction sold at ask `a` in period `t`. -/
def sold (t : ℕ) (a : ℝ) (ω : Ω) : ℝ := share a (V.cond t ω).1 (V.cond t ω).2

/-- The volume of turnaways at ask `a` in period `t`. -/
def away (t : ℕ) (a : ℝ) (ω : Ω) : ℝ := turnedAway a (V.cond t ω).1 (V.cond t ω).2

/-- The marginal value in period `t`. -/
def marginal (t : ℕ) (ω : Ω) : ℝ := marginalValue (V.cond t ω).1 (V.cond t ω).2

/-- Given the ask, the observation determines the seller's own sales. -/
def SeesSales : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' →
  V.sold t a ω = V.sold t a ω'

/-- Given the ask, the observation determines the posted prices of the seller's good. -/
def SeesPrices : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' →
  (V.cond t ω).1 = (V.cond t ω').1

/-- Given the ask, the observation determines the volume of turnaways. -/
def SeesAway : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' →
  V.away t a ω = V.away t a ω'

/-- Given the ask, the observation determines whether turnaways are positive. -/
def SeesWhetherAway : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' →
  (0 < V.away t a ω ↔ 0 < V.away t a ω')

/-! ### Surprise -/

/-- The seller's doubt `e_i^t` is the conditional probability assigned to observations other
than the one realised in period `t`. It is one after a history of probability zero. -/
def doubt (μ : Measure Ω) (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) : ℝ :=
  V.problem.doubt μ φ ω t

lemma doubt_eq (μ : Measure Ω) (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.doubt μ φ ω t = 1 - (μ[|V.event φ (V.hist φ ω t)]).real
      {ω' | V.see t (φ (V.hist φ ω t)) ω' = V.see t (φ (V.hist φ ω t)) ω} := rfl

attribute [eqns doubt_eq] doubt

/-- The seller's surprise `S_i^T = ln (1 / Q_i(h_i^T))` before period `T`, infinite for a
history of probability zero. -/
def surprise (μ : Measure Ω) (φ : PricingRule g Obs) (ω : Ω) (T : ℕ) : ℝ≥0∞ :=
  V.problem.surprise μ φ ω T

lemma surprise_eq (μ : Measure Ω) (φ : PricingRule g Obs) (ω : Ω) (T : ℕ) :
    V.surprise μ φ ω T = if μ (V.event φ (V.hist φ ω T)) = 0 then ⊤
      else ENNReal.ofReal (Real.log (1 / μ.real (V.event φ (V.hist φ ω T)))) := rfl

attribute [eqns surprise_eq] surprise

variable {V}

lemma doubt_nonneg {μ : Measure Ω} (φ : PricingRule g Obs) (ω : Ω)
    (t : ℕ) : 0 ≤ V.doubt μ φ ω t := RepeatedProblem.doubt_nonneg (D := V.problem) φ ω t

lemma doubt_le_one {μ : Measure Ω} (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.doubt μ φ ω t ≤ 1 := RepeatedProblem.doubt_le_one (D := V.problem) φ ω t

/-- Each state belongs to the event corresponding to the history it generates. -/
lemma mem_event_hist (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) : ω ∈ V.event φ (V.hist φ ω t) :=
  RepeatedProblem.mem_event_hist (D := V.problem) φ ω t

lemma event_hist_succ (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.event φ (V.hist φ ω (t + 1)) = V.event φ (V.hist φ ω t) ∩
      {ω' | V.see t (φ (V.hist φ ω t)) ω' = V.see t (φ (V.hist φ ω t)) ω} :=
  RepeatedProblem.event_hist_succ (D := V.problem) φ ω t

lemma event_hist_antitone (φ : PricingRule g Obs) (ω : Ω) :
    Antitone fun t ↦ V.event φ (V.hist φ ω t) :=
  RepeatedProblem.event_hist_antitone (D := V.problem) φ ω

lemma measure_event_ne_zero_of_le {μ : Measure Ω} {φ : PricingRule g Obs} {ω : Ω} {s t : ℕ}
    (hst : s ≤ t) (h : μ (V.event φ (V.hist φ ω t)) ≠ 0) : μ (V.event φ (V.hist φ ω s)) ≠ 0 :=
  RepeatedProblem.measure_event_ne_zero_of_le (D := V.problem) hst h

variable [MeasurableSingletonClass Obs]

lemma measurableSet_see_eq (t : ℕ) (a : ℝ) (o : Obs) : MeasurableSet {ω | V.see t a ω = o} :=
  RepeatedProblem.measurableSet_see_eq (D := V.problem) t a o

lemma measureReal_event_succ (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : PricingRule g Obs)
    (ω : Ω) (t : ℕ) : μ.real (V.event φ (V.hist φ ω (t + 1))) =
      μ.real (V.event φ (V.hist φ ω t)) * (1 - V.doubt μ φ ω t) :=
  RepeatedProblem.measureReal_event_succ (D := V.problem) μ φ ω t

lemma doubt_lt_one {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : PricingRule g Obs} {ω : Ω}
    {t : ℕ} (h : μ (V.event φ (V.hist φ ω (t + 1))) ≠ 0) : V.doubt μ φ ω t < 1 :=
  RepeatedProblem.doubt_lt_one (D := V.problem) h

/-- Equation (10): surprise adds up over periods. -/
theorem log_eq_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : PricingRule g Obs) (ω : Ω)
    (T : ℕ) (h : μ (V.event φ (V.hist φ ω T)) ≠ 0) :
    Real.log (1 / μ.real (V.event φ (V.hist φ ω T))) =
      ∑ t ∈ Finset.range T, Real.log (1 / (1 - V.doubt μ φ ω t)) :=
  RepeatedProblem.log_eq_sum (D := V.problem) μ φ ω T h

omit [MeasurableSingletonClass Obs] in
lemma log_nonneg_event (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : PricingRule g Obs)
    (h : List (ℝ × Obs)) : 0 ≤ Real.log (1 / μ.real (V.event φ h)) :=
  RepeatedProblem.log_nonneg_event (D := V.problem) μ φ h

/-- In equation (10), cumulative doubt up to a positive-probability history is bounded by its
surprise. -/
theorem sum_doubt_le_log (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : PricingRule g Obs) (ω : Ω)
    (T : ℕ) (h : μ (V.event φ (V.hist φ ω T)) ≠ 0) :
    ∑ t ∈ Finset.range T, V.doubt μ φ ω t ≤
      Real.log (1 / μ.real (V.event φ (V.hist φ ω T))) :=
  RepeatedProblem.sum_doubt_le_log (D := V.problem) μ φ ω T h

theorem sum_doubt_le_surprise (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : PricingRule g Obs)
    (ω : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, V.doubt μ φ ω t) ≤ V.surprise μ φ ω T :=
  RepeatedProblem.sum_doubt_le_surprise (D := V.problem) μ φ ω T

omit [MeasurableSingletonClass Obs] in
/-- After equation (10): if the seller gives the truth a probability of at least `ε > 0`, its
surprise is at most `ln (1 / ε)`. -/
theorem surprise_le_log {μ : Measure Ω} [IsProbabilityMeasure μ] (φ : PricingRule g Obs) {ω : Ω}
    {ε : ℝ} (hε : 0 < ε) (h : ε ≤ μ.real {ω}) (T : ℕ) :
    V.surprise μ φ ω T ≤ ENNReal.ofReal (Real.log (1 / ε)) :=
  RepeatedProblem.surprise_le_log (D := V.problem) φ hε h T

omit [MeasurableSingletonClass Obs] in
lemma surprise_ne_top_iff {μ : Measure Ω} {φ : PricingRule g Obs} {ω : Ω} {T : ℕ} :
    V.surprise μ φ ω T ≠ ⊤ ↔ μ (V.event φ (V.hist φ ω T)) ≠ 0 :=
  RepeatedProblem.surprise_ne_top_iff (D := V.problem)

/-! ### Lemma 2 -/

/-- **Lemma 2** (deviations). Given a history `h` of positive probability, suppose observation
`o` has conditional probability `1 - e` under ask `φ h`. The conditional expected gain in
current profit from any alternative ask is at most `β V e / (1 - β) + δ h.length`. -/
theorem deviation (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsFiniteMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) {h : List (ℝ × Obs)}
    (hh : μ (V.event φ h) ≠ 0) (o : Obs) {e : ℝ}
    (he : (μ[|V.event φ h]).real {ω | V.see h.length (φ h) ω = o} = 1 - e) {z : ℝ} (hz : z ∈ g.A) :
    ∫ ω, (z - g.k) * V.sold h.length z ω ∂(μ[|V.event φ h]) ≤
      ∫ ω, (φ h - g.k) * V.sold h.length (φ h) ω ∂(μ[|V.event φ h]) +
        β * g.V / (1 - β) * e + δ h.length := by
  have := deviation_general hβ0 hβ1 hφ hh hz (T := fun _ ↦ o) measurable_const
    (measurableSet_see_eq _ _ _)
  rw [he, sub_sub_cancel] at this
  exact this

omit [MeasurableSingletonClass Obs] in
/-- A lower bound on expected profit for an ask that sells in full in the event `E`. -/
lemma mul_le_integral_profit {ν : Measure Ω} [IsProbabilityMeasure ν] {t : ℕ} {z : ℝ}
    (hz : z ∈ g.A) {E : Set Ω} (hE : MeasurableSet E) (h : ∀ ω ∈ E, V.sold t z ω = 1) :
    ν.real E * (z - g.k) ≤ ∫ ω, (z - g.k) * V.sold t z ω ∂ν := by
  have hw : ∀ ω ∈ E, z - g.k ≤ V.problem.profit t z ω := by
    intro ω hω
    change _ ≤ (z - g.k) * V.sold t z ω
    rw [h ω hω, mul_one]
  have hb := RepeatedProblem.le_integral_profit_of_event (ν := ν) hz hE hw
  rw [show V.problem.low = 0 from rfl, mul_zero, add_zero] at hb
  exact hb

omit [MeasurableSingletonClass Obs] in
/-- An upper bound on expected profit for an ask that sells the share `s` in the event `E`. -/
lemma integral_profit_le {ν : Measure Ω} [IsProbabilityMeasure ν] {t : ℕ} {y s : ℝ}
    (hy : y ∈ g.A) {E : Set Ω} (hE : MeasurableSet E) (h : ∀ ω ∈ E, V.sold t y ω = s) :
    ∫ ω, (y - g.k) * V.sold t y ω ∂ν ≤ ν.real E * ((y - g.k) * s) + (1 - ν.real E) * g.V := by
  have hu : ∀ ω ∈ E, V.problem.profit t y ω ≤ (y - g.k) * s := by
    intro ω hω
    change (y - g.k) * V.sold t y ω ≤ _
    rw [h ω hω]
  have hb := RepeatedProblem.integral_profit_le_of_event (ν := ν) hy hE hu
  rw [show V.problem.low + V.problem.spread = g.V from zero_add _] at hb
  exact hb

omit [MeasurableSingletonClass Obs] in
lemma margin_le_marginal (t : ℕ) (ω : Ω) : g.k + g.κ ≤ V.marginal t ω :=
  margin_le_marginalValue _ _

/-! ### Lemma 3 -/

/-- **Lemma 3** (unsold quantity). When the seller observes sales `σ`, the unsold fraction
satisfies `κ (1 - σ) ≤ V e / (1 - β) + δ t`, where `e` is the seller's doubt. -/
theorem unsold (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) (hS : V.SeesSales)
    {ω₀ : Ω} {t : ℕ} (hδ : 0 ≤ δ t) (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) :
    g.κ * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t := by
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
  have he0 : 0 ≤ e := doubt_nonneg φ ω₀ t
  have he1 : e ≤ 1 := doubt_le_one φ ω₀ t
  set s := V.sold t y ω₀ with hsd
  have hs0 : 0 ≤ s := share_nonneg _ _ _
  have hs1 : s ≤ 1 := share_le_one _ _ _
  have hsE : ∀ ω ∈ E, V.sold t y ω = s := fun ω hω ↦ hS t y hy ω ω₀ hω
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  -- equation (12)
  have key : ∀ z ∈ g.A, ∫ ω, (z - g.k) * V.sold t z ω ∂ν ≤
      (1 - e) * ((y - g.k) * s) + (g.V / (1 - β) * e + δ t) := by
    intro z hz
    have h1 := deviation (z := z) (e := e) hβ0 hβ1 hφ hh (V.see t y ω₀) (by rw [hl]; exact heE) hz
    rw [hl] at h1
    have h2 := integral_profit_le (V := V) (ν := ν) hy hE hsE
    rw [heE, sub_sub_cancel] at h2
    have h3 : e * g.V + β * g.V / (1 - β) * e = g.V / (1 - β) * e := by field_simp; ring
    linarith
  -- first comparison
  have first : g.κ ≤ (1 - e) * ((y - g.k) * s) + (g.V / (1 - β) * e + δ t) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hz : g.k + g.κ - min ε g.κ / 2 ∈ g.A := by
      have h1 : 0 < min ε g.κ := lt_min hε g.κ_pos
      have h2 : min ε g.κ ≤ g.κ := min_le_right _ _
      exact ⟨by linarith, by linarith [g.le_abar]⟩
    have h1 := key _ hz
    have h2 := mul_le_integral_profit (V := V) (ν := ν) (t := t) hz MeasurableSet.univ
      fun ω _ ↦ share_of_lt (lt_of_lt_of_le
        (by linarith [lt_min hε g.κ_pos] : g.k + g.κ - min ε g.κ / 2 < g.k + g.κ)
        (margin_le_marginal (V := V) t ω))
    rw [probReal_univ, one_mul] at h2
    have h3 : min ε g.κ ≤ ε := min_le_left _ _
    linarith
  rcases hs0.eq_or_lt with hs | hs
  · rw [← hs] at first ⊢; linarith
  rcases hs1.eq_or_lt with hs' | hs'
  · rw [hs', sub_self, mul_zero]
    have := mul_nonneg (div_pos g.V_pos hβ).le he0; linarith
  -- second comparison
  have second : (1 - s) * ((1 - e) * (y - g.k)) ≤ g.V / (1 - β) * e + δ t := by
    have hlim : (1 - e) * (y - g.k) ≤
        (1 - e) * ((y - g.k) * s) + (g.V / (1 - β) * e + δ t) := by
      rcases hy.1.eq_or_lt with hk | hk
      · have := mul_nonneg (div_pos g.V_pos hβ).le he0
        rw [← hk]; simp only [sub_self, zero_mul, mul_zero]; linarith
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have h0 : 0 < min ε (y - g.k) := lt_min hε (sub_pos.2 hk)
      have h0' : min ε (y - g.k) ≤ y - g.k := min_le_right _ _
      have hz : y - min ε (y - g.k) / 2 ∈ g.A := ⟨by linarith, by linarith [hy.2]⟩
      have h1 := key _ hz
      have h2 := mul_le_integral_profit (V := V) (ν := ν) (t := t) hz hE fun ω hω ↦ by
        have h3 : y = V.marginal t ω := eq_marginalValue_of_share
          (by have := hsE ω hω; unfold sold at this; rw [this]; exact hs)
          (by have := hsE ω hω; unfold sold at this; rw [this]; exact hs')
        exact share_of_lt (lt_of_lt_of_eq (by linarith) h3)
      rw [heE] at h2
      have h3 : min ε (y - g.k) ≤ ε := min_le_left _ _
      have h4 : (1 - e) * (min ε (y - g.k) / 2) < ε := by
        have : (1 - e) * (min ε (y - g.k) / 2) ≤ 1 * (min ε (y - g.k) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h5 : (1 - e) * (y - min ε (y - g.k) / 2 - g.k) =
        (1 - e) * (y - g.k) - (1 - e) * (min ε (y - g.k) / 2) := by ring
      linarith
    linarith
  rcases le_or_gt g.κ ((1 - e) * (y - g.k)) with hc | hc
  · have := mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hs1)
    linarith
  · have h1 : (1 - e) * ((y - g.k) * s) ≤ g.κ * s := by
      have := mul_le_mul_of_nonneg_right hc.le hs0; linarith
    linarith

/-! ### Lemma 5 -/

omit [MeasurableSingletonClass Obs] in
/-- When the ask `y` is below marginal value, observing posted prices and the volume of
turnaways guarantees that in every state yielding the same observation the gap above `y` is
at least `b / B` times the realised gap. -/
lemma safe_of_seesAway (hP : V.SeesPrices) (hQ : V.SeesAway) {y : ℝ} (hy : y ∈ g.A)
    {ω ω₀ : Ω} {t : ℕ}
    (hym : y < V.marginal t ω₀) (hω : V.see t y ω = V.see t y ω₀) :
    V.marginal t ω₀ - y ≤ g.B / g.b * (V.marginal t ω - y) := by
  have h1 : (V.cond t ω).1 = (V.cond t ω₀).1 := hP t y hy ω ω₀ hω
  have h2 : V.away t y ω = V.away t y ω₀ := hQ t y hy ω ω₀ hω
  have h3 : 0 < V.away t y ω₀ := (turnedAway_pos_iff _ _ hy).2 hym
  have h4 : (V.cond t ω₀).1.supply y < (V.cond t ω₀).2.demand y := by
    unfold away turnedAway at h3
    rcases lt_max_iff.1 h3 with h | h
    · exact sub_pos.1 h
    · exact absurd h (lt_irrefl _)
  have h5 : (V.cond t ω₀).2.demand y = (V.cond t ω).2.demand y := by
    have h6 := h3; rw [← h2] at h6
    unfold away turnedAway at h2 h3 h6
    rw [max_eq_left (by
      rcases lt_max_iff.1 h6 with h | h
      · exact h.le
      · exact absurd h (lt_irrefl _)), max_eq_left (sub_pos.2 h4).le, h1] at h2
    linarith
  have := (marginalValue_sub_le (V.cond t ω₀).1 _ _ hy h5 h4).2
  rw [← h1] at this
  unfold marginal
  rw [← h1]; exact this

/-- Suppose the seller sells the whole unit at ask `y`. If every positive gap `m - y` remains at
least `(m - y) / c` in all states yielding the same observation, then `0 ≤ m - y ≤ c (V e /
(1 - β) + δ t)`. -/
theorem turned_of_safe (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) {ω₀ : Ω} {t : ℕ}
    (hδ : 0 ≤ δ t) (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0)
    (hs : V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1) {c : ℝ} (hc : 1 ≤ c)
    (hsafe : φ (V.hist φ ω₀ t) < V.marginal t ω₀ → ∀ ω, V.see t (φ (V.hist φ ω₀ t)) ω =
      V.see t (φ (V.hist φ ω₀ t)) ω₀ →
        V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤ c * (V.marginal t ω - φ (V.hist φ ω₀ t))) :
    0 ≤ V.marginal t ω₀ - φ (V.hist φ ω₀ t) ∧
    V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤ c * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) := by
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
  have he0 : 0 ≤ e := doubt_nonneg φ ω₀ t
  have he1 : e ≤ 1 := doubt_le_one φ ω₀ t
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hc0 : 0 < c := one_pos.trans_le hc
  have hym : y ≤ V.marginal t ω₀ := le_marginalValue_of_share_pos (by
    unfold sold at hs; rw [hs]; exact one_pos)
  refine ⟨sub_nonneg.2 hym, ?_⟩
  rcases hym.eq_or_lt with hym | hym
  · rw [← hym, sub_self]
    have := mul_nonneg (div_pos g.V_pos hβ).le he0
    exact mul_nonneg hc0.le (by linarith)
  set m := V.marginal t ω₀ with hm
  have hG : ∀ ω ∈ E, m - y ≤ c * (V.marginal t ω - y) := fun ω hω ↦ hsafe hym ω hω
  -- the bound on asks at which the seller would have sold
  have hz : ∀ z ∈ g.A, y < z → (∀ ω ∈ E, z < V.marginal t ω) →
      z - y ≤ g.V / (1 - β) * e + δ t := by
    intro z hz hyz hzE
    have h1 := deviation (z := z) (e := e) hβ0 hβ1 hφ hh (V.see t y ω₀) (by rw [hl]; exact heE) hz
    rw [hl] at h1
    have h2 := mul_le_integral_profit (V := V) (ν := ν) (t := t) hz hE
      fun ω hω ↦ share_of_lt (hzE ω hω)
    have h3 : ∫ ω, (y - g.k) * V.sold t y ω ∂ν ≤ y - g.k := by
      have := integral_mono (integrable_profit (V := V) ν hy t) (integrable_const (y - g.k))
        fun ω ↦ profit_le_sub (V := V) hy t ω
      rwa [integral_const, probReal_univ, one_smul] at this
    rw [heE] at h2
    have h4 : e * (z - g.k) ≤ e * g.V :=
      mul_le_mul_of_nonneg_left (by unfold Good.V; linarith [hz.2]) he0
    have h5 : e * g.V + β * g.V / (1 - β) * e = g.V / (1 - β) * e := by field_simp; ring
    linarith
  -- insert
  have hr : 0 < (m - y) / c := div_pos (sub_pos.2 hym) hc0
  have hr' : (m - y) / c ≤ m - y :=
    div_le_self (sub_pos.2 hym).le hc
  have hfin : (m - y) / c ≤ g.V / (1 - β) * e + δ t := by
    refine le_of_forall_lt fun r hr1 ↦ ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between (max_lt hr1 hr)
    have hc'0 : 0 < c' := (le_max_right _ _).trans_lt hc1
    refine (le_max_left r 0).trans_lt (hc1.trans_le ?_)
    have := hz (y + c') ⟨by linarith [hy.1], by
      linarith [marginalValue_le_abar (V.cond t ω₀).1 (V.cond t ω₀).2,
        show m = marginalValue (V.cond t ω₀).1 (V.cond t ω₀).2 from rfl]⟩ (by linarith)
      (fun ω hω ↦ by
        have := (div_le_iff₀' hc0).2 (hG ω hω)
        linarith)
    linarith
  exact (div_le_iff₀' hc0).1 hfin

/-- **Lemma 5** (turnaways). For a seller observing posted prices and the volume of turnaways,
full sale implies `0 ≤ m - y ≤ (B / b) (V e / (1 - β) + δ t)`. -/
theorem turned (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) (hP : V.SeesPrices)
    (hQ : V.SeesAway) {ω₀ : Ω} {t : ℕ} (hδ : 0 ≤ δ t)
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0)
    (hs : V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1) :
    0 ≤ V.marginal t ω₀ - φ (V.hist φ ω₀ t) ∧
    V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤
      g.B / g.b * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) := by
  exact turned_of_safe hβ0 hβ1 hφ hδ hh hs g.one_le_B_div_b fun hym ω hω ↦
    safe_of_seesAway hP hQ (φ.mem _) hym hω

/-! ### Theorem 3(i) -/

/-- Bound the absolute gap between ask and marginal value plus the unsold fraction weighted by
any `C ≥ 0`, under the information condition of `turned_of_safe` and observed sales. -/
theorem abs_ask_sub_add_le_of_safe (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) (hS : V.SeesSales)
    {ω₀ : Ω} {t : ℕ} (hδ : 0 ≤ δ t) (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (hsafe : φ (V.hist φ ω₀ t) < V.marginal t ω₀ → ∀ ω, V.see t (φ (V.hist φ ω₀ t)) ω =
      V.see t (φ (V.hist φ ω₀ t)) ω₀ →
        V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤ c * (V.marginal t ω - φ (V.hist φ ω₀ t))) {C :
        ℝ} (hC : 0 ≤ C) :
    |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      max c ((g.V + C) / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) := by
  set y := φ (V.hist φ ω₀ t) with hyd
  have hy : y ∈ g.A := φ.mem _
  set R := g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t with hR
  have hR0 : 0 ≤ R := add_nonneg (mul_nonneg (div_pos g.V_pos (sub_pos.2 hβ1)).le
    (doubt_nonneg _ _ _)) hδ
  have hs0 : 0 ≤ V.sold t y ω₀ := share_nonneg _ _ _
  have hs1 : V.sold t y ω₀ ≤ 1 := share_le_one _ _ _
  rcases hs1.eq_or_lt with h1 | h1
  · have h := turned_of_safe hβ0 hβ1 hφ hδ hh h1 hc hsafe
    rw [h1, sub_self, mul_zero, add_zero, abs_sub_comm, abs_of_nonneg h.1]
    exact h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0)
  · have h := unsold hβ0 hβ1 hφ hS hδ hh
    have h2 : |y - V.marginal t ω₀| ≤ g.V * (1 - V.sold t y ω₀) := by
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0, sub_zero, mul_one, abs_le]
        have hm := marginalValue_mem_A (V.cond t ω₀).1 (V.cond t ω₀).2
        change V.marginal t ω₀ ∈ g.A at hm
        unfold Good.V
        exact ⟨by linarith [hy.1, hm.2], by linarith [hy.2, hm.1]⟩
      · have h3 : y = V.marginal t ω₀ := eq_marginalValue_of_share h0 h1
        rw [abs_eq_zero.2 (sub_eq_zero.2 h3)]
        exact mul_nonneg g.V_pos.le (sub_nonneg.2 hs1)
    calc |y - V.marginal t ω₀| + C * (1 - V.sold t y ω₀)
        ≤ (g.V + C) / g.κ * (g.κ * (1 - V.sold t y ω₀)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ g.κ_pos.ne']; linarith
      _ ≤ (g.V + C) / g.κ * R := mul_le_mul_of_nonneg_left h
          (div_nonneg (add_nonneg g.V_pos.le hC) g.κ_pos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0

/-- Bound the absolute gap between ask and marginal value plus the unsold fraction weighted by
`C ≥ 0` when the seller observes posted prices, sales and the volume of turnaways. -/
theorem abs_ask_sub_add_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) (hS : V.SeesSales)
    (hP : V.SeesPrices) (hQ : V.SeesAway) {ω₀ : Ω} {t : ℕ} (hδ : 0 ≤ δ t)
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {C : ℝ} (hC : 0 ≤ C) :
    |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      max (g.B / g.b) ((g.V + C) / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) := by
  exact abs_ask_sub_add_le_of_safe hβ0 hβ1 hφ hS hδ hh g.one_le_B_div_b
    (fun hym ω hω ↦ safe_of_seesAway hP hQ (φ.mem _) hym hω) hC

/-- **Theorem 3(i)** for a near-optimal rule and a history of positive probability. The
cumulative absolute gap between ask and marginal value is bounded in terms of surprise and
the sum of the tolerances `δ t`. -/
theorem sum_abs_ask_sub_le_log (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t) {φ : PricingRule g Obs}
    (hφ : V.IsNearOptimal μ β δ φ) (hS : V.SeesSales) (hP : V.SeesPrices) (hQ : V.SeesAway)
    {ω₀ : Ω} {T : ℕ} (hh : μ (V.event φ (V.hist φ ω₀ T)) ≠ 0) :
    ∑ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀| ≤
      max (g.B / g.b) (g.V / g.κ) *
        (g.V / (1 - β) * Real.log (1 / μ.real (V.event φ (V.hist φ ω₀ T))) +
          ∑ t ∈ Finset.range T, δ t) := by
  have h1 : ∀ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀| ≤
      max (g.B / g.b) (g.V / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) := by
    intro t ht
    have := abs_ask_sub_add_le hβ0 hβ1 hφ hS hP hQ (hδ t)
      (measure_event_ne_zero_of_le (Finset.mem_range.1 ht).le hh) le_rfl
    simpa using this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ((div_pos g.B_pos g.b_pos).le.trans (le_max_left _ _))
  have := mul_le_mul_of_nonneg_left (sum_doubt_le_log μ φ ω₀ T hh)
    (div_pos g.V_pos (sub_pos.2 hβ1)).le
  linarith

/-- **Theorem 3(i)**. For an optimal seller observing posted prices, sales and the volume of
turnaways, the cumulative absolute gap between ask and marginal value is at most a constant
times the seller's surprise. -/
theorem sum_abs_ask_sub_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) (hP : V.SeesPrices) (hQ : V.SeesAway) (ω₀ : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀|) ≤
      ENNReal.ofReal (g.V / (1 - β) * max (g.B / g.b) (g.V / g.κ)) * V.surprise μ φ ω₀ T := by
  have hK : 0 < g.V / (1 - β) * max (g.B / g.b) (g.V / g.κ) :=
    mul_pos (div_pos g.V_pos (sub_pos.2 hβ1)) (lt_max_of_lt_left (div_pos g.B_pos g.b_pos))
  by_cases hh : μ (V.event φ (V.hist φ ω₀ T)) = 0
  · rw [surprise_eq, ite_eq_left hh, ENNReal.mul_top (by simpa using hK)]; exact le_top
  · rw [surprise_eq, ite_eq_right hh, ← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sum_abs_ask_sub_le_log hβ0 hβ1 (fun _ ↦ le_rfl) hφ.isNearOptimal hS hP hQ hh
    simp only [Finset.sum_const_zero, add_zero] at this
    linarith

end View

end PostedPrices
