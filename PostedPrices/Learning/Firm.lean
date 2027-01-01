/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Problem
public import PostedPrices.Market.PriceSpace

/-!
# A seller's pricing problem

Section 2.5 specialises the repeated decision problem to a seller whose actions are asks.
For each period and state `ω`, a `View` gives the posted prices and demand curve for the seller's
good and the observation following each possible ask. An ask can affect the seller's profit,
observation and subsequent decisions. It leaves market conditions unchanged.

In `Market.view`, the state is a sequence of market conditions with belief `Q_i`. Equilibrium
arguments can instead use the path of economies as the state. A history at the start of period
`t` lists the `t` pairs of asks and observations in reverse chronological order.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]

/-- The posted price schedule and inverse demand curve of the seller's own good. -/
abbrev Condition (g : Good) : Type := PostedPrice g × DemandCurve g

/-- For each period and state, the market condition for good `g` and the seller's observation
under each possible ask. -/
structure View (g : Good) (Ω Obs : Type*) [MeasurableSpace Ω] [MeasurableSpace Obs] where
  /-- The market condition in a period. -/
  cond : ℕ → Ω → Condition g
  /-- What a seller sees in a period in which it asks a given price. -/
  see : ℕ → ℝ → Ω → Obs
  measurable_cond : ∀ t, Measurable (cond t)
  measurable_see : ∀ t, Measurable fun p : ℝ × Ω ↦ see t p.1 p.2

/-- A pricing rule: a (measurable) function from histories to asks. -/
abbrev PricingRule (g : Good) (Obs : Type*) [MeasurableSpace Obs] : Type _ := Rule g.A Obs

namespace PricingRule

lemma mem (φ : PricingRule g Obs) (h : List (ℝ × Obs)) : φ h ∈ g.A := φ.mem' h

/-- The rule that asks the same price after every history. -/
abbrev const (p : ℝ) (hp : p ∈ g.A) : PricingRule g Obs := Rule.const p hp

lemma const_apply {p : ℝ} (hp : p ∈ g.A) (h : List (ℝ × Obs)) :
    (const p hp : PricingRule g Obs) h = p := rfl

/-- The rule that asks `m t` in period `t`, whatever has happened. -/
abbrev timed (m : ℕ → ℝ) (hm : ∀ t, m t ∈ g.A) : PricingRule g Obs := Rule.timed m hm

lemma timed_apply {m : ℕ → ℝ} (hm : ∀ t, m t ∈ g.A) (h : List (ℝ × Obs)) :
    (timed m hm : PricingRule g Obs) h = m h.length := rfl

instance : Nonempty (PricingRule g Obs) := ⟨const g.k g.k_mem⟩

end PricingRule

/-! ### The problem of the seller -/

namespace View

variable (V : View g Ω Obs)

/-- The profit `(a - k_j) σ` of a seller that asks `a` in period `t`. -/
def profit (t : ℕ) (a : ℝ) (ω : Ω) : ℝ := (a - g.k) * share a (V.cond t ω).1 (V.cond t ω).2

variable {V}

lemma profit_nonneg {a : ℝ} (ha : a ∈ g.A) (t : ℕ) (ω : Ω) : 0 ≤ V.profit t a ω :=
  mul_nonneg (sub_nonneg.2 ha.1) (share_nonneg _ _ _)

lemma profit_le_sub {a : ℝ} (ha : a ∈ g.A) (t : ℕ) (ω : Ω) : V.profit t a ω ≤ a - g.k :=
  mul_le_of_le_one_right (sub_nonneg.2 ha.1) (share_le_one _ _ _)

/-- Profits lie between zero and `V`. -/
lemma profit_le {a : ℝ} (ha : a ∈ g.A) (t : ℕ) (ω : Ω) : V.profit t a ω ≤ g.V :=
  (profit_le_sub ha t ω).trans (by unfold Good.V; linarith [ha.2])

lemma measurable_profit {α : Type*} [MeasurableSpace α] {a : α → ℝ} {w : α → Ω}
    (ha : Measurable a) (hw : Measurable w) (t : ℕ) : Measurable fun x ↦ V.profit t (a x) (w x) :=
  (ha.sub measurable_const).mul (measurable_share ha
    (measurable_fst.comp ((V.measurable_cond t).comp hw))
    (measurable_snd.comp ((V.measurable_cond t).comp hw)))

variable (V)

/-- The repeated problem of the seller: its actions are asks. -/
def problem : RepeatedProblem g.A Ω Obs where
  see := V.see
  profit := V.profit
  low := 0
  spread := g.V
  measurable_see := V.measurable_see
  measurable_profit' t := measurable_profit measurable_fst measurable_snd t
  low_le' t _ ha ω := profit_nonneg ha t ω
  le_high' t _ ha ω := by rw [zero_add]; exact profit_le ha t ω

end View

/-! ### Paths of a rule -/

namespace View

variable (V : View g Ω Obs)

/-- Extend the history by the prescribed ask and the resulting observation. -/
def step (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) : List (ℝ × Obs) :=
  V.problem.step φ ω h

/-- The history after `n` more periods in which the seller follows the rule `φ` from the history
`h` on. -/
def path (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) (n : ℕ) : List (ℝ × Obs) :=
  V.problem.path φ ω h n

/-- The history at the start of period `t` if the seller follows `φ` in the state `ω`. -/
def hist (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) : List (ℝ × Obs) := V.problem.hist φ ω t

variable {V}

@[simp] lemma path_zero (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) :
    V.path φ ω h 0 = h := rfl

@[simp] lemma length_path (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) (n : ℕ) :
    (V.path φ ω h n).length = h.length + n := RepeatedProblem.length_path (D := V.problem) φ ω h n

lemma path_succ (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) (n : ℕ) :
    V.path φ ω h (n + 1) = (φ (V.path φ ω h n),
      V.see (h.length + n) (φ (V.path φ ω h n)) ω) :: V.path φ ω h n :=
  RepeatedProblem.path_succ (D := V.problem) φ ω h n

lemma path_add (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) (m n : ℕ) :
    V.path φ ω h (m + n) = V.path φ ω (V.path φ ω h m) n :=
  RepeatedProblem.path_add (D := V.problem) φ ω h m n

@[simp] lemma hist_zero (φ : PricingRule g Obs) (ω : Ω) : V.hist φ ω 0 = [] := rfl

@[simp] lemma length_hist (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    (V.hist φ ω t).length = t := RepeatedProblem.length_hist (D := V.problem) φ ω t

lemma hist_succ (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.hist φ ω (t + 1) = (φ (V.hist φ ω t), V.see t (φ (V.hist φ ω t)) ω) :: V.hist φ ω t :=
  RepeatedProblem.hist_succ (D := V.problem) φ ω t

lemma hist_suffix (φ : PricingRule g Obs) (ω : Ω) {s t : ℕ} (h : s ≤ t) :
    V.hist φ ω s <:+ V.hist φ ω t := RepeatedProblem.hist_suffix (D := V.problem) φ ω h

lemma histMeas_path (φ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) :
    HistMeas (h.length + n) fun ω ↦ V.path φ ω h n :=
  RepeatedProblem.histMeas_path (D := V.problem) φ h n

lemma histMeas_hist (φ : PricingRule g Obs) (t : ℕ) : HistMeas t fun ω ↦ V.hist φ ω t :=
  RepeatedProblem.histMeas_hist (D := V.problem) φ t

variable (V)

/-! ### Profit after a history -/

/-- The profit `n` periods after the history `h` if the seller follows the rule `ψ` from `h` on. -/
def laterProfit (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) (ω : Ω) : ℝ :=
  V.problem.laterProfit ψ h n ω

lemma laterProfit_eq (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) (ω : Ω) :
    V.laterProfit ψ h n ω = V.profit (h.length + n) (ψ (V.path ψ ω h n)) ω := rfl

attribute [eqns laterProfit_eq] laterProfit

/-- The discounted profit from the history `h` on if the seller follows `ψ` from then on. -/
def payoff (β : ℝ) (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (ω : Ω) : ℝ :=
  V.problem.payoff β ψ h ω

lemma payoff_eq (β : ℝ) (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (ω : Ω) :
    V.payoff β ψ h ω = ∑' n, β ^ n * V.laterProfit ψ h n ω := rfl

attribute [eqns payoff_eq] payoff

variable {V} {β : ℝ}

lemma laterProfit_nonneg (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) (ω : Ω) :
    0 ≤ V.laterProfit ψ h n ω := profit_nonneg (ψ.mem _) _ _

lemma laterProfit_le (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) (ω : Ω) :
    V.laterProfit ψ h n ω ≤ g.V := profit_le (ψ.mem _) _ _

lemma measurable_laterProfit (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) :
    Measurable (V.laterProfit ψ h n) :=
  RepeatedProblem.measurable_laterProfit (D := V.problem) ψ h n

lemma summable_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ψ : PricingRule g Obs) (h : List (ℝ × Obs))
    (ω : Ω) : Summable fun n ↦ β ^ n * V.laterProfit ψ h n ω :=
  RepeatedProblem.summable_payoff (D := V.problem) hβ0 hβ1 ψ h ω

lemma payoff_nonneg (hβ0 : 0 ≤ β) (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (ω : Ω) :
    0 ≤ V.payoff β ψ h ω :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hβ0 n) (laterProfit_nonneg ψ h n ω)

lemma payoff_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ψ : PricingRule g Obs) (h : List (ℝ × Obs))
    (ω : Ω) : V.payoff β ψ h ω ≤ g.V / (1 - β) :=
  by
  have := RepeatedProblem.payoff_le (D := V.problem) hβ0 hβ1 ψ h ω
  rwa [show V.problem.low + V.problem.spread = g.V from zero_add _] at this

lemma measurable_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ψ : PricingRule g Obs)
    (h : List (ℝ × Obs)) : Measurable (V.payoff β ψ h) :=
  RepeatedProblem.measurable_payoff (D := V.problem) hβ0 hβ1 ψ h

lemma integrable_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω)

lemma integrable_laterProfit (μ : Measure Ω) [IsFiniteMeasure μ] (ψ : PricingRule g Obs)
    (h : List (ℝ × Obs)) (n : ℕ) : Integrable (V.laterProfit ψ h n) μ :=
  RepeatedProblem.integrable_laterProfit (D := V.problem) μ ψ h n

lemma integrable_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω) [IsFiniteMeasure μ]
    (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) : Integrable (V.payoff β ψ h) μ :=
  RepeatedProblem.integrable_payoff (D := V.problem) hβ0 hβ1 μ ψ h

lemma integrable_profit (μ : Measure Ω) [IsFiniteMeasure μ] {a : ℝ} (ha : a ∈ g.A) (t : ℕ) :
    Integrable (V.profit t a) μ :=
  RepeatedProblem.integrable_profit (D := V.problem) μ ha t

/-- Expected discounted profit is the discounted sum of expected profits. -/
lemma integral_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω) [IsFiniteMeasure μ]
    (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    ∫ ω, V.payoff β ψ h ω ∂μ = ∑' n, β ^ n * ∫ ω, V.laterProfit ψ h n ω ∂μ :=
  RepeatedProblem.integral_payoff (D := V.problem) hβ0 hβ1 μ ψ h

lemma summable_integral_laterProfit (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω)
    [IsFiniteMeasure μ] (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    Summable fun n ↦ β ^ n * ∫ ω, V.laterProfit ψ h n ω ∂μ :=
  RepeatedProblem.summable_integral_laterProfit (D := V.problem) hβ0 hβ1 μ ψ h

/-- The profit of the current period and the discounted later profits. -/
lemma payoff_eq_add (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ψ : PricingRule g Obs) (h : List (ℝ × Obs))
    (ω : Ω) : V.payoff β ψ h ω =
      V.profit h.length (ψ h) ω + β * V.payoff β ψ (V.path ψ ω h 1) ω :=
  RepeatedProblem.payoff_eq_add (D := V.problem) hβ0 hβ1 ψ h ω

/-! ### Beliefs and optimality -/

variable (V)

/-- The states in which a seller that follows `φ` sees the history `h`. -/
def event (φ : PricingRule g Obs) (h : List (ℝ × Obs)) : Set Ω := V.problem.event φ h

lemma event_eq (φ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    V.event φ h = {ω | V.hist φ ω h.length = h} := rfl

attribute [eqns event_eq] event

/-- The expected discounted profit (equation (9)) from the history `h` on if the seller follows
`ψ` from then on, given that it has followed `φ` and has seen `h`. -/
def value (μ : Measure Ω) (β : ℝ) (φ ψ : PricingRule g Obs) (h : List (ℝ × Obs)) : ℝ :=
  V.problem.value μ β φ ψ h

lemma value_eq (μ : Measure Ω) (β : ℝ) (φ ψ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    V.value μ β φ ψ h = ∫ ω, V.payoff β ψ h ω ∂(μ[|V.event φ h]) := rfl

attribute [eqns value_eq] value

/-- A pricing rule is optimal for the belief `μ` if it maximises expected discounted profit among
all pricing rules conditional on each history reached with positive probability under the rule and
`μ`. -/
def IsOptimal (μ : Measure Ω) (β : ℝ) (φ : PricingRule g Obs) : Prop :=
  V.problem.IsOptimal μ β φ

/-- After every history of length `t` that has positive probability, the rule comes within `δ t` of
the highest expected discounted profit (after Theorem 3). -/
def IsNearOptimal (μ : Measure Ω) (β : ℝ) (δ : ℕ → ℝ) (φ : PricingRule g Obs) : Prop :=
  V.problem.IsNearOptimal μ β δ φ

variable {V}

lemma IsOptimal.isNearOptimal {μ : Measure Ω} {φ : PricingRule g Obs} (h : V.IsOptimal μ β φ) :
    V.IsNearOptimal μ β (fun _ ↦ 0) φ :=
  RepeatedProblem.IsOptimal.isNearOptimal (D := V.problem) h

variable [MeasurableSingletonClass Obs]

lemma measurableSet_event (φ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    MeasurableSet (V.event φ h) := RepeatedProblem.measurableSet_event (D := V.problem) φ h

omit [MeasurableSingletonClass Obs] in
@[simp] lemma event_nil (φ : PricingRule g Obs) : V.event φ [] = univ :=
  RepeatedProblem.event_nil (D := V.problem) φ

omit [MeasurableSingletonClass Obs] in
/-- Extending history `h` by the prescribed action and observation `o` intersects the event for
`h` with the states in which that action yields `o`. -/
lemma event_cons (φ : PricingRule g Obs) (h : List (ℝ × Obs)) (o : Obs) :
    V.event φ ((φ h, o) :: h) = V.event φ h ∩ {ω | V.see h.length (φ h) ω = o} :=
  RepeatedProblem.event_cons (D := V.problem) φ h o

/-! ### The deviation lemma -/

omit [MeasurableSingletonClass Obs] in
/-- **Lemma 2** for a seller. After a history `h` of positive probability, let `e` be the
conditional probability that `T` fails to recover the observation under `φ h` from the one
under `z`. For a rule optimal up to `δ t`, the conditional expected gain in current profit
from switching to `z` is at most `β V e / (1 - β) + δ t`, where `t = h.length` and `V` is
the profit spread. -/
theorem deviation_general (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsFiniteMeasure μ]
    {δ : ℕ → ℝ} {φ : PricingRule g Obs} (hφ : V.IsNearOptimal μ β δ φ) {h : List (ℝ × Obs)}
    (hh : μ (V.event φ h) ≠ 0) {z : ℝ} (hz : z ∈ g.A) {T : Obs → Obs} (hT : Measurable T)
    (hset : MeasurableSet {ω | V.see h.length (φ h) ω = T (V.see h.length z ω)}) :
    ∫ ω, V.profit h.length z ω ∂(μ[|V.event φ h]) ≤
      ∫ ω, V.profit h.length (φ h) ω ∂(μ[|V.event φ h]) +
        β * g.V / (1 - β) *
          (1 - (μ[|V.event φ h]).real {ω | V.see h.length (φ h) ω = T (V.see h.length z ω)}) +
        δ h.length := RepeatedProblem.deviation_general (D := V.problem) hβ0 hβ1 hφ hh hz hT hset

end View

end PostedPrices
