/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Errors
public import PostedPrices.Learning.OptimalRules

/-!
# Optimality of pricing rules

For `0 < β < 1`, maximising expected discounted profit from period zero is equivalent to
optimality after every history of positive probability. A profitable continuation would give
a profitable initial rule by switching to that continuation once its history occurs.

The sufficient conditions `isOptimal_of_fibers` and `isNearOptimal_of_fibers` also apply at
`β = 0`. They compare current profits on each cell of a countable measurable partition
that determines the history under every rule. That partition may be finer than the history.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  {V : View g Ω Obs} {β : ℝ}

lemma histMeas_drop {α : Type*} [MeasurableSpace α] {n : ℕ} {H : α → List (ℝ × Obs)}
    (hH : HistMeas n H) (k : ℕ) : HistMeas (n - k) fun a ↦ (H a).drop k :=
  RepeatedProblem.histMeas_drop hH k

variable [MeasurableSingletonClass Obs]

/-- Follow `φ` until the history `h` occurs and `ψ` from then on. -/
abbrev splice (φ ψ : PricingRule g Obs) (h : List (ℝ × Obs)) : PricingRule g Obs :=
  RepeatedProblem.splice φ ψ h

lemma splice_of_suffix {φ ψ : PricingRule g Obs} {h l : List (ℝ × Obs)} (hl : h <:+ l) :
    splice φ ψ h l = ψ l := RepeatedProblem.splice_of_suffix hl

lemma splice_of_not_suffix {φ ψ : PricingRule g Obs} {h l : List (ℝ × Obs)} (hl : ¬ h <:+ l) :
    splice φ ψ h l = φ l := RepeatedProblem.splice_of_not_suffix hl

omit [MeasurableSingletonClass Obs] in
lemma suffix_hist_iff (φ : PricingRule g Obs) (ω : Ω) (h : List (ℝ × Obs)) (t : ℕ) :
    h <:+ V.hist φ ω t ↔ h.length ≤ t ∧ V.hist φ ω h.length = h :=
  RepeatedProblem.suffix_hist_iff (D := V.problem) φ ω h t

omit [MeasurableSingletonClass Obs] in
lemma hist_add (φ : PricingRule g Obs) (ω : Ω) (s n : ℕ) :
    V.hist φ ω (s + n) = V.path φ ω (V.hist φ ω s) n :=
  RepeatedProblem.hist_add (D := V.problem) φ ω s n

lemma hist_splice_of_le {φ ψ : PricingRule g Obs} {h : List (ℝ × Obs)} (ω : Ω) {t : ℕ}
    (ht : t ≤ h.length) : V.hist (splice φ ψ h) ω t = V.hist φ ω t :=
  RepeatedProblem.hist_splice_of_le (D := V.problem) ω ht

lemma hist_splice_of_notMem {φ ψ : PricingRule g Obs} {h : List (ℝ × Obs)} {ω : Ω}
    (hω : ω ∉ V.event φ h) (t : ℕ) : V.hist (splice φ ψ h) ω t = V.hist φ ω t :=
  RepeatedProblem.hist_splice_of_notMem (D := V.problem) hω t

lemma path_splice (φ ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (ω : Ω) (n : ℕ) :
    h <:+ V.path ψ ω h n ∧ V.path (splice φ ψ h) ω h n = V.path ψ ω h n :=
  RepeatedProblem.path_splice (D := V.problem) φ ψ h ω n

omit [MeasurableSingletonClass Obs] in
/-- The payoff from the first period on is that of the periods before `s` plus the discounted payoff
after the history at `s`. -/
lemma payoff_nil_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ : PricingRule g Obs) (ω : Ω) (s : ℕ) :
    V.payoff β φ [] ω = ∑ t ∈ Finset.range s, β ^ t * V.laterProfit φ [] t ω +
      β ^ s * V.payoff β φ (V.hist φ ω s) ω :=
  RepeatedProblem.payoff_nil_eq (D := V.problem) hβ0 hβ1 φ ω s

lemma payoff_splice (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ ψ : PricingRule g Obs) (h : List (ℝ × Obs))
    (ω : Ω) : V.payoff β (splice φ ψ h) [] ω = V.payoff β φ [] ω +
      (V.event φ h).indicator
        (fun ω ↦ β ^ h.length * (V.payoff β ψ h ω - V.payoff β φ h ω)) ω :=
  RepeatedProblem.payoff_splice (D := V.problem) hβ0 hβ1 φ ψ h ω

omit [MeasurableSingletonClass Obs] in
lemma value_nil {μ : Measure Ω} [IsProbabilityMeasure μ] (φ ψ : PricingRule g Obs) :
    V.value μ β φ ψ [] = ∫ ω, V.payoff β ψ [] ω ∂μ :=
  RepeatedProblem.value_nil (D := V.problem) φ ψ

omit [MeasurableSingletonClass Obs] in
/-- Optimal pricing maximises expected profit from the start, even with zero discounting. -/
lemma IsOptimal.integral_payoff_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} (h : V.IsOptimal μ β φ) (ψ : PricingRule g Obs) :
    ∫ ω, V.payoff β ψ [] ω ∂μ ≤ ∫ ω, V.payoff β φ [] ω ∂μ :=
  RepeatedProblem.IsOptimal.integral_payoff_le (D := V.problem) h ψ

/-- With a positive discount factor, a pricing rule is optimal after every history that has positive
probability if and only if it maximises expected discounted profit from the first period on. -/
theorem isOptimal_iff (hβ0 : 0 < β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} : V.IsOptimal μ β φ ↔
      ∀ ψ, ∫ ω, V.payoff β ψ [] ω ∂μ ≤ ∫ ω, V.payoff β φ [] ω ∂μ :=
  RepeatedProblem.isOptimal_iff (D := V.problem) hβ0 hβ1

/-- Suppose the countable measurable partition given by `I t` determines the history at each
date `t` under every rule. If the prescribed ask is within `ε` of the best expected current
profit on each cell of positive probability, the rule is optimal up to `ε / (1 - β)` after
every history of positive probability. -/
theorem isNearOptimal_of_fibers (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} {K : ℕ → Type*} [∀ t, Countable (K t)] (I : ∀ t, Ω → K t)
    (hI : ∀ t κ, MeasurableSet (I t ⁻¹' {κ}))
    (hinf : ∀ (ψ : PricingRule g Obs) t ω ω', I t ω = I t ω' → V.hist ψ ω t = V.hist ψ ω' t)
    {ε : ℝ} (hbest : ∀ t ω₀, ∀ y ∈ g.A, ∫ ω in I t ⁻¹' {I t ω₀}, V.profit t y ω ∂μ ≤
      ∫ ω in I t ⁻¹' {I t ω₀}, V.profit t (φ (V.hist φ ω₀ t)) ω ∂μ +
        ε * μ.real (I t ⁻¹' {I t ω₀})) : V.IsNearOptimal μ β (fun _ ↦ ε / (1 - β)) φ :=
  RepeatedProblem.isNearOptimal_of_fibers (D := V.problem) hβ0 hβ1 I hI hinf hbest

/-- Suppose the countable measurable partition given by `I t` determines the history at each
date `t` under every rule. If the prescribed ask maximises expected current profit on each
cell of positive probability, the rule is optimal for any `0 ≤ β < 1`. -/
theorem isOptimal_of_fibers (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} {K : ℕ → Type*} [∀ t, Countable (K t)] (I : ∀ t, Ω → K t)
    (hI : ∀ t κ, MeasurableSet (I t ⁻¹' {κ}))
    (hinf : ∀ (ψ : PricingRule g Obs) t ω ω', I t ω = I t ω' → V.hist ψ ω t = V.hist ψ ω' t)
    (hbest : ∀ t ω₀, ∀ y ∈ g.A, ∫ ω in I t ⁻¹' {I t ω₀}, V.profit t y ω ∂μ ≤
      ∫ ω in I t ⁻¹' {I t ω₀}, V.profit t (φ (V.hist φ ω₀ t)) ω ∂μ) : V.IsOptimal μ β φ :=
  RepeatedProblem.isOptimal_of_fibers (D := V.problem) hβ0 hβ1 I hI hinf hbest

/-- A pricing rule is optimal if it maximises expected current profit in period zero and, almost
surely, maximises current profit in the realised state in every subsequent period. -/
theorem isOptimal_of_first_period (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs}
    (h0 : ∀ y ∈ g.A, ∫ ω, V.profit 0 y ω ∂μ ≤ ∫ ω, V.profit 0 (φ []) ω ∂μ)
    (h1 : ∀ᵐ ω ∂μ, ∀ t, 1 ≤ t → ∀ y ∈ g.A, V.profit t y ω ≤ V.profit t (φ (V.hist φ ω t)) ω) :
    V.IsOptimal μ β φ :=
  RepeatedProblem.isOptimal_of_first_period (D := V.problem) hβ0 hβ1 h0 h1

/-- Let the discount factor be positive. A pricing rule is optimal if, for every other rule, there
are arbitrarily late dates up to which the other rule has not earned more in expectation. -/
theorem isOptimal_of_frequently (hβ0 : 0 < β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs}
    (h : ∀ ψ : PricingRule g Obs, ∃ᶠ T in atTop,
      ∑ t ∈ Finset.range T, β ^ t * ∫ ω, V.profit t (ψ (V.hist ψ ω t)) ω ∂μ ≤
        ∑ t ∈ Finset.range T, β ^ t * ∫ ω, V.profit t (φ (V.hist φ ω t)) ω ∂μ) :
    V.IsOptimal μ β φ :=
  RepeatedProblem.isOptimal_of_frequently (D := V.problem) hβ0 hβ1 h

omit [MeasurableSingletonClass Obs] in
lemma isOptimal_iff_setIntegral {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : PricingRule g Obs} :
    V.IsOptimal μ β φ ↔ ∀ h, μ (V.event φ h) ≠ 0 → ∀ ψ : PricingRule g Obs,
      ∫ ω in V.event φ h, V.payoff β ψ h ω ∂μ ≤ ∫ ω in V.event φ h, V.payoff β φ h ω ∂μ :=
  RepeatedProblem.isOptimal_iff_setIntegral (D := V.problem)

omit [MeasurableSingletonClass Obs] in
/-- The last entry of a nonempty history records the period-zero ask and observation. -/
lemma getLast?_hist (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    (V.hist φ ω (t + 1)).getLast? = some (φ [], V.see 0 (φ []) ω) := by
  induction t with
  | zero => rw [hist_succ]; simp
  | succ t ih =>
    rw [hist_succ, List.getLast?_cons, ih]; rfl

end View

/-! ### Change of variables -/

namespace View

variable {g : Good} {Ω Ω' Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Obs]
  {β : ℝ}

/-- The same decision problem with states `ω'` that lead to the states `f ω'`. -/
def comap (V : View g Ω Obs) (f : Ω' → Ω) (hf : Measurable f) : View g Ω' Obs where
  cond t ω' := V.cond t (f ω')
  see t y ω' := V.see t y (f ω')
  measurable_cond t := (V.measurable_cond t).comp hf
  measurable_see t := (V.measurable_see t).comp (measurable_fst.prodMk (hf.comp measurable_snd))

variable {V : View g Ω Obs} {f : Ω' → Ω} {hf : Measurable f}

@[simp] lemma comap_path (φ : PricingRule g Obs) (ω' : Ω') (h : List (ℝ × Obs)) (n : ℕ) :
    (V.comap f hf).path φ ω' h n = V.path φ (f ω') h n :=
  RepeatedProblem.comap_path (D := V.problem) (f := f) (hf := hf) φ ω' h n

@[simp] lemma comap_hist (φ : PricingRule g Obs) (ω' : Ω') (t : ℕ) :
    (V.comap f hf).hist φ ω' t = V.hist φ (f ω') t := comap_path φ ω' [] t

lemma comap_event (φ : PricingRule g Obs) (h : List (ℝ × Obs)) :
    (V.comap f hf).event φ h = f ⁻¹' V.event φ h :=
  RepeatedProblem.comap_event (D := V.problem) (f := f) (hf := hf) φ h

lemma comap_payoff (φ : PricingRule g Obs) (h : List (ℝ × Obs)) (ω' : Ω') :
    (V.comap f hf).payoff β φ h ω' = V.payoff β φ h (f ω') :=
  RepeatedProblem.comap_payoff (D := V.problem) (f := f) (hf := hf) φ h ω'

/-- Optimality for the distribution of `f` is optimality in the problem with states `ω'`. -/
theorem isOptimal_map_iff [MeasurableSingletonClass Obs] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {φ : PricingRule g Obs} :
    V.IsOptimal (μ.map f) β φ ↔ (V.comap f hf).IsOptimal μ β φ :=
  RepeatedProblem.isOptimal_map_iff (D := V.problem) (f := f) (hf := hf) hβ0 hβ1

end View

/-- If a bound `W` for the value of the future decreases by at least the profit of each period, it
bounds the discounted sum of profits. -/
lemma tsum_le_of_potential {β : ℝ} (hβ0 : 0 ≤ β) {u W : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hW : ∀ n, 0 ≤ W n) (h : ∀ n, u n + β * W (n + 1) ≤ W n) :
    ∑' n, β ^ n * u n ≤ W 0 := by
  have key : ∀ N, ∑ n ∈ Finset.range N, β ^ n * u n + β ^ N * W N ≤ W 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have := mul_le_mul_of_nonneg_left (h N) (pow_nonneg hβ0 N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n ↦ mul_nonneg (pow_nonneg hβ0 n) (hu n)) fun N ↦ by
    linarith [key N, mul_nonneg (pow_nonneg hβ0 N) (hW N)]

end PostedPrices
