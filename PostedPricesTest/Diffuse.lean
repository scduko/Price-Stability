/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Posterior

/-!
# Zero discounting and diffuse histories

A seller observes the state, drawn uniformly from the unit interval. It asks the clearing
price in period zero and the value `k` of an unsold unit thereafter. With `β = 0`, this rule
is optimal after every positive-probability history. Every nonempty history is null, yet the
continuation in period `t = 1` fails the posterior optimality test.
-/

open PostedPrices MeasureTheory

@[expose] public noncomputable section

namespace PostedPricesTest.Diffuse

variable {g : Good} (v : DemandCurve g)

/-- The market stays at the clearing price and the signal reveals the state. -/
def market : View g unitInterval unitInterval where
  cond _ _ := (PostedPrice.uniform v.clearing v.clearing_mem_A, v)
  see _ _ ω := ω
  measurable_cond _ := measurable_const
  measurable_see _ := measurable_snd

/-- Only the initial ask yields a positive profit. -/
def once : PricingRule g unitInterval :=
  Rule.timed (fun t ↦ if t = 0 then v.clearing else g.k)
    (fun _ ↦ by split <;> first | exact v.clearing_mem_A | exact g.k_mem)

private lemma expected (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (φ : PricingRule g unitInterval) (h : List (ℝ × unitInterval)) :
    ∫ ω, (market v).payoff 0 φ h ω ∂μ =
      (φ h - g.k) * (if φ h ≤ v.clearing then 1 else 0) := by
  have hs := sales_uniform_eq_one v v.clearing_mem_A le_rfl
  have hp : ∀ ω, (market v).payoff 0 φ h ω =
      (φ h - g.k) * (if φ h ≤ v.clearing then 1 else 0) := by
    intro ω
    rw [View.payoff_eq_add le_rfl zero_lt_one, zero_mul, add_zero, View.profit]
    exact congrArg ((φ h - g.k) * ·) (share_of_sales_eq_one _ _ hs)
  simp [hp]

/-- Every nonempty history identifies a single state, at most. -/
theorem null_history (p : ℝ × unitInterval) (h : List (ℝ × unitInterval)) :
    volume ((market v).event (once v) (p :: h)) = 0 := by
  refine measure_mono_null ?_ (measure_singleton p.2)
  intro ω hω
  rw [View.event_eq, Set.mem_ofPred_eq, List.length_cons, View.hist_succ] at hω
  exact congrArg Prod.snd (List.cons.inj hω).1

/-- Only the initial ask matters for optimality at histories of positive probability. -/
theorem optimal : (market v).IsOptimal volume 0 (once v) := by
  refine View.isOptimal_iff_setIntegral.2 ?_
  rintro (_ | ⟨p, h⟩) hh ψ
  · rw [View.event_nil, Measure.restrict_univ, expected, expected]
    simp only [once, Rule.timed_apply, List.length_nil, ite_true, le_refl, mul_one]
    split
    · rw [mul_one]; exact sub_le_sub ‹_› le_rfl
    · rw [mul_zero]; exact sub_nonneg.2 v.clearing_mem_A.1
  · exact (hh (null_history v p h)).elim

/-- No posterior can justify asking `k` in period `t = 1`. -/
theorem not_sequential (κ : ℕ → unitInterval → Measure unitInterval) :
    ¬ (market v).IsSequentiallyOptimal volume 0 (once v) κ := by
  intro h
  obtain ⟨ω, hω⟩ := (h.optimal 1).exists
  have := (h.posterior 1).prob ω
  have hle := hω (PricingRule.const v.clearing v.clearing_mem_A)
  rw [expected, expected] at hle
  simp [once] at hle
  have hfloor : g.k + g.κ ≤ v.clearing := v.one_mem.1
  linarith [g.κ_pos]

end PostedPricesTest.Diffuse
