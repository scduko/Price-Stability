/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Reports.FiniteReports
public import CompetitiveEquilibriumStability.Reports.Questions
public import CompetitiveEquilibriumStability.Reports.RareChanges

/-!
# Questions that miss some sizes of errors (Theorem OA.1(ii))

Failure of condition (F) leaves a gap in the set of price increases a report can distinguish.
The construction spaces informative dates far enough apart that a seller cannot profit from
experimenting to resolve this uncertainty. A positive pricing error can then recur in equilibrium.

Dates and economies are numbered from zero here. The economy `l` has the prior probability `2 ρ_l`,
which makes the probability of `N = l` given `N ≥ l` at least `2 ρ_l`, and this is all that the
argument needs.

* `QuestionsFail.State`, `QuestionsFail.prior`: the economies `*`, `∞` and `0, 1, 2, …`, and the
  prior;
* `QuestionsFail.exists_dates`: the dates (OA.4);
* `QuestionsFail.isNashFor`: the pricing rules of the example are a Nash equilibrium;
* `exists_isNashFor_of_not_keepsRefining`: **Theorem OA.1(ii)**;
* `exists_isNashFor_constant_of_not_keepsRefining`: the same with constant prices and an economy
  that changes.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace QuestionsFail

/-- One good with zero cost, asks in `[0, 2]` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

/-- At uniform asks below the clearing price, the safe increase is the distance to it. -/
lemma safeIncrease_uniform {j : Unit} {p : ℝ} (hp : p ∈ (market.good j).A)
    (v : DemandCurve (market.good j)) (h : p ≤ v.clearing) {y : ℝ} (hy : y ∈ (market.good j).A) :
    safeIncrease y (PostedPrice.uniform p hp) v = max (v.clearing - y) 0 := by
  have hm : marginalValue (PostedPrice.uniform p hp) v = v.clearing :=
    marginalValue_eq_clearing (sales_uniform_eq_one v hp h)
  have h1 := mul_sub_le_safeIncrease (P := PostedPrice.uniform p hp) (v := v) hy
  have h2 := safeIncrease_le (P := PostedPrice.uniform p hp) (v := v) hy
  rw [hm] at h1 h2
  have h3 : (market.good j).b / (market.good j).B = 1 := div_one 1
  rw [h3, one_mul] at h1
  exact le_antisymm h2 h1

/-! ### States -/

/-- The states: `star` is the economy `*`, `inf` is the economy `∞`, and `num l` is the economy
`l`. -/
inductive State
  | star : State
  | inf : State
  | num : ℕ → State

instance : MeasurableSpace State := ⊤

instance : DiscreteMeasurableSpace State := ⟨fun _ ↦ trivial⟩

instance : Countable State := by
  refine Function.Injective.countable (f := fun ω : State ↦ match ω with
    | .star => (none : Option (Option ℕ))
    | .inf => some none
    | .num n => some (some n)) ?_
  rintro (_ | _ | a) (_ | _ | b) h <;> simp_all

/-- The random number `N` of the paper. -/
def level : State → ℕ∞
  | .star => ⊤
  | .inf => ⊤
  | .num l => l

/-- The small step `ρ_n`. -/
def ρ (ε : ℝ) (n : ℕ) : ℝ := ε / 2 ^ (n + 1)

/-- The distance from the ask to the clearing price on date `T n`. -/
def gap (ε : ℝ) (n : ℕ) : State → ℝ
  | .star => ε
  | .inf => ρ ε n
  | .num l => if n < l then ρ ε n else 0

variable {ε : ℝ}

lemma ρ_pos (hε : 0 < ε) (n : ℕ) : 0 < ρ ε n := div_pos hε (by positivity)

lemma ρ_le (hε : 0 < ε) (n : ℕ) : ρ ε n ≤ ε / 2 := by
  refine div_le_div_of_nonneg_left hε.le two_pos ?_
  rw [pow_succ]
  linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)]

lemma two_mul_ρ_le (hε : 0 < ε) {n l : ℕ} (h : n < l) : 2 * ρ ε l ≤ ρ ε n := by
  unfold ρ
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (n + 1 + 1) ≤ 2 ^ (l + 1) := pow_le_pow_right₀ one_le_two (by omega)
  rw [pow_succ] at h1
  linarith [mul_le_mul_of_nonneg_left h1 hε.le]

lemma gap_nonneg (hε : 0 < ε) (n : ℕ) (ω : State) : 0 ≤ gap ε n ω := by
  rcases ω with _ | _ | l
  · exact hε.le
  · exact (ρ_pos hε n).le
  · simp only [gap]; split_ifs
    exacts [(ρ_pos hε n).le, le_rfl]

lemma gap_le (hε : 0 < ε) (n : ℕ) (ω : State) : gap ε n ω ≤ ε := by
  have h := ρ_le hε n
  rcases ω with _ | _ | l
  · exact le_rfl
  · simp only [gap]; linarith
  · simp only [gap]; split_ifs <;> linarith

lemma gap_of_le {n : ℕ} {ω : State} (h : level ω ≤ n) : gap ε n ω = 0 := by
  rcases ω with _ | _ | l
  · exact absurd h (not_le.2 (ENat.natCast_lt_top n))
  · exact absurd h (not_le.2 (ENat.natCast_lt_top n))
  · exact ite_eq_right (not_lt.2 (Nat.cast_le.1 h))

lemma le_gap (hε : 0 < ε) {n : ℕ} {ω : State} (h : n < level ω) : ρ ε n ≤ gap ε n ω := by
  rcases ω with _ | _ | l
  · simp only [gap]; linarith [ρ_le hε n]
  · exact le_rfl
  · simp only [gap]; rw [ite_eq_left (Nat.cast_lt.1 h)]

/-- The prior. The economy `l` has the probability `2 ρ_l`. The rest is divided between `*` and `∞`
in the ratio of one to three. -/
def prior (ε : ℝ) : Measure State :=
  ENNReal.ofReal ((1 - 2 * ε) / 4) • Measure.dirac .star +
    ENNReal.ofReal (3 * (1 - 2 * ε) / 4) • Measure.dirac .inf +
      ENNReal.ofReal (2 * ε) • (geom FixedCode.half).map .num

lemma isProbabilityMeasure_prior (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    IsProbabilityMeasure (prior ε) := by
  constructor
  have h1 : ((geom FixedCode.half).map State.num) univ = 1 := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
      measure_univ]
  have h2 : 0 ≤ 1 - 2 * ε := by linarith [hε.2]
  simp only [prior, add_apply, smul_apply, h1, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by linarith [hε.1]), ← ENNReal.ofReal_one]
  congr 1; ring

lemma prior_real (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (s : Set State) : (prior ε).real s =
    (1 - 2 * ε) / 4 * (Measure.dirac State.star).real s +
      3 * (1 - 2 * ε) / 4 * (Measure.dirac State.inf).real s +
        2 * ε * (geom FixedCode.half).real (State.num ⁻¹' s) := by
  have h2 : 0 ≤ 1 - 2 * ε := by linarith [hε.2]
  have h3 : 0 ≤ 2 * ε := by linarith [hε.1]
  have hne : ∀ (a : ℝ) (m : Measure State) [IsFiniteMeasure m], ENNReal.ofReal a * m s ≠ ⊤ :=
    fun a m _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp only [prior, measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne _ _, hne _ _⟩) (hne _ _),
    ENNReal.toReal_add (hne _ _) (hne _ _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal h3,
    Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete]

lemma prior_star (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : (prior ε).real {.star} = (1 - 2 * ε) / 4 := by
  rw [prior_real hε, show State.num ⁻¹' {State.star} = ∅ by ext; simp]
  simp [measureReal_def]

lemma prior_inf (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : (prior ε).real {.inf} = 3 * (1 - 2 * ε) / 4 := by
  rw [prior_real hε, show State.num ⁻¹' {State.inf} = ∅ by ext; simp]
  simp [measureReal_def]

lemma prior_num (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (n : ℕ) :
    (prior ε).real {.num n} = 2 * ρ ε n := by
  have hh1 : FixedCode.half < 1 := by
    have : ((1 / 2 : ℝ)) < 1 := by norm_num
    exact_mod_cast this
  rw [prior_real hε, show State.num ⁻¹' {State.num n} = {n} by ext; simp, geom_singleton hh1]
  simp only [measureReal_def, FixedCode.half]
  simp [ρ]
  ring

/-! ### Optimality -/

/-- The set of states with `n ≤ N`. -/
def upper (n : ℕ) : Set State := {ω | (n : ℕ∞) ≤ level ω}

lemma four_mul_star_le (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (n : ℕ) :
    4 * (prior ε).real {.star} ≤ (prior ε).real (upper n) := by
  have := isProbabilityMeasure_prior hε
  have h1 : ({.star} ∪ {.inf} : Set State) ⊆ upper n := by
    rintro ω (rfl | rfl)
    · exact (le_top : (n : ℕ∞) ≤ ⊤)
    · exact (le_top : (n : ℕ∞) ≤ ⊤)
  have h2 : (prior ε).real ({.star} ∪ {.inf} : Set State) =
      (prior ε).real {.star} + (prior ε).real {.inf} :=
    measureReal_union (by simp) MeasurableSet.of_discrete
  refine le_trans (le_of_eq ?_) (measureReal_mono h1)
  rw [h2, prior_star hε, prior_inf hε]; ring

variable {R : ℕ → Finset ℝ} {β : ℝ} {T : ℕ → ℕ}

/-- The decision problem of a firm in the examples. All others ask `p t` in period `t`. The clearing
price is the same on all dates other than `T 0, T 1, …`, and on date `T n` it is by `gap ε n ω`
higher in state `ω`. It is optimal to ask what the others ask. -/
theorem isOptimal (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hT : StrictMono T)
    (hR : ∀ n, ∀ r ∈ R (T n), r ∉ Ico (ρ ε n / 2) ε)
    (hpow : ∀ n, β ^ (T (n + 1) - T n) ≤ (1 - β) / 2 ^ (n + 1)) {j : Unit}
    {V : View (market.good j) State (market.Posted × ℝ × (Question R → Prop))} {p : ℕ → ℝ}
    (hp : ∀ t, p t ∈ (market.good j).A) (hpT : ∀ n, p (T n) ∈ Icc (1 : ℝ) (5 / 4))
    {c : ℕ → State → ℝ} (hoff : ∀ t ∉ range T, ∀ ω, c t ω = p t)
    (hon : ∀ n ω, c (T n) ω = p (T n) + gap ε n ω)
    (hsold : ∀ t y ω, V.sold t y ω = if y ≤ c t ω then 1 else 0) (P : ℕ → market.Posted)
    (hsee : ∀ t, ∀ y ∈ (market.good j).A, ∀ ω, V.see t y ω = (P t, if y ≤ c t ω then 1 else 0,
      fun r ↦ r.1 ∈ R t ∧ r.1 * 2 < max (c t ω - y) 0)) :
    V.IsOptimal (prior ε) β (PricingRule.timed p hp) := by
  classical
  have := isProbabilityMeasure_prior hε
  have hε0 := hε.1
  have hprofit : ∀ t y ω, V.problem.profit t y ω = if y ≤ c t ω then y else 0 := fun t y ω ↦ by
    change (y - 0) * V.sold t y ω = _
    rw [hsold]; split_ifs <;> simp
  have hgap := gap_nonneg hε0
  have hA0 : ∀ {y}, y ∈ (market.good j).A → 0 ≤ y := fun h ↦ h.1
  have key : V.problem.RareChanges (prior ε) β p T level
      (fun n ↦ {y | y ∈ (market.good j).A ∧ p (T n) - ε < y ∧ y ≤ p (T n)}) p (ρ ε) ε :=
    { strictMono := hT
      measurableSet_le := fun _ ↦ MeasurableSet.of_discrete
      profit_plan := fun t ω ↦ by
        rw [hprofit, ite_eq_left]
        by_cases ht : t ∈ range T
        · obtain ⟨n, rfl⟩ := ht
          rw [hon]; linarith [hgap n ω]
        · rw [hoff t ht]
      profit_off := fun t ht y hy ω ↦ by
        rw [hprofit, hoff t ht]; split_ifs with h
        exacts [h, hA0 (hp t)]
      see_off := fun t ht y hy ω ω' ↦ by
        change V.see t y ω = V.see t y ω'
        rw [hsee t y hy, hsee t y hy, hoff t ht, hoff t ht]
      profit_of_le := fun n ω h y hy ↦ by
        rw [hprofit, hon, gap_of_le h, add_zero]; split_ifs with h
        exacts [h, hA0 (hp _)]
      profit_le_add := fun n y hy ω ↦ by
        rw [hprofit, hon]; split_ifs with h
        · linarith [gap_le hε0 n ω]
        · linarith [hA0 (hp (T n))]
      nonneg := hε0.le
      plan_mem := fun n ↦ ⟨hp _, by linarith, le_rfl⟩
      profit_safe := fun n y hy ω ↦ by
        rw [hprofit]; split_ifs
        exacts [hy.2.2, hA0 (hp _)]
      see_safe := fun n y hy ω ω' h h' ↦ by
        change V.see (T n) y ω = V.see (T n) y ω'
        -- all answers are the same
        have h1 : ∀ ω, (n : ℕ∞) < level ω → V.see (T n) y ω = (P (T n), 1, fun r ↦
            r.1 ∈ R (T n) ∧ r.1 * 2 < ρ ε n) := fun ω hω ↦ by
          have h2 := le_gap hε0 hω
          have h3 := gap_le hε0 n ω
          have h4 := ρ_pos hε0 n
          rw [hsee _ y hy.1, hon, ite_eq_left (by linarith [hy.2.2])]
          refine congrArg _ (congrArg _ (funext fun r ↦ propext (and_congr_right fun hr ↦ ?_)))
          rw [max_eq_left (by linarith [hy.2.2])]
          refine ⟨fun h5 ↦ ?_, fun h5 ↦ by linarith [hy.2.2]⟩
          by_contra h6
          exact hR n r.1 hr ⟨by linarith, by linarith [hy.2.1]⟩
        rw [h1 ω h, h1 ω' h']
      profit_risky := fun n y hy hyn ↦ by
        change ∫ ω in upper n, V.problem.profit (T n) y ω ∂(prior ε) ≤
          (p (T n) - ρ ε n) * (prior ε).real (upper n)
        have h4 := ρ_pos hε0 n
        have h5 := ρ_le hε0 n
        have h6 := hpT n
        have hq0 : 0 ≤ (prior ε).real (upper n) := measureReal_nonneg
        have hq1 : (prior ε).real (upper n) ≤ 1 := measureReal_le_one
        have hU : MeasurableSet (upper n) := MeasurableSet.of_discrete
        have hi : Integrable (V.problem.profit (T n) y) (prior ε) :=
          RepeatedProblem.integrable_profit (D := V.problem) _ hy _
        rcases le_or_gt y (p (T n) - ρ ε n) with h7 | h7
        · -- an ask that is much lower
          calc ∫ ω in upper n, V.problem.profit (T n) y ω ∂(prior ε)
              ≤ ∫ _ in upper n, (p (T n) - ρ ε n) ∂(prior ε) := by
                refine setIntegral_mono hi.integrableOn (integrable_const _).integrableOn
                  fun ω ↦ ?_
                rw [hprofit]; split_ifs
                exacts [h7, by linarith [h6.1, hε.2]]
            _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        have h8 : p (T n) < y := by
          by_contra h8
          exact hyn ⟨hy, by linarith, not_lt.1 h8⟩
        rcases le_or_gt y (p (T n) + ρ ε n) with h9 | h9
        · -- a small increase, which loses the sale if `N = n`
          have h10 : ∫ ω in upper n, V.problem.profit (T n) y ω ∂(prior ε) ≤
              ∫ ω in upper n, (y - ({.num n} : Set State).indicator (fun _ ↦ y) ω) ∂(prior ε) := by
            refine setIntegral_mono hi.integrableOn (((integrable_const _).sub
              ((integrable_const _).indicator MeasurableSet.of_discrete)).integrableOn) fun ω ↦ ?_
            dsimp only
            rw [hprofit, hon]
            by_cases h11 : ω = .num n
            · subst h11
              rw [gap_of_le (le_refl (level (.num n))), add_zero, ite_eq_right (not_le.2 h8),
                indicator_of_mem (mem_singleton _), sub_self]
            · rw [indicator_of_notMem (by simpa using h11), sub_zero]
              split_ifs
              exacts [le_rfl, hA0 hy]
          have h12 : (prior ε).real (upper n ∩ {.num n}) = 2 * ρ ε n := by
            rw [inter_eq_right.2 (singleton_subset_iff.2 (show (n : ℕ∞) ≤ level (.num n) from
              le_rfl)), prior_num hε]
          rw [integral_sub (integrable_const _).integrableOn
            ((integrable_const _).indicator MeasurableSet.of_discrete).integrableOn,
            setIntegral_const, setIntegral_indicator MeasurableSet.of_discrete, setIntegral_const,
            h12, smul_eq_mul, smul_eq_mul] at h10
          have h13 : 2 * ρ ε n ≤ (prior ε).real (upper n) := by
            rw [← h12]; exact measureReal_mono inter_subset_left
          refine h10.trans ?_
          have h14 : ((prior ε).real (upper n) - 2 * ρ ε n) * y ≤
              ((prior ε).real (upper n) - 2 * ρ ε n) * (p (T n) + ρ ε n) :=
            mul_le_mul_of_nonneg_left h9 (sub_nonneg.2 h13)
          have h15 : ρ ε n * (prior ε).real (upper n) ≤ ρ ε n * p (T n) :=
            mul_le_mul_of_nonneg_left (hq1.trans h6.1) h4.le
          nlinarith [mul_pos h4 h4]
        · -- a large increase, which is safe only in the state `*`
          have h10 : ∫ ω in upper n, V.problem.profit (T n) y ω ∂(prior ε) ≤
              ∫ ω in upper n, ({.star} : Set State).indicator (fun _ ↦ p (T n) + ε) ω
                ∂(prior ε) := by
            refine setIntegral_mono hi.integrableOn
              ((integrable_const _).indicator MeasurableSet.of_discrete).integrableOn fun ω ↦ ?_
            dsimp only
            rw [hprofit, hon]
            rcases ω with _ | _ | l
            · rw [indicator_of_mem (mem_singleton _)]
              split_ifs with h
              exacts [h, by linarith [h6.1]]
            · rw [indicator_of_notMem (by simp), ite_eq_right]
              exact not_le.2 h9
            · rw [indicator_of_notMem (by simp), ite_eq_right]
              rw [not_le]
              refine lt_of_le_of_lt ?_ h9
              simp only [gap]; split_ifs <;> linarith
          rw [setIntegral_indicator MeasurableSet.of_discrete, setIntegral_const,
            smul_eq_mul] at h10
          have h11 : (prior ε).real (upper n ∩ {.star}) ≤ (prior ε).real {.star} :=
            measureReal_mono inter_subset_right
          have h12 := four_mul_star_le hε n
          have h13 : (prior ε).real (upper n ∩ {.star}) * (p (T n) + ε) ≤
              (prior ε).real (upper n) / 4 * (3 / 2) :=
            mul_le_mul (by linarith) (by linarith [h6.2, hε.2]) (by linarith [h6.1]) (by linarith)
          have h14 : 3 / 8 * (prior ε).real (upper n) ≤
              (p (T n) - ρ ε n) * (prior ε).real (upper n) :=
            mul_le_mul_of_nonneg_right (by linarith [h6.1, hε.2]) hq0
          linarith
      pow_mul_le := fun n ↦ by
        refine (mul_le_mul_of_nonneg_right (hpow n) hε0.le).trans (le_of_eq ?_)
        unfold ρ; ring }
  exact key.isOptimal hβ0 hβ1 hp

/-! ### Nash equilibrium -/

/-- Suppose that all firms ask `p t` in period `t`, and that market conditions are as in
`isOptimal`. Then this is a Nash equilibrium. -/
theorem isNashFor (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hT : StrictMono T)
    (hR : ∀ n, ∀ r ∈ R (T n), r ∉ Ico (ρ ε n / 2) ε)
    (hpow : ∀ n, β ^ (T (n + 1) - T n) ≤ (1 - β) / 2 ^ (n + 1)) {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {E : Economy market Θ} {θ : State → ℕ → Θ} {p : ℕ → ℝ}
    (hp : ∀ t, (fun _ ↦ p t) ∈ market.A) (hpT : ∀ n, p (T n) ∈ Icc (1 : ℝ) (5 / 4))
    (hoff : ∀ t ∉ range T, ∀ ω j, E.cu (fun _ ↦ p t) (θ ω t) j = p t)
    (hon : ∀ n ω j, E.cu (fun _ ↦ p (T n)) (θ ω (T n)) j = p (T n) + gap ε n ω) :
    E.IsNashFor (market.viewQ R) noSignal ((prior ε).map θ) β
      (fun j _ ↦ PricingRule.timed p fun t ↦ hp t j)
      fun _ t ↦ market.constAsks (fun _ ↦ p t) (hp t) := by
  have := isProbabilityMeasure_prior hε
  have hmeas : ∀ j : Unit, AEMeasurable (fun η ↦ E.truth j (noSignal j)
      (fun t ↦ market.constAsks (fun _ ↦ p t) (hp t)) η) ((prior ε).map θ) :=
    fun j ↦ aemeasurable_map_of_countable _ _ _
  refine ⟨fun _ ↦ Market.viewQ_isReport,
    fun j t ↦ (measurable_pi_apply t).comp_aemeasurable (hmeas j),
    Eventually.of_forall fun η t j i ↦ ?_, fun j i ↦ ?_⟩
  · rw [PricingRule.timed_apply, View.length_hist]; rfl
  rw [Economy.belief_map (measurable_of_countable _) (hmeas j)]
  refine (View.isOptimal_map_iff (hf := measurable_of_countable _) hβ0 hβ1).2 ?_
  have hle : ∀ t ω, p t ≤ E.cu (fun _ ↦ p t) (θ ω t) j := fun t ω ↦ by
    by_cases ht : t ∈ range T
    · obtain ⟨n, rfl⟩ := ht
      rw [hon]; linarith [gap_nonneg hε.1 n ω]
    · rw [hoff t ht]
  refine isOptimal hε hβ0 hβ1 hT hR hpow (fun t ↦ hp t j) hpT
    (c := fun t ω ↦ E.cu (fun _ ↦ p t) (θ ω t) j) (fun t ht ω ↦ hoff t ht ω j)
    (fun n ω ↦ hon n ω j) (fun t y ω ↦ ?_) (fun t ↦ market.uni fun _ ↦ p t) fun t y hy ω ↦ ?_
  · change share y ((market.constAsks (fun _ ↦ p t) (hp t)).posted j) (E.v j
      (market.constAsks (fun _ ↦ p t) (hp t)).posted (θ ω t)) = _
    rw [Market.posted_constAsks, Market.uni_apply (hp t j)]
    exact share_uniform_of_le _ (hp t j) (hle t ω) y
  · change ((market.constAsks (fun _ ↦ p t) (hp t)).posted, share y
      ((market.constAsks (fun _ ↦ p t) (hp t)).posted j) (E.v j
        (market.constAsks (fun _ ↦ p t) (hp t)).posted (θ ω t)), fun r : Question R ↦
          y ∈ (market.good j).A ∧ r.1 ∈ R t ∧ r.1 * (market.good j).V < safeIncrease y
            ((market.constAsks (fun _ ↦ p t) (hp t)).posted j) (E.v j
              (market.constAsks (fun _ ↦ p t) (hp t)).posted (θ ω t))) = _
    rw [Market.posted_constAsks, Market.uni_apply (hp t j)]
    have hV : (market.good j).V = 2 := sub_zero _
    have h1 := safeIncrease_uniform (hp t j) (E.v j (market.uni fun _ ↦ p t) (θ ω t)) (hle t ω) hy
    have h2 := share_uniform_of_le (E.v j (market.uni fun _ ↦ p t) (θ ω t)) (hp t j) (hle t ω) y
    rw [h1, h2, hV]
    refine congrArg _ (congrArg₂ _ rfl (funext fun r ↦ propext ?_))
    exact and_iff_right hy

/-! ### Dates -/

/-- The dates (OA.4) if condition (F) fails. -/
lemma exists_dates (hR : ¬ KeepsRefining R) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ ε ∈ Ioc (0 : ℝ) (1 / 4), ∃ T : ℕ → ℕ, StrictMono T ∧
      (∀ n, ∀ r ∈ R (T n), r ∉ Ico (ρ ε n / 2) ε) ∧
        ∀ n, β ^ (T (n + 1) - T n) ≤ (1 - β) / 2 ^ (n + 1) := by
  unfold KeepsRefining at hR
  push Not at hR
  obtain ⟨ε', hε', h⟩ := hR
  set ε := min ε' (1 / 4) with hεd
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 4) := ⟨lt_min hε'.1 (by norm_num), min_le_right _ _⟩
  have h1 : ∀ n a, ∃ b > a, (∀ r ∈ R b, r ∉ Ico (ρ ε n / 2) ε) := fun n a ↦ by
    have h2 := ρ_pos hε.1 n
    have h3 := ρ_le hε.1 n
    obtain ⟨b, hb, hb1⟩ := h (ρ ε n / 2) ⟨half_pos h2, by linarith [hε.1, min_le_left ε' (1 / 4)]⟩
      (a + 1)
    exact ⟨b, hb, fun r hr hr1 ↦ hb1 r hr ⟨hr1.1, hr1.2.trans_le (min_le_left _ _)⟩⟩
  have h2 : ∀ n, ∃ k, β ^ k ≤ (1 - β) / 2 ^ (n + 1) := fun n ↦
    (exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hβ1) (by positivity)) hβ1).imp fun _ h ↦ h.le
  choose f hf hf' using h1
  choose k hk using h2
  let T : ℕ → ℕ := fun n ↦ Nat.rec (f 0 0) (fun n a ↦ f (n + 1) (a + k n)) n
  have hT : ∀ n, T (n + 1) = f (n + 1) (T n + k n) := fun _ ↦ rfl
  refine ⟨ε, hε, T, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hT]; exact (Nat.le_add_right _ _).trans_lt (hf _ _)
  · cases n with
    | zero => exact hf' 0 0
    | succ n => rw [hT]; exact hf' _ _
  · refine (pow_le_pow_of_le_one hβ0 hβ1.le ?_).trans (hk n)
    have := hf (n + 1) (T n + k n)
    rw [hT]; omega

/-! ### The economies -/

/-- What is added to the price `x` in the economy `ω`. -/
def extra (ε : ℝ) (ω : State) (x : ℝ) : ℝ :=
  match ω with
  | .star => ε
  | .inf => max (x - 1) 0
  | .num l => min (max (x - 1) 0) (2 * max (x - (1 + ρ ε l)) 0)

lemma extra_nonneg (hε : 0 < ε) (ω : State) (x : ℝ) : 0 ≤ extra ε ω x := by
  rcases ω with _ | _ | l
  · exact hε.le
  · exact le_max_right _ _
  · exact le_min (le_max_right _ _) (mul_nonneg two_pos.le (le_max_right _ _))

lemma continuous_extra (ω : State) : Continuous (extra ε ω) := by
  rcases ω with _ | _ | l <;> unfold extra <;> fun_prop

/-- On date `T n`, the clearing price is by `gap ε n ω` above the price `1 + ρ_n`. -/
lemma extra_eq (hε : 0 < ε) (n : ℕ) (ω : State) : extra ε ω (1 + ρ ε n) = gap ε n ω := by
  have h := ρ_pos hε n
  rcases ω with _ | _ | l
  · rfl
  · simp only [extra, gap]
    rw [add_sub_cancel_left, max_eq_left h.le]
  · simp only [extra, gap]
    rw [add_sub_cancel_left, max_eq_left h.le, add_sub_add_left_eq_sub]
    split_ifs with hl
    · have h1 := two_mul_ρ_le hε hl
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · have h1 : ρ ε n ≤ ρ ε l := div_le_div_of_nonneg_left hε.le (by positivity)
        (pow_le_pow_right₀ one_le_two (by omega))
      rw [max_eq_right (by linarith), mul_zero, min_eq_right h.le]

/-- The economies of the example. The clearing price is
`min {3/2, max {1, P̄} + extra ε ω P̄}`. -/
def economy (hε : 0 < ε) : Economy market State :=
  meanEconomy market (fun q ω _ ↦ min (3 / 2) (max 1 (q ()) + extra ε ω (q ()))) fun q _ ω _ ↦ by
    have h := extra_nonneg hε ω (q ())
    refine ⟨?_, (min_le_left _ _).trans (by norm_num [unitMarket])⟩
    refine le_min (by norm_num [unitMarket]) ?_
    have h1 : (market.k () + market.κ : ℝ) = 1 := zero_add 1
    linarith [le_max_left 1 (q ())]

lemma cu_economy (hε : 0 < ε) {x : ℝ} (hx : (fun _ : Unit ↦ x) ∈ market.A) (ω : State)
    (j : Unit) : (economy hε).cu (fun _ ↦ x) ω j = min (3 / 2) (max 1 x + extra ε ω x) :=
  congrFun (cu_meanEconomy hx ω) j

/-- The only equilibrium of the economy `*` is the price `3/2`. -/
lemma W_economy_star (hε : 0 < ε) : (economy hε).W .star = {fun _ ↦ 3 / 2} := by
  ext q
  rw [mem_singleton_iff]
  have hq : q = fun _ ↦ q () := funext fun _ ↦ rfl
  constructor
  · intro h
    have h1 := (Economy.mem_W_iff _).1 h
    rw [hq] at h1
    have h2 := congrFun h1.2 ()
    rw [cu_economy hε h1.1] at h2
    rw [hq]
    funext _
    simp only [extra] at h2
    rcases min_choice (3 / 2 : ℝ) (max 1 (q ()) + ε) with h3 | h3
    · linarith
    · linarith [le_max_right 1 (q ())]
  · rintro rfl
    have hA : (fun _ : Unit ↦ (3 / 2 : ℝ)) ∈ market.A :=
      fun _ ↦ ⟨by norm_num [unitMarket], by norm_num [unitMarket]⟩
    refine (Economy.mem_W_iff _).2 ⟨hA, funext fun j ↦ ?_⟩
    rw [cu_economy hε hA, extra, min_eq_left]
    linarith [le_max_right (1 : ℝ) (3 / 2)]

lemma continuousClearing_economy (hε : 0 < ε) (ω : State) :
    (economy hε).ContinuousClearing ω := by
  refine continuousClearing_meanEconomy (continuous_pi fun _ ↦ ?_)
  have := continuous_extra (ε := ε) ω
  fun_prop

lemma prior_ne_zero (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (ω : State) : prior ε {ω} ≠ 0 := by
  have h : 0 < (prior ε).real {ω} := by
    have h2 : 0 < 1 - 2 * ε := by linarith [hε.2]
    rcases ω with _ | _ | l
    · rw [prior_star hε]; positivity
    · rw [prior_inf hε]; positivity
    · rw [prior_num hε]; exact mul_pos two_pos (ρ_pos hε.1 l)
  exact fun h1 ↦ h.ne' (by rw [measureReal_def, h1, ENNReal.toReal_zero])

lemma le_prior_star (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : 1 / 8 ≤ (prior ε).real {.star} := by
  rw [prior_star hε]; linarith [hε.2]

open Classical in
/-- The function that is `f n` on date `T n` and `z` on all other dates. -/
def onDates {α : Type*} (T : ℕ → ℕ) (f : ℕ → α) (z : α) (t : ℕ) : α :=
  if h : ∃ n, T n = t then f h.choose else z

lemma onDates_apply {α : Type*} (hT : StrictMono T) (f : ℕ → α) (z : α) (n : ℕ) :
    onDates T f z (T n) = f n := by
  have h : ∃ k, T k = T n := ⟨n, rfl⟩
  unfold onDates
  rw [dite_eq_left h]
  exact congrArg f (hT.injective h.choose_spec)

lemma onDates_of_notMem {α : Type*} (f : ℕ → α) (z : α) {t : ℕ} (ht : t ∉ range T) :
    onDates T f z t = z := by
  unfold onDates; exact dite_eq_right ht

end QuestionsFail

open QuestionsFail

/-- **Theorem OA.1(ii).** Failure of (F) permits a countable prior on permanent states and a Nash
equilibrium under the prescribed questions. A state with mass at least `1/8` has a unique
competitive price, yet a fixed positive error recurs infinitely often there. The prior gives
every state positive mass. -/
theorem exists_isNashFor_of_not_keepsRefining {R : ℕ → Finset ℝ} (hR : ¬ KeepsRefining R) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (E : Economy market State) (μ : Measure State) (p : ℕ → ℝ)
      (hp : ∀ t, (fun _ ↦ p t) ∈ market.A) (ε : ℝ),
      IsProbabilityMeasure μ ∧ (∀ ω, μ {ω} ≠ 0) ∧ (∀ ω, E.ContinuousClearing ω) ∧
      E.IsNashFor (market.viewQ R) noSignal (μ.map fun ω _ ↦ ω) β
        (fun j _ ↦ PricingRule.timed p fun t ↦ hp t j)
        (fun _ t ↦ market.constAsks (fun _ ↦ p t) (hp t)) ∧
      1 / 8 ≤ μ.real {.star} ∧ E.W .star = {fun _ ↦ 3 / 2} ∧ 0 < ε ∧
      ∃ᶠ t in atTop, E.Γ (market.uni fun _ ↦ p t) .star = ε := by
  obtain ⟨ε, hε, T, hT, hRT, hpow⟩ := exists_dates hR hβ0 hβ1
  have hε0 := hε.1
  set p : ℕ → ℝ := onDates T (fun n ↦ 1 + ρ ε n) (3 / 2) with hpd
  have hpT : ∀ n, p (T n) = 1 + ρ ε n := fun n ↦ onDates_apply hT _ _ n
  have hpo : ∀ t ∉ range T, p t = 3 / 2 := fun t ht ↦ onDates_of_notMem _ _ ht
  have hp1 : ∀ t, p t ∈ Icc (1 : ℝ) (3 / 2) := fun t ↦ by
    by_cases ht : t ∈ range T
    · obtain ⟨n, rfl⟩ := ht
      rw [hpT]
      exact ⟨by linarith [ρ_pos hε0 n], by linarith [ρ_le hε0 n, hε.2]⟩
    · rw [hpo t ht]; norm_num
  have hp : ∀ t, (fun _ ↦ p t) ∈ market.A := fun t _ ↦
    ⟨by change 0 ≤ p t; linarith [(hp1 t).1], by change p t ≤ 2; linarith [(hp1 t).2]⟩
  have hon : ∀ n ω j, (economy hε0).cu (fun _ ↦ p (T n)) ω j = p (T n) + gap ε n ω :=
    fun n ω j ↦ by
      have h1 := ρ_pos hε0 n
      rw [cu_economy hε0 (hp _), hpT, extra_eq hε0, max_eq_right (by linarith), min_eq_right]
      linarith [ρ_le hε0 n, gap_le hε0 n ω, hε.2]
  have hoff : ∀ t ∉ range T, ∀ ω j, (economy hε0).cu (fun _ ↦ p t) ω j = p t := fun t ht ω j ↦ by
    rw [cu_economy hε0 (hp _), hpo t ht, min_eq_left]
    linarith [le_max_right (1 : ℝ) (3 / 2), extra_nonneg hε0 ω (3 / 2)]
  refine ⟨economy hε0, prior ε, p, hp, ε, isProbabilityMeasure_prior hε, prior_ne_zero hε,
    continuousClearing_economy hε0, ?_, le_prior_star hε, W_economy_star hε0, hε0, ?_⟩
  · refine isNashFor (θ := fun ω _ ↦ ω) hε hβ0 hβ1 hT hRT hpow hp (fun n ↦ ?_) hoff hon
    rw [hpT]
    exact ⟨by linarith [ρ_pos hε0 n], by linarith [ρ_le hε0 n, hε.2]⟩
  · refine (hT.tendsto_atTop.frequently (p := fun t ↦
      (economy hε0).Γ (market.uni fun _ ↦ p t) .star = ε)
      (Eventually.of_forall fun n ↦ ?_).frequently)
    rw [Economy.Γ_uni _ (hp _)]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hon, sub_add_cancel_left, abs_neg]
    exact abs_of_pos hε0

namespace QuestionsFail

/-- The economies in which the clearing price is `θ`, whatever the prices are. -/
def givenPrice : Economy market (Icc (1 : ℝ) 2) :=
  meanEconomy market (fun _ θ _ ↦ θ) fun _ _ θ _ ↦
    ⟨(zero_add (1 : ℝ)).le.trans θ.2.1, θ.2.2⟩

end QuestionsFail

/-- **Constant prices after Theorem OA.1.** With a time-varying economy, the ask can remain at
`1` throughout. With probability at least `1/8` a fixed positive error recurs infinitely often.
The tested questions are specified by date. -/
theorem exists_isNashFor_constant_of_not_keepsRefining {R : ℕ → Finset ℝ} (hR : ¬ KeepsRefining R)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h1 : (fun _ ↦ 1) ∈ market.A) :
    ∃ (E : Economy market (Icc (1 : ℝ) 2)) (θ : State → ℕ → Icc (1 : ℝ) 2) (μ : Measure State)
      (ε : ℝ), IsProbabilityMeasure μ ∧ (∀ ω, μ {ω} ≠ 0) ∧
      E.IsNashFor (market.viewQ R) noSignal (μ.map θ) β
        (fun j _ ↦ PricingRule.const 1 (h1 j)) (fun _ _ ↦ market.constAsks (fun _ ↦ 1) h1) ∧
      1 / 8 ≤ μ.real {.star} ∧ 0 < ε ∧
      ∃ᶠ t in atTop, E.Γ (market.uni fun _ ↦ 1) (θ .star t) = ε := by
  obtain ⟨ε, hε, T, hT, hRT, hpow⟩ := exists_dates hR hβ0 hβ1
  have hε0 := hε.1
  let θ : State → ℕ → Icc (1 : ℝ) 2 := fun ω ↦ onDates T (fun n ↦ ⟨1 + gap ε n ω,
    by linarith [gap_nonneg hε0 n ω], by linarith [gap_le hε0 n ω, hε.2]⟩) ⟨1, le_rfl, one_le_two⟩
  have hcu : ∀ η j, givenPrice.cu (fun _ ↦ 1) η j = η := fun η j ↦
    congrFun (cu_meanEconomy h1 η) j
  have hon : ∀ n ω j, givenPrice.cu (fun _ ↦ 1) (θ ω (T n)) j = 1 + gap ε n ω := fun n ω j ↦ by
    rw [hcu]; exact congrArg Subtype.val (onDates_apply hT _ _ n)
  have hoff : ∀ t ∉ range T, ∀ ω j, givenPrice.cu (fun _ ↦ 1) (θ ω t) j = 1 := fun t ht ω j ↦ by
    rw [hcu]; exact congrArg Subtype.val (onDates_of_notMem _ _ ht)
  refine ⟨givenPrice, θ, prior ε, ε, isProbabilityMeasure_prior hε, prior_ne_zero hε, ?_,
    le_prior_star hε, hε0, ?_⟩
  · exact isNashFor (p := fun _ ↦ 1) hε hβ0 hβ1 hT hRT hpow (fun _ ↦ h1)
      (fun _ ↦ ⟨le_rfl, by norm_num⟩) hoff hon
  · refine (hT.tendsto_atTop.frequently (p := fun t ↦
      givenPrice.Γ (market.uni fun _ ↦ 1) (θ .star t) = ε)
      (Eventually.of_forall fun n ↦ ?_).frequently)
    rw [Economy.Γ_uni _ h1]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hon, sub_add_cancel_left, abs_neg]
    exact abs_of_pos hε0

end PostedPrices
