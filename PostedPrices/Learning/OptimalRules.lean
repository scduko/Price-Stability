/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Surprise

/-!
# Optimality of decision rules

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
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}
  {D : RepeatedProblem S Ω Obs} {β : ℝ}

lemma histMeas_drop {α : Type*} [MeasurableSpace α] {n : ℕ} {H : α → List (A × Obs)}
    (hH : HistMeas n H) (k : ℕ) : HistMeas (n - k) fun a ↦ (H a).drop k := by
  obtain ⟨G, hG, hGH⟩ := hH
  refine ⟨fun a i ↦ G a ⟨k + i, by omega⟩, ?_, fun a ↦ ?_⟩
  · exact measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).comp hG
  · dsimp only
    rw [hGH]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

open Classical in
/-- Follow `φ` until the history `h` occurs and `ψ` from then on. -/
def splice (φ ψ : Rule S Obs) (h : List (A × Obs)) : Rule S Obs where
  toFun l := if h <:+ l then ψ l else φ l
  mem' l := by split_ifs; exacts [ψ.mem l, φ.mem l]
  measurable' n := by
    refine Measurable.ite ?_ (ψ.measurable' n) (φ.measurable' n)
    have h1 : HistMeas n fun f : Fin n → A × Obs ↦ List.ofFn f := ⟨id, measurable_id, fun _ ↦ rfl⟩
    have h2 := (histMeas_drop h1 (n - h.length)).measurableSet_eq h
    convert h2 using 1
    ext f
    simp only [mem_ofPred_eq, List.suffix_iff_eq_drop, List.length_ofFn, eq_comm]

lemma splice_of_suffix {φ ψ : Rule S Obs} {h l : List (A × Obs)} (hl : h <:+ l) :
    splice φ ψ h l = ψ l := by
  classical
  exact ite_eq_left hl

lemma splice_of_not_suffix {φ ψ : Rule S Obs} {h l : List (A × Obs)} (hl : ¬ h <:+ l) :
    splice φ ψ h l = φ l := by
  classical
  exact ite_eq_right hl

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma suffix_hist_iff (φ : Rule S Obs) (ω : Ω) (h : List (A × Obs)) (t : ℕ) :
    h <:+ D.hist φ ω t ↔ h.length ≤ t ∧ D.hist φ ω h.length = h := by
  constructor
  · intro hs
    have hl : h.length ≤ t := by simpa using hs.length_le
    refine ⟨hl, ?_⟩
    have h1 := hist_suffix (D := D) φ ω hl
    exact (List.suffix_of_suffix_length_le h1 hs (by simp)).eq_of_length (by simp)
  · rintro ⟨hl, h1⟩
    have := hist_suffix (D := D) φ ω hl
    rwa [h1] at this

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma hist_add (φ : Rule S Obs) (ω : Ω) (s n : ℕ) :
    D.hist φ ω (s + n) = D.path φ ω (D.hist φ ω s) n := path_add φ ω [] s n

lemma hist_splice_of_le {φ ψ : Rule S Obs} {h : List (A × Obs)} (ω : Ω) {t : ℕ}
    (ht : t ≤ h.length) : D.hist (splice φ ψ h) ω t = D.hist φ ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 : splice φ ψ h (D.hist φ ω t) = φ (D.hist φ ω t) := splice_of_not_suffix fun hs ↦ by
      have := hs.length_le; rw [length_hist] at this; omega
    rw [hist_succ, hist_succ, h1, h2]

lemma hist_splice_of_notMem {φ ψ : Rule S Obs} {h : List (A × Obs)} {ω : Ω}
    (hω : ω ∉ D.event φ h) (t : ℕ) : D.hist (splice φ ψ h) ω t = D.hist φ ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 : splice φ ψ h (D.hist φ ω t) = φ (D.hist φ ω t) := splice_of_not_suffix fun hs ↦
      hω ((suffix_hist_iff φ ω h t).1 hs).2
    rw [hist_succ, hist_succ, ih, h2]

lemma path_splice (φ ψ : Rule S Obs) (h : List (A × Obs)) (ω : Ω) (n : ℕ) :
    h <:+ D.path ψ ω h n ∧ D.path (splice φ ψ h) ω h n = D.path ψ ω h n := by
  induction n with
  | zero => exact ⟨List.suffix_rfl, rfl⟩
  | succ n ih =>
    have h1 : splice φ ψ h (D.path ψ ω h n) = ψ (D.path ψ ω h n) := splice_of_suffix ih.1
    refine ⟨?_, ?_⟩
    · rw [path_succ]; exact ih.1.trans (List.suffix_cons _ _)
    · rw [path_succ, path_succ, ih.2, h1]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- The payoff from the first period on is that of the periods before `s` plus the discounted payoff
after the history at `s`. -/
lemma payoff_nil_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ : Rule S Obs) (ω : Ω) (s : ℕ) :
    D.payoff β φ [] ω = ∑ t ∈ Finset.range s, β ^ t * D.laterProfit φ [] t ω +
      β ^ s * D.payoff β φ (D.hist φ ω s) ω := by
  rw [payoff, ← (summable_payoff hβ0 hβ1 φ [] ω).sum_add_tsum_nat_add s, payoff, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have : D.laterProfit φ [] (n + s) ω = D.laterProfit φ (D.hist φ ω s) n ω := by
    unfold laterProfit
    rw [length_hist, add_comm n s]
    simp only [List.length_nil, zero_add]
    rw [show D.path φ ω [] (s + n) = D.path φ ω (D.hist φ ω s) n from path_add φ ω [] s n]
  rw [this, pow_add]; ring

lemma payoff_splice (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ ψ : Rule S Obs) (h : List (A × Obs))
    (ω : Ω) : D.payoff β (splice φ ψ h) [] ω = D.payoff β φ [] ω +
      (D.event φ h).indicator
        (fun ω ↦ β ^ h.length * (D.payoff β ψ h ω - D.payoff β φ h ω)) ω := by
  by_cases hω : ω ∈ D.event φ h
  · rw [indicator_of_mem hω, payoff_nil_eq hβ0 hβ1 _ ω h.length,
      payoff_nil_eq hβ0 hβ1 φ ω h.length, hist_splice_of_le ω le_rfl]
    have h1 : D.hist φ ω h.length = h := hω
    have h2 : D.payoff β (splice φ ψ h) h ω = D.payoff β ψ h ω := by
      refine tsum_congr fun n ↦ ?_
      obtain ⟨h3, h4⟩ := path_splice (D := D) φ ψ h ω n
      unfold laterProfit
      rw [h4, splice_of_suffix h3]
    have h5 : ∑ t ∈ Finset.range h.length, β ^ t * D.laterProfit (splice φ ψ h) [] t ω =
        ∑ t ∈ Finset.range h.length, β ^ t * D.laterProfit φ [] t ω := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht := Finset.mem_range.1 ht
      have h6 := hist_splice_of_le (D := D) (φ := φ) (ψ := ψ) (h := h) ω ht.le
      unfold laterProfit
      change β ^ t * D.profit _ (splice φ ψ h (D.hist _ ω t)) ω =
        β ^ t * D.profit _ (φ (D.hist φ ω t)) ω
      rw [h6, splice_of_not_suffix fun hs ↦ by
        have := hs.length_le; rw [length_hist] at this; omega]
    rw [h1, h2, h5]; ring
  · rw [indicator_of_notMem hω, add_zero]
    refine tsum_congr fun t ↦ ?_
    unfold laterProfit
    change β ^ t * D.profit _ (splice φ ψ h (D.hist _ ω t)) ω =
        β ^ t * D.profit _ (φ (D.hist φ ω t)) ω
    rw [hist_splice_of_notMem hω, splice_of_not_suffix fun hs ↦
      hω ((suffix_hist_iff φ ω h t).1 hs).2]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma value_nil {μ : Measure Ω} [IsProbabilityMeasure μ] (φ ψ : Rule S Obs) :
    D.value μ β φ ψ [] = ∫ ω, D.payoff β ψ [] ω ∂μ := by
  rw [value, event_nil, cond_univ]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- At the empty history every optimal rule maximises the expected payoff, including when
the discount factor is zero. -/
lemma IsOptimal.integral_payoff_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Rule S Obs} (h : D.IsOptimal μ β φ) (ψ : Rule S Obs) :
    ∫ ω, D.payoff β ψ [] ω ∂μ ≤ ∫ ω, D.payoff β φ [] ω ∂μ := by
  have := h [] (by simp) ψ
  rwa [value_nil, value_nil] at this

/-- With a positive discount factor, a rule is optimal after every history that has positive
probability if and only if it maximises expected discounted profit from the first period on. -/
theorem isOptimal_iff (hβ0 : 0 < β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Rule S Obs} : D.IsOptimal μ β φ ↔
      ∀ ψ, ∫ ω, D.payoff β ψ [] ω ∂μ ≤ ∫ ω, D.payoff β φ [] ω ∂μ := by
  constructor
  · exact fun h ↦ h.integral_payoff_le
  · intro h l hl ψ
    have h1 := h (splice φ ψ l)
    have hE := measurableSet_event (D := D) φ l
    have i0 := fun χ : Rule S Obs ↦ integrable_payoff (D := D) hβ0.le hβ1 μ χ l
    have i1 : Integrable ((D.event φ l).indicator
        (fun ω ↦ β ^ l.length * (D.payoff β ψ l ω - D.payoff β φ l ω))) μ :=
      (((i0 ψ).sub (i0 φ)).const_mul _).indicator hE
    simp only [payoff_splice hβ0.le hβ1] at h1
    rw [integral_add (integrable_payoff hβ0.le hβ1 μ φ []) i1, integral_indicator hE,
      integral_const_mul] at h1
    have h2 : ∫ ω in D.event φ l, (D.payoff β ψ l ω - D.payoff β φ l ω) ∂μ ≤ 0 := by
      by_contra hcon
      have := mul_pos (pow_pos hβ0 l.length) (not_le.1 hcon)
      linarith
    rw [integral_sub (i0 ψ).integrableOn (i0 φ).integrableOn] at h2
    unfold value ProbabilityTheory.cond
    rw [integral_smul_measure, integral_smul_measure]
    exact smul_le_smul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg

/-- Suppose the countable measurable partition given by `I t` determines the history at each
date `t` under every rule. If the prescribed action is within `ε` of the best expected
current profit on each cell of positive probability, the rule is optimal up to `ε / (1 - β)`
after every history of positive probability. -/
theorem isNearOptimal_of_fibers (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Rule S Obs} {K : ℕ → Type*} [∀ t, Countable (K t)] (I : ∀ t, Ω → K t)
    (hI : ∀ t κ, MeasurableSet (I t ⁻¹' {κ}))
    (hinf : ∀ (ψ : Rule S Obs) t ω ω', I t ω = I t ω' → D.hist ψ ω t = D.hist ψ ω' t)
    {ε : ℝ} (hbest : ∀ t ω₀, ∀ y ∈ S, ∫ ω in I t ⁻¹' {I t ω₀}, D.profit t y ω ∂μ ≤
      ∫ ω in I t ⁻¹' {I t ω₀}, D.profit t (φ (D.hist φ ω₀ t)) ω ∂μ +
        ε * μ.real (I t ⁻¹' {I t ω₀})) : D.IsNearOptimal μ β (fun _ ↦ ε / (1 - β)) φ := by
  intro h hh ψ
  have hE := measurableSet_event (D := D) φ h
  set E := D.event φ h with hEdef
  -- after `h`, the rule `ψ` is the rule that switches to `ψ` once `h` has occurred
  set χ := splice φ ψ h with hχ
  have hpos : 0 < (μ E).toReal := ENNReal.toReal_pos hh (measure_ne_top _ _)
  have key : ∀ n, ∫ ω in E, D.laterProfit ψ h n ω ∂μ ≤
      ∫ ω in E, D.laterProfit φ h n ω ∂μ + ε * μ.real E := by
    intro n
    set t := h.length + n with ht
    have e1 : ∀ ω ∈ E, D.laterProfit ψ h n ω = D.profit t (χ (D.hist χ ω t)) ω := by
      intro ω hω
      have h1 : D.hist χ ω h.length = h := (hist_splice_of_le ω le_rfl).trans hω
      obtain ⟨h3, h4⟩ := path_splice (D := D) φ ψ h ω n
      unfold laterProfit
      rw [ht, hist_add, h1, h4, splice_of_suffix h3]
    have e2 : ∀ ω ∈ E, D.laterProfit φ h n ω = D.profit t (φ (D.hist φ ω t)) ω := by
      intro ω hω
      unfold laterProfit
      rw [ht, hist_add, show D.hist φ ω h.length = h from hω]
    rw [setIntegral_congr_fun hE e1, setIntegral_congr_fun hE e2]
    -- split into the pieces on which the partition index is constant
    have hcover : E = ⋃ κ : K t, E ∩ I t ⁻¹' {κ} := by
      ext ω; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun κ : K t ↦ E ∩ I t ⁻¹' {κ}) := by
      intro κ κ' hne
      refine disjoint_left.2 fun ω h1 h2 ↦ hne ?_
      rw [← show I t ω = κ from h1.2, ← show I t ω = κ' from h2.2]
    have hm : ∀ κ : K t, MeasurableSet (E ∩ I t ⁻¹' {κ}) := fun κ ↦ hE.inter (hI t κ)
    have hint : ∀ ρ : Rule S Obs, Integrable (fun ω ↦ D.profit t (ρ (D.hist ρ ω t)) ω) μ :=
      fun ρ ↦ by
        have := integrable_laterProfit (D := D) μ ρ [] t
        unfold laterProfit at this
        simp only [List.length_nil, zero_add] at this
        exact this
    have s1 := hasSum_integral_iUnion hm hdisj (hint χ).integrableOn
    have s2 := hasSum_integral_iUnion hm hdisj (hint φ).integrableOn
    have s3 := hasSum_integral_iUnion hm hdisj (integrable_const (μ := μ) (1 : ℝ)).integrableOn
    rw [← hcover] at s1 s2 s3
    simp only [setIntegral_const, smul_eq_mul, mul_one] at s3
    refine hasSum_le (fun κ ↦ ?_) s1 (s2.add (s3.mul_left ε))
    rcases (E ∩ I t ⁻¹' {κ}).eq_empty_or_nonempty with he | ⟨ω₀, hω₀, hκ⟩
    · simp [he]
    -- the event `h` is itself known at the start of period `t`
    have hsub : E ∩ I t ⁻¹' {κ} = I t ⁻¹' {I t ω₀} := by
      rw [show I t ω₀ = κ from hκ]
      refine inter_eq_right.2 fun ω hω ↦ ?_
      have h1 : D.hist φ ω t = D.hist φ ω₀ t := hinf φ t ω ω₀ (by
        rw [show I t ω = κ from hω, show I t ω₀ = κ from hκ])
      have h2 : h <:+ D.hist φ ω₀ t := (suffix_hist_iff φ ω₀ h t).2 ⟨by omega, hω₀⟩
      rw [← h1] at h2
      exact ((suffix_hist_iff φ ω h t).1 h2).2
    have hconst : ∀ ρ : Rule S Obs, ∫ ω in I t ⁻¹' {I t ω₀},
        D.profit t (ρ (D.hist ρ ω t)) ω ∂μ =
          ∫ ω in I t ⁻¹' {I t ω₀}, D.profit t (ρ (D.hist ρ ω₀ t)) ω ∂μ := fun ρ ↦
      setIntegral_congr_fun (hI t _) fun ω hω ↦ by
        simp only [hinf ρ t ω ω₀ hω]
    rw [hsub, hconst, hconst]
    exact hbest t ω₀ _ (χ.mem _)
  -- add up over periods
  have hsum : ∀ ρ : Rule S Obs, ∫ ω in E, D.payoff β ρ h ω ∂μ =
      ∑' n, β ^ n * ∫ ω in E, D.laterProfit ρ h n ω ∂μ := fun ρ ↦
    integral_payoff hβ0 hβ1 (μ.restrict E) ρ h
  have h1β : 0 < 1 - β := by linarith
  have hle : ∫ ω in E, D.payoff β ψ h ω ∂μ ≤ ∫ ω in E,
      D.payoff β φ h ω ∂μ + ε / (1 - β) * μ.real E := by
    rw [hsum, hsum]
    have s1 := summable_integral_laterProfit (D := D) hβ0 hβ1 (μ.restrict E) φ h
    have s2 : HasSum (fun n ↦ β ^ n * (ε * μ.real E)) (ε / (1 - β) * μ.real E) := by
      have := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (ε * μ.real E)
      convert this using 1
      rw [div_eq_mul_inv]; ring
    rw [← s2.tsum_eq, ← s1.tsum_add s2.summable]
    refine (summable_integral_laterProfit hβ0 hβ1 (μ.restrict E) ψ h).tsum_le_tsum (fun n ↦ ?_)
      (s1.add s2.summable)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (key n) (pow_nonneg hβ0 n)
  unfold value ProbabilityTheory.cond
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv]
  have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
  rw [mul_add, mul_left_comm, measureReal_def, inv_mul_cancel₀ hpos.ne', mul_one] at h1
  exact h1

/-- Suppose the countable measurable partition given by `I t` determines the history at each
date `t` under every rule. If the prescribed action maximises expected current profit on
each cell of positive probability, the rule is optimal for any `0 ≤ β < 1`. -/
theorem isOptimal_of_fibers (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Rule S Obs} {K : ℕ → Type*} [∀ t, Countable (K t)] (I : ∀ t, Ω → K t)
    (hI : ∀ t κ, MeasurableSet (I t ⁻¹' {κ}))
    (hinf : ∀ (ψ : Rule S Obs) t ω ω', I t ω = I t ω' → D.hist ψ ω t = D.hist ψ ω' t)
    (hbest : ∀ t ω₀, ∀ y ∈ S, ∫ ω in I t ⁻¹' {I t ω₀}, D.profit t y ω ∂μ ≤
      ∫ ω in I t ⁻¹' {I t ω₀}, D.profit t (φ (D.hist φ ω₀ t)) ω ∂μ) : D.IsOptimal μ β φ := by
  have h := isNearOptimal_of_fibers (D := D) hβ0 hβ1 I hI hinf (ε := 0) (φ := φ) (μ := μ)
    fun t ω₀ y hy ↦ by rw [zero_mul, add_zero]; exact hbest t ω₀ y hy
  intro l hl ψ
  simpa using h l hl ψ

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma isOptimal_iff_setIntegral {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} :
    D.IsOptimal μ β φ ↔ ∀ h, μ (D.event φ h) ≠ 0 → ∀ ψ : Rule S Obs,
      ∫ ω in D.event φ h, D.payoff β ψ h ω ∂μ ≤ ∫ ω in D.event φ h, D.payoff β φ h ω ∂μ := by
  refine forall₂_congr fun h hh ↦ forall_congr' fun ψ ↦ ?_
  have hpos : 0 < ((μ (D.event φ h))⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 hh)
  unfold value ProbabilityTheory.cond
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_le_mul_iff_right₀ hpos]

/-- A rule is optimal if it maximises expected current profit in period zero and, almost surely,
maximises current profit in the realised state in every subsequent period. -/
theorem isOptimal_of_first_period (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs}
    (h0 : ∀ y ∈ S, ∫ ω, D.profit 0 y ω ∂μ ≤ ∫ ω, D.profit 0 (φ []) ω ∂μ)
    (h1 : ∀ᵐ ω ∂μ, ∀ t, 1 ≤ t → ∀ y ∈ S, D.profit t y ω ≤ D.profit t (φ (D.hist φ ω t)) ω) :
    D.IsOptimal μ β φ := by
  refine isOptimal_iff_setIntegral.2 fun h _ ψ ↦ ?_
  have hE := measurableSet_event (D := D) φ h
  rw [integral_payoff hβ0 hβ1 (μ.restrict _) ψ h, integral_payoff hβ0 hβ1 (μ.restrict _) φ h]
  refine (summable_integral_laterProfit hβ0 hβ1 (μ.restrict _) ψ h).tsum_le_tsum (fun n ↦ ?_)
    (summable_integral_laterProfit hβ0 hβ1 (μ.restrict _) φ h)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 n)
  rcases Nat.eq_zero_or_pos (h.length + n) with ht | ht
  · obtain ⟨hl, rfl⟩ := Nat.add_eq_zero_iff.1 ht
    obtain rfl := List.length_eq_zero_iff.1 hl
    rw [event_nil, Measure.restrict_univ]
    exact h0 _ (ψ.mem [])
  · refine setIntegral_mono_on_ae (integrable_laterProfit μ ψ h n).integrableOn
      (integrable_laterProfit μ φ h n).integrableOn hE ?_
    filter_upwards [h1] with ω hω hh
    have h2 := hω _ ht _ (ψ.mem (D.path ψ ω h n))
    rw [hist_add, show D.hist φ ω h.length = h from hh] at h2
    exact h2

/-- Let the discount factor be positive. A rule is optimal if, for every other rule, there are
arbitrarily late dates up to which the other rule has not earned more in expectation. -/
theorem isOptimal_of_frequently (hβ0 : 0 < β) (hβ1 : β < 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs}
    (h : ∀ ψ : Rule S Obs, ∃ᶠ T in atTop,
      ∑ t ∈ Finset.range T, β ^ t * ∫ ω, D.profit t (ψ (D.hist ψ ω t)) ω ∂μ ≤
        ∑ t ∈ Finset.range T, β ^ t * ∫ ω, D.profit t (φ (D.hist φ ω t)) ω ∂μ) :
    D.IsOptimal μ β φ := by
  refine (isOptimal_iff hβ0 hβ1).2 fun ψ ↦ ?_
  have key : ∀ χ : Rule S Obs, Tendsto (fun T ↦ ∑ t ∈ Finset.range T, β ^ t *
      ∫ ω, D.profit t (χ (D.hist χ ω t)) ω ∂μ) atTop (𝓝 (∫ ω, D.payoff β χ [] ω ∂μ)) := fun χ ↦ by
    rw [integral_payoff hβ0.le hβ1 μ χ []]
    refine (summable_integral_laterProfit hβ0.le hβ1 μ χ []).hasSum.tendsto_sum_nat.congr fun T ↦
      Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [laterProfit, List.length_nil, zero_add]; rfl
  exact le_of_tendsto_of_tendsto_of_frequently (key ψ) (key φ) (h ψ)

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- The last entry of a nonempty history records the period-zero action and observation. -/
lemma getLast?_hist (φ : Rule S Obs) (ω : Ω) (t : ℕ) :
    (D.hist φ ω (t + 1)).getLast? = some (φ [], D.see 0 (φ []) ω) := by
  induction t with
  | zero => rw [hist_succ]; simp
  | succ t ih =>
    rw [hist_succ, List.getLast?_cons, ih]; rfl

end RepeatedProblem

/-! ### Change of variables -/

namespace RepeatedProblem

variable {A Ω Ω' Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace Obs] {S : Set A} {β : ℝ}

/-- The same decision problem with states `ω'` that lead to the states `f ω'`. -/
def comap (D : RepeatedProblem S Ω Obs) (f : Ω' → Ω) (hf : Measurable f) :
    RepeatedProblem S Ω' Obs where
  see t y ω' := D.see t y (f ω')
  profit t y ω' := D.profit t y (f ω')
  low := D.low
  spread := D.spread
  measurable_see t := (D.measurable_see t).comp (measurable_fst.prodMk (hf.comp measurable_snd))
  measurable_profit' t :=
    (D.measurable_profit' t).comp (measurable_fst.prodMk (hf.comp measurable_snd))
  low_le' t a ha ω' := D.low_le' t a ha (f ω')
  le_high' t a ha ω' := D.le_high' t a ha (f ω')

variable {D : RepeatedProblem S Ω Obs} {f : Ω' → Ω} {hf : Measurable f}

@[simp] lemma comap_path (φ : Rule S Obs) (ω' : Ω') (h : List (A × Obs)) (n : ℕ) :
    (D.comap f hf).path φ ω' h n = D.path φ (f ω') h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path_succ, path_succ, ih]; rfl

@[simp] lemma comap_hist (φ : Rule S Obs) (ω' : Ω') (t : ℕ) :
    (D.comap f hf).hist φ ω' t = D.hist φ (f ω') t := comap_path φ ω' [] t

lemma comap_event (φ : Rule S Obs) (h : List (A × Obs)) :
    (D.comap f hf).event φ h = f ⁻¹' D.event φ h := by
  ext ω'; simp only [event, mem_ofPred_eq, comap_hist, mem_preimage]

lemma comap_payoff (φ : Rule S Obs) (h : List (A × Obs)) (ω' : Ω') :
    (D.comap f hf).payoff β φ h ω' = D.payoff β φ h (f ω') := by
  refine tsum_congr fun n ↦ ?_
  unfold laterProfit
  rw [comap_path]; rfl

/-- Optimality for the distribution of `f` is optimality in the problem with states `ω'`. -/
theorem isOptimal_map_iff [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {φ : Rule S Obs} :
    D.IsOptimal (μ.map f) β φ ↔ (D.comap f hf).IsOptimal μ β φ := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [isOptimal_iff_setIntegral, isOptimal_iff_setIntegral]
  refine forall_congr' fun h ↦ ?_
  have hE := measurableSet_event (D := D) φ h
  rw [Measure.map_apply hf hE, comap_event]
  refine forall_congr' fun _ ↦ forall_congr' fun ψ ↦ ?_
  have : ∀ χ : Rule S Obs, ∫ ω in D.event φ h, D.payoff β χ h ω ∂(μ.map f) =
      ∫ ω' in f ⁻¹' D.event φ h, (D.comap f hf).payoff β χ h ω' ∂μ := fun χ ↦ by
    rw [setIntegral_map hE (measurable_payoff hβ0 hβ1 χ h).aestronglyMeasurable hf.aemeasurable]
    simp only [comap_payoff]
  rw [this, this]

end RepeatedProblem

end PostedPrices
