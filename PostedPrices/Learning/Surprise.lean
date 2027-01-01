/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Problem

/-!
# Doubt and surprise

Doubt `e^t` compares the prediction before period `t` with that period's observation. Surprise
`S^T` is the negative logarithm of the prior probability of the history before period `T`.
`RepeatedProblem.sum_doubt_le_surprise` bounds cumulative doubt by surprise.

`RepeatedProblem.surprise_bounded_iff` characterises bounded surprise by positive prior mass
on states that generate the same history at every horizon under the rule. This implies
`RepeatedProblem.Foresees`, meaning that doubt tends to zero.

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

variable (D)

/-- Doubt `e^t` is the conditional probability assigned to observations other than the one
realised in period `t` in state `ω`. It is one after a history of probability zero. -/
def doubt (μ : Measure Ω) (φ : Rule S Obs) (ω : Ω) (t : ℕ) : ℝ :=
  1 - (μ[|D.event φ (D.hist φ ω t)]).real
    {ω' | D.see t (φ (D.hist φ ω t)) ω' = D.see t (φ (D.hist φ ω t)) ω}

/-- Surprise `S^T = ln (1 / Q(h^T))` before period `T`, with value `∞` for a history of
probability zero. -/
def surprise (μ : Measure Ω) (φ : Rule S Obs) (ω : Ω) (T : ℕ) : ℝ≥0∞ :=
  if μ (D.event φ (D.hist φ ω T)) = 0 then ⊤
  else ENNReal.ofReal (Real.log (1 / μ.real (D.event φ (D.hist φ ω T))))

variable {D}

lemma doubt_nonneg {μ : Measure Ω} (φ : Rule S Obs) (ω : Ω)
    (t : ℕ) : 0 ≤ D.doubt μ φ ω t := by
  unfold doubt
  rcases eq_or_ne (μ (D.event φ (D.hist φ ω t))) 0 with h | h
  · rw [cond_eq_zero_of_meas_eq_zero h]; simp
  rcases eq_or_ne (μ (D.event φ (D.hist φ ω t))) ⊤ with h' | h'
  · have : μ[|D.event φ (D.hist φ ω t)] = 0 := by simp [ProbabilityTheory.cond, h']
    rw [this]; simp
  · have := cond_isProbabilityMeasure_of_finite h h'
    exact sub_nonneg.2 measureReal_le_one

lemma doubt_le_one {μ : Measure Ω} (φ : Rule S Obs) (ω : Ω) (t : ℕ) :
    D.doubt μ φ ω t ≤ 1 := by
  unfold doubt; linarith [measureReal_nonneg (μ := μ[|D.event φ (D.hist φ ω t)])
    (s := {ω' | D.see t (φ (D.hist φ ω t)) ω' = D.see t (φ (D.hist φ ω t)) ω})]

/-- Each state belongs to the event corresponding to the history it generates. -/
lemma mem_event_hist (φ : Rule S Obs) (ω : Ω) (t : ℕ) : ω ∈ D.event φ (D.hist φ ω t) := by
  simp [event]

lemma event_hist_succ (φ : Rule S Obs) (ω : Ω) (t : ℕ) :
    D.event φ (D.hist φ ω (t + 1)) = D.event φ (D.hist φ ω t) ∩
      {ω' | D.see t (φ (D.hist φ ω t)) ω' = D.see t (φ (D.hist φ ω t)) ω} := by
  rw [hist_succ, event_cons, length_hist]

lemma event_hist_antitone (φ : Rule S Obs) (ω : Ω) :
    Antitone fun t ↦ D.event φ (D.hist φ ω t) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [event_hist_succ]; exact inter_subset_left

lemma measure_event_ne_zero_of_le {μ : Measure Ω} {φ : Rule S Obs} {ω : Ω} {s t : ℕ}
    (hst : s ≤ t) (h : μ (D.event φ (D.hist φ ω t)) ≠ 0) : μ (D.event φ (D.hist φ ω s)) ≠ 0 :=
  fun h0 ↦ h (measure_mono_null (event_hist_antitone φ ω hst) h0)

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

omit [MeasurableSingletonClass A] in
lemma measurableSet_see_eq (t : ℕ) (a : A) (o : Obs) : MeasurableSet {ω | D.see t a ω = o} :=
  ((D.measurable_see t).comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton o)

lemma measureReal_event_succ (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Rule S Obs)
    (ω : Ω) (t : ℕ) : μ.real (D.event φ (D.hist φ ω (t + 1))) =
      μ.real (D.event φ (D.hist φ ω t)) * (1 - D.doubt μ φ ω t) := by
  rw [event_hist_succ, doubt, sub_sub_cancel]
  rcases eq_or_ne (μ (D.event φ (D.hist φ ω t))) 0 with h | h
  · rw [measureReal_def, measure_mono_null inter_subset_left h, measureReal_def, h]; simp
  · have h1 : 0 < μ.real (D.event φ (D.hist φ ω t)) := ENNReal.toReal_pos h (measure_ne_top _ _)
    rw [measureReal_def (μ[|D.event φ (D.hist φ ω t)]),
      ProbabilityTheory.cond_apply (measurableSet_event φ _), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← mul_assoc,
      mul_inv_cancel₀ h1.ne', one_mul]

lemma doubt_lt_one {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} {ω : Ω}
    {t : ℕ} (h : μ (D.event φ (D.hist φ ω (t + 1))) ≠ 0) : D.doubt μ φ ω t < 1 := by
  have h1 := measureReal_event_succ (D := D) μ φ ω t
  have h2 : 0 < μ.real (D.event φ (D.hist φ ω (t + 1))) :=
    ENNReal.toReal_pos h (measure_ne_top _ _)
  have h3 : 0 ≤ μ.real (D.event φ (D.hist φ ω t)) := measureReal_nonneg
  by_contra hcon
  have h4 : 1 - D.doubt μ φ ω t ≤ 0 := by linarith [not_lt.1 hcon]
  linarith [mul_nonpos_of_nonneg_of_nonpos h3 h4]

/-- For a history of positive probability, surprise is the sum of the negative logs of the
conditional observation probabilities. -/
theorem log_eq_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Rule S Obs) (ω : Ω)
    (T : ℕ) (h : μ (D.event φ (D.hist φ ω T)) ≠ 0) :
    Real.log (1 / μ.real (D.event φ (D.hist φ ω T))) =
      ∑ t ∈ Finset.range T, Real.log (1 / (1 - D.doubt μ φ ω t)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h0 := measure_event_ne_zero_of_le (Nat.le_succ T) h
    have h1 : 0 < μ.real (D.event φ (D.hist φ ω T)) :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have h2 := doubt_lt_one h
    rw [Finset.sum_range_succ, ← ih h0, measureReal_event_succ,
      ← Real.log_mul (by positivity) (one_div_pos.2 (sub_pos.2 h2)).ne', one_div_mul_one_div]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma log_nonneg_event (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Rule S Obs)
    (h : List (A × Obs)) : 0 ≤ Real.log (1 / μ.real (D.event φ h)) := by
  rw [one_div, Real.log_inv, neg_nonneg]
  exact Real.log_nonpos measureReal_nonneg measureReal_le_one

/-- Cumulative doubt is bounded by surprise for a history of positive probability. -/
theorem sum_doubt_le_log (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Rule S Obs) (ω : Ω)
    (T : ℕ) (h : μ (D.event φ (D.hist φ ω T)) ≠ 0) :
    ∑ t ∈ Finset.range T, D.doubt μ φ ω t ≤
      Real.log (1 / μ.real (D.event φ (D.hist φ ω T))) := by
  rw [log_eq_sum μ φ ω T h]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have h1 : D.doubt μ φ ω t < 1 :=
    doubt_lt_one (measure_event_ne_zero_of_le (Finset.mem_range.1 ht) h)
  rw [one_div, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (sub_pos.2 h1)]

theorem sum_doubt_le_surprise (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Rule S Obs)
    (ω : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, D.doubt μ φ ω t) ≤ D.surprise μ φ ω T := by
  unfold surprise
  split_ifs with h
  · exact le_top
  · exact ENNReal.ofReal_le_ofReal (sum_doubt_le_log μ φ ω T h)

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- If the realised state has prior probability at least `ε > 0`, surprise is at most `ln (1 /
ε)`. -/
theorem surprise_le_log {μ : Measure Ω} [IsProbabilityMeasure μ] (φ : Rule S Obs) {ω : Ω}
    {ε : ℝ} (hε : 0 < ε) (h : ε ≤ μ.real {ω}) (T : ℕ) :
    D.surprise μ φ ω T ≤ ENNReal.ofReal (Real.log (1 / ε)) := by
  have h1 : ε ≤ μ.real (D.event φ (D.hist φ ω T)) :=
    h.trans (measureReal_mono (singleton_subset_iff.2 (mem_event_hist φ ω T)))
  have h2 : μ (D.event φ (D.hist φ ω T)) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0] at h1; simp at h1; linarith
  rw [surprise, ite_eq_right h2]
  exact ENNReal.ofReal_le_ofReal
    (Real.log_le_log (one_div_pos.2 (hε.trans_le h1)) (one_div_le_one_div_of_le hε h1))

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma surprise_ne_top_iff {μ : Measure Ω} {φ : Rule S Obs} {ω : Ω} {T : ℕ} :
    D.surprise μ φ ω T ≠ ⊤ ↔ μ (D.event φ (D.hist φ ω T)) ≠ 0 := by
  unfold surprise; split_ifs with h <;> simp [h]

/-! ### What a grain of truth amounts to -/

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

variable (D) in
/-- States that generate the same histories as `ω` at every horizon under rule `φ`. -/
def alike (φ : Rule S Obs) (ω : Ω) : Set Ω := ⋂ t, D.event φ (D.hist φ ω t)

lemma mem_alike_iff {φ : Rule S Obs} {ω ω' : Ω} :
    ω' ∈ D.alike φ ω ↔ ∀ t, D.hist φ ω' t = D.hist φ ω t := by
  simp only [alike, mem_iInter]
  refine forall_congr' fun t ↦ ?_
  change D.hist φ ω' (D.hist φ ω t).length = _ ↔ _
  rw [length_hist]

lemma mem_alike_self (φ : Rule S Obs) (ω : Ω) : ω ∈ D.alike φ ω :=
  mem_iInter.2 fun _ ↦ mem_event_hist _ _ _

lemma alike_subset (φ : Rule S Obs) (ω : Ω) (t : ℕ) :
    D.alike φ ω ⊆ D.event φ (D.hist φ ω t) := iInter_subset _ t

/-- Positive prior mass on the realised state implies positive prior mass on its observational
equivalence class. -/
lemma measure_alike_ne_zero {μ : Measure Ω} {φ : Rule S Obs} {ω : Ω} (h : μ {ω} ≠ 0) :
    μ (D.alike φ ω) ≠ 0 := fun h0 ↦
  h (measure_mono_null (singleton_subset_iff.2 (mem_alike_self φ ω)) h0)

variable (D) in
/-- Under belief `μ` and rule `φ`, doubt along the history in state `ω` tends to zero. -/
def Foresees (μ : Measure Ω) (φ : Rule S Obs) (ω : Ω) : Prop :=
  Tendsto (D.doubt μ φ ω) atTop (𝓝 0)

/-- Doubt is one after a history of probability zero. -/
lemma doubt_eq_one {μ : Measure Ω} {φ : Rule S Obs} {ω : Ω} {t : ℕ}
    (h : μ (D.event φ (D.hist φ ω t)) = 0) : D.doubt μ φ ω t = 1 := by
  have h1 : μ[|D.event φ (D.hist φ ω t)] = 0 := cond_eq_zero_of_meas_eq_zero h
  rw [doubt, h1]; simp

/-- Vanishing doubt implies that no finite prefix of the observed history has zero mass. -/
lemma Foresees.ne_zero {μ : Measure Ω} {φ : Rule S Obs} {ω : Ω} (h : D.Foresees μ φ ω) (t : ℕ) :
    μ (D.event φ (D.hist φ ω t)) ≠ 0 := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  have h1 : μ (D.event φ (D.hist φ ω (max s t))) ≠ 0 := fun h0 ↦ by
    have := hs _ (le_max_left s t)
    rw [doubt_eq_one h0] at this
    exact lt_irrefl _ this
  exact measure_event_ne_zero_of_le (le_max_right _ _) h1

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

lemma measurableSet_alike (φ : Rule S Obs) (ω : Ω) : MeasurableSet (D.alike φ ω) :=
  MeasurableSet.iInter fun _ ↦ measurableSet_event _ _

/-- The prior probabilities of successive histories converge to the prior mass on states
generating the same histories at every horizon. -/
lemma tendsto_measure_event (μ : Measure Ω) [IsFiniteMeasure μ] (φ : Rule S Obs) (ω : Ω) :
    Tendsto (fun t ↦ μ (D.event φ (D.hist φ ω t))) atTop (𝓝 (μ (D.alike φ ω))) :=
  tendsto_measure_iInter_atTop (fun _ ↦ (measurableSet_event _ _).nullMeasurableSet)
    (event_hist_antitone φ ω) ⟨0, measure_ne_top _ _⟩

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
theorem surprise_le_log_alike {μ : Measure Ω} (φ : Rule S Obs) {ω : Ω}
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) (h : ε ≤ μ.real (D.event φ (D.hist φ ω T))) :
    D.surprise μ φ ω T ≤ ENNReal.ofReal (Real.log (1 / ε)) := by
  have h1 : 0 < μ.real (D.event φ (D.hist φ ω T)) := hε.trans_le h
  have h2 : μ (D.event φ (D.hist φ ω T)) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at h1
  rw [surprise, ite_eq_right h2]
  exact ENNReal.ofReal_le_ofReal
    (Real.log_le_log (one_div_pos.2 h1) (one_div_le_one_div_of_le hε h))

/-- Surprise stays bounded exactly when the prior assigns positive mass to states generating the
same histories as the realised state at every horizon under `φ`. -/
theorem surprise_bounded_iff {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} {ω : Ω} :
    (∃ C : ℝ, ∀ T, D.surprise μ φ ω T ≤ ENNReal.ofReal C) ↔ μ (D.alike φ ω) ≠ 0 := by
  constructor
  · rintro ⟨C, hC⟩ h0
    have h1 : ∀ T, ENNReal.ofReal (Real.exp (-max C 0)) ≤ μ (D.event φ (D.hist φ ω T)) := fun T ↦ by
      have hne : μ (D.event φ (D.hist φ ω T)) ≠ 0 :=
        surprise_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC T))
      have h2 := (hC T).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
      rw [surprise, ite_eq_right hne, ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)] at h2
      have hpos : 0 < μ.real (D.event φ (D.hist φ ω T)) :=
        ENNReal.toReal_pos hne (measure_ne_top _ _)
      rw [one_div, Real.log_inv] at h2
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 := ge_of_tendsto' (tendsto_measure_event μ φ ω) h1
    rw [h0] at h3
    have h4 := ENNReal.ofReal_pos.2 (Real.exp_pos (-max C 0))
    exact absurd (h4.trans_le h3) (lt_irrefl _)
  · intro h
    exact ⟨_, fun T ↦ surprise_le_log_alike φ (ENNReal.toReal_pos h (measure_ne_top _ _)) T
      (measureReal_mono (alike_subset φ ω T))⟩

/-- Positive prior mass on the observational equivalence class of the realised state implies
summable doubt. -/
theorem summable_doubt {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} {ω : Ω}
    (h : μ (D.alike φ ω) ≠ 0) : Summable (D.doubt μ φ ω) := by
  have hh : ∀ T, μ (D.event φ (D.hist φ ω T)) ≠ 0 := fun T h0 ↦
    h (measure_mono_null (alike_subset φ ω T) h0)
  have hε : 0 < μ.real (D.alike φ ω) := ENNReal.toReal_pos h (measure_ne_top _ _)
  refine summable_of_sum_range_le (c := Real.log (1 / μ.real (D.alike φ ω)))
    (fun t ↦ doubt_nonneg _ _ _) fun T ↦ (sum_doubt_le_log _ _ _ T (hh T)).trans ?_
  have h1 : μ.real (D.alike φ ω) ≤ μ.real (D.event φ (D.hist φ ω T)) :=
    measureReal_mono (alike_subset φ ω T)
  exact Real.log_le_log (one_div_pos.2 (hε.trans_le h1)) (one_div_le_one_div_of_le hε h1)

/-- Positive prior mass on that class implies that doubt tends to zero. -/
theorem foresees_of_alike {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule S Obs} {ω : Ω}
    (h : μ (D.alike φ ω) ≠ 0) : D.Foresees μ φ ω := (summable_doubt h).tendsto_atTop_zero

end RepeatedProblem

end PostedPrices
