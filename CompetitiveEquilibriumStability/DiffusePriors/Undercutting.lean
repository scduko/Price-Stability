/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Recurrence

/-!
# Two bounds for a single firm over many periods

These are the individual parts of the proof of Lemma OA.1, on dispersed prices.

* `sum_sold_lower`: on any event, the number of sales in periods that the firm selects in advance is
  on average at least `κ / (4 V)` times their number, up to a constant that does not depend on the
  horizon;
* `undercut_le`: on an event that the firm knows when it sets its ask, it would not gain by a lower
  ask;
* `card_filter_count_lt`: the combinatorics of stopping after `n` marked dates.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Counting -/

open Classical in
/-- The number of periods `s` with `t₀ ≤ s < t` in which `e` holds. -/
def count (e : ℕ → Prop) (t₀ t : ℕ) : ℕ := ((Finset.Ico t₀ t).filter e).card

open Classical in
lemma count_succ (e : ℕ → Prop) {t₀ t : ℕ} (h : t₀ ≤ t) :
    count e t₀ (t + 1) = count e t₀ t + if e t then 1 else 0 := by
  unfold count
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma count_mono (e : ℕ → Prop) (t₀ : ℕ) : Monotone (count e t₀) := fun s t hst ↦ by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hst))

lemma count_of_le (e : ℕ → Prop) {t₀ t : ℕ} (h : t ≤ t₀) : count e t₀ t = 0 := by
  classical
  unfold count; rw [Finset.Ico_eq_empty_of_le h]; rfl

/-- The number of periods in which `e` holds for one of the first `n` times. -/
lemma card_filter_count_lt (e : ℕ → Prop) (t₀ n : ℕ) (T : ℕ) :
    count (fun t ↦ e t ∧ count e t₀ t < n) t₀ T = min n (count e t₀ T) := by
  classical
  rcases le_or_gt T t₀ with hT | hT
  · rw [count_of_le _ hT, count_of_le _ hT]; simp
  · induction T, hT using Nat.le_induction with
    | base =>
      rw [count_succ _ le_rfl, count_succ _ le_rfl, count_of_le _ le_rfl, count_of_le _ le_rfl]
      by_cases h : e t₀ <;> by_cases hn : 0 < n <;> simp [h, hn] <;> omega
    | succ T hT ih =>
      have h0 : t₀ ≤ T := by omega
      rw [count_succ _ h0, count_succ _ h0, ih]
      by_cases h : e T <;> by_cases hn : count e t₀ T < n <;> simp [h, hn] <;> omega

lemma count_eq_sum (e : ℕ → Prop) [DecidablePred e] (t₀ t : ℕ) :
    (count e t₀ t : ℝ) = ∑ s ∈ Finset.Ico t₀ t, if e s then (1 : ℝ) else 0 := by
  have h : count e t₀ t = ((Finset.Ico t₀ t).filter e).card := by
    unfold count; congr!
  rw [h, Finset.card_filter]; push_cast; rfl

/-- If `e` holds infinitely often, the count grows beyond all bounds. -/
lemma exists_count_ge {e : ℕ → Prop} (h : ∃ᶠ t in atTop, e t) (t₀ n : ℕ) :
    ∃ T, n ≤ count e t₀ T := by
  classical
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨s, hs, hes⟩ := (frequently_atTop.1 h) (max T t₀)
    refine ⟨s + 1, ?_⟩
    rw [count_succ _ ((le_max_right _ _).trans hs), ite_eq_left hes]
    exact Nat.succ_le_succ (hT.trans (count_mono e t₀ ((le_max_left _ _).trans hs)))

/-! ### Sales in selected periods -/

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X]
  [MeasurableSingletonClass X] {j : J} {β : ℝ} {μ : Measure (ℕ → M.Cond j X)}
  [IsProbabilityMeasure μ] {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

omit [Finite J] [MeasurableSingletonClass X] in
/-- A lower bound for the chance of a sale, weighted by a function of what the firm knows. -/
lemma sold_weighted (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) (t : ℕ) {W : (ℕ → M.Cond j X) → ℝ}
    (hW : Measurable[(M.viewC j X).information φ t] W) {C : ℝ} (h0 : ∀ ω, 0 ≤ W ω)
    (h1 : ∀ ω, W ω ≤ C) :
    M.κ / (2 * (M.good j).V) * ∫ ω, W ω ∂μ ≤
      ∫ ω, W ω * (M.viewC j X).sold t (φ ((M.viewC j X).hist φ ω t)) ω ∂μ := by
  set V := M.viewC j X
  set s := M.κ / (2 * (M.good j).V) with hs
  set σ : (ℕ → M.Cond j X) → ℝ := fun ω ↦ V.sold t (φ (V.hist φ ω t)) ω with hσ
  have mσ : Measurable σ := measurable_sold_hist φ t
  have iσ : Integrable σ μ := View.integrable_of_bdd mσ (fun ω ↦ share_nonneg _ _ _)
    fun ω ↦ share_le_one _ _ _
  have hm := (V.information φ).le t
  have hW' : Measurable W := hW.mono hm le_rfl
  have iW : Integrable W μ := View.integrable_of_bdd hW' h0 h1
  have iWσ : Integrable (fun ω ↦ W ω * σ ω) μ := by
    refine View.integrable_of_bdd (hW'.mul mσ) (fun ω ↦ mul_nonneg (h0 ω) (share_nonneg _ _ _))
      (C := C) fun ω ↦ ?_
    exact (mul_le_of_le_one_right (h0 ω) (share_le_one _ _ _)).trans (h1 ω)
  -- the conditional chance of a sale is at least `s`
  have hc : ∀ᵐ ω ∂μ, s ≤ (μ[σ | V.information φ t]) ω := by
    refine ae_le_of_ae_le_trim (hm := hm) ?_
    refine ae_le_of_forall_setIntegral_le (integrable_const s)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) fun G hG _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_const hG,
      ← setIntegral_trim hm stronglyMeasurable_condExp hG, setIntegral_condExp hm iσ hG,
      setIntegral_const, smul_eq_mul, mul_comm]
    obtain ⟨G', hG', rfl⟩ := View.measurableSet_information.1 hG
    refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      ((sold_chance hβ0 hβ1 hφ hid hG').trans ?_)
    · rw [hs]
      exact div_le_div_of_nonneg_left M.κ_pos.le (M.good j).V_pos (by linarith [(M.good j).V_pos])
    set F := {ω | V.sold t (φ (V.hist φ ω t)) ω = 1}
    have mF : MeasurableSet F := measurableSet_eq_fun mσ measurable_const
    have h2 : μ.real ({ω | V.hist φ ω t ∈ G'} ∩ F) =
        ∫ ω in {ω | V.hist φ ω t ∈ G'}, F.indicator (fun _ ↦ 1) ω ∂μ := by
      rw [integral_indicator mF, setIntegral_const, measureReal_restrict_apply mF, inter_comm,
        smul_eq_mul, mul_one]
    refine h2.trans_le (integral_mono ((integrable_const (1 : ℝ)).indicator mF).integrableOn
      iσ.integrableOn fun ω ↦ ?_)
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω]; exact hω.ge
    · rw [indicator_of_notMem hω]; exact share_nonneg _ _ _
  have h2 : ∫ ω, W ω * σ ω ∂μ = ∫ ω, W ω * (μ[σ | V.information φ t]) ω ∂μ := by
    rw [← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable iWσ iσ)
  have i3 : Integrable (fun ω ↦ W ω * (μ[σ | V.information φ t]) ω) μ :=
    integrable_condExp.congr
      (condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable iWσ iσ)
  rw [h2, ← integral_const_mul]
  refine integral_mono_ae (iW.const_mul s) i3 ?_
  filter_upwards [hc] with ω hω
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hω (h0 ω)

omit [Finite J] [IsProbabilityMeasure μ] [MeasurableSingletonClass X] in
lemma measurable_information_sold (t : ℕ) : Measurable[(M.viewC j X).information φ (t + 1)]
    fun ω ↦ (M.viewC j X).sold t (φ ((M.viewC j X).hist φ ω t)) ω :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (View.measurable_information_see (V := M.viewC j X) φ t)

omit [Finite J] [MeasurableSingletonClass X] in
/-- The firm selects periods in advance: `h t` is an event that it knows at the start of period `t`.
The exponential moment of the number of selected periods, weighted by `κ / (4 V)`, minus sales in
them is at most one, whatever the horizon. -/
lemma exp_moment_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {h : ℕ → Set (ℕ → M.Cond j X)}
    (hh : ∀ t, MeasurableSet[(M.viewC j X).information φ t] (h t)) (T : ℕ) :
    ∫ ω, Real.exp (∑ t ∈ Finset.range T, (h t).indicator (fun ω ↦ M.κ / (2 * (M.good j).V) / 2 -
      (M.viewC j X).sold t (φ ((M.viewC j X).hist φ ω t)) ω) ω) ∂μ ≤ 1 := by
  set V := M.viewC j X
  set s := M.κ / (2 * (M.good j).V) with hs
  have hκV := (M.good j).κ_le_V
  have hκ : 0 < M.κ := M.κ_pos
  have hV := (M.good j).V_pos
  have hs0 : 0 < s := div_pos hκ (by linarith)
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by linarith)]
    have : (M.good j).κ = M.κ := rfl
    linarith
  set σ : ℕ → (ℕ → M.Cond j X) → ℝ := fun t ω ↦ V.sold t (φ (V.hist φ ω t)) ω with hσ
  set U : ℕ → (ℕ → M.Cond j X) → ℝ := fun T ω ↦
    ∑ t ∈ Finset.range T, (h t).indicator (fun ω ↦ s / 2 - σ t ω) ω with hU
  have hterm : ∀ t ω, (h t).indicator (fun ω ↦ s / 2 - σ t ω) ω ≤ 1 := fun t ω ↦ by
    refine indicator_apply_le' (fun _ ↦ ?_) fun _ ↦ zero_le_one
    have := share_nonneg ((ω t).1 j) (ω t).2.1 (φ (V.hist φ ω t))
    change s / 2 - share (φ (V.hist φ ω t)) ((ω t).1 j) (ω t).2.1 ≤ 1
    linarith
  have hUT : ∀ T ω, U T ω ≤ T := fun T ω ↦ by
    refine (Finset.sum_le_sum fun t _ ↦ hterm t ω).trans ?_
    simp
  have mU : ∀ T, Measurable[V.information φ T] (U T) := fun T ↦ by
    refine Finset.measurable_sum (m := V.information φ T) _ fun t ht ↦ ?_
    have ht := Finset.mem_range.1 ht
    refine Measurable.indicator (m := V.information φ T) ?_
      ((V.information φ).mono ht.le _ (hh t))
    exact measurable_const.sub
      ((measurable_information_sold t).mono ((V.information φ).mono ht) le_rfl)
  change ∫ ω, Real.exp (U T ω) ∂μ ≤ 1
  induction T with
  | zero => simp [hU]
  | succ T ih =>
    refine le_trans ?_ ih
    have hm := (V.information φ).le T
    set W : (ℕ → M.Cond j X) → ℝ := fun ω ↦ Real.exp (U T ω) with hW
    have mW : Measurable[V.information φ T] W := Real.measurable_exp.comp (mU T)
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω ↦ (Real.exp_pos _).le
    have hWT : ∀ ω, W ω ≤ Real.exp T := fun ω ↦ Real.exp_le_exp.2 (hUT T ω)
    have mW' : Measurable W := mW.mono hm le_rfl
    have iW : Integrable W μ := View.integrable_of_bdd mW' hW0 hWT
    have mh : MeasurableSet (h T) := hm _ (hh T)
    have mσ : Measurable (σ T) := measurable_sold_hist φ T
    have mWh : Measurable[V.information φ T] ((h T).indicator W) :=
      Measurable.indicator (m := V.information φ T) mW (hh T)
    have hWh0 : ∀ ω, 0 ≤ (h T).indicator W ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ hW0 _) _
    have hWhT : ∀ ω, (h T).indicator W ω ≤ Real.exp T := fun ω ↦
      indicator_apply_le' (fun _ ↦ hWT ω) fun _ ↦ (Real.exp_pos _).le
    have iWh : Integrable ((h T).indicator W) μ := iW.indicator mh
    have key := sold_weighted hβ0 hβ1 hφ hid T mWh hWh0 hWhT
    have iWhσ : Integrable (fun ω ↦ (h T).indicator W ω * σ T ω) μ := by
      refine View.integrable_of_bdd ((mW'.indicator mh).mul mσ)
        (fun ω ↦ mul_nonneg (hWh0 ω) (share_nonneg _ _ _)) (C := Real.exp T) fun ω ↦ ?_
      exact (mul_le_of_le_one_right (hWh0 ω) (share_le_one _ _ _)).trans (hWhT ω)
    -- one more period
    have hstep : ∀ᵐ ω ∂μ, Real.exp (U (T + 1) ω) ≤ W ω - (h T).indicator W ω +
        Real.exp (s / 2) * ((h T).indicator W ω - (h T).indicator W ω * σ T ω / 2) := by
      filter_upwards [ae_sold_zero_or_one hβ0 hβ1 hφ hid T] with ω hω
      have h1 : U (T + 1) ω = U T ω + (h T).indicator (fun ω ↦ s / 2 - σ T ω) ω := by
        simp only [hU, Finset.sum_range_succ]
      rw [h1, Real.exp_add]
      by_cases hωh : ω ∈ h T
      · rw [indicator_of_mem hωh, indicator_of_mem hωh, sub_self, zero_add, Real.exp_sub]
        have hσω : σ T ω = 0 ∨ σ T ω = 1 := hω
        rcases hσω with h2 | h2
        · rw [h2]; simp only [Real.exp_zero, div_one, mul_zero, zero_div, sub_zero]
          rw [mul_comm]
        · rw [h2]
          have h3 : Real.exp (s / 2) / Real.exp 1 ≤ Real.exp (s / 2) * (1 / 2) := by
            rw [div_eq_mul_one_div]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
          calc Real.exp (U T ω) * (Real.exp (s / 2) / Real.exp 1)
              ≤ Real.exp (U T ω) * (Real.exp (s / 2) * (1 / 2)) :=
                mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
            _ = Real.exp (s / 2) * (W ω - W ω * 1 / 2) := by simp only [hW]; ring
      · rw [indicator_of_notMem hωh, indicator_of_notMem hωh]
        simp [hW]
    have mU1 : Measurable fun ω ↦ Real.exp (U (T + 1) ω) :=
      Real.measurable_exp.comp ((mU (T + 1)).mono ((V.information φ).le _) le_rfl)
    have i1 : Integrable (fun ω ↦ Real.exp (U (T + 1) ω)) μ :=
      View.integrable_of_bdd mU1 (fun ω ↦ (Real.exp_pos _).le)
        fun ω ↦ Real.exp_le_exp.2 (hUT (T + 1) ω)
    have h2 := integral_mono_ae i1 ((iW.sub iWh).add
      ((iWh.sub (iWhσ.div_const 2)).const_mul (Real.exp (s / 2)))) hstep
    refine h2.trans ?_
    have e1 : ∫ ω, (W ω - (h T).indicator W ω + Real.exp (s / 2) *
        ((h T).indicator W ω - (h T).indicator W ω * σ T ω / 2)) ∂μ =
        ∫ ω, W ω ∂μ - ∫ ω, (h T).indicator W ω ∂μ + Real.exp (s / 2) *
          (∫ ω, (h T).indicator W ω ∂μ - (∫ ω, (h T).indicator W ω * σ T ω ∂μ) / 2) := by
      have i2 : Integrable (fun ω ↦ (h T).indicator W ω * σ T ω / 2) μ := iWhσ.div_const 2
      have i3 : Integrable (fun ω ↦ Real.exp (s / 2) *
          ((h T).indicator W ω - (h T).indicator W ω * σ T ω / 2)) μ := (iWh.sub i2).const_mul _
      have i4 : Integrable (fun ω ↦ W ω - (h T).indicator W ω) μ := iW.sub iWh
      rw [integral_add i4 i3, integral_sub iW iWh, integral_const_mul, integral_sub iWh i2,
        integral_div]
    refine e1.trans_le ?_
    set I := ∫ ω, (h T).indicator W ω ∂μ with hI
    have hI0 : 0 ≤ I := integral_nonneg hWh0
    -- `exp (s / 2) (1 - s / 2) ≤ 1`
    have h3 : Real.exp (s / 2) * (1 - s / 2) ≤ 1 := by
      have h4 := Real.add_one_le_exp (-(s / 2))
      calc Real.exp (s / 2) * (1 - s / 2) ≤ Real.exp (s / 2) * Real.exp (-(s / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (s / 2) * (I - (∫ ω, (h T).indicator W ω * σ T ω ∂μ) / 2) ≤
        Real.exp (s / 2) * (1 - s / 2) * I := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith
    nlinarith

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Sales in selected periods.** The firm selects periods in advance, and `S` is any event, which
it need not observe. Up to the constant one, expected sales in the selected periods on `S` are at
least `κ / (4 V)` times the expected number of these periods on `S`. -/
theorem sum_sold_lower (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {h : ℕ → Set (ℕ → M.Cond j X)}
    (hh : ∀ t, MeasurableSet[(M.viewC j X).information φ t] (h t)) (T : ℕ)
    (S : Set (ℕ → M.Cond j X)) :
    ∫ ω in S, ∑ t ∈ Finset.range T, (h t).indicator (fun ω ↦ M.κ / (2 * (M.good j).V) / 2 -
      (M.viewC j X).sold t (φ ((M.viewC j X).hist φ ω t)) ω) ω ∂μ ≤ 1 := by
  have key := exp_moment_le hβ0 hβ1 hφ hid hh T
  set V := M.viewC j X
  set U : (ℕ → M.Cond j X) → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, (h t).indicator
    (fun ω ↦ M.κ / (2 * (M.good j).V) / 2 - V.sold t (φ (V.hist φ ω t)) ω) ω with hU
  have mU : Measurable U := by
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    exact (measurable_const.sub (measurable_sold_hist φ t)).indicator
      ((V.information φ).le t _ (hh t))
  have hκV := (M.good j).κ_le_V
  have hκ : 0 < M.κ := M.κ_pos
  have hs0 : 0 ≤ M.κ / (2 * (M.good j).V) / 2 := by have := (M.good j).V_pos; positivity
  have hs1 : M.κ / (2 * (M.good j).V) / 2 ≤ 1 := by
    have hV := (M.good j).V_pos
    have h1 : M.κ / (2 * (M.good j).V) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : (M.good j).κ = M.κ := rfl
      linarith
    linarith
  have hUb : ∀ ω, |U ω| ≤ T := fun ω ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun t _ ↦ ?_).trans (by simp))
    by_cases hω : ω ∈ h t
    · rw [indicator_of_mem hω]
      have h1 := share_nonneg ((ω t).1 j) (ω t).2.1 (φ (V.hist φ ω t))
      have h2 := share_le_one ((ω t).1 j) (ω t).2.1 (φ (V.hist φ ω t))
      change |_ - share (φ (V.hist φ ω t)) ((ω t).1 j) (ω t).2.1| ≤ 1
      rw [abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem hω, abs_zero]; exact zero_le_one
  have iU : Integrable U μ := Integrable.of_bound mU.aestronglyMeasurable T
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hUb ω)
  have iE : Integrable (fun ω ↦ Real.exp (U ω)) μ :=
    View.integrable_of_bdd (Real.measurable_exp.comp mU) (fun ω ↦ (Real.exp_pos _).le)
      fun ω ↦ Real.exp_le_exp.2 ((le_abs_self _).trans (hUb ω))
  calc ∫ ω in S, U ω ∂μ ≤ ∫ ω in S, Real.exp (U ω) ∂μ :=
        integral_mono iU.integrableOn iE.integrableOn fun ω ↦ by
          linarith [Real.add_one_le_exp (U ω)]
    _ ≤ ∫ ω, Real.exp (U ω) ∂μ :=
        setIntegral_le_integral iE (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    _ ≤ 1 := key

omit [Finite J] [MeasurableSingletonClass X] in
/-- **No gain from undercutting.** If the event `q` is known at the start of period `t` and the ask
is at least `z` when it occurs, then the ask `z` does not bring more on `q`. -/
theorem undercut_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {t : ℕ} {q : Set (ℕ → M.Cond j X)}
    (hq : MeasurableSet[(M.viewC j X).information φ t] q) {z : ℝ} (hz : z ∈ (M.good j).A)
    (hqz : ∀ ω ∈ q, z ≤ φ ((M.viewC j X).hist φ ω t)) :
    ∫ ω, q.indicator (fun ω ↦ (M.viewC j X).profit t z ω -
      (M.viewC j X).profit t (φ ((M.viewC j X).hist φ ω t)) ω) ω ∂μ ≤ 0 := by
  have mq := ((M.viewC j X).information φ).le t _ hq
  obtain ⟨G, hG, rfl⟩ := View.measurableSet_information.1 hq
  let ζ := φ.modify (fun y ↦ min y z) (by fun_prop) fun y hy ↦
    ⟨le_min hy.1 hz.1, (min_le_left _ _).trans hy.2⟩
  have h1 := compare_asks hβ0 hβ1 hφ hid hG ζ MeasurableSet.empty fun ω _ _ ↦
    Or.inr (min_le_left _ _)
  simp only [inter_empty, measureReal_empty, mul_zero, add_zero] at h1
  rw [integral_indicator mq, integral_sub (View.integrable_profit μ hz t).integrableOn
    (integrable_profit_hist φ t).integrableOn, sub_nonpos]
  refine le_trans (le_of_eq ?_) h1
  refine setIntegral_congr_fun mq fun ω hω ↦ ?_
  change _ = (M.viewC j X).profit t (min (φ ((M.viewC j X).hist φ ω t)) z) ω
  rw [min_eq_right (hqz ω hω)]

end PostedPrices
