/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Convergence

/-!
# Firms that consider finitely many paths possible

This file formalizes Theorem 4(i). If a firm considers finitely many sequences of market conditions
possible, it is enough that it sees whether it turned anybody away (assumption (C⁻)).

* `View.bad_periods_le`: such a firm sells its unit at marginal value except in at most `n - 1`
  periods, where `n` is the number of sequences that it considers possible.
* `Economy.tsum_Γ_le_of_finite`: the resulting bound for the pricing error.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- A sequence of finite sets that decreases and has a common element changes at most `n - 1` times,
where `n` is the number of elements of the first set. -/
lemma card_changes_le {α : Type*} {S : ℕ → Finset α} (hS : Antitone S) {x : α}
    (hx : ∀ t, x ∈ S t) :
    {t | S (t + 1) ≠ S t}.Finite ∧ {t | S (t + 1) ≠ S t}.ncard ≤ (S 0).card - 1 := by
  classical
  have key : ∀ T, ((Finset.range T).filter fun t ↦ S (t + 1) ≠ S t).card + (S T).card ≤
      (S 0).card := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        have : (S (T + 1)).card < (S T).card :=
          Finset.card_lt_card ((hS (Nat.le_succ T)).lt_of_ne h)
        omega
      · rw [not_not] at h; rw [h]; exact ih
  have hcard : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ {t | S (t + 1) ≠ S t} → s.card ≤ (S 0).card - 1 := by
    intro s hs
    obtain ⟨T, hT⟩ := s.exists_nat_subset_range
    have h1 : s ⊆ (Finset.range T).filter fun t ↦ S (t + 1) ≠ S t := fun t ht ↦
      Finset.mem_filter.2 ⟨hT ht, hs ht⟩
    have h2 := Finset.card_le_card h1
    have h3 := key T
    have h4 : 0 < (S T).card := Finset.card_pos.2 ⟨x, hx T⟩
    omega
  have hfin : {t | S (t + 1) ≠ S t}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf ((S 0).card - 1 + 1)
    have := hcard s hs
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard _ (by simp)

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  {V : View g Ω Obs} {β : ℝ} [MeasurableSingletonClass Obs]

omit [MeasurableSingletonClass Obs] in
lemma measurable_marginal (t : ℕ) : Measurable (V.marginal t) :=
  measurable_marginalValue (measurable_fst.comp (V.measurable_cond t))
    (measurable_snd.comp (V.measurable_cond t))

/-- In a period in which the firm rules nothing out, it sells the unit in full at marginal value.
Here, `s` is a finite set of states that has probability one. -/
lemma ask_eq_marginal_of_no_news (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) (hS : V.SeesSales)
    (hW : V.SeesWhetherAway) {s : Finset Ω} (hs : μ (↑s : Set Ω)ᶜ = 0) {ω₀ : Ω}
    (hω₀ : ω₀ ∈ s) {t : ℕ} (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0)
    (hnews : ∀ ω ∈ s, ω ∈ V.event φ (V.hist φ ω₀ t) →
      V.see t (φ (V.hist φ ω₀ t)) ω = V.see t (φ (V.hist φ ω₀ t)) ω₀) :
    φ (V.hist φ ω₀ t) = V.marginal t ω₀ ∧ V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1 := by
  set h := V.hist φ ω₀ t with hhd
  have hl : h.length = t := length_hist φ ω₀ t
  set y := φ h with hyd
  have hy : y ∈ g.A := φ.mem h
  set ν := μ[|V.event φ h] with hν
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hh
  have hEv : MeasurableSet (V.event φ h) := measurableSet_event φ h
  -- a set that contains all states that are still possible has probability one
  have hone : ∀ D : Set Ω, MeasurableSet D → (∀ ω ∈ s, ω ∈ V.event φ h → ω ∈ D) →
      ν.real D = 1 := by
    intro D hD hsub
    have h0 : ν Dᶜ = 0 := by
      rw [hν, ProbabilityTheory.cond_apply hEv]
      have : V.event φ h ∩ Dᶜ ⊆ (↑s : Set Ω)ᶜ := fun ω hω hωs ↦ hω.2 (hsub ω hωs hω.1)
      rw [measure_mono_null this hs, mul_zero]
    rw [measureReal_def, (prob_compl_eq_zero_iff hD).1 h0]; rfl
  have hdoubt : V.doubt μ φ ω₀ t = 0 := by
    have := hone _ (measurableSet_see_eq t y (V.see t y ω₀)) hnews
    simp only [doubt_eq]; rw [← hhd]
    change 1 - ν.real _ = 0
    rw [this, sub_self]
  -- the firm sells its whole unit
  have hsold : V.sold t y ω₀ = 1 := by
    have h1 := unsold hβ0 hβ1 hφ.isNearOptimal hS (ω₀ := ω₀) (t := t) le_rfl hh
    rw [hdoubt, mul_zero, add_zero] at h1
    have h2 : 1 - V.sold t y ω₀ ≤ 0 := nonpos_of_mul_nonpos_right h1 g.κ_pos
    exact le_antisymm (share_le_one _ _ _) (by linarith)
  refine ⟨le_antisymm (le_marginalValue_of_share_pos
    (by unfold sold at hsold; rw [hsold]; exact one_pos)) ?_, hsold⟩
  -- suppose that it turns customers away
  by_contra hcon
  have hcon : y < V.marginal t ω₀ := not_le.1 hcon
  have hmarg : ∀ ω ∈ s, ω ∈ V.event φ h → y < V.marginal t ω := fun ω hω hωE ↦
    (turnedAway_pos_iff _ _ hy).1 ((hW t y hy ω ω₀ (hnews ω hω hωE)).2
      ((turnedAway_pos_iff _ _ hy).2 hcon))
  -- a small increase would preserve a full sale in every remaining state
  classical
  obtain ⟨z, hyz, hz⟩ : ∃ z, y < z ∧ ∀ ω ∈ s.filter (fun ω ↦ ω ∈ V.event φ h),
      z < V.marginal t ω := by
    obtain ⟨ω₁, h1, h2⟩ := (s.filter fun ω ↦ ω ∈ V.event φ h).exists_min_image (V.marginal t)
      ⟨ω₀, Finset.mem_filter.2 ⟨hω₀, mem_event_hist φ ω₀ t⟩⟩
    obtain ⟨z, h3, h4⟩ := exists_between (hmarg ω₁ (Finset.mem_filter.1 h1).1
      (Finset.mem_filter.1 h1).2)
    exact ⟨z, h3, fun ω hω ↦ h4.trans_le (h2 ω hω)⟩
  have hzA : z ∈ g.A := ⟨hy.1.trans hyz.le,
    (hz ω₀ (Finset.mem_filter.2 ⟨hω₀, mem_event_hist φ ω₀ t⟩)).le.trans
      (marginalValue_le_abar _ _)⟩
  have h1 := deviation (e := 0) hβ0 hβ1 hφ.isNearOptimal hh (V.see t y ω₀) (by
    rw [hl, sub_zero]
    exact hone _ (measurableSet_see_eq t y (V.see t y ω₀)) hnews) hzA
  rw [hl, mul_zero, add_zero, add_zero] at h1
  have hD : MeasurableSet {ω | z < V.marginal t ω} :=
    measurableSet_lt measurable_const (measurable_marginal t)
  have h2 := mul_le_integral_profit (V := V) (ν := ν) (t := t) hzA hD fun ω hω ↦ share_of_lt hω
  rw [hone _ hD fun ω hω hωE ↦ hz ω (Finset.mem_filter.2 ⟨hω, hωE⟩), one_mul] at h2
  have h3 : ∫ ω, (y - g.k) * V.sold t y ω ∂ν ≤ y - g.k := by
    have := integral_mono (integrable_profit (V := V) ν hy t) (integrable_const (y - g.k))
      fun ω ↦ profit_le_sub (V := V) hy t ω
    rwa [integral_const, probReal_univ, one_smul] at this
  linarith

/-- **Theorem 4(i)**, first claim. Suppose that a firm sees its sales and whether it turned
customers away. Let its rule be optimal, let its belief be concentrated on `n` states, and let it
not have ruled out the state `ω₀` that occurs. Full sales at marginal value occur except in at
most `n - 1` periods. -/
theorem bad_periods_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) (hS : V.SeesSales) (hW : V.SeesWhetherAway)
    {s : Finset Ω} (hs : μ (↑s : Set Ω)ᶜ = 0) {ω₀ : Ω} (hω₀ : μ {ω₀} ≠ 0) :
    {t | ¬ (φ (V.hist φ ω₀ t) = V.marginal t ω₀ ∧ V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1)}.Finite ∧
    {t | ¬ (φ (V.hist φ ω₀ t) = V.marginal t ω₀ ∧ V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1)}.ncard ≤
      s.card - 1 := by
  classical
  have hmem : ω₀ ∈ s := by
    by_contra h
    exact hω₀ (measure_mono_null (singleton_subset_iff.2 (by simpa using h)) hs)
  have hh : ∀ t, μ (V.event φ (V.hist φ ω₀ t)) ≠ 0 := fun t h0 ↦
    hω₀ (measure_mono_null (singleton_subset_iff.2 (mem_event_hist φ ω₀ t)) h0)
  let S : ℕ → Finset Ω := fun t ↦ s.filter fun ω ↦ ω ∈ V.event φ (V.hist φ ω₀ t)
  have hSanti : Antitone S := fun t t' htt' ω hω ↦ by
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, event_hist_antitone φ ω₀ htt' hω.2⟩
  obtain ⟨hfin, hcard⟩ := card_changes_le hSanti
    (fun t ↦ Finset.mem_filter.2 ⟨hmem, mem_event_hist φ ω₀ t⟩)
  have hsub : {t | ¬ (φ (V.hist φ ω₀ t) = V.marginal t ω₀ ∧
      V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1)} ⊆ {t | S (t + 1) ≠ S t} := by
    intro t ht heq
    refine ht (ask_eq_marginal_of_no_news hβ0 hβ1 hφ hS hW hs hmem (hh t) fun ω hω hωE ↦ ?_)
    have h1 : ω ∈ S (t + 1) := by rw [heq]; exact Finset.mem_filter.2 ⟨hω, hωE⟩
    have h2 := (Finset.mem_filter.1 h1).2
    rw [event_hist_succ] at h2
    exact h2.2
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans ?_)⟩
  exact Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1

end View

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {a : ℕ → M.Asks} {θ : ℕ → Θ} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × Prop))}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Theorem 4(i)**, second claim. Suppose that firms see posted prices, their sales and whether
they turned customers away. Suppose all firms price optimally. Assume each seller assigns positive
probability to its realised path, and suppose firm `i` assigns all its probability to a finite set
`s_i`
of sequences of market
conditions, which has `n_i` elements. Then `∑_t Γ(P^t, θ_t) ≤ (V + B) ∑_j ∫ (n_i - 1) di`. -/
theorem tsum_Γ_le_of_finite (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownCminus measurable_ownCminus sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownCminus measurable_ownCminus j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0)
    {s : ∀ j, Firm → Finset (ℕ → M.Cond j (X j))}
    (hs : ∀ j, ∀ᵐ i, Q j i (↑(s j i) : Set (ℕ → M.Cond j (X j)))ᶜ = 0) :
    ∑' t, ENNReal.ofReal (E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.V + M.B) * ∑ j, ∫⁻ i, (((s j i).card - 1 : ℕ) : ℝ≥0∞) := by
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ E.Γ_nonneg _ _]
  have hΓ : ∀ t, E.Γ (a t).posted (θ t) ≤ ∑ j, ∫ i : Firm,
      (|a t j i - E.m j (a t).posted (θ t)| +
        M.B * (1 - E.σ j (a t j i) (a t).posted (θ t))) := fun t ↦ by
    have := E.Γ_posted (a t) (θ t)
    rw [show E.Γ (a t).posted (θ t) = _ from this]
    exact Finset.sum_le_sum fun j _ ↦ E.integral_abs_sub_c_le (a t) (θ t) j
  have hpos : ∀ t j i, 0 ≤ |a t j i - E.m j (a t).posted (θ t)| +
        M.B * (1 - E.σ j (a t j i) (a t).posted (θ t)) := fun t j i ↦
    add_nonneg (abs_nonneg _) (mul_nonneg M.B_pos.le (sub_nonneg.2 (share_le_one _ _ _)))
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ ↦ hΓ t)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg (hpos t j)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine ofReal_sum_integral_le (fun t i ↦ hpos t j i) (fun t ↦ (integrable_abs_sub (a t) j _).add
    ((E.integrable_σ (a t) (θ t) j).const_mul _)) ?_
  have hfol' := ae_all_iff.2 fun t ↦ hfol t j
  filter_upwards [hfol', hopt j, htruth j, hs j] with i hi hoi hti hsi
  set V := M.view (X := X j) ownCminus measurable_ownCminus j
  set ω₀ := E.truth j (sig j) a θ
  have hVB : 0 ≤ M.V + M.B := add_nonneg M.V_nonneg M.B_pos.le
  obtain ⟨hfin, hcard⟩ := View.bad_periods_le hβ0 hβ1 hoi Market.view_ownCminus_seesSales
    Market.view_ownCminus_seesWhetherAway hsi hti
  set D := {t | ¬ (φ j i (V.hist (φ j i) ω₀ t) = V.marginal t ω₀ ∧
    V.sold t (φ j i (V.hist (φ j i) ω₀ t)) ω₀ = 1)}
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hVB]
  refine ENNReal.ofReal_le_ofReal ?_
  classical
  have h1 : ∀ t ∈ Finset.range T, |a t j i - E.m j (a t).posted (θ t)| +
      M.B * (1 - E.σ j (a t j i) (a t).posted (θ t)) ≤
        if t ∈ hfin.toFinset then M.V + M.B else 0 := by
    intro t _
    by_cases ht : t ∈ D
    · rw [ite_eq_left (hfin.mem_toFinset.2 ht)]
      refine add_le_add ?_ ?_
      · refine le_trans ?_ (M.V_le j)
        have h1 := (a t j).mem i
        have h2 := marginalValue_mem_A ((a t).posted j) (E.v j (a t).posted (θ t))
        change E.m j (a t).posted (θ t) ∈ _ at h2
        rw [abs_le]; unfold Good.V
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      · have : 1 - E.σ j (a t j i) (a t).posted (θ t) ≤ 1 := by
          linarith [show 0 ≤ E.σ j (a t j i) (a t).posted (θ t) from share_nonneg _ _ _]
        calc _ ≤ M.B * 1 := mul_le_mul_of_nonneg_left this M.B_pos.le
          _ = M.B := mul_one _
    · rw [ite_eq_right (fun h ↦ ht (hfin.mem_toFinset.1 h))]
      have ht' := not_not.1 ht
      rw [← hi t] at ht'
      have e1 : a t j i = E.m j (a t).posted (θ t) := ht'.1
      have e2 : E.σ j (a t j i) (a t).posted (θ t) = 1 := ht'.2
      rw [e2, abs_eq_zero.2 (sub_eq_zero.2 e1)]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hVB
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun t ht ↦ ?_) hcard)
  exact (Finset.mem_filter.1 ht).2

end Economy

end PostedPrices
