/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import CompetitiveEquilibriumStability.DiffusePriors.CommonBelief

/-!
# Bounds on the asks that can recur when prices differ within a market

This file completes the proof of Lemma OA.1, on dispersed prices.

* `CommonBelief.ae_tendsto_excess`: if the clearing price is at most `C` from some period on, then
  the total excess of prices over any `z > C` tends to zero;
* `CommonBelief.ae_asks`: for almost every firm, almost surely, all limit points of its asks lie
  between the lower and the upper limit of the clearing price;
* `CommonBelief.ae_liminf_limsup_state_first` gives Lemma OA.1 in the paper's order. Almost
  surely, the bounds hold for almost every seller. `CommonBelief.ae_liminf_limsup` interchanges
  the two almost-everywhere quantifiers.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}
  {μ : Measure (ℕ → M.Cond j X)} {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

omit [Finite J] in
lemma measurable_pricesOf_all : Measurable fun ω : ℕ → M.Cond j X ↦ pricesOf ω :=
  measurable_pi_iff.2 measurable_pricesOf

omit [Finite J] in
/-- Events that depend on finitely many posted prices are public after these periods. -/
lemma isPublic_cylinder {s : Finset ℕ} {S : Set (∀ _ : s, PostedPrice (M.good j))}
    (hS : MeasurableSet S) {t₀ : ℕ} (h : ∀ r ∈ s, r < t₀) :
    IsPublic t₀ {ω : ℕ → M.Cond j X | pricesOf ω ∈ cylinder s S} := fun ψ ↦ by
  have h1 : Measurable[(M.viewC j X).information ψ t₀]
      fun (ω : ℕ → M.Cond j X) (r : s) ↦ pricesOf ω r := by
    refine (@measurable_pi_iff _ _ _ ((M.viewC j X).information ψ t₀) _ _).2 fun r ↦ ?_
    exact (measurable_information_prices ψ r).mono
      (((M.viewC j X).information ψ).mono (h r r.2)) le_rfl
  exact h1 hS

/-- Limits of measures of a growing sequence of sets. -/
lemma tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A : ℕ → Set α} (hA : Monotone A) : Tendsto (fun T ↦ μ.real (A T)) atTop
      (𝓝 (μ.real (⋃ T, A T))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hA)

/-- The price sequences for which the total excess over `z` does not vanish. -/
def excessPersists (g : Good) (z : ℝ) : Set (ℕ → PostedPrice g) :=
  {P | ¬ Tendsto (fun t ↦ excess z (P t)) atTop (𝓝 0)}

lemma measurableSet_excessPersists (g : Good) (z : ℝ) : MeasurableSet (excessPersists g z) :=
  (measurableSet_tendsto (𝓝 0) fun t ↦ measurable_excess z (measurable_pi_apply t)).compl

lemma excessPersists_anti {g : Good} {z z' : ℝ} (h : z ≤ z') :
    excessPersists g z' ⊆ excessPersists g z := fun _ hP h1 ↦ hP
  (squeeze_zero (fun _ ↦ excess_nonneg _ _) (fun _ ↦ excess_anti h _) h1)

lemma excessPersists_of_ge {g : Good} {z : ℝ} (h : g.abar ≤ z) : excessPersists g z = ∅ := by
  ext P
  simp only [excessPersists, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
  simp only [excess_eq_zero h]
  exact tendsto_const_nhds

namespace CommonBelief

variable [MeasurableSingletonClass X] [IsProbabilityMeasure μ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : CommonBelief β μ φ) {z d C ε : ℝ}

omit [Finite J] [MeasurableSingletonClass X] in
lemma measurableSet_lowClearing (C : ℝ) :
    MeasurableSet (lowClearing C : Set (ℕ → M.Cond j X)) := by
  have : (lowClearing C : Set (ℕ → M.Cond j X)) =
      ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t), {ω | (curvesOf ω t).clearing ≤ C} := by
    ext ω; simp [lowClearing, eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_clearingOf t) measurable_const

include h hβ0 hβ1

omit [Finite J] [MeasurableSingletonClass X] in
/-- The bound for public events extends to all events that depend on the whole sequence of posted
prices. -/
lemma bound_tail (hz : z ∈ (M.good j).A) (hd0 : 0 ≤ d) (hd : d ≤ (z - C) / (M.good j).B)
    (hε : 0 ≤ ε) {B : Set (ℕ → PostedPrice (M.good j))} (hB : MeasurableSet B)
    (hBε : ∀ P ∈ B, ∀ᶠ t in atTop, excess z (P t) ≤ ε) :
    (z - (M.good j).k) * (M.κ / (2 * (M.good j).V) / 2) * d ^ 2 *
        μ.real ({ω | pricesOf ω ∈ B} ∩ (lowClearing C ∩ oftenMarked z d)) ≤
      ε * μ.real {ω | pricesOf ω ∈ B} := by
  have hV := (M.good j).V_pos
  have hzk : 0 ≤ z - (M.good j).k := by linarith [hz.1]
  have hs0 : 0 ≤ M.κ / (2 * (M.good j).V) / 2 := by have := M.κ_pos; positivity
  set K := (z - (M.good j).k) * (M.κ / (2 * (M.good j).V) / 2) * d ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set H : Set (ℕ → M.Cond j X) := {ω | pricesOf ω ∈ B} with hH
  have mH : MeasurableSet H := measurable_pricesOf_all hB
  set Bad : Set (ℕ → M.Cond j X) := lowClearing C ∩ oftenMarked z d
  have key : ∀ δ > 0, K * μ.real (H ∩ Bad) ≤ ε * μ.real H + (K + ε + 2 * (M.good j).V) * δ := by
    intro δ hδ
    -- a public event close to `H`
    have : IsProbabilityMeasure (μ.map fun ω ↦ pricesOf ω) :=
      (Measure.isProbabilityMeasure_map_iff measurable_pricesOf_all.aemeasurable).2 inferInstance
    obtain ⟨D, hD, hDB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ.map fun ω : ℕ → M.Cond j X ↦ pricesOf ω)
      (isSetRing_measurableCylinders (α := fun _ : ℕ ↦ PostedPrice (M.good j)))
      ⟨{univ}, countable_singleton _, by
        rw [singleton_subset_iff]; exact univ_mem_measurableCylinders _, by simp⟩
      generateFrom_measurableCylinders.symm hB (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hD
    -- a period after which the excess is small
    set F : ℕ → Set (ℕ → M.Cond j X) := fun t₀ ↦ {ω | ∀ t ≥ t₀, excess z (pricesOf ω t) ≤ ε} with hF
    have hFm : Monotone fun t₀ ↦ H ∩ F t₀ := fun t t' htt' ω hω ↦
      ⟨hω.1, fun r hr ↦ hω.2 r (le_trans htt' hr)⟩
    have hFu : ⋃ t₀, H ∩ F t₀ = H := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, exists_and_left, and_iff_left_iff_imp]
      intro hω
      exact eventually_atTop.1 (hBε _ hω)
    have h1 := tendsto_measureReal_iUnion (μ := μ) hFm
    rw [hFu] at h1
    have h2 : ∀ᶠ t₀ in atTop, μ.real H - δ < μ.real (H ∩ F t₀) :=
      h1.eventually (lt_mem_nhds (by linarith))
    obtain ⟨t₀, ht₀, ht₀s⟩ := (h2.and (eventually_gt_atTop (s.sup id))).exists
    set G : Set (ℕ → M.Cond j X) := {ω | pricesOf ω ∈ cylinder s S} with hG
    have mG : MeasurableSet G := measurable_pricesOf_all (MeasurableSet.cylinder s hS)
    have pG : IsPublic t₀ G := isPublic_cylinder hS fun r hr ↦
      (Finset.le_sup (f := id) hr).trans_lt ht₀s
    have h3 : K * μ.real (G ∩ Bad) ≤ ε * μ.real G + (M.good j).V * μ.real (G \ F t₀) :=
      h.bound_public hβ0 hβ1 hz hd0 hd hε pG
    -- the difference between the two events
    have h4 : μ.real (symmDiff G H) ≤ δ := by
      have h5 : μ (symmDiff G H) < ENNReal.ofReal δ := by
        rw [Measure.map_apply measurable_pricesOf_all
          ((MeasurableSet.cylinder s hS).symmDiff hB)] at hDB
        exact hDB
      exact ENNReal.toReal_le_of_le_ofReal hδ.le h5.le
    have h5 : μ.real (H ∩ Bad) ≤ μ.real (G ∩ Bad) + δ := by
      refine le_trans ?_ (add_le_add le_rfl h4)
      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
      intro ω hω
      by_cases hωG : ω ∈ G
      · exact Or.inl ⟨hωG, hω.2⟩
      · exact Or.inr (Or.inr ⟨hω.1, hωG⟩)
    have h6 : μ.real G ≤ μ.real H + δ := by
      refine le_trans ?_ (add_le_add le_rfl h4)
      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
      intro ω hω
      by_cases hωH : ω ∈ H
      · exact Or.inl hωH
      · exact Or.inr (Or.inl ⟨hω, hωH⟩)
    have h7 : μ.real (H \ F t₀) ≤ δ := by
      have h8 := measureReal_inter_add_sdiff (μ := μ) (s := H) (t := F t₀) (by
        have : F t₀ = ⋂ t, ⋂ (_ : t₀ ≤ t), {ω | excess z (pricesOf ω t) ≤ ε} := by
          ext ω; simp [hF]
        rw [this]
        exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (measurable_excess z (measurable_pricesOf t)) measurable_const)
      linarith
    have h8 : μ.real (G \ F t₀) ≤ 2 * δ := by
      have h9 : μ.real (G \ F t₀) ≤ μ.real (H \ F t₀) + μ.real (symmDiff G H) := by
        refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
        intro ω hω
        by_cases hωH : ω ∈ H
        · exact Or.inl ⟨hωH, hω.2⟩
        · exact Or.inr (Or.inl ⟨hω.1, hωH⟩)
      linarith
    calc K * μ.real (H ∩ Bad) ≤ K * (μ.real (G ∩ Bad) + δ) := mul_le_mul_of_nonneg_left h5 hK0
      _ ≤ (ε * μ.real G + (M.good j).V * μ.real (G \ F t₀)) + K * δ := by rw [mul_add]; linarith
      _ ≤ (ε * (μ.real H + δ) + (M.good j).V * (2 * δ)) + K * δ := by
          have := mul_le_mul_of_nonneg_left h6 hε
          have := mul_le_mul_of_nonneg_left h8 hV.le
          linarith
      _ = ε * μ.real H + (K + ε + 2 * (M.good j).V) * δ := by ring
  have hc : 0 < K + ε + 2 * (M.good j).V := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have := key (η / (K + ε + 2 * (M.good j).V)) (by positivity)
  rwa [mul_div_cancel₀ _ hc.ne'] at this

omit [Finite J] [MeasurableSingletonClass X] in
/-- If the clearing price is at most `C < z` from some period on, then there are infinitely many
marked periods, or the excess over `z` vanishes. -/
lemma ae_marked_or_tendsto (hz : (M.good j).k ≤ z) (hd : d ≤ (z - C) / (M.good j).B) :
    ∀ᵐ ω ∂μ, ω ∈ lowClearing C → ω ∉ oftenMarked z d → pricesOf ω ∉ excessPersists
      (M.good j) z := by
  classical
  have hV := (M.good j).V_pos
  have hs0 : 0 < M.κ / (2 * (M.good j).V) / 2 := by have := M.κ_pos; positivity
  set s := M.κ / (2 * (M.good j).V) / 2 with hs
  have key : ∀ m n : ℕ, ∀ᵐ ω ∂μ, (∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) 0 T ≤ m) →
      (∀ T, count (markedOf z d ω) 0 T ≤ n) →
        Tendsto (fun t ↦ above z (pricesOf ω t)) atTop (𝓝 0) := by
    intro m n
    set S : Set (ℕ → M.Cond j X) := {ω | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) 0 T ≤ m} ∩
      {ω | ∀ T, count (markedOf z d ω) 0 T ≤ n} with hS
    have mS : MeasurableSet S := by
      refine (measurableSet_few C 0 m).inter ?_
      have : {ω : ℕ → M.Cond j X | ∀ T, count (markedOf z d ω) 0 T ≤ n} =
          ⋂ T, {ω | count (markedOf z d ω) 0 T ≤ n} := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun T ↦ measurableSet_le (measurable_count_marked z d 0 T)
        measurable_const
    have h1 : ∀ T, ∑ t ∈ Finset.range T, ∫⁻ ω in S, ENNReal.ofReal (above z (pricesOf ω t)) ∂μ ≤
        ENNReal.ofReal ((1 + m + (n + 1)) / s) := by
      intro T
      have h2 := h.above_le_hits hβ0 hβ1 hd mS (fun ω hω ↦ hω.1) (n + 1) T
      have h3 : ∫ ω in S, (hits z d C 0 (n + 1) (pricesOf ω) (curvesOf ω) T : ℝ) ∂μ ≤ n + 1 := by
        have h4 := integral_mono (integrable_hits (μ := μ) z d C 0 (n + 1) T hd).integrableOn
          (integrable_const ((n : ℝ) + 1)) (μ := μ.restrict S) fun ω ↦ by
            exact_mod_cast hits_le z d C 0 (n + 1) T (pricesOf ω) (curvesOf ω) hd
        refine h4.trans ?_
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) measureReal_le_one
      have h4 : ∫ ω in S, (∑ t ∈ Finset.Ico 0 T,
          if count (markedOf z d ω) 0 t < n + 1 then above z (pricesOf ω t) else 0) ∂μ =
          ∑ t ∈ Finset.range T, ∫ ω in S, above z (pricesOf ω t) ∂μ := by
        rw [← integral_finsetSum _ fun t _ ↦ (integrable_above z t).integrableOn,
          Finset.range_eq_Ico]
        refine setIntegral_congr_fun mS fun ω hω ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        exact ite_eq_left (Nat.lt_succ_of_le (hω.2 t))
      rw [h4] at h2
      have h5 : ∑ t ∈ Finset.range T, ∫⁻ ω in S, ENNReal.ofReal (above z (pricesOf ω t)) ∂μ =
          ENNReal.ofReal (∑ t ∈ Finset.range T, ∫ ω in S, above z (pricesOf ω t) ∂μ) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ integral_nonneg fun ω ↦ above_nonneg _ _]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact (ofReal_integral_eq_lintegral_ofReal (integrable_above z t).integrableOn
          (Eventually.of_forall fun ω ↦ above_nonneg _ _)).symm
      rw [h5]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hs] at h2
      rw [le_div_iff₀ hs0, mul_comm]
      linarith
    have h2 : ∫⁻ ω in S, ∑' t, ENNReal.ofReal (above z (pricesOf ω t)) ∂μ ≠ ⊤ := by
      rw [lintegral_tsum fun t ↦
        (measurable_above z (measurable_pricesOf t)).ennreal_ofReal.aemeasurable]
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ENNReal.tsum_le_of_sum_range_le h1)
    have h3 := ae_lt_top' (Measurable.tsum fun t ↦
      (measurable_above z (measurable_pricesOf t)).ennreal_ofReal).aemeasurable h2
    rw [ae_restrict_iff' mS] at h3
    filter_upwards [h3] with ω hω h5 h6
    have h7 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hω ⟨h5, h6⟩).ne
    have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h7
    simpa [Function.comp_def, ENNReal.toReal_ofReal, above_nonneg] using h8
  have key' := ae_all_iff.2 fun m ↦ ae_all_iff.2 (key m)
  filter_upwards [key', h.consistent] with ω h1 h2 h3 h4 h5
  obtain ⟨m, hm⟩ := (eventually_not_iff_count (e := fun t ↦ C < (curvesOf ω t).clearing) 0).1
    (h3.mono fun t ht ↦ not_lt.2 ht)
  obtain ⟨n, hn⟩ := (eventually_not_iff_count (e := markedOf z d ω) 0).1 (not_frequently.1 h4)
  refine h5 (squeeze_zero (fun _ ↦ excess_nonneg _ _) (fun t ↦ ?_)
    (by simpa using (h1 m n hm hn).const_mul (M.good j).V))
  obtain ⟨a, ha, -⟩ := h2 t
  rw [← ha]
  exact a.excess_le hz

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Low clearing prices rule out many high asks.** Almost surely, if the clearing price is at most
`C` from some period on, then the total excess of prices over any `z > C` tends to zero. -/
theorem ae_tendsto_excess (hC : (M.good j).k ≤ C) (hCz : C < z) :
    ∀ᵐ ω ∂μ, (∀ᶠ t in atTop, (curvesOf ω t).clearing ≤ C) →
      Tendsto (fun t ↦ excess z (pricesOf ω t)) atTop (𝓝 0) := by
  have hV := (M.good j).V_pos
  have hB := (M.good j).B_pos
  have hs0 : 0 < M.κ / (2 * (M.good j).V) / 2 := by have := M.κ_pos; positivity
  set s := M.κ / (2 * (M.good j).V) / 2 with hs
  have hδ : 0 < z - C := by linarith
  set d := (z - C) / (M.good j).B with hd
  have hd0 : 0 < d := by positivity
  set K := (z - C) * s * d ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set a : ℝ → ℝ :=
    fun z ↦ μ.real (lowClearing C ∩ {ω | pricesOf ω ∈ excessPersists (M.good j) z}) with ha
  set b : ℝ → ℝ :=
    fun z ↦ μ.real {ω : ℕ → M.Cond j X | pricesOf ω ∈ excessPersists (M.good j) z} with hb
  have mN : ∀ z, MeasurableSet {ω : ℕ → M.Cond j X | pricesOf ω ∈ excessPersists (M.good j) z} :=
    fun z ↦ measurable_pricesOf_all (measurableSet_excessPersists _ z)
  -- one step
  have step : ∀ ε > 0, ∀ z' ≥ z, K * a z' - 2 * ε * b z' ≤ K * a (z' + ε) - 2 * ε * b (z' + ε) := by
    intro ε hε z' hz'
    rcases le_or_gt (M.good j).abar z' with h1 | h1
    · have h2 : a z' = 0 := by simp only [ha, excessPersists_of_ge h1]; simp
      have h3 : b z' = 0 := by simp only [hb, excessPersists_of_ge h1]; simp
      have h4 : a (z' + ε) = 0 := by
        simp only [ha, excessPersists_of_ge (h1.trans (le_add_of_nonneg_right hε.le))]; simp
      have h5 : b (z' + ε) = 0 := by
        simp only [hb, excessPersists_of_ge (h1.trans (le_add_of_nonneg_right hε.le))]; simp
      rw [h2, h3, h4, h5]
    · have hzA : z' ∈ (M.good j).A := ⟨by linarith, h1.le⟩
      have hdz : d ≤ (z' - C) / (M.good j).B :=
        div_le_div_of_nonneg_right (by linarith) hB.le
      have hsub : {ω : ℕ → M.Cond j X | pricesOf ω ∈ excessPersists (M.good j) (z' + ε)} ⊆
          {ω | pricesOf ω ∈ excessPersists (M.good j) z'} := fun ω hω ↦
        excessPersists_anti (le_add_of_nonneg_right hε.le) hω
      have h2 := h.bound_tail hβ0 hβ1 hzA hd0.le hdz (ε := 2 * ε) (by positivity)
        (B := excessPersists (M.good j) z' \ excessPersists (M.good j) (z' + ε))
        ((measurableSet_excessPersists _ _).diff (measurableSet_excessPersists _ _)) (by
          rintro P ⟨-, hP⟩
          have hP' : Tendsto (fun t ↦ excess (z' + ε) (P t)) atTop (𝓝 0) := not_not.1 hP
          filter_upwards [hP'.eventually (gt_mem_nhds hε)] with t ht
          have := excess_lipschitz (le_add_of_nonneg_right hε.le : z' ≤ z' + ε) (P t)
          linarith)
      set H : Set (ℕ → M.Cond j X) :=
        {ω | pricesOf ω ∈ excessPersists (M.good j) z' \ excessPersists (M.good j) (z' + ε)} with hH
      have h3 : a z' - a (z' + ε) ≤ μ.real (H ∩ (lowClearing C ∩ oftenMarked z' d)) := by
        have h4 : a z' - a (z' + ε) = μ.real (lowClearing C ∩ H) := by
          simp only [ha]
          rw [← measureReal_sdiff (inter_subset_inter_right _ hsub)
            ((measurableSet_lowClearing C).inter (mN _))]
          congr 1
          ext ω
          simp only [hH, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
          tauto
        rw [h4]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [h.ae_marked_or_tendsto hβ0 hβ1 hzA.1 hdz] with ω h5 h6
        refine ⟨h6.2, h6.1, ?_⟩
        by_contra h7
        exact h5 h6.1 h7 h6.2.1
      have h5 : μ.real H = b z' - b (z' + ε) := by
        simp only [hb]
        rw [← measureReal_sdiff hsub (mN _)]
        rfl
      have h6 : K ≤ (z' - (M.good j).k) * s * d ^ 2 := by
        have : z - C ≤ z' - (M.good j).k := by linarith
        have h7 : 0 ≤ s * d ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right this h7
        simp only [hK]
        linarith
      have h8 := mul_le_mul_of_nonneg_left h3 hK0.le
      have h9 := mul_le_mul_of_nonneg_right h6
        (measureReal_nonneg (μ := μ) (s := H ∩ (lowClearing C ∩ oftenMarked z' d)))
      rw [h5, ← hs] at h2
      linarith
  -- all steps
  have h1 : ∀ ε > 0, ∀ l : ℕ, K * a z - 2 * ε * b z ≤
      K * a (z + l * ε) - 2 * ε * b (z + l * ε) := by
    intro ε hε l
    induction l with
    | zero => simp
    | succ l ih =>
      refine ih.trans ((step ε hε (z + l * ε) (le_add_of_nonneg_right (by positivity))).trans
        (le_of_eq ?_))
      push_cast
      ring_nf
  have h2 : ∀ ε > 0, K * a z ≤ 0 + 2 * ε := by
    intro ε hε
    obtain ⟨l, hl⟩ := exists_nat_gt (((M.good j).abar - z) / ε)
    rw [div_lt_iff₀ hε] at hl
    have h3 : (M.good j).abar ≤ z + l * ε := by linarith
    have h4 := h1 ε hε l
    have h5 : a (z + l * ε) = 0 := by simp only [ha, excessPersists_of_ge h3]; simp
    have h6 : b (z + l * ε) = 0 := by simp only [hb, excessPersists_of_ge h3]; simp
    have h7 : b z ≤ 1 := measureReal_le_one
    rw [h5, h6] at h4
    nlinarith
  have h3 : K * a z ≤ 0 := le_of_forall_pos_le_add fun η hη ↦ by
    have := h2 (η / 2) (by positivity)
    linarith
  have h4 : a z = 0 := le_antisymm (nonpos_of_mul_nonpos_right h3 hK0) measureReal_nonneg
  have h5 : ∀ᵐ ω ∂μ, ω ∉ lowClearing C ∩ {ω | pricesOf ω ∈ excessPersists (M.good j) z} := by
    rw [ha, measureReal_eq_zero_iff] at h4
    exact measure_eq_zero_iff_ae_notMem.1 h4
  filter_upwards [h5] with ω h6 h7
  by_contra h8
  exact h6 ⟨h7, h8⟩

end CommonBelief

/-- All limit points of the sequence `y` lie between the lower and the upper limit of `c`. -/
def LimitsBetween (c y : ℕ → ℝ) : Prop :=
  ∀ C, ((∀ᶠ t in atTop, C ≤ c t) → ∀ z < C, ∀ᶠ t in atTop, z ≤ y t) ∧
    ((∀ᶠ t in atTop, c t ≤ C) → ∀ z > C, ∀ᶠ t in atTop, y t ≤ z)

lemma limitsBetween_iff_rat {c y : ℕ → ℝ} : LimitsBetween c y ↔ ∀ q r : ℚ, q < r →
    ((∀ᶠ t in atTop, (r : ℝ) ≤ c t) → ∀ᶠ t in atTop, (q : ℝ) ≤ y t) ∧
      ((∀ᶠ t in atTop, c t ≤ q) → ∀ᶠ t in atTop, y t ≤ r) := by
  constructor
  · intro h q r hqr
    exact ⟨fun h1 ↦ (h r).1 h1 q (by exact_mod_cast hqr),
      fun h1 ↦ (h q).2 h1 r (by exact_mod_cast hqr)⟩
  · intro h C
    constructor
    · intro h1 z hz
      obtain ⟨q, hzq, hqC⟩ := exists_rat_btwn hz
      obtain ⟨r, hqr, hrC⟩ := exists_rat_btwn hqC
      exact ((h q r (by exact_mod_cast hqr)).1 (h1.mono fun t ht ↦ hrC.le.trans ht)).mono
        fun t ht ↦ hzq.le.trans ht
    · intro h1 z hz
      obtain ⟨r, hCr, hrz⟩ := exists_rat_btwn hz
      obtain ⟨q, hCq, hqr⟩ := exists_rat_btwn hCr
      exact ((h q r (by exact_mod_cast hqr)).2 (h1.mono fun t ht ↦ ht.trans hCq.le)).mono
        fun t ht ↦ ht.trans hrz.le

/-- In terms of upper and lower limits. -/
lemma LimitsBetween.liminf_limsup {c y : ℕ → ℝ} (h : LimitsBetween c y) {l u : ℝ}
    (hc : ∀ t, c t ∈ Icc l u) (hy : ∀ t, y t ∈ Icc l u) :
    liminf c atTop ≤ liminf y atTop ∧ liminf y atTop ≤ limsup y atTop ∧
      limsup y atTop ≤ limsup c atTop := by
  have b1 : ∀ {x : ℕ → ℝ}, (∀ t, x t ∈ Icc l u) → IsBoundedUnder (· ≤ ·) atTop x := fun hx ↦
    isBoundedUnder_of ⟨u, fun t ↦ (hx t).2⟩
  have b2 : ∀ {x : ℕ → ℝ}, (∀ t, x t ∈ Icc l u) → IsBoundedUnder (· ≥ ·) atTop x := fun hx ↦
    isBoundedUnder_of ⟨l, fun t ↦ (hx t).1⟩
  refine ⟨?_, liminf_le_limsup (b1 hy) (b2 hy), ?_⟩
  · refine le_of_forall_lt fun z hz ↦ ?_
    obtain ⟨z', hz', hz''⟩ := exists_between hz
    obtain ⟨C, hC, hC'⟩ := exists_between hz''
    have h1 := (h C).1 ((eventually_lt_of_lt_liminf hC' (b2 hc)).mono fun t ht ↦ ht.le) z' hC
    exact hz'.trans_le (le_liminf_of_le (b1 hy).isCoboundedUnder_ge h1)
  · refine le_of_forall_gt fun z hz ↦ ?_
    obtain ⟨z', hz', hz''⟩ := exists_between hz
    obtain ⟨C, hC, hC'⟩ := exists_between hz'
    have h1 := (h C).2 ((eventually_lt_of_limsup_lt hC (b1 hc)).mono fun t ht ↦ ht.le) z' hC'
    exact (limsup_le_of_le (b2 hy).isCoboundedUnder_le h1).trans_lt hz''

lemma measurableSet_limitsBetween {α : Type*} [MeasurableSpace α] {c y : α → ℕ → ℝ}
    (hc : ∀ t, Measurable fun x ↦ c x t) (hy : ∀ t, Measurable fun x ↦ y x t) :
    MeasurableSet {x | LimitsBetween (c x) (y x)} := by
  have ev : ∀ {f g : α → ℕ → ℝ}, (∀ t, Measurable fun x ↦ f x t) → (∀ t, Measurable fun x ↦ g x t) →
      MeasurableSet {x | ∀ᶠ t in atTop, f x t ≤ g x t} := fun {f g} hf hg ↦ by
    have : {x | ∀ᶠ t in atTop, f x t ≤ g x t} =
        ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t), {x | f x t ≤ g x t} := by
      ext x; simp [eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hf t) (hg t)
  have : {x | LimitsBetween (c x) (y x)} = ⋂ q : ℚ, ⋂ r : ℚ, ⋂ (_ : q < r),
      ({x | ∀ᶠ t in atTop, (r : ℝ) ≤ c x t}ᶜ ∪ {x | ∀ᶠ t in atTop, (q : ℝ) ≤ y x t}) ∩
        ({x | ∀ᶠ t in atTop, c x t ≤ q}ᶜ ∪ {x | ∀ᶠ t in atTop, y x t ≤ r}) := by
    ext x
    simp only [mem_ofPred_eq, limitsBetween_iff_rat, mem_iInter, mem_inter_iff, mem_union,
      mem_compl_iff, imp_iff_not_or]
  rw [this]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    ((ev (fun _ ↦ measurable_const) hc).compl.union (ev (fun _ ↦ measurable_const) hy)).inter
      ((ev hc fun _ ↦ measurable_const).compl.union (ev hy fun _ ↦ measurable_const))

namespace CommonBelief

variable [MeasurableSingletonClass X] [IsProbabilityMeasure μ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : CommonBelief β μ φ)

include h hβ0 hβ1

omit [Finite J] [MeasurableSingletonClass X] in
/-- **The lemma on dispersed prices.** For almost every firm, almost surely, all limit points of its
asks lie between the lower and the upper limit of the clearing price. -/
theorem ae_asks : ∀ᵐ i : Firm, ∀ᵐ ω ∂μ,
    LimitsBetween (fun t ↦ (curvesOf ω t).clearing) (askOf φ ω i) := by
  have hB := (M.good j).B_pos
  have h1 : ∀ᵐ ω ∂μ, ∀ q r : ℚ, (M.good j).k ≤ q → q < r →
      (∀ᶠ t in atTop, (curvesOf ω t).clearing ≤ q) →
      Tendsto (fun t ↦ excess (((q : ℝ) + r) / 2) (pricesOf ω t)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun r ↦ ?_
    by_cases hq : (M.good j).k ≤ q ∧ q < r
    · have hqr : (q : ℝ) < r := by exact_mod_cast hq.2
      filter_upwards [h.ae_tendsto_excess hβ0 hβ1 hq.1 (z := ((q : ℝ) + r) / 2) (by linarith)]
        with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  filter_upwards [h.optimal] with i hi
  have h2 : ∀ᵐ ω ∂μ, ∀ q r : ℚ, q < r → (∃ᶠ t in atTop, askOf φ ω i t ∈ Iio (q : ℝ)) →
      ∃ᶠ t in atTop, askOf φ ω i t ∈ Iio (q : ℝ) ∧ (curvesOf ω t).demand (askOf φ ω i t) <
        1 + (r - q) / (M.good j).B := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun r ↦ ?_
    by_cases hqr : q < r
    · have hqr' : (0 : ℝ) < (r - q) / (M.good j).B := by
        have : (q : ℝ) < r := by exact_mod_cast hqr
        exact div_pos (by linarith) hB
      filter_upwards [frequently_demand_lt hβ0 hβ1 hi h.identified
        (measurableSet_Iio (a := (q : ℝ)))
        hqr'] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h1 ↦ absurd h1 hqr
  have h3 : ∀ᵐ ω ∂μ, ∀ r : ℚ, (∃ᶠ t in atTop, askOf φ ω i t ∈ Ioi (r : ℝ)) →
      ∃ᶠ t in atTop, askOf φ ω i t ∈ Ioi (r : ℝ) ∧
        share (askOf φ ω i t) (pricesOf ω t) (curvesOf ω t) = 1 :=
    ae_all_iff.2 fun r ↦ frequently_sold hβ0 hβ1 hi h.identified measurableSet_Ioi
  filter_upwards [h1, h2, h3, h.consistent] with ω h1 h2 h3 h4
  refine limitsBetween_iff_rat.2 fun q r hqr ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · by_contra hcon
    have h5 : ∃ᶠ t in atTop, askOf φ ω i t ∈ Iio (q : ℝ) := by
      refine (not_eventually.1 hcon).mono fun t ht ↦ ?_
      exact not_le.1 ht
    obtain ⟨t, ⟨h6, h7⟩, h8⟩ := ((h2 q r hqr h5).and_eventually hc).exists
    have hqr' : (0 : ℝ) < (r - q) / (M.good j).B := by
      have : (q : ℝ) < r := by exact_mod_cast hqr
      exact div_pos (by linarith) hB
    have h9 := (curvesOf ω t).clearing_le_of_demand (askOf_mem ω i t) hqr'.le h7
    rw [mul_div_cancel₀ _ hB.ne'] at h9
    have h10 : askOf φ ω i t < q := h6
    linarith
  · have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
    have hkq : (M.good j).k ≤ q := by
      obtain ⟨t, ht⟩ := hc.exists
      have h5 := (curvesOf ω t).one_mem.1
      have h6 : (curvesOf ω t) 1 ≤ q := ht
      linarith [(M.good j).κ_pos]
    have h5 := h1 q r hkq hqr hc
    have hd : 0 < ((r : ℝ) - q) / (M.good j).B := div_pos (by linarith) hB
    have h6 : ∀ᶠ t in atTop, ¬ Marked r ((r - q) / (M.good j).B) (pricesOf ω) t := by
      filter_upwards [h5.eventually (gt_mem_nhds (show 0 < ((r : ℝ) - q) / 2 *
        ((r - q) / (M.good j).B) by positivity))] with t ht hm
      obtain ⟨a, ha, -⟩ := h4 t
      have h7 := a.above_le (z := ((q : ℝ) + r) / 2) (z' := r) (by linarith)
      rw [ha] at h7
      have h8 : ((r : ℝ) - q) / 2 * ((r - q) / (M.good j).B) ≤
          ((r : ℝ) - q) / 2 * above r (pricesOf ω t) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      have h9 : (r : ℝ) - (q + r) / 2 = (r - q) / 2 := by ring
      rw [h9] at h7
      linarith
    by_contra hcon
    have h7 : ∃ᶠ t in atTop, askOf φ ω i t ∈ Ioi (r : ℝ) := by
      refine (not_eventually.1 hcon).mono fun t ht ↦ ?_
      exact not_le.1 ht
    obtain ⟨t, ⟨h8, h9⟩, h10, h11⟩ := ((h3 r h7).and_eventually (h6.and hc)).exists
    have h12 : OffSale r ((r - q) / (M.good j).B) (pricesOf ω) (curvesOf ω) (askOf φ ω i) t :=
      ⟨h10, h8, by rw [h9]; exact one_pos⟩
    exact absurd h11 (not_le.2 (h12.lt_clearing le_rfl))

omit [Finite J] [MeasurableSingletonClass X] in
/-- The lemma for almost all firms at once. -/
theorem ae_ae_asks : ∀ᵐ ω ∂μ, ∀ᵐ i : Firm,
    LimitsBetween (fun t ↦ (curvesOf ω t).clearing) (askOf φ ω i) := by
  refine ae_ae_swap ?_ (h.ae_asks hβ0 hβ1)
  have h1 :
      AEMeasurable (fun x : (ℕ → M.Cond j X) × Firm ↦ (x.1, askOf φ x.1 x.2)) (μ.prod volume) :=
    measurable_fst.aemeasurable.prodMk h.measurable
  have h2 : MeasurableSet {x : (ℕ → M.Cond j X) × (ℕ → ℝ) |
      LimitsBetween (fun t ↦ (curvesOf x.1 t).clearing) x.2} :=
    measurableSet_limitsBetween (fun t ↦ (measurable_clearingOf t).comp measurable_fst)
      fun t ↦ (measurable_pi_apply t).comp measurable_snd
  exact h1.nullMeasurable h2

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Lemma OA.1**, as the paper states it: equation (OA.12). -/
theorem ae_liminf_limsup_state_first : ∀ᵐ ω ∂μ, ∀ᵐ i : Firm,
    liminf (fun t ↦ (curvesOf ω t).clearing) atTop ≤ liminf (askOf φ ω i) atTop ∧
      liminf (askOf φ ω i) atTop ≤ limsup (askOf φ ω i) atTop ∧
      limsup (askOf φ ω i) atTop ≤ limsup (fun t ↦ (curvesOf ω t).clearing) atTop := by
  filter_upwards [h.ae_ae_asks hβ0 hβ1] with ω hi
  filter_upwards [hi] with i hω
  exact hω.liminf_limsup (l := (M.good j).k) (u := (M.good j).abar)
    (fun t ↦ (curvesOf ω t).one_mem_A) fun t ↦ askOf_mem ω i t

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Lemma OA.1**, with the firm fixed first. -/
theorem ae_liminf_limsup : ∀ᵐ i : Firm, ∀ᵐ ω ∂μ,
    liminf (fun t ↦ (curvesOf ω t).clearing) atTop ≤ liminf (askOf φ ω i) atTop ∧
      liminf (askOf φ ω i) atTop ≤ limsup (askOf φ ω i) atTop ∧
      limsup (askOf φ ω i) atTop ≤ limsup (fun t ↦ (curvesOf ω t).clearing) atTop := by
  filter_upwards [h.ae_asks hβ0 hβ1] with i hi
  filter_upwards [hi] with ω hω
  exact hω.liminf_limsup (l := (M.good j).k) (u := (M.good j).abar)
    (fun t ↦ (curvesOf ω t).one_mem_A) fun t ↦ askOf_mem ω i t

end CommonBelief

end PostedPrices
