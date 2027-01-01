/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Prediction.Entropy

/-!
# Convergence almost surely, given how much firms can observe

This file formalizes two results of Section 4.4 for economies that are drawn from an arbitrary
common distribution.

* `Economy.ae_tendsto_average_Γ`, `Economy.IsNashAlong.ae_tendsto_average_Γ`: if what firms see
  before date `T` takes at most `N_T` values, and `ln N_T` grows more slowly than `T`, the average
  pricing error goes to zero almost surely.
* `Economy.ae_tendsto_Γ_of_countable_histories`,
  `Economy.IsNashAlong.ae_tendsto_Γ_of_countable_histories`: if the complete history of almost every
  firm takes countably many values almost surely, the pricing error goes to zero almost
  surely. These values may differ across firms.

The proof of the first result considers the values of what firms see that have a probability of at
most `exp (-η T) / N_T`. Together, their probability is at most `exp (-η T)`. By the Borel–Cantelli
lemma, such values occur only finitely often. For all other values, the surprise of firms is at most
`ln N_T + η T`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Section 4.4.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- The values of a random variable that have a small probability, taken together, are unlikely if
there are few values. -/
lemma measure_rare_values_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (s : Ω → ι) (c : ℝ≥0∞) :
    μ {ω | μ (s ⁻¹' {s ω}) ≤ c} ≤ Fintype.card ι * c := by
  classical
  have h1 : {ω | μ (s ⁻¹' {s ω}) ≤ c} ⊆ ⋃ i ∈ Finset.univ.filter fun i ↦ μ (s ⁻¹' {i}) ≤ c,
      s ⁻¹' {i} :=
    fun ω hω ↦ mem_iUnion₂.2 ⟨s ω, by simpa using hω, rfl⟩
  calc μ {ω | μ (s ⁻¹' {s ω}) ≤ c}
      ≤ ∑ i ∈ Finset.univ.filter fun i ↦ μ (s ⁻¹' {i}) ≤ c, μ (s ⁻¹' {i}) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ Finset.univ.filter fun i ↦ μ (s ⁻¹' {i}) ≤ c, c :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.1 hi).2
    _ ≤ Fintype.card ι * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _

/-- If `s T` takes at most `N T ≥ 1` values, then almost surely, for every `η > 0`, the value that
occurs has a probability above `exp (-η T) / N T` for all sufficiently large `T`. -/
lemma ae_eventually_logInv_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {N : ℕ → ℕ} (s : ∀ T, Ω → Fin (N T)) :
    ∀ᵐ ω ∂μ, ∀ η > 0, ∀ᶠ T : ℕ in atTop,
      logInv (μ (s T ⁻¹' {s T ω})) ≤ ENNReal.ofReal (Real.log (N T) + η * T) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hN : ∀ T, 0 < N T := fun T ↦ (Nat.zero_le _).trans_lt (s T ω₀).2
  have key : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ T : ℕ in atTop,
      logInv (μ (s T ⁻¹' {s T ω})) ≤ ENNReal.ofReal (Real.log (N T) + 1 / (m + 1) * T) := by
    intro m
    set η : ℝ := 1 / (m + 1) with hη
    have hη0 : 0 < η := by positivity
    set c : ℕ → ℝ := fun T ↦ Real.exp (-(η * T)) / N T with hc
    have hc0 : ∀ T, 0 < c T := fun T ↦ div_pos (Real.exp_pos _) (by exact_mod_cast hN T)
    have h1 : ∀ T, μ {ω | μ (s T ⁻¹' {s T ω}) ≤ ENNReal.ofReal (c T)} ≤
        ENNReal.ofReal (Real.exp (-η) ^ T) := by
      intro T
      refine (measure_rare_values_le μ (s T) _).trans (le_of_eq ?_)
      rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc]
      congr 1
      have : (N T : ℝ) ≠ 0 := by exact_mod_cast (hN T).ne'
      rw [mul_div_cancel₀ _ this, ← Real.exp_nat_mul]
      congr 1; ring
    have h2 : ∑' T, μ {ω | μ (s T ⁻¹' {s T ω}) ≤ ENNReal.ofReal (c T)} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun T ↦ by positivity)
        (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem h2] with ω hω
    filter_upwards [hω] with T hT
    have h3 : ENNReal.ofReal (c T) ≤ μ (s T ⁻¹' {s T ω}) := (not_le.1 hT).le
    refine (antitone_logInv h3).trans (le_of_eq ?_)
    rw [logInv_of_ne_zero (ENNReal.ofReal_pos.2 (hc0 T)).ne', ENNReal.toReal_ofReal (hc0 T).le]
    congr 1
    have h4 : (0 : ℝ) < N T := by exact_mod_cast hN T
    rw [one_div, Real.log_inv, hc, Real.log_div (Real.exp_pos _).ne' h4.ne', Real.log_exp]
    ring
  filter_upwards [ae_all_iff.2 key] with ω hω η hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  filter_upwards [hω m] with T hT
  refine hT.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  exact mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _)

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {β : ℝ} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Learning on average, almost surely.** Let economies be drawn from an arbitrary distribution
`Λ`, let each firm price optimally, and let the beliefs of firms give every event at least `ε`
times its actual probability. If what firms see before date `T` takes at most `N T` values, and
`ln (N T)` grows more slowly than `T`, the average pricing error goes to zero almost
surely. -/
theorem ae_tendsto_average_Γ [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {N : ℕ → ℕ} {s : ∀ T, (ℕ → Θ) → Fin (N T)} {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    ∀ᵐ θ ∂Λ, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T)
      atTop (𝓝 0) := by
  have hK := M.K_nonneg hβ1
  filter_upwards [ae_eventually_logInv_le (μ := Λ) s, hfol, hR] with θ h1 h2 h3
  set L : ℝ := |Real.log (1 / ε)| with hL
  -- the bound for large `T`
  have h4 : ∀ η > 0, ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T ≤
      M.K β * (Fintype.card J * (Real.log (N T) / T + η + L / T)) := by
    intro η hη
    filter_upwards [h1 η hη, eventually_gt_atTop 0] with T hT hT0
    have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
    have h5 := sum_Γ_le_logInv hβ0 hβ1 hae hopt hε hQ T hR (hsee T) h2 h3
    have h6 : 0 ≤ Real.log (N T) + η * T := by
      have := Real.log_natCast_nonneg (N T); positivity
    have h7 : ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ≤
        ENNReal.ofReal (M.K β * (Fintype.card J * (Real.log (N T) + η * T + L))) := by
      refine h5.trans ?_
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add h6 (abs_nonneg _)]
      gcongr
      exact le_abs_self _
    have h8 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg h6 (abs_nonneg _))))).1 h7
    rw [div_le_iff₀ hT0']
    refine h8.trans (le_of_eq ?_)
    rw [hL]
    field_simp
  have h0 : ∀ T : ℕ, 0 ≤ (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T := fun T ↦
    div_nonneg (Finset.sum_nonneg fun t _ ↦ E.Γ_nonneg _ _) (Nat.cast_nonneg _)
  rw [Metric.tendsto_atTop']
  intro δ hδ
  set C : ℝ := M.K β * Fintype.card J with hC
  have hC0 : 0 ≤ C := mul_nonneg hK (Nat.cast_nonneg _)
  set η : ℝ := δ / (2 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h5 : Tendsto (fun T : ℕ ↦ M.K β * (Fintype.card J * (Real.log (N T) / T + η + L / T)))
      atTop (𝓝 (M.K β * (Fintype.card J * (0 + η + 0)))) :=
    (((hN.add tendsto_const_nhds).add (tendsto_const_div_atTop_nhds_zero_nat L)).const_mul
      _).const_mul _
  have h6 : M.K β * (Fintype.card J * (0 + η + 0)) < δ := by
    have h7 : C * η < δ := by
      rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    calc _ = C * η := by rw [hC]; ring
      _ < δ := h7
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((h4 η hη0).and (h5.eventually (gt_mem_nhds h6)))
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 T)]
  exact (hT₀ T hT.le).1.trans_lt (hT₀ T hT.le).2

/-- In a Nash equilibrium with an arbitrary common prior, the average pricing error goes
to zero almost surely if the logarithm of the number of things that firms can see before date `T`
grows more slowly than `T`. -/
theorem IsNashAlong.ae_tendsto_average_Γ [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {N : ℕ → ℕ} {s : ∀ T, (ℕ → Θ) → Fin (N T)}
    {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    ∀ᵐ θ ∂Λ, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) / T)
      atTop (𝓝 0) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  exact Economy.ae_tendsto_average_Γ (Q := fun j _ ↦ E.belief sig Λ a j) (ε := 1) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal one_pos
    (fun j ↦ Eventually.of_forall fun i ↦ by simp) hR hsee hN

/-- What firm `i` of good `j` ever sees: its history at all dates. -/
def completeHistory (E : Economy M Θ) (sig : ∀ j, M.Asks → Θ → X j)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ)))
    (a : (ℕ → Θ) → ℕ → M.Asks) (j : J) (i : Firm) (θ : ℕ → Θ) :
    ℕ → List (ℝ × M.Obs (X j) (ℝ × ℝ)) :=
  fun T ↦ E.historyOf sig φ a j i T θ

/-- **Countably many histories for each seller.** Suppose pricing rules are jointly measurable.
For each good and almost every seller, assume optimality and absolute continuity of the true law
of market conditions with respect to the seller's belief. If each such seller's complete history
almost surely lies in a countable set, pricing error tends to zero almost surely. The countable
set may depend on the seller. -/
theorem ae_tendsto_Γ_of_countable_histories [∀ j, MeasurableEq (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hac : ∀ j, ∀ᵐ i, E.belief sig Λ a j ≪ Q j i) (hφ : ∀ j, JointlyMeasurable (φ j))
    (hcount : ∀ j, ∀ᵐ i : Firm, ∃ C : Set (ℕ → List (ℝ × M.Obs (X j) (ℝ × ℝ))), C.Countable ∧
      ∀ᵐ θ ∂Λ, E.completeHistory sig φ a j i θ ∈ C) :
    ∀ᵐ θ ∂Λ, Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  have : ∀ j, MeasurableSingletonClass (X j) := fun j ↦ inferInstance
  -- almost surely, almost every firm sees something that has a positive probability
  have key : ∀ j, ∀ᵐ θ ∂Λ, ∀ᵐ i : Firm,
      Λ {θ' | ∀ t, E.historyOf sig φ a j i t θ' = E.historyOf sig φ a j i t θ} ≠ 0 := by
    intro j
    have : IsProbabilityMeasure (E.belief sig Λ a j) :=
      (Measure.isProbabilityMeasure_map_iff (hae j)).2 inferInstance
    set V := M.view (X := X j) ownC measurable_ownC j with hV
    -- the event that a firm sees the same up to date `T`
    let F : ℕ → (ℕ → M.Cond j (X j)) × Firm → ℝ≥0∞ := fun T x ↦
      E.belief sig Λ a j (V.event (φ j x.2) (V.hist (φ j x.2) x.1 T))
    have hF : ∀ T, Measurable (F T) := fun T ↦ (hφ j).measurable_event _ T
    have hfirm : ∀ᵐ i : Firm, ∀ᵐ θ ∂Λ, (⨅ T, F T (E.truth j (sig j) (a θ) θ, i)) ≠ 0 := by
      filter_upwards [hcount j] with i hi
      obtain ⟨C, hC, hCi⟩ := hi
      have h1 : ∀ᵐ θ ∂Λ, Λ (E.completeHistory sig φ a j i ⁻¹' {E.completeHistory sig φ a j i θ}) ≠
          0 := by
        have h2 : ∀ᵐ θ ∂Λ, ∀ c ∈ C, Λ (E.completeHistory sig φ a j i ⁻¹' {c}) = 0 →
            E.completeHistory sig φ a j i θ ≠ c := by
          refine (ae_ball_iff hC).2 fun c _ ↦ ?_
          by_cases h3 : Λ (E.completeHistory sig φ a j i ⁻¹' {c}) = 0
          · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with θ hθ _ h4
            exact hθ h4
          · exact Eventually.of_forall fun θ h4 ↦ absurd h4 h3
        filter_upwards [h2, hCi] with θ h3 h4 h5
        exact h3 _ h4 h5 rfl
      filter_upwards [h1] with θ hθ h2
      refine hθ (le_antisymm ?_ zero_le)
      rw [← h2]
      refine le_iInf fun T ↦ ?_
      have h3 : F T (E.truth j (sig j) (a θ) θ, i) =
          Λ (E.historyOf sig φ a j i T ⁻¹' {E.historyOf sig φ a j i T θ}) :=
        E.belief_event (hae j) i T θ
      rw [h3]
      exact measure_mono fun θ' hθ' ↦ congrFun (hθ' : E.completeHistory sig φ a j i θ' = _) T
    -- change the order of quantifiers
    have hswap : ∀ᵐ ω ∂(E.belief sig Λ a j), ∀ᵐ i : Firm, (⨅ T, F T (ω, i)) ≠ 0 := by
      have hS : MeasurableSet {x : (ℕ → M.Cond j (X j)) × Firm | (⨅ T, F T x) ≠ 0} :=
        (measurableSet_eq_fun (Measurable.iInf hF) measurable_const).compl
      refine (Measure.ae_ae_comm (p := fun ω i ↦ (⨅ T, F T (ω, i)) ≠ 0) hS).2 ?_
      filter_upwards [hfirm] with i hi
      exact (ae_map_iff (hae j) (measurable_prodMk_right hS)).2 hi
    filter_upwards [ae_of_ae_map (hae j) hswap] with θ hθ
    filter_upwards [hθ] with i hi h2
    refine hi ?_
    -- the probability of the complete history is the limit of the probabilities of finite histories
    set ω := E.truth j (sig j) (a θ) θ
    set A : ℕ → Set (ℕ → M.Cond j (X j)) := fun T ↦ V.event (φ j i) (V.hist (φ j i) ω T) with hA
    have hAmem : ∀ T ω', ω' ∈ A T ↔ V.hist (φ j i) ω' T = V.hist (φ j i) ω T := fun T ω' ↦ by
      change V.hist (φ j i) ω' (V.hist (φ j i) ω T).length = _ ↔ _
      rw [View.length_hist]
    have hanti : Antitone A := antitone_nat_of_succ_le fun T ω' hω' ↦ by
      rw [hAmem] at hω' ⊢
      rw [View.hist_succ, View.hist_succ] at hω'
      exact (List.cons.inj hω').2
    have hAm : ∀ T, MeasurableSet (A T) := fun T ↦ View.measurableSet_event _ _
    have h3 := hanti.measure_iInter (μ := E.belief sig Λ a j) (fun T ↦ (hAm T).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
    change ⨅ T, E.belief sig Λ a j (A T) = 0
    rw [← h3, belief, Measure.map_apply_of_aemeasurable (hae j) (MeasurableSet.iInter hAm), ← h2]
    congr 1
    ext θ'
    simp only [mem_preimage, mem_iInter, hAmem]
    rfl
  filter_upwards [ae_tendsto_Γ_of_alike hβ0 hβ1 hae hfol hopt hac, ae_all_iff.2 key] with θ h1 h2
  exact h1 h2

/-- In a Nash equilibrium with an arbitrary common prior and jointly measurable rules, the error
goes to zero almost surely if the complete history of almost every firm takes
countably many values almost surely. -/
theorem IsNashAlong.ae_tendsto_Γ_of_countable_histories [∀ j, MeasurableEq (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    (hφ : ∀ j, JointlyMeasurable (φ j))
    (hcount : ∀ j, ∀ᵐ i : Firm, ∃ C : Set (ℕ → List (ℝ × M.Obs (X j) (ℝ × ℝ))), C.Countable ∧
      ∀ᵐ θ ∂Λ, E.completeHistory sig φ a j i θ ∈ C) :
    ∀ᵐ θ ∂Λ, Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  exact Economy.ae_tendsto_Γ_of_countable_histories (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal (fun j ↦ Eventually.of_forall fun i ↦
      Measure.AbsolutelyContinuous.rfl)
    hφ hcount

end Economy

end PostedPrices
