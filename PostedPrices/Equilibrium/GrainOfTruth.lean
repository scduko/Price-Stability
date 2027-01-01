/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Convergence

/-!
# Convergence under weaker beliefs

Positive belief mass on the realised state suffices for bounded surprise. The exact condition
for a given seller is positive mass on the entire class of states generating the same histories
under its rule. Bounded surprise implies summable doubt, hence doubt tending to zero
(`View.Foresees`).

Under (C) and optimal play by almost every seller of each good, vanishing doubt almost
everywhere suffices for the pricing error `Γ` to tend to zero. `Economy.eventually_Γ_lt`
allows exceptions and near-optimal rules. The results on time averages instead assume
sublinear growth of aggregate surprise, the sum over goods of the lower integrals over sellers.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {V : View g Ω Obs}

variable (V) in
/-- States that generate the same histories as `ω` at every horizon under pricing rule `φ`. -/
def alike (φ : PricingRule g Obs) (ω : Ω) : Set Ω := V.problem.alike φ ω

lemma mem_alike_iff {φ : PricingRule g Obs} {ω ω' : Ω} :
    ω' ∈ V.alike φ ω ↔ ∀ t, V.hist φ ω' t = V.hist φ ω t :=
  RepeatedProblem.mem_alike_iff (D := V.problem)

lemma mem_alike_self (φ : PricingRule g Obs) (ω : Ω) : ω ∈ V.alike φ ω :=
  RepeatedProblem.mem_alike_self (D := V.problem) φ ω

lemma alike_subset (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.alike φ ω ⊆ V.event φ (V.hist φ ω t) :=
  RepeatedProblem.alike_subset (D := V.problem) φ ω t

/-- Positive mass on the realised state implies positive mass on its observational equivalence
class. -/
lemma measure_alike_ne_zero {μ : Measure Ω} {φ : PricingRule g Obs} {ω : Ω} (h : μ {ω} ≠ 0) :
    μ (V.alike φ ω) ≠ 0 := RepeatedProblem.measure_alike_ne_zero (D := V.problem) h

variable (V) in
/-- Under belief `μ` and pricing rule `φ`, the seller's doubt in state `ω` tends to zero. -/
def Foresees (μ : Measure Ω) (φ : PricingRule g Obs) (ω : Ω) : Prop :=
  V.problem.Foresees μ φ ω

/-- Doubt is one after a history of probability zero. -/
lemma doubt_eq_one {μ : Measure Ω} {φ : PricingRule g Obs} {ω : Ω} {t : ℕ}
    (h : μ (V.event φ (V.hist φ ω t)) = 0) : V.doubt μ φ ω t = 1 :=
  RepeatedProblem.doubt_eq_one (D := V.problem) h

/-- Vanishing doubt implies that no finite prefix of the observed history has zero mass. -/
lemma Foresees.ne_zero {μ : Measure Ω} {φ : PricingRule g Obs} {ω : Ω}
    (h : V.Foresees μ φ ω) (t : ℕ) :
    μ (V.event φ (V.hist φ ω t)) ≠ 0 := RepeatedProblem.Foresees.ne_zero (D := V.problem) h t

variable [MeasurableSingletonClass Obs]

lemma measurableSet_alike (φ : PricingRule g Obs) (ω : Ω) : MeasurableSet (V.alike φ ω) :=
  RepeatedProblem.measurableSet_alike (D := V.problem) φ ω

/-- The probabilities of successive histories converge to the mass on states generating the same
histories at every horizon. -/
lemma tendsto_measure_event (μ : Measure Ω) [IsFiniteMeasure μ] (φ : PricingRule g Obs) (ω : Ω) :
    Tendsto (fun t ↦ μ (V.event φ (V.hist φ ω t))) atTop (𝓝 (μ (V.alike φ ω))) :=
  RepeatedProblem.tendsto_measure_event (D := V.problem) μ φ ω

omit [MeasurableSingletonClass Obs] in
theorem surprise_le_log_alike {μ : Measure Ω} (φ : PricingRule g Obs) {ω : Ω}
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) (h : ε ≤ μ.real (V.event φ (V.hist φ ω T))) :
    V.surprise μ φ ω T ≤ ENNReal.ofReal (Real.log (1 / ε)) :=
  RepeatedProblem.surprise_le_log_alike (D := V.problem) φ hε T h

/-- A seller's surprise stays bounded exactly when its belief assigns positive mass to the
observational equivalence class of the realised state under `φ`. -/
theorem surprise_bounded_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} {ω : Ω} :
    (∃ C : ℝ, ∀ T, V.surprise μ φ ω T ≤ ENNReal.ofReal C) ↔ μ (V.alike φ ω) ≠ 0 :=
  RepeatedProblem.surprise_bounded_iff (D := V.problem)

/-- Positive belief mass on the observational equivalence class of the realised state implies
summable doubt. -/
theorem summable_doubt {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : PricingRule g Obs} {ω : Ω}
    (h : μ (V.alike φ ω) ≠ 0) : Summable (V.doubt μ φ ω) :=
  RepeatedProblem.summable_doubt (D := V.problem) h

/-- Positive belief mass on that class implies that doubt tends to zero. -/
theorem foresees_of_alike {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : PricingRule g Obs} {ω : Ω}
    (h : μ (V.alike φ ω) ≠ 0) : V.Foresees μ φ ω :=
  RepeatedProblem.foresees_of_alike (D := V.problem) h

end View

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {a : ℕ → M.Asks} {θ : ℕ → Θ} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-! ### When only some sellers learn -/

/-- Suppose almost every seller in each measurable set `G j` follows a near-optimal rule with
tolerance `δ t → d` and has vanishing doubt. With no restriction outside these sets, pricing
error is eventually below every number strictly greater than `∑_j ((V + B) · volume ((G j)ᶜ)
+ C d)`. -/
theorem eventually_Γ_lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) {δ : ℕ → ℝ} {d : ℝ} (hδ : ∀ t, 0 ≤ δ t)
    (hd : Tendsto δ atTop (𝓝 d)) {G : J → Set Firm} (hG : ∀ j, MeasurableSet (G j))
    (hfol : ∀ t j, ∀ᵐ i : Firm, i ∈ G j → a t j i =
      φ j i ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) a θ) t))
    (hopt : ∀ j, ∀ᵐ i, i ∈ G j → (M.view ownC measurable_ownC j).IsNearOptimal (Q j i) β δ (φ j i))
    (hfore : ∀ j, ∀ᵐ i, i ∈ G j →
      (M.view ownC measurable_ownC j).Foresees (Q j i) (φ j i) (E.truth j (sig j) a θ))
    {ε : ℝ} (hε : ∑ j, ((M.V + M.B) * volume.real (G j)ᶜ + M.C * d) < ε) :
    ∀ᶠ t in atTop, E.Γ (a t).posted (θ t) < ε := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  let f : J → ℕ → Firm → ℝ := fun j t ↦ E.contribution j (a t) (θ t)
  have hΓ : ∀ t, E.Γ (a t).posted (θ t) ≤ ∑ j, ∫ i : Firm, f j t i :=
    fun t ↦ E.Γ_le_sum_integral_contribution (a t) (θ t)
  have hf1 : ∀ j t i, f j t i ≤ M.V + M.B := fun j t i ↦
    (E.contribution_le (j := j) (a t) (θ t) i).trans (add_le_add_left (M.V_le j) _)
  have hfi : ∀ j t, Integrable (f j t) volume := fun _ t ↦
    E.integrable_contribution (a t) (θ t)
  have hVB : 0 ≤ M.V + M.B := add_nonneg M.V_nonneg M.B_pos.le
  -- the errors of the sellers in `G j`, beyond `C δ t`
  let h : J → ℕ → Firm → ℝ := fun j t i ↦ max (f j t i - M.C * δ t) 0
  have hhi : ∀ j t, Integrable (h j t) volume := fun j t ↦
    ((hfi j t).sub (integrable_const _)).pos_part
  have hh0 : ∀ j, Tendsto (fun t ↦ ∫ i in G j, h j t i) atTop (𝓝 0) := fun j ↦ by
    rw [show (0 : ℝ) = ∫ _ in G j, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M.V + M.B)
      (fun t ↦ (hhi j t).aestronglyMeasurable.restrict) (integrable_const _)
      (fun t ↦ Eventually.of_forall fun i ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (mul_nonneg M.C_pos.le (hδ t))).trans (hf1 j t i)) hVB
    · have hfol' := ae_all_iff.2 fun t ↦ hfol t j
      rw [ae_restrict_iff' (hG j)]
      filter_upwards [hfol', hopt j, hfore j] with i hi hoi hti hiG
      have h1 : Tendsto (fun t ↦ M.C * (M.V / (1 - β) *
          (M.view ownC measurable_ownC j).doubt (Q j i) (φ j i) (E.truth j (sig j) a θ) t))
          atTop (𝓝 0) := by
        have ht : Tendsto ((M.view ownC measurable_ownC j).doubt (Q j i) (φ j i)
            (E.truth j (sig j) a θ)) atTop (𝓝 0) := hti hiG
        simpa using (ht.const_mul (M.V / (1 - β))).const_mul M.C
      refine squeeze_zero (fun t ↦ le_max_right _ _) (fun t ↦ ?_) h1
      have h2 := error_le (Q := Q) (φ := φ) hβ0 hβ1 hδ (hoi hiG) ((hti hiG).ne_zero t)
      rw [← hi t hiG] at h2
      have h3 : f j t i ≤ M.C * (M.V / (1 - β) *
          (M.view ownC measurable_ownC j).doubt (Q j i) (φ j i) (E.truth j (sig j) a θ) t + δ t) :=
            h2
      rw [mul_add] at h3
      exact max_le (by linarith) (mul_nonneg M.C_pos.le (mul_nonneg
        (div_nonneg M.V_nonneg hβ.le) (View.doubt_nonneg _ _ _)))
  have hbound : ∀ j t, ∫ i, f j t i ≤
      (∫ i in G j, h j t i) + M.C * δ t + (M.V + M.B) * volume.real (G j)ᶜ := fun j t ↦ by
    rw [← integral_add_compl (hG j) (hfi j t)]
    refine add_le_add ?_ ?_
    · have h1 : ∫ i in G j, f j t i ≤ ∫ i in G j, (h j t i + M.C * δ t) :=
        integral_mono (hfi j t).integrableOn ((hhi j t).integrableOn.add (integrable_const _))
          fun i ↦ by have := le_max_left (f j t i - M.C * δ t) 0; dsimp only [h]; linarith
      refine h1.trans ?_
      rw [integral_add (hhi j t).integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
      have h2 : volume.real (G j) * (M.C * δ t) ≤ 1 * (M.C * δ t) :=
        mul_le_mul_of_nonneg_right measureReal_le_one (mul_nonneg M.C_pos.le (hδ t))
      linarith
    · have h1 : ∫ i in (G j)ᶜ, f j t i ≤ ∫ _ in (G j)ᶜ, (M.V + M.B) :=
        integral_mono (hfi j t).integrableOn (integrable_const _) fun i ↦ hf1 j t i
      refine h1.trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hlim : Tendsto (fun t ↦ ∑ j, ((∫ i in G j, h j t i) + M.C * δ t +
      (M.V + M.B) * volume.real (G j)ᶜ)) atTop
      (𝓝 (∑ j, (0 + M.C * d + (M.V + M.B) * volume.real (G j)ᶜ))) :=
    tendsto_finsetSum _ fun j _ ↦ ((hh0 j).add (hd.const_mul _)).add_const _
  have hε' : ∑ j, (0 + M.C * d + (M.V + M.B) * volume.real (G j)ᶜ) < ε := by
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ ↦ ?_) hε
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds hε')] with t ht
  exact ((hΓ t).trans (Finset.sum_le_sum fun j _ ↦ hbound j t)).trans_lt ht

/-! ### Convergence without a grain of truth -/

/-- Under (C), pricing error tends to zero if almost every seller of each good follows an
optimal rule and has vanishing doubt. -/
theorem tendsto_Γ_of_foresees (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ j, ∀ᵐ i,
      (M.view ownC measurable_ownC j).Foresees (Q j i) (φ j i) (E.truth j (sig j) a θ)) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun t ↦ hc.trans_le (E.Γ_nonneg _ _),
    fun c hc ↦ ?_⟩
  refine eventually_Γ_lt (G := fun _ ↦ univ) (δ := fun _ ↦ 0) (d := 0) hβ0 hβ1 (fun _ ↦ le_rfl)
    tendsto_const_nhds (fun _ ↦ MeasurableSet.univ) (fun t j ↦ (hfol t j).mono fun i hi _ ↦ hi)
    (fun j ↦ (hopt j).mono fun i hi _ ↦ hi.isNearOptimal) (fun j ↦ (hfore j).mono fun i hi _ ↦ hi)
      ?_
  simpa using hc

/-- **Corollary 2(i)**. For convergence of pricing error to zero it suffices that almost every
seller of each good follows an optimal rule under (C) and assigns positive mass to the
observational equivalence class of the realised state. -/
theorem tendsto_Γ_of_alike (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hgrain : ∀ j, ∀ᵐ i,
      Q j i ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)) ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) :=
  tendsto_Γ_of_foresees hβ0 hβ1 hfol hopt fun j ↦
    (hgrain j).mono fun _ hi ↦ View.foresees_of_alike hi

/-- **Corollary 2(i)**. In the cumulative pricing error bound, one may use the probability of
the entire observational equivalence class in place of the probability of the realised
state. -/
theorem tsum_Γ_le_of_alike (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hgrain : ∀ j, ∀ᵐ i,
      Q j i ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)) ≠ 0) :
    ∑' t, ENNReal.ofReal (E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i, ENNReal.ofReal (Real.log (1 / (Q j i).real
        ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)))) := by
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ E.Γ_nonneg _ _]
  refine (sum_Γ_le hβ0 hβ1 hfol hopt T).trans ?_
  refine mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ lintegral_mono_ae ?_) _
  filter_upwards [hgrain j] with i hi
  exact View.surprise_le_log_alike _ (ENNReal.toReal_pos hi (measure_ne_top _ _)) T
    (measureReal_mono (View.alike_subset _ _ T))

/-- **Corollary 2(i)**. If the bound in `Economy.tsum_Γ_le_of_alike` is finite and equal to `L`,
there are at most `L / δ` periods with pricing error `Γ > δ` for any `δ > 0`. -/
theorem card_periods_le_of_alike (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hgrain : ∀ j, ∀ᵐ i,
      Q j i ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)) ≠ 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hLeq : ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i, ENNReal.ofReal (Real.log (1 / (Q j i).real
      ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)))) =
        ENNReal.ofReal L) :
    Summable (fun t ↦ E.Γ (a t).posted (θ t)) ∧ ∑' t, E.Γ (a t).posted (θ t) ≤ L ∧
      ∀ δ > 0, {t | δ < E.Γ (a t).posted (θ t)}.Finite ∧
        ({t | δ < E.Γ (a t).posted (θ t)}.ncard : ℝ) ≤ L / δ :=
  card_periods_le' (fun _ ↦ E.Γ_nonneg _ _) hL (hLeq ▸ tsum_Γ_le_of_alike hβ0 hβ1 hfol hopt hgrain)

/-- **Corollary 2(ii)**. Under the hypotheses of `tendsto_Γ_of_foresees`, if the economy is
eventually constant and its clearing prices are continuous in posted prices, posted prices
approach its set of competitive schedules. -/
theorem tendsto_W_of_foresees (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ j, ∀ᵐ i,
      (M.view ownC measurable_ownC j).Foresees (Q j i) (φ j i) (E.truth j (sig j) a θ)) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝ˢ (M.uni '' E.W θ')) ∧
      Tendsto (fun t ↦ Metric.infDist (a t).posted (M.uni '' E.W θ')) atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ E.Γ (a t).posted θ') atTop (𝓝 0) :=
    (tendsto_Γ_of_foresees hβ0 hβ1 hfol hopt hfore).congr' (hθ.mono fun t ht ↦ by simp only [ht])
  exact ⟨tendsto_W_of_tendsto_Γ hc h, tendsto_infDist_W hc h⟩

omit [Fintype J] in
/-- **Corollary 2(ii)**. If the competitive equilibrium in `tendsto_W_of_foresees` is unique,
posted prices converge to its uniform schedule. -/
theorem tendsto_unique_of_foresees [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ j, ∀ᵐ i,
      (M.view ownC measurable_ownC j).Foresees (Q j i) (φ j i) (E.truth j (sig j) a θ)) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') {p : J → ℝ}
    (hW : E.W θ' = {p}) : Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) := by
  cases nonempty_fintype J
  have := (tendsto_W_of_foresees hβ0 hβ1 hfol hopt hfore hθ hc).1
  rwa [hW, image_singleton, nhdsSet_singleton] at this

/-! ### Slowly growing surprise -/

/-- The average pricing error over `T` periods is at most `K` times aggregate surprise at `T`
divided by `T`. -/
theorem average_Γ_le_surprise (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal ((∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) / T) ≤
      ENNReal.ofReal (M.K β) * ((∑ j, ∫⁻ i, (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
        (E.truth j (sig j) a θ) T) / T) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hT), ENNReal.ofReal_natCast, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (sum_Γ_le hβ0 hβ1 hfol hopt T) _

/-- Under optimal play almost everywhere with (C), the time average of pricing error tends to
zero if aggregate surprise divided by `T` tends to zero. -/
theorem tendsto_average_Γ (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hslow :
      Tendsto (fun T : ℕ ↦ (∑ j, ∫⁻ i, (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
        (E.truth j (sig j) a θ) T) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) / T) atTop (𝓝 0) := by
  have h0 : ∀ T : ℕ, 0 ≤ (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) / T := fun T ↦
    div_nonneg (Finset.sum_nonneg fun t _ ↦ E.Γ_nonneg _ _) (Nat.cast_nonneg _)
  have h1 := ENNReal.Tendsto.const_mul hslow (Or.inr (ENNReal.ofReal_ne_top (r := M.K β)))
  rw [mul_zero] at h1
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun T ↦ average_Γ_le_surprise hβ0 hβ1 hfol hopt T
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (h0 _), ENNReal.toReal_zero] using h3

/-- For a nonnegative sequence with averages tending to zero, the fraction of terms at least `δ`
tends to zero for any `δ > 0`. -/
lemma tendsto_card_div {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, f t) / T) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℕ ↦ (((Finset.range T).filter fun t ↦ δ ≤ f t).card : ℝ) / T) atTop (𝓝 0) := by
  have h1 := h.div_const δ
  rw [zero_div] at h1
  refine squeeze_zero (fun T ↦ by positivity) (fun T ↦ ?_) h1
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ hδ, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ f δ fun t ht ↦ (Finset.mem_filter.1 ht).2).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ ↦ hf t

/-- Under the hypotheses of `tendsto_average_Γ`, for any `δ > 0` the fraction of periods with
pricing error at least `δ` tends to zero. -/
theorem tendsto_density (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hslow :
      Tendsto (fun T : ℕ ↦ (∑ j, ∫⁻ i, (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
        (E.truth j (sig j) a θ) T) / T) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℕ ↦
      (((Finset.range T).filter fun t ↦ δ ≤ E.Γ (a t).posted (θ t)).card : ℝ) / T)
      atTop (𝓝 0) :=
  tendsto_card_div (fun _ ↦ E.Γ_nonneg _ _) (tendsto_average_Γ hβ0 hβ1 hfol hopt hslow) hδ

/-- For a horizon `T ≥ 1`, suppose almost every seller of each good assigns probability at least
`ε T^(-m)` to its realised history. Under optimal play with (C), cumulative pricing error is
at most `K J (ln (1/ε) + m ln T)`. -/
theorem sum_Γ_le_of_power (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {T : ℕ}
    (hT : 1 ≤ T) {ε m : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m)
    (hpow : ∀ j, ∀ᵐ i, ε * (T : ℝ) ^ (-m) ≤
      (Q j i).real ((M.view ownC measurable_ownC j).event (φ j i)
      ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) a θ) T))) :
    ∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t) ≤
      M.K β * Fintype.card J * (Real.log (1 / ε) + m * Real.log T) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hK := M.K_nonneg hβ1
  have hp : 0 < (T : ℝ) ^ (-m) := Real.rpow_pos_of_pos hT0 _
  have hlog : Real.log (1 / (ε * (T : ℝ) ^ (-m))) = Real.log (1 / ε) + m * Real.log T := by
    rw [one_div, Real.log_inv, Real.log_mul hε.ne' hp.ne', Real.log_rpow hT0, one_div, Real.log_inv]
    ring
  have hL : 0 ≤ Real.log (1 / ε) + m * Real.log T :=
    add_nonneg (Real.log_nonneg ((one_le_div hε).2 hε1)) (mul_nonneg hm (Real.log_nonneg hT1))
  have h1 := sum_Γ_le hβ0 hβ1 hfol hopt T
  have h2 : ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i,
        (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T ≤
      ENNReal.ofReal (M.K β * Fintype.card J * (Real.log (1 / ε) + m * Real.log T)) := by
    rw [mul_assoc, ENNReal.ofReal_mul hK]
    gcongr
    rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    calc _ ≤ ∫⁻ _ : Firm, ENNReal.ofReal (Real.log (1 / ε) + m * Real.log T) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpow j] with i hi
          rw [← hlog]
          exact View.surprise_le_log_alike _ (mul_pos hε hp) T hi
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)

end Economy

end PostedPrices
