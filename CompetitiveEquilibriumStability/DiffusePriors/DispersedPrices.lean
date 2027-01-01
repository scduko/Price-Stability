/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.AskBounds
public import CompetitiveEquilibriumStability.DiffusePriors.IntervalResult
public import PostedPrices.Models.MeanMarket

/-!
# Convergence with dispersed prices

The dispersed case of Theorem 5 allows any common prior on state paths. The convergence
claim applies almost surely on paths that become constant in a state satisfying the
continuity, conditional clearing and comparison hypotheses.

* `Economy.IsNashAlong.dispersedPricing` derives `Economy.DispersedPricing` from the Nash
  conditions under (C), the hypotheses of Lemma 6 and joint measurability of pricing rules.
* `Economy.IsNashAlong.uniformPricing`: if, in addition, almost all firms of a good ask the same
  price, the results on uniform prices apply;
* `Economy.DispersedPricing.tendsto_of_ranges`: convergence if the iterated ranges of clearing
  prices, taken over all schedules of posted prices, shrink to one point;
* `Economy.DispersedPricing.tendsto_of_boxes`: **Theorem 5**, convergence if the boxes of equation
  (21) shrink to one point and the comparison (22), `Economy.DispersedComparison`, holds;
* `Economy.dispersedComparison_of_means`, `Economy.dispersedComparison_of_monotone`: two sufficient
  conditions for the comparison (22).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Limits of schedules -/

section schedules

variable {g : Good}

/-- The sum of the excess of `y` above `u` and its shortfall below `l`, taking positive parts. For
`l ≤ u` this is the distance from `y` to `[l,u]`. -/
def gapFun (l u y : ℝ) : ℝ := max (y - u) 0 + max (l - y) 0

lemma gapFun_nonneg (l u y : ℝ) : 0 ≤ gapFun l u y :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma continuous_gapFun (l u : ℝ) : Continuous (gapFun l u) := by unfold gapFun; fun_prop

lemma gapFun_eq_zero {l u y : ℝ} (hl : l ≤ y) (hu : y ≤ u) : gapFun l u y = 0 := by
  unfold gapFun
  rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero]

lemma mem_of_gapFun {l u y : ℝ} (h : gapFun l u y = 0) : l ≤ y ∧ y ≤ u := by
  unfold gapFun at h
  have h1 := le_max_left (y - u) 0
  have h2 := le_max_right (y - u) 0
  have h3 := le_max_left (l - y) 0
  have h4 := le_max_right (l - y) 0
  constructor <;> linarith

lemma abs_gapFun_sub_le (l u y y' : ℝ) : |gapFun l u y - gapFun l u y'| ≤ 2 * |y - y'| := by
  have h1 := abs_max_sub_max_le_abs (y - u) (y' - u) 0
  have h2 := abs_max_sub_max_le_abs (l - y) (l - y') 0
  have h3 : y - u - (y' - u) = y - y' := by ring
  have h4 : l - y - (l - y') = -(y - y') := by ring
  rw [h3] at h1
  rw [h4, abs_neg] at h2
  unfold gapFun
  calc |max (y - u) 0 + max (l - y) 0 - (max (y' - u) 0 + max (l - y') 0)|
      = |(max (y - u) 0 - max (y' - u) 0) + (max (l - y) 0 - max (l - y') 0)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * |y - y'| := by linarith

/-- The average of `gapFun` over the posted price schedule. For `l ≤ u` this is the mean distance
to `[l,u]`. -/
def gap (l u : ℝ) (P : PostedPrice g) : ℝ := ∫ x in Ioc (0 : ℝ) 1, gapFun l u (P x)

lemma gapFun_le {l u y : ℝ} (hy : y ∈ g.A) : gapFun l u y ≤ |g.k| + |g.abar| + |l| + |u| := by
  have h1 := le_abs_self g.abar
  have h2 := neg_abs_le g.k
  have h3 := neg_abs_le u
  have h4 := le_abs_self l
  have := hy.1; have := hy.2
  have := abs_nonneg g.k; have := abs_nonneg g.abar; have := abs_nonneg l; have := abs_nonneg u
  unfold gapFun
  rcases max_cases (y - u) 0 with h | h <;> rcases max_cases (l - y) 0 with h' | h' <;>
    rw [h.1, h'.1] <;> linarith

lemma integrableOn_gapFun (l u : ℝ) (P : PostedPrice g) :
    IntegrableOn (fun x ↦ gapFun l u (P x)) (Ioc 0 1) := by
  refine Integrable.of_bound
    ((continuous_gapFun l u).measurable.comp P.measurable).aestronglyMeasurable
    (|g.k| + |g.abar| + |l| + |u|) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gapFun_nonneg _ _ _)]
  exact gapFun_le (P.mem x)

lemma continuous_gap (l u : ℝ) : Continuous (gap l u : PostedPrice g → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun P P' ↦ ?_).continuous
  rw [Real.dist_eq, gap, gap,
    ← integral_sub (integrableOn_gapFun l u P) (integrableOn_gapFun l u P'), PostedPrice.dist_def,
      NNReal.coe_ofNat, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrableOn_gapFun l u P).sub (integrableOn_gapFun l u P')).abs
    ((P.integrableOn_sub P').const_mul 2) fun x ↦ abs_gapFun_sub_le _ _ _ _)

/-- If the mean distance of posted prices to an interval is zero, all posted prices lie in it. -/
lemma mem_of_gap_eq_zero {l u : ℝ} {P : PostedPrice g} (h : gap l u P = 0) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : P x ∈ Icc l u := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), gapFun l u (P x) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ gapFun_nonneg _ _ _) (integrableOn_gapFun l u P)).1 h
  rw [ae_restrict_iff' measurableSet_Ioc] at h1
  -- points to the left of `x` where the price is in the interval
  have h2 : ∃ᶠ y in 𝓝[<] x, P y ∈ Icc l u := by
    have h3 : ∀ a < x, ∃ y ∈ Ioo a x, P y ∈ Icc l u := by
      intro a ha
      have h4 : 0 < volume (Ioo (max a 0) x) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.2 (max_lt ha hx.1)
      obtain ⟨y, hy, hy'⟩ := (nonempty_of_measure_ne_zero (μ := volume)
        (s := Ioo (max a 0) x ∩ {y | y ∈ Ioc (0 : ℝ) 1 → gapFun l u (P y) = 0}) (by
          rw [measure_inter_conull (by rw [← mem_ae_iff]; exact h1)]; exact h4.ne'))
      refine ⟨y, ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩, ?_⟩
      exact mem_of_gapFun (hy' ⟨(le_max_right _ _).trans_lt hy.1, hy.2.le.trans hx.2⟩)
    rw [(nhdsLT_basis x).frequently_iff]
    intro a ha
    exact h3 a ha
  have h3 : Tendsto P (𝓝[<] x) (𝓝 (P x)) := (P.leftCts x).mono Iio_subset_Iic_self
  exact isClosed_Icc.mem_of_frequently_of_tendsto h2 h3

/-- If the distance of almost all asks to the interval goes to zero, so does the mean distance. -/
lemma tendsto_gap_of_tendsto {P : ℕ → PostedPrice g} {y : Firm → ℕ → ℝ} {l u : ℝ}
    (ha : ∀ t, ∃ a : AskProfile g, a.posted = P t ∧ ∀ᵐ i : Firm, a i = y i t)
    (h : ∀ᵐ i : Firm, Tendsto (fun t ↦ gapFun l u (y i t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ gap l u (P t)) atTop (𝓝 0) := by
  choose a haP hay using ha
  have h1 : ∀ t, gap l u (P t) = ∫ i : Firm, gapFun l u (a t i) := fun t ↦ by
    rw [← haP t]
    exact (a t).integral_posted (continuous_gapFun l u).measurable
  simp only [h1]
  have h2 : ∫ _ : Firm, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h2]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ |g.k| + |g.abar| + |l| + |u|)
    (fun t ↦ ((continuous_gapFun l u).measurable.comp_aemeasurable
      (a t).aemeasurable).aestronglyMeasurable) (integrable_const _) (fun t ↦ ?_) ?_
  · refine Eventually.of_forall fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gapFun_nonneg _ _ _)]
    exact gapFun_le ((a t).mem i)
  · filter_upwards [h, ae_all_iff.2 hay] with i hi hi'
    exact hi.congr fun t ↦ by rw [hi' t]

/-- If almost all asks are eventually in the interval, the mean distance vanishes. -/
lemma tendsto_gap {P : ℕ → PostedPrice g} {y : Firm → ℕ → ℝ} {l u : ℝ}
    (ha : ∀ t, ∃ a : AskProfile g, a.posted = P t ∧ ∀ᵐ i : Firm, a i = y i t)
    (h : ∀ᵐ i : Firm, ∀ᶠ t in atTop, y i t ∈ Icc l u) :
    Tendsto (fun t ↦ gap l u (P t)) atTop (𝓝 0) :=
  tendsto_gap_of_tendsto ha (h.mono fun _ hi ↦
    tendsto_const_nhds.congr' (hi.mono fun _ ht ↦ (gapFun_eq_zero ht.1 ht.2).symm))

/-- Posted prices are determined by the supply at rational prices. -/
lemma PostedPrice.ext_supply {P P' : PostedPrice g} (h : ∀ q : ℚ, P.supply q = P'.supply q) :
    P = P' := by
  have key : ∀ {P P' : PostedPrice g}, (∀ q : ℚ, P.supply q = P'.supply q) →
      ∀ x ∈ Ioc (0 : ℝ) 1, P' x ≤ P x := fun {P P'} h x hx ↦ by
    by_contra hcon
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hcon)
    have h3 := (P.le_supply_iff hx).2 h1.le
    rw [h q] at h3
    exact absurd ((P'.le_supply_iff hx).1 h3) (not_le.2 h2)
  exact PostedPrice.ext_Ioc fun x hx ↦ le_antisymm (key (fun q ↦ (h q).symm) x hx) (key h x hx)

end schedules

/-! ### Hypotheses -/

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j}
  {Λ : Measure (ℕ → Θ)} {β : ℝ} {a : (ℕ → Θ) → ℕ → M.Asks}

variable (E sig Λ β a) in
/-- In each market, a common belief dominates the induced law of market conditions. Almost every
seller follows a rule satisfying the continuation comparisons under that belief and report (C),
possibly with an extra signal. Sellers may set different asks within a market. -/
def Economy.DispersedPricing : Prop :=
  ∀ j, ∃ (Q : Measure (ℕ → M.Cond j (X j)))
    (φ : Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))), IsProbabilityMeasure Q ∧
      CommonBelief β Q φ ∧ AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ ∧
      Λ.map (fun θ ↦ E.truth j (sig j) (a θ) θ) ≪ Q ∧
      ∀ᵐ θ ∂Λ, ∀ t, ∀ᵐ i : Firm, a θ t j i = askOf φ (E.truth j (sig j) (a θ) θ) i t

/-- The pricing rules of the firms are jointly measurable in the firm and the history. -/
def JointlyMeasurable {g : Good} {Obs : Type*} [MeasurableSpace Obs]
    (φ : Firm → PricingRule g Obs) :
    Prop :=
  ∀ n, Measurable fun x : Firm × (Fin n → ℝ × Obs) ↦ φ x.1 (List.ofFn x.2)

/-- With jointly measurable rules, histories are jointly measurable in market conditions and
firms. -/
lemma histMeas_hist_joint {j : J} {Y : Type*} [MeasurableSpace Y]
    {φ : Firm → PricingRule (M.good j) (M.Obs Y (ℝ × ℝ))} (hφ : JointlyMeasurable φ) (t : ℕ) :
    HistMeas t fun x : (ℕ → M.Cond j Y) × Firm ↦ (M.viewC j Y).hist (φ x.2) x.1 t := by
  have h1 : ∀ {n : ℕ} {H : (ℕ → M.Cond j Y) × Firm → List (ℝ × M.Obs Y (ℝ × ℝ))}, HistMeas n H →
      Measurable fun x ↦ φ x.2 (H x) := by
    rintro n H ⟨G, hG, hGH⟩
    simp only [hGH]
    exact (hφ n).comp (measurable_snd.prodMk hG)
  induction t with
  | zero => exact ⟨fun _ ↦ Fin.elim0, measurable_const, fun _ ↦ by simp⟩
  | succ t ih =>
    simp only [View.hist_succ]
    exact ih.cons ((h1 ih).prodMk (((M.viewC j Y).measurable_see t).comp
      ((h1 ih).prodMk measurable_fst)))

/-- With jointly measurable rules, asks are jointly measurable in market conditions and firms. -/
lemma measurable_askOf {j : J} {Y : Type*} [MeasurableSpace Y]
    {φ : Firm → PricingRule (M.good j) (M.Obs Y (ℝ × ℝ))} (hφ : JointlyMeasurable φ) :
    Measurable fun x : (ℕ → M.Cond j Y) × Firm ↦ askOf φ x.1 x.2 := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  obtain ⟨G, hG, hGH⟩ := histMeas_hist_joint hφ t
  unfold askOf
  simp only [hGH]
  exact (hφ t).comp (measurable_snd.prodMk hG)

/-- If the rules `φ` are jointly measurable and optimal for the distribution of the market
conditions `T`, and posted prices are always those that the rules lead to, then the firms have a
common belief, namely this distribution. -/
theorem CommonBelief.of_map {j : J} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {Λ : Measure Ω}
    {T : Ω → ℕ → M.Cond j Y} (hT : AEMeasurable T Λ)
    {φ : Firm → PricingRule (M.good j) (M.Obs Y (ℝ × ℝ))} (hφ : JointlyMeasurable φ)
    (hopt : ∀ᵐ i, (M.viewC j Y).IsOptimalAE (Λ.map T) β (φ i)) (hid : Identified (Λ.map T) β)
    (hfol : ∀ᵐ x ∂Λ, ∀ t, ∃ b : AskProfile (M.good j), b.posted = pricesOf (T x) t ∧
      ∀ᵐ i : Firm, b i = askOf φ (T x) i t) : CommonBelief β (Λ.map T) φ := by
  have mφ := measurable_askOf hφ
  refine ⟨hopt, hid, mφ.aemeasurable, ?_⟩
  -- posted prices are those of the asks
  have ms : ∀ t (q : ℚ), MeasurableSet {x : (ℕ → M.Cond j Y) × Firm | askOf φ x.1 x.2 t ≤ q} :=
    fun t q ↦ measurableSet_le ((measurable_pi_apply t).comp mφ) measurable_const
  have mp : MeasurableSet {ω : ℕ → M.Cond j Y | ∀ t, ∀ q : ℚ,
      (volume {i : Firm | askOf φ ω i t ≤ q}).toReal = (pricesOf ω t).supply q} := by
    have : {ω : ℕ → M.Cond j Y | ∀ t, ∀ q : ℚ,
        (volume {i : Firm | askOf φ ω i t ≤ q}).toReal = (pricesOf ω t).supply q} =
        ⋂ t, ⋂ q : ℚ, {ω | (volume {i : Firm | askOf φ ω i t ≤ q}).toReal =
          (pricesOf ω t).supply q} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun q ↦ measurableSet_eq_fun
      (measurable_measure_prodMk_left (ms t q)).ennreal_toReal
      (measurable_supply (measurable_pricesOf t) measurable_const)
  have h1 : ∀ᵐ ω ∂(Λ.map T), ∀ t, ∀ q : ℚ,
      (volume {i : Firm | askOf φ ω i t ≤ q}).toReal = (pricesOf ω t).supply q := by
    refine (ae_map_iff hT mp).2 ?_
    filter_upwards [hfol] with x h2 t q
    obtain ⟨b, hb, hb'⟩ := h2 t
    rw [← hb, AskProfile.supply_posted, AskProfile.supply, measureReal_def]
    congr 1
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hb'] with i hi
    rw [hi]
  filter_upwards [h1] with ω h2 t
  refine ⟨⟨fun i ↦ askOf φ ω i t, (((measurable_pi_apply t).comp mφ).comp
    measurable_prodMk_left).aemeasurable, fun i ↦ CommonBelief.askOf_mem ω i t⟩, ?_,
      Eventually.of_forall fun i ↦ rfl⟩
  refine PostedPrice.ext_supply fun q ↦ ?_
  rw [AskProfile.supply_posted, ← h2 t q]
  rfl

/-- Under (C), joint measurability of pricing rules and the information and continuation
hypotheses of Lemma 6 give `CommonBelief` for the induced law in this market. -/
theorem Economy.IsNashAlong.commonBelief [Finite J] [∀ j, MeasurableSingletonClass (X j)]
    [IsProbabilityMeasure Λ] (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {j : J} (hid : β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : JointlyMeasurable (φ j)) : CommonBelief β (E.belief sig Λ a j) (φ j) := by
  cases nonempty_fintype J
  have := h.isProbabilityMeasure_belief j
  have hT := h.aemeasurable_truth j
  refine CommonBelief.of_map hT hφ ?_ (identified_belief hid hT)
    (h.follows.mono fun θ h1 t ↦ ⟨a θ t j, rfl, h1 t j⟩)
  rcases hopt with h0 | h0
  · filter_upwards [h.optimal j] with i hi using hi.isOptimalAE h0 hβ1
  · exact h0

/-- A Nash equilibrium under (C) gives `DispersedPricing` by applying
`Economy.IsNashAlong.commonBelief` market by market. -/
theorem Economy.IsNashAlong.dispersedPricing [Finite J] [∀ j, MeasurableSingletonClass (X j)]
    [IsProbabilityMeasure Λ] (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) : E.DispersedPricing sig Λ β a := by
  cases nonempty_fintype J
  exact fun j ↦
    ⟨E.belief sig Λ a j, φ j, h.isProbabilityMeasure_belief j,
      h.commonBelief hβ1 (hid j) (hopt.imp id fun h0 ↦ h0 j) (hφ j), h.aemeasurable_truth j,
      Measure.AbsolutelyContinuous.rfl, h.follows.mono fun θ h1 t ↦ h1 t j⟩

/-- If prices are uniform in a Nash equilibrium, in the sense that *almost all* firms of a good ask
the same price, then `Economy.UniformPricing` holds. In comparison to
`Economy.IsNash.uniformPricing`, some firms may deviate from the common price or from their rules,
and pricing rules have to be jointly measurable. -/
theorem Economy.IsNashAlong.uniformPricing [Finite J] [∀ j, MeasurableSingletonClass (X j)]
    [IsProbabilityMeasure Λ] (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) {p : (ℕ → Θ) → ℕ → J → ℝ}
    (hp : ∀ᵐ θ ∂Λ, ∀ t, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t)) :
    E.UniformPricing sig Λ β a p where
  posted := hp
  firm j := by
    cases nonempty_fintype J
    have := h.isProbabilityMeasure_belief j
    have hT := h.aemeasurable_truth j
    have hc := h.commonBelief hβ1 (hid j) (hopt.imp id fun h0 ↦ h0 j) (hφ j)
    have mask : Measurable fun x : (ℕ → M.Cond j (X j)) × Firm ↦ askOf (φ j) x.1 x.2 :=
      measurable_askOf (hφ j)
    -- almost every firm almost surely asks the common price
    have ms : MeasurableSet {x : (ℕ → M.Cond j (X j)) × Firm |
        ∀ t, askOf (φ j) x.1 x.2 t = pricesOf x.1 t 1} := by
      have : {x : (ℕ → M.Cond j (X j)) × Firm | ∀ t, askOf (φ j) x.1 x.2 t = pricesOf x.1 t 1} =
          ⋂ t, {x | askOf (φ j) x.1 x.2 t = pricesOf x.1 t 1} := by ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun t ↦ measurableSet_eq_fun ((measurable_pi_apply t).comp mask)
        (((PostedPrice.measurable_eval 1).comp (measurable_pricesOf t)).comp measurable_fst)
    have hA : ∀ {θ t}, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t) →
        ∃ hj : p θ t j ∈ (M.good j).A, (a θ t j).posted = PostedPrice.uniform (p θ t j) hj :=
      fun {θ t} h1 ↦ ⟨h1.1 j, by
        have h2 := congrFun h1.2 j
        rwa [Market.uni_apply (h1.1 j)] at h2⟩
    have h1 : ∀ᵐ θ ∂Λ, ∀ t, pricesOf (E.truth j (sig j) (a θ) θ) t 1 = p θ t j := by
      filter_upwards [hp] with θ h1 t
      obtain ⟨hj, h2⟩ := hA (h1 t)
      change (a θ t j).posted 1 = _
      rw [h2, PostedPrice.uniform_apply hj ⟨one_pos, le_rfl⟩]
    have h2 : ∀ᵐ ω ∂(E.belief sig Λ a j), ∀ᵐ i : Firm, ∀ t,
        askOf (φ j) ω i t = pricesOf ω t 1 := by
      have mS : MeasurableSet {ω : ℕ → M.Cond j (X j) |
          ∀ᵐ i : Firm, ∀ t, askOf (φ j) ω i t = pricesOf ω t 1} :=
        measurable_measure_prodMk_left ms.compl (measurableSet_singleton 0)
      refine (ae_map_iff hT mS).2 ?_
      filter_upwards [hp, h1, h.follows] with θ h2 h3 h4
      refine ae_all_iff.2 fun t ↦ ?_
      obtain ⟨hj, h5⟩ := hA (h2 t)
      filter_upwards [(a θ t j).ae_eq_of_posted_eq_uniform hj h5, h4 t j] with i h6 h7
      rw [h3 t, ← h6]
      exact h7.symm
    have h3 : ∀ᵐ i : Firm, ∀ᵐ ω ∂(E.belief sig Λ a j), ∀ t,
        askOf (φ j) ω i t = pricesOf ω t 1 :=
      ae_ae_swap (p := fun i ω ↦ ∀ t, askOf (φ j) ω i t = pricesOf ω t 1)
        (measurable_swap ms).nullMeasurableSet h2
    obtain ⟨i, h4, h5⟩ := (h3.and hc.optimal).exists
    refine ⟨E.belief sig Λ a j, φ j i, inferInstance, h5, hc.identified, hT,
      Measure.AbsolutelyContinuous.rfl, ?_⟩
    filter_upwards [ae_of_ae_map hT h4, h1] with θ h6 h7 t
    exact (h6 t).trans (h7 t)

namespace Economy

/-- Posted prices of each good lie in the given set. -/
def _root_.PostedPrices.Market.Supported (S : J → Set ℝ) (P : M.Posted) : Prop :=
  ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, P j x ∈ S j

variable (E) in
/-- Iterated ranges of clearing prices: starting from all feasible prices, take for each good all
prices between two clearing prices that schedules within the preceding ranges lead to. -/
def ranges (θ₀ : Θ) : ℕ → J → Set ℝ
  | 0 => fun j ↦ (M.good j).A
  | n +
    1 =>
      fun j ↦ {y | ∃ P P' : M.Posted, M.Supported (ranges θ₀ n) P ∧ M.Supported (ranges θ₀ n) P' ∧
      E.c j P θ₀ ≤ y ∧ y ≤ E.c j P' θ₀}

variable (E) in
/-- The comparison (22) between dispersed and uniform prices. If posted prices lie in the box
between `ℓ` and `u`, then the clearing price of good `j` is at least the one at some uniform prices
in the box with the lowest price `ℓ j` for good `j`, and at most the one at some uniform prices in
the box with the highest price `u j` for good `j`. -/
def DispersedComparison (θ₀ : Θ) : Prop :=
  ∀ ℓ ∈ M.A, ∀ u ∈ M.A, ℓ ≤ u → ∀ P : M.Posted, M.Supported (fun j ↦ Icc (ℓ j) (u j)) P → ∀ j,
    (∃ p ∈ Icc ℓ u, p j = ℓ j ∧ E.cu p θ₀ j ≤ E.c j P θ₀) ∧
      ∃ p ∈ Icc ℓ u, p j = u j ∧ E.c j P θ₀ ≤ E.cu p θ₀ j

variable [Fintype J] {θ₀ : Θ}

omit [Fintype J] in
/-- Posted prices in `[p, p]` are uniform. -/
lemma _root_.PostedPrices.Market.Supported.eq_uni {p : J → ℝ} (hp : p ∈ M.A) {P : M.Posted}
    (hP : M.Supported (fun j ↦ Icc (p j) (p j)) P) : P = M.uni p := by
  funext j
  refine PostedPrice.ext_Ioc fun x hx ↦ ?_
  have := hP j x hx
  rw [Market.uni_apply_apply (hp j) hx]
  exact le_antisymm this.2 this.1

omit [MeasurableSpace Θ] [Fintype J] in
/-- **The limit box.** The posted prices `P t` are those of asks whose limit points lie between the
lower and the upper limit of clearing prices. Then all limits of posted prices lie in the box
`[ℓ, u]` of these lower and upper limits, and for each good, the bounds are clearing prices at
limits of posted prices. -/
theorem exists_limit_box [Finite J] (hc : E.ContinuousClearing θ₀) {P : ℕ → M.Posted}
    {y : J → Firm → ℕ → ℝ}
    (ha : ∀ j t, ∃ a : AskProfile (M.good j), a.posted = P t j ∧ ∀ᵐ i : Firm, a i = y j i t)
    (h : ∀ j, ∀ᵐ i : Firm, LimitsBetween (fun t ↦ E.c j (P t) θ₀) (y j i)) :
    ∃ ℓ ∈ M.A, ∃ u ∈ M.A, ℓ ≤ u ∧
      (∀ Q, MapClusterPt Q atTop P → M.Supported (fun j ↦ Icc (ℓ j) (u j)) Q) ∧
      (∀ j, (∃ Q, MapClusterPt Q atTop P ∧ E.c j Q θ₀ = ℓ j) ∧
        ∃ Q, MapClusterPt Q atTop P ∧ E.c j Q θ₀ = u j) ∧
      ∀ j, ∀ z < ℓ j, ∀ z' > u j, ∀ᵐ i : Firm, ∀ᶠ t in atTop, y j i t ∈ Icc z z' := by
  cases nonempty_fintype J
  have hb : ∀ j t, E.c j (P t) θ₀ ∈ Icc (M.good j).k (M.good j).abar := fun j t ↦ E.c_mem_A j _ θ₀
  have b1 : ∀ j, IsBoundedUnder (· ≤ ·) atTop fun t ↦ E.c j (P t) θ₀ := fun j ↦
    isBoundedUnder_of ⟨_, fun t ↦ (hb j t).2⟩
  have b2 : ∀ j, IsBoundedUnder (· ≥ ·) atTop fun t ↦ E.c j (P t) θ₀ := fun j ↦
    isBoundedUnder_of ⟨_, fun t ↦ (hb j t).1⟩
  set ℓ : J → ℝ := fun j ↦ liminf (fun t ↦ E.c j (P t) θ₀) atTop with hℓ
  set u : J → ℝ := fun j ↦ limsup (fun t ↦ E.c j (P t) θ₀) atTop with hu
  have hℓu : ℓ ≤ u := fun j ↦ liminf_le_limsup (b1 j) (b2 j)
  have hℓk : ∀ j, (M.good j).k ≤ ℓ j := fun j ↦
    le_liminf_of_le (b1 j).isCoboundedUnder_ge (Eventually.of_forall fun t ↦ (hb j t).1)
  have hua : ∀ j, u j ≤ (M.good j).abar := fun j ↦
    limsup_le_of_le (b2 j).isCoboundedUnder_le (Eventually.of_forall fun t ↦ (hb j t).2)
  -- asks
  have h1 : ∀ j, ∀ z < ℓ j, ∀ z' > u j, ∀ᵐ i : Firm, ∀ᶠ t in atTop, y j i t ∈ Icc z z' := by
    intro j z hz z' hz'
    obtain ⟨C, hC, hC'⟩ := exists_between hz
    obtain ⟨C₂, hC₂, hC₂'⟩ := exists_between hz'
    filter_upwards [h j] with i hi
    exact ((hi C).1 ((eventually_lt_of_lt_liminf hC' (b2 j)).mono fun t ht ↦ ht.le) z hC).and
      ((hi C₂).2 ((eventually_lt_of_limsup_lt hC₂ (b1 j)).mono fun t ht ↦ ht.le) z' hC₂')
  refine ⟨ℓ, fun j ↦ ⟨hℓk j, (hℓu j).trans (hua j)⟩, u, fun j ↦ ⟨(hℓk j).trans (hℓu j), hua j⟩, hℓu,
    ?_, ?_, h1⟩
  · intro Q hQ j x hx
    have h2 : ∀ z < ℓ j, ∀ z' > u j, Q j x ∈ Icc z z' := by
      intro z hz z' hz'
      refine mem_of_gap_eq_zero ?_ hx
      have h3 : Continuous fun Q : M.Posted ↦ gap z z' (Q j) :=
        (continuous_gap z z').comp (continuous_apply j)
      have h4 : MapClusterPt (gap z z' (Q j)) atTop fun t ↦ gap z z' (P t j) :=
        MapClusterPt.continuousAt_comp (f := fun Q : M.Posted ↦ gap z z' (Q j)) h3.continuousAt hQ
      have h5 := tendsto_gap (ha j) (h1 j z hz z' hz')
      exact eq_of_nhds_neBot (ClusterPt.mono h4 h5)
    exact ⟨le_of_forall_lt fun z hz ↦ by
        obtain ⟨w, hw, hw'⟩ := exists_between hz
        exact hw.trans_le (h2 w hw' (u j + 1) (by linarith)).1,
      le_of_forall_gt fun z hz ↦ by
        obtain ⟨w, hw, hw'⟩ := exists_between hz
        exact (h2 (ℓ j - 1) (by linarith) w hw).2.trans_lt hw'⟩
  · intro j
    have hcS : ContinuousOn (fun Q : M.Posted ↦ E.c j Q θ₀) univ := (hc j).continuousOn
    constructor
    · obtain ⟨q, -, hq, hq', -⟩ := exists_mapClusterPt_le isCompact_univ
        (z := P) (Eventually.of_forall fun _ ↦ mem_univ _) hcS hcS (x := ℓ j) fun ε hε ↦ by
          have h2 := frequently_lt_of_liminf_lt (b1 j).isCoboundedUnder_ge
            (show liminf (fun t ↦ E.c j (P t) θ₀) atTop < ℓ j + ε by simp only [hℓ]; linarith)
          have h3 := eventually_lt_of_lt_liminf
            (show ℓ j - ε < liminf (fun t ↦ E.c j (P t) θ₀) atTop by simp only [hℓ]; linarith)
              (b2 j)
          refine (h2.and_eventually h3).mono fun t ht ↦ ⟨?_, ht.1.le⟩
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      exact ⟨q, hq, hq'⟩
    · obtain ⟨q, -, hq, hq', -⟩ := exists_mapClusterPt_ge isCompact_univ
        (z := P) (Eventually.of_forall fun _ ↦ mem_univ _) hcS hcS (x := u j) fun ε hε ↦ by
          have h2 := frequently_lt_of_lt_limsup (b2 j).isCoboundedUnder_le
            (show u j - ε < limsup (fun t ↦ E.c j (P t) θ₀) atTop by simp only [hu]; linarith)
          have h3 := eventually_lt_of_limsup_lt
            (show limsup (fun t ↦ E.c j (P t) θ₀) atTop <
              u j + ε by simp only [hu]; linarith) (b1 j)
          refine (h2.and_eventually h3).mono fun t ht ↦ ⟨?_, ht.1.le⟩
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      exact ⟨q, hq, hq'⟩

omit [MeasurableSpace Θ] [Fintype J] in
/-- The end of the proof of Theorem 5. Suppose that the comparison (22) holds and that the boxes
shrink to one point. If every limit of posted prices lies in the box between `ℓ` and `u`, and `ℓ j`
and `u j` are clearing prices of good `j` at such limits, the box is that point. -/
theorem eq_of_limit_box [DecidableEq J] [Finite J] (hc : E.ContinuousClearing θ₀)
    (hcomp : E.DispersedComparison θ₀) {r : (J → ℝ) → J → ℝ} (hr : E.IsRoot θ₀ r) {p₀ : J → ℝ}
    (hp₀ : (⋂ n, boxes M r n) = {p₀}) {P : ℕ → M.Posted} {ℓ u : J → ℝ} (hℓ : ℓ ∈ M.A)
    (hu : u ∈ M.A) (hℓu : ℓ ≤ u)
    (h2 : ∀ Q, MapClusterPt Q atTop P → M.Supported (fun j ↦ Icc (ℓ j) (u j)) Q)
    (h3 : ∀ j, (∃ Q, MapClusterPt Q atTop P ∧ E.c j Q θ₀ = ℓ j) ∧
      ∃ Q, MapClusterPt Q atTop P ∧ E.c j Q θ₀ = u j) : ℓ = p₀ ∧ u = p₀ := by
  have hcu := hc.continuous_cu.continuousOn (s := M.A)
  have hIA : Icc ℓ u ⊆ M.A := fun p hp j ↦ ⟨(hℓ j).1.trans (hp.1 j), (hp.2 j).trans (hu j).2⟩
  have h5 : ∀ n, Icc ℓ u ⊆ boxes M r n := by
    intro n
    induction n with
    | zero => exact hIA
    | succ n ih =>
      intro w hw j
      obtain ⟨⟨Q, hQ, hQc⟩, Q', hQ', hQc'⟩ := h3 j
      obtain ⟨p, hp, hpj, hpc⟩ := (hcomp ℓ hℓ u hu hℓu Q (h2 Q hQ) j).1
      obtain ⟨q, hq, hqj, hqc⟩ := (hcomp ℓ hℓ u hu hℓu Q' (h2 Q' hQ') j).2
      refine ⟨p, ih hp, q, ih hq, ?_, ?_⟩
      · refine (hr.le_of_cu_le hcu (hIA hp) ?_).trans (hpj.le.trans (hw.1 j))
        rw [hpj, ← hQc]; exact hpc
      · refine le_trans ((hw.2 j).trans hqj.ge) (hr.ge_of_le_cu hcu (hIA hq) ?_)
        rw [hqj, ← hQc']; exact hqc
  have h6 : ℓ = p₀ := by
    have : ℓ ∈ ⋂ n, boxes M r n := mem_iInter.2 fun n ↦ h5 n ⟨le_rfl, hℓu⟩
    rw [hp₀] at this; exact this
  have h7 : u = p₀ := by
    have : u ∈ ⋂ n, boxes M r n := mem_iInter.2 fun n ↦ h5 n ⟨hℓu, le_rfl⟩
    rw [hp₀] at this; exact this
  exact ⟨h6, h7⟩

omit [MeasurableSpace Θ] in
/-- If the limit box is a point `p₀`, then posted prices and almost all asks converge to `p₀`, which
are market-clearing prices, and errors tend to zero. -/
theorem tendsto_of_limit_box (hc : E.ContinuousClearing θ₀) {P : ℕ → M.Posted}
    {y : J → Firm → ℕ → ℝ} {p₀ : J → ℝ} (hp₀ : p₀ ∈ M.A)
    (h1 : ∀ Q, MapClusterPt Q atTop P → M.Supported (fun j ↦ Icc (p₀ j) (p₀ j)) Q)
    (h2 : ∀ j, ∃ Q, MapClusterPt Q atTop P ∧ E.c j Q θ₀ = p₀ j)
    (h3 : ∀ j, ∀ z < p₀ j, ∀ z' > p₀ j, ∀ᵐ i : Firm, ∀ᶠ t in atTop, y j i t ∈ Icc z z') :
    p₀ ∈ E.W θ₀ ∧ Tendsto P atTop (𝓝 (M.uni p₀)) ∧ Tendsto (fun t ↦ E.Γ (P t) θ₀) atTop (𝓝 0) ∧
      ∀ j, ∀ᵐ i : Firm, Tendsto (y j i) atTop (𝓝 (p₀ j)) := by
  have hW : p₀ ∈ E.W θ₀ := by
    refine ⟨hp₀, fun j ↦ ?_⟩
    obtain ⟨Q, hQ, hQc⟩ := h2 j
    rw [← (h1 Q hQ).eq_uni hp₀, hQc]
  have hlim : Tendsto P atTop (𝓝 (M.uni p₀)) :=
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ ↦ mem_univ _)
      fun Q _ hQ ↦ (h1 Q hQ).eq_uni hp₀
  refine ⟨hW, hlim, ?_, fun j ↦ ?_⟩
  · have h4 := (hc.continuous_Γ.tendsto (M.uni p₀)).comp hlim
    rwa [(E.Γ_eq_zero_iff _ _).2 ⟨p₀, hW, rfl⟩] at h4
  · have h4 : ∀ᵐ i : Firm, ∀ n : ℕ, ∀ᶠ t in atTop,
        y j i t ∈ Icc (p₀ j - 1 / ((n : ℝ) + 1)) (p₀ j + 1 / ((n : ℝ) + 1)) := by
      refine ae_all_iff.2 fun n ↦ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h3 j _ (by linarith) _ (by linarith)
    filter_upwards [h4] with i hi
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hi n)
    refine ⟨N, fun t ht ↦ ?_⟩
    have := hN t ht.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [this.1, this.2]

namespace DispersedPricing

variable [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : E.DispersedPricing sig Λ β a)

include hβ0 hβ1 h

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **The lemma on dispersed prices**, for any process of economies: almost surely, for each good
and almost every firm, all limit points of its asks lie between the lower and the upper limit of the
clearing price. -/
theorem ae_limitsBetween [Finite J] : ∀ᵐ θ ∂Λ, ∀ j, ∀ᵐ i : Firm,
    LimitsBetween (fun t ↦ E.c j (a θ t).posted (θ t)) (fun t ↦ a θ t j i) := by
  cases nonempty_fintype J
  refine ae_all_iff.2 fun j ↦ ?_
  obtain ⟨Q, φ, hQ, hb, hT, hac, hask⟩ := h j
  have h1 := ae_of_ae_map hT (hac.ae_le (hb.ae_ae_asks hβ0 hβ1))
  filter_upwards [h1, hask] with θ h2 h3
  filter_upwards [h2, ae_all_iff.2 h3] with i h4 h5
  have h6 : askOf φ (E.truth j (sig j) (a θ) θ) i = fun t ↦ a θ t j i := funext fun t ↦ (h5 t).symm
  rw [h6] at h4
  exact h4

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- The limit box along almost every path on which the economy is eventually permanent. -/
theorem ae_limit_box [Finite J] : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    E.ContinuousClearing θ₀ →
    ∃ ℓ ∈ M.A, ∃ u ∈ M.A, ℓ ≤ u ∧
      (∀ Q, MapClusterPt Q atTop (fun t ↦ (a θ t).posted) →
        M.Supported (fun j ↦ Icc (ℓ j) (u j)) Q) ∧
      (∀ j, (∃ Q, MapClusterPt Q atTop (fun t ↦ (a θ t).posted) ∧ E.c j Q θ₀ = ℓ j) ∧
        ∃ Q, MapClusterPt Q atTop (fun t ↦ (a θ t).posted) ∧ E.c j Q θ₀ = u j) ∧
      ∀ j, ∀ z < ℓ j, ∀ z' > u j, ∀ᵐ i : Firm, ∀ᶠ t in atTop, a θ t j i ∈ Icc z z' := by
  cases nonempty_fintype J
  filter_upwards [h.ae_limitsBetween hβ0 hβ1] with θ h1 θ₀ hθ hc
  refine exists_limit_box hc (P := fun t ↦ (a θ t).posted) (y := fun j i t ↦ a θ t j i)
    (fun j t ↦ ⟨a θ t j, rfl, Eventually.of_forall fun i ↦ rfl⟩) fun j ↦ ?_
  filter_upwards [h1 j] with i hi C
  have h2 : ∀ᶠ t in atTop, E.c j (a θ t).posted (θ t) = E.c j (a θ t).posted θ₀ :=
    hθ.mono fun t ht ↦ by rw [ht]
  exact ⟨fun h3 ↦ (hi C).1 ((h3.and h2).mono fun t ht ↦ ht.1.trans_eq ht.2.symm),
    fun h3 ↦ (hi C).2 ((h3.and h2).mono fun t ht ↦ ht.2.trans_le ht.1)⟩

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **Convergence with dispersed prices, by ranges of clearing prices.** Whatever the prior: almost
surely, if the economy is `θ₀` from some period on, clearing prices are continuous, and the iterated
ranges of clearing prices over all schedules shrink to `p₀`, then posted prices and almost all asks
converge to `p₀`, which are market-clearing prices, and errors tend to zero. No assumption on
conditional clearing or on the relation between dispersed and uniform prices is needed. -/
theorem tendsto_of_ranges : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) → E.ContinuousClearing θ₀ →
    ∀ p₀, (∀ j, (⋂ n, E.ranges θ₀ n j) ⊆ {p₀ j}) →
      p₀ ∈ E.W θ₀ ∧ Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p₀)) ∧
        Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) ∧
        ∀ j, ∀ᵐ i : Firm, Tendsto (fun t ↦ a θ t j i) atTop (𝓝 (p₀ j)) := by
  filter_upwards [h.ae_limit_box hβ0 hβ1] with θ h1 θ₀ hθ hc p₀ hp₀
  obtain ⟨ℓ, hℓ, u, hu, hℓu, h2, h3, h4⟩ := h1 θ₀ hθ hc
  have h5 : ∀ n j, Icc (ℓ j) (u j) ⊆ E.ranges θ₀ n j := by
    intro n
    induction n with
    | zero => exact fun j y hy ↦ ⟨(hℓ j).1.trans hy.1, hy.2.trans (hu j).2⟩
    | succ n ih =>
      intro j y hy
      obtain ⟨⟨Q, hQ, hQc⟩, Q', hQ', hQc'⟩ := h3 j
      exact ⟨Q, Q', fun l x hx ↦ ih l (h2 Q hQ l x hx), fun l x hx ↦ ih l (h2 Q' hQ' l x hx),
        by rw [hQc]; exact hy.1, by rw [hQc']; exact hy.2⟩
  have h6 : ℓ = p₀ := funext fun j ↦ hp₀ j (mem_iInter.2 fun n ↦ h5 n j ⟨le_rfl, hℓu j⟩)
  have h7 : u = p₀ := funext fun j ↦ hp₀ j (mem_iInter.2 fun n ↦ h5 n j ⟨hℓu j, le_rfl⟩)
  subst h6
  rw [h7] at h2 h4
  obtain ⟨h8, h9, h10, h11⟩ := tendsto_of_limit_box hc hℓ h2 (fun j ↦ (h3 j).1) h4
  refine ⟨h8, h9, h10.congr' ?_, h11⟩
  filter_upwards [hθ] with t ht
  rw [ht]

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **Theorem 5** for dispersed prices. Whatever the prior: almost surely, if the economy is `θ₀`
from some period on, clearing prices are continuous, each good has a unique conditional clearing
price `r p j`, the comparison (22) holds, and the boxes shrink to one point `p₀`, then posted prices
and almost all asks converge to `p₀` and errors tend to zero. -/
theorem tendsto_of_boxes [DecidableEq J] : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    E.ContinuousClearing θ₀ → E.DispersedComparison θ₀ → ∀ r, E.IsRoot θ₀ r →
      ∀ p₀, (⋂ n, boxes M r n) = {p₀} →
        p₀ ∈ E.W θ₀ ∧ Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p₀)) ∧
          Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) ∧
          ∀ j, ∀ᵐ i : Firm, Tendsto (fun t ↦ a θ t j i) atTop (𝓝 (p₀ j)) := by
  filter_upwards [h.ae_limit_box hβ0 hβ1] with θ h1 θ₀ hθ hc hcomp r hr p₀ hp₀
  obtain ⟨ℓ, hℓ, u, hu, hℓu, h2, h3, h4⟩ := h1 θ₀ hθ hc
  obtain ⟨h6, h7⟩ := eq_of_limit_box hc hcomp hr hp₀ hℓ hu hℓu h2 h3
  subst h6
  rw [h7] at h2 h4
  obtain ⟨h8, h9, h10, h11⟩ := tendsto_of_limit_box hc hℓ h2 (fun j ↦ (h3 j).1) h4
  refine ⟨h8, h9, h10.congr' ?_, h11⟩
  filter_upwards [hθ] with t ht
  rw [ht]

end DispersedPricing

/-! ### Sufficient conditions for the comparison (22) -/

omit [Fintype J] in
lemma _root_.PostedPrices.PostedPrice.mean_mem_Icc {g : Good} {P : PostedPrice g} {l u : ℝ}
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, P x ∈ Icc l u) : P.mean ∈ Icc l u := by
  have h1 : ∀ c : ℝ, ∫ _ in Ioc (0 : ℝ) 1, c = c := fun c ↦ by simp
  constructor
  · rw [← h1 l]
    exact setIntegral_mono_on (integrable_const _) P.integrableOn measurableSet_Ioc
      fun x hx ↦ (h x hx).1
  · rw [← h1 u]
    exact setIntegral_mono_on P.integrableOn (integrable_const _) measurableSet_Ioc
      fun x hx ↦ (h x hx).2

omit [Fintype J] in
omit [MeasurableSpace Θ] in
/-- The comparison (22) holds if clearing prices depend on mean prices only and the clearing price
of each good is nondecreasing in the mean price of the good itself. -/
theorem dispersedComparison_of_means [DecidableEq J] {C : (J → ℝ) → J → ℝ}
    (hC : ∀ P j, E.c j P θ₀ = C (M.means P) j)
    (hmono : ∀ p ∈ M.A, ∀ j, ∀ y ∈ (M.good j).A, ∀ y' ∈ (M.good j).A, y ≤ y' →
      C (Function.update p j y) j ≤ C (Function.update p j y') j) : E.DispersedComparison θ₀ := by
  intro ℓ hℓ u hu hℓu P hP j
  have h1 : ∀ l, M.means P l ∈ Icc (ℓ l) (u l) := fun l ↦ PostedPrice.mean_mem_Icc (hP l)
  have h2 : ∀ y ∈ Icc (ℓ j) (u j), Function.update (M.means P) j y ∈ Icc ℓ u := fun y hy ↦ by
    constructor <;> intro l <;> rcases eq_or_ne l j with rfl | hl
    · rw [Function.update_self]; exact hy.1
    · rw [Function.update_of_ne hl]; exact (h1 l).1
    · rw [Function.update_self]; exact hy.2
    · rw [Function.update_of_ne hl]; exact (h1 l).2
  have hIA : Icc ℓ u ⊆ M.A := fun p hp j ↦ ⟨(hℓ j).1.trans (hp.1 j), (hp.2 j).trans (hu j).2⟩
  have h3 : ∀ p ∈ M.A, E.cu p θ₀ j = C p j := fun p hp ↦ by
    change E.c j (M.uni p) θ₀ = _
    rw [hC, Market.means_uni hp]
  have h4 := M.means_mem P
  have h5 := h2 (ℓ j) ⟨le_rfl, hℓu j⟩
  have h6 := h2 (u j) ⟨hℓu j, le_rfl⟩
  refine ⟨⟨_, h5, Function.update_self _ _ _, ?_⟩, _, h6, Function.update_self _ _ _, ?_⟩
  · rw [h3 _ (hIA h5), hC]
    have := hmono _ h4 j (ℓ j) (hℓ j) _ (h4 j) (h1 j).1
    rwa [Function.update_eq_self] at this
  · rw [h3 _ (hIA h6), hC]
    have := hmono _ h4 j _ (h4 j) (u j) (hu j) (h1 j).2
    rwa [Function.update_eq_self] at this

omit [Fintype J] in
omit [MeasurableSpace Θ] in
/-- The comparison (22) holds if clearing prices are nondecreasing in the posted schedules of all
goods. -/
theorem dispersedComparison_of_monotone
    (hmono : ∀ P P' : M.Posted, (∀ l, ∀ x ∈ Ioc (0 : ℝ) 1, P l x ≤ P' l x) →
      ∀ j, E.c j P θ₀ ≤ E.c j P' θ₀) : E.DispersedComparison θ₀ := by
  intro ℓ hℓ u hu hℓu P hP j
  refine ⟨⟨ℓ, ⟨le_rfl, hℓu⟩, rfl, hmono _ _ (fun l x hx ↦ ?_) j⟩, u, ⟨hℓu, le_rfl⟩, rfl,
    hmono _ _ (fun l x hx ↦ ?_) j⟩
  · rw [Market.uni_apply_apply (hℓ l) hx]; exact (hP l x hx).1
  · rw [Market.uni_apply_apply (hu l) hx]; exact (hP l x hx).2

end Economy

end PostedPrices
