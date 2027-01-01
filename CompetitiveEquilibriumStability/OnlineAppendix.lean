/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Posterior
public import CompetitiveEquilibriumStability.Existence.Main
public import CompetitiveEquilibriumStability.Existence.NoEquilibriumCustomers
public import CompetitiveEquilibriumStability.Existence.NoPrivateEquilibrium
public import CompetitiveEquilibriumStability.Existence.OwnSales
public import CompetitiveEquilibriumStability.Existence.SalesHide
public import CompetitiveEquilibriumStability.OnlineAppendix.IndexConvergence
public import CompetitiveEquilibriumStability.OnlineAppendix.QueueInformation
public import CompetitiveEquilibriumStability.Recovery.TestingRule
public import CompetitiveEquilibriumStability.Recovery.Varieties
public import CompetitiveEquilibriumStability.Reports.QuestionsFail

/-!
# Numbered results of the Online Appendix

The statements follow the Online Appendix in paper order. They use the subject modules listed above.
Within this namespace, `theorem1_i` denotes Theorem OA.1(i).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open PostedPrices PostedPrices.Economy

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStability.OnlineAppendix

/-! ### Online Appendix OA.1: pricing rules based on sales -/

section

variable {g : Good} {u d : ℕ → ℝ} {v : ℕ → DemandCurve g} {a : ℕ → AskProfile g}

/-- **Proposition OA.1.** The testing rule confines the asymptotic range across all sellers' asks
to the limiting range of clearing prices. -/
theorem proposition1_bounds
    (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t)) :
    liminf (fun t ↦ (v t).clearing) atTop ≤ liminf (fun t ↦ ⨅ i, a t i) atTop ∧
      liminf (fun t ↦ ⨅ i, a t i) atTop ≤ limsup (fun t ↦ ⨆ i, a t i) atTop ∧
      limsup (fun t ↦ ⨆ i, a t i) atTop ≤ limsup (fun t ↦ (v t).clearing) atTop :=
  Testing.bounds hs ha

/-- **Proposition OA.1**, last claim: if clearing prices converge, all asks converge to their limit
uniformly, and in the limit everything is sold. -/
theorem proposition1_convergence
    (hs : TestSteps u d) (ha : ∀ t, a (t + 1) = (a t).testStep (v t) (u t) (d t))
    {c : ℝ} (hc : Tendsto (fun t ↦ (v t).clearing) atTop (𝓝 c)) :
    TendstoUniformly (fun t i ↦ a t i) (fun _ ↦ c) atTop ∧
      Tendsto (fun t ↦ sales (a t).posted (v t)) atTop (𝓝 1) :=
  Testing.tendsto hs ha hc

/-- **Proposition OA.1**, its example of steps: a rise of `1 / (t + 2)` and a cut of
`1 / √(t + 2)` satisfy the assumptions. -/
theorem proposition1_steps : TestSteps (fun t ↦ 1 / ((t : ℝ) + 2)) fun t ↦ 1 / √((t : ℝ) + 2) :=
  Testing.rates

/-- **Proposition OA.2**: a firm that sells a variety of its own and considers finitely many paths
possible charges the price that maximises its profit, once its ask and posted prices have
settled. -/
theorem proposition2 {Prices Θ Ω : Type*} {F : Variety Prices Θ} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] [MeasurableSpace Prices]
    {P : ℕ → Ω → Prices} {θ : Ω → Θ}
    {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule (Icc F.k F.abar) (Prices × ℝ)}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hφ : (F.problem P θ).IsOptimal μ β φ)
    (hagree : ∀ ω ω', μ {ω} ≠ 0 → μ {ω'} ≠ 0 → ∀ p l u, l < u → Ioo l u ⊆ Icc F.k F.abar →
      EqOn (fun y ↦ F.demand y p (θ ω)) (fun y ↦ F.demand y p (θ ω')) (Ioo l u) →
      EqOn (fun y ↦ F.demand y p (θ ω)) (fun y ↦ F.demand y p (θ ω')) (Icc F.k F.abar))
    {ω₀ : Ω} (hω₀ : μ {ω₀} ≠ 0) {p : Prices} {a : ℝ} (ha : a ∈ Ioo F.k F.abar)
    (hs : ∀ᶠ t in atTop, P t ω₀ = p ∧ φ ((F.problem P θ).hist φ ω₀ t) = a) :
    IsMaxOn (fun y ↦ F.profit y p (θ ω₀)) (Icc F.k F.abar) a :=
  Variety.isMaxOn_of_settled hβ0 hβ1 hφ hagree hω₀ ha hs

end

/-! ### Online Appendix OA.2: finite sets of questions about price increases -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ} {R : ℕ → Finset ℝ}

/-- **Theorem OA.1(i)**: errors vanish if the market keeps asking about ever smaller increases. -/
theorem theorem1_i
    [Fintype J] {Ω Obs : J → Type*} [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Obs j)]
    [∀ j, MeasurableSingletonClass (Obs j)] {V : ∀ j, View (M.good j) (Ω j) (Obs j)}
    {μ : ∀ j, Firm → Measure (Ω j)} [∀ j i, IsProbabilityMeasure (μ j i)]
    {φ : ∀ j, Firm → PricingRule (M.good j) (Obs j)} {ω₀ : ∀ j, Ω j} (hF : KeepsRefining R)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : ∀ j, (V j).SeesSales) (hR : ∀ j, (V j).SeesAnswers R)
    {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ j t, (V j).cond t (ω₀ j) = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ j t, ∀ᵐ i, a t j i = φ j i ((V j).hist (φ j i) (ω₀ j) t))
    (hopt : ∀ j, ∀ᵐ i, (V j).IsOptimal (μ j i) β (φ j i)) (hgrain : ∀ j, ∀ᵐ i, μ j i {ω₀ j} ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) :=
  tendsto_Γ_of_questions hF hβ0 hβ1 hS hR hcond hfol hopt hgrain

/-- **Theorem OA.1(ii).** Failure of (F) allows a recurring positive error in a state with a
unique competitive price and prior mass at least `1/8`. -/
theorem theorem1_ii (hR : ¬ KeepsRefining R) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (E : Economy QuestionsFail.market QuestionsFail.State) (μ : Measure QuestionsFail.State)
      (p : ℕ → ℝ) (hp : ∀ t, (fun _ ↦ p t) ∈ QuestionsFail.market.A) (ε : ℝ),
      IsProbabilityMeasure μ ∧ (∀ ω, μ {ω} ≠ 0) ∧ (∀ ω, E.ContinuousClearing ω) ∧
      E.IsNashFor (QuestionsFail.market.viewQ R) noSignal (μ.map fun ω _ ↦ ω) β
        (fun j _ ↦ PricingRule.timed p fun t ↦ hp t j)
        (fun _ t ↦ QuestionsFail.market.constAsks (fun _ ↦ p t) (hp t)) ∧
      1 / 8 ≤ μ.real {.star} ∧ E.W .star = {fun _ ↦ 3 / 2} ∧ 0 < ε ∧
      ∃ᶠ t in atTop, E.Γ (QuestionsFail.market.uni fun _ ↦ p t) .star = ε :=
  exists_isNashFor_of_not_keepsRefining hR hβ0 hβ1

/-- **Theorem OA.1(iii)**: this needs ever more questions. -/
theorem theorem1_iii_card
    (hR : KeepsRefining R) : Tendsto (fun t ↦ (R t).card) atTop atTop := hR.tendsto_card

/-- **Theorem OA.1(iii)**: halving the increase again and again is enough. -/
theorem theorem1_iii_dyadic
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) : KeepsRefining fun t ↦ twoPow (N t) :=
  keepsRefining_twoPow hN

/-- **Theorem OA.1(iv)**: the bound for `N` questions a day. -/
theorem theorem1_iv {j : J} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    [MeasurableSingletonClass Obs] {V : View (M.good j) Ω Obs} {μ : Firm → Measure Ω}
    [∀ i, IsProbabilityMeasure (μ i)] {φ : Firm → PricingRule (M.good j) Obs} {ω₀ : Ω} {N : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales) (hR : V.SeesAnswers (dailyQuestions N))
    {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal (((T : ℝ) + 1) ^ (1 / ((N : ℝ) + 1))) *
        (ENNReal.ofReal ((M.good j).K β) * (∫⁻ i, V.surprise (μ i) (φ i) ω₀ T) +
          ENNReal.ofReal ((N + 1) * (M.B / M.b) * (M.good j).V)) :=
  sum_Γat_le_of_questions hβ0 hβ1 hS hR hcond hfol hopt T

end

/-! ### Online Appendix OA.4: forecast errors from small changes in turnaways -/

section

open PostedPrices.QueueInformation

/-- **Proposition OA.3**: with an equilibrium whose prices stay wrong, forecast errors can have a
finite sum. -/
theorem proposition3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (E : Economy market State) (φ : ∀ j, Firm →
      PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (p : State → ℕ → Fin 2 → ℝ) (hp : ∀ s t, p s t ∈ market.A),
      (∀ j, ∃ κ, ∀ i, E.IsSequentiallyOptimal ownC measurable_ownC noSignal prior β
        (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j (φ j i) κ) ∧
      (∀ s, prior {s} = 0) ∧
      (∀ j x, 0 < x → Continuous fun z : market.Posted × State ↦ E.v j z.1 z.2 x) ∧
      (∀ s, E.W s = {fun _ ↦ 2} ∧ E.IsRegular s fun _ ↦ 2) ∧
      E.IsNash ownC measurable_ownC noSignal (prior.map fun s _ ↦ s) β φ
        (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) ∧
      (∀ s t j, E.σ j (p s t j) (market.uni (p s t)) s = 1) ∧
      (∀ j, JointlyMeasurable (φ j)) ∧
      (∀ ν : Fin 2 → ∀ t, Kernel (Firm × (Fin t → ℝ × market.Obs Unit (ℝ × ℝ))) ℝ,
        (∀ j t, IsMarkovKernel (ν j t)) →
        (∀ j t, IsForecast (E.belief noSignal (prior.map fun s _ ↦ s)
          (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j) (φ j) t (ν j t)) →
        ∑' t, ∑ j, ∫⁻ i, ∫⁻ ω, meanDistance (ν j t (i, (market.viewC j Unit).recs (φ j i) t ω))
          ∂(E.belief noSignal (prior.map fun s _ ↦ s)
            (fun η t ↦ market.constAsks (p (η 0) t) (hp _ t)) j) = ENNReal.ofReal (β / 9)) ∧
      ∀ s t, E.Γ (market.uni (p s t)) s = β / 8 := by
  obtain ⟨E, φ, p, hp, h, hseq⟩ := exists_summable_forecast_errors_with_posteriors hβ0 hβ1
  exact ⟨E, φ, p, hp, hseq, h⟩

end

/-! ### Online Appendix OA.6: the range of asks -/

section

variable {J : Type*} {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}
  {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

/-- **Lemma OA.1.** On a set of paths of probability one, almost every seller's limiting range of
asks is contained in the limiting range of clearing prices. -/
theorem lemma1 (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : CommonBelief β μ φ) :
    ∀ᵐ ω ∂μ, ∀ᵐ i : Firm,
      liminf (fun t ↦ (curvesOf ω t).clearing) atTop ≤ liminf (askOf φ ω i) atTop ∧
        liminf (askOf φ ω i) atTop ≤ limsup (askOf φ ω i) atTop ∧
        limsup (askOf φ ω i) atTop ≤ limsup (fun t ↦ (curvesOf ω t).clearing) atTop :=
  CommonBelief.ae_liminf_limsup_state_first hβ0 hβ1 h

end

/-! ### Online Appendix OA.7: a continuum of goods -/

section

variable {J : Type*} [MeasurableSpace J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {θ : Θ}
  {ν : Measure J} [IsFiniteMeasure ν] {G : J → ℝ → F} {C : J → F → ℝ} {R L : ℝ}

/-- **Proposition OA.4**: the map from an index to the next has a fixed point. -/
theorem proposition4_fixed_point (h : E.HasIndex θ ν G C R L) :
    {s | nextIndex ν G C s = s}.Nonempty :=
  HasIndex.nonempty_fixedPoints h

/-- **Proposition OA.4**: the set of fixed points is compact. -/
theorem proposition4_compact (h : E.HasIndex θ ν G C R L) :
    IsCompact {s | nextIndex ν G C s = s} :=
  HasIndex.isCompact_fixedPoints h

omit [IsFiniteMeasure ν] in
/-- **Proposition OA.4**. Profiles may differ on a null set of goods. -/
theorem proposition4_ae (h : E.HasIndex θ ν G C R L) (P : M.Posted) :
    (∀ᵐ j ∂ν, E.Γat j P θ = 0) ↔
      ∃ s, nextIndex ν G C s = s ∧ ∀ᵐ j ∂ν, P j = PostedPrice.uniform (C j s) (h.mem j s) :=
  h.ae_Γat_eq_zero_iff P

omit [IsFiniteMeasure ν] in
/-- **Proposition OA.4**: the competitive profiles are the clearing prices at the fixed points. -/
theorem proposition4_competitive_profiles (h : E.HasIndex θ ν G C R L) :
    E.W θ = {p | ∃ s ∈ {s | nextIndex ν G C s = s}, p = fun j ↦ C j s} := by
  ext p
  rw [HasIndex.mem_W_iff h]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ funext_iff.symm

/-- **Proposition OA.4.** When aggregate pricing error tends to zero, the distance `dist₁` from
posted prices to the set of competitive profiles tends to zero. -/
theorem proposition4_convergence (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ⨅ p ∈ E.W θ, dist₁ ν (P t) p) atTop (𝓝 0) :=
  HasIndex.tendsto_infDist₁ h hL hV hm hP

/-- **Proposition OA.4**: a single competitive profile. -/
theorem proposition4_unique (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ}
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖) (hsmall : L * q * ν.real univ < 1) :
    ∃ s, (∀ s', nextIndex ν G C s' = s' ↔ s' = s) ∧ E.W θ = {fun j ↦ C j s} :=
  HasIndex.existsUnique_of_contraction h hL hq hsmall

/-- **Proposition OA.4**: the distance to the competitive profile. -/
theorem proposition4_distance (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖)
    (hsmall : L * q * ν.real univ < 1) {s : F} (hs : nextIndex ν G C s = s) {P : M.Posted}
    (hm : AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P l x)) ν) :
    dist₁ ν P (fun j ↦ C j s) ≤
      (∫⁻ j, ENNReal.ofReal (E.Γat j P θ) ∂ν) / ENNReal.ofReal (1 - L * q * ν.real univ) :=
  HasIndex.dist₁_le_of_contraction h hL hq0 hq hsmall hs hm

end

/-! ### Online Appendix OA.7.3: convergence of the index -/

section

variable {J : Type*} [MeasurableSpace J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ]
  {E : Economy M Θ} {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, MeasurableSingletonClass (X j)] {ν : Measure J} [IsFiniteMeasure ν]
  {sg : ∀ j, M.Posted → Θ → X j} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → Θ) → ℕ → M.Asks} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [∀ j, MeasurableSingletonClass (X j)] [IsFiniteMeasure ν] in
/-- The myopic continuation premise of **Proposition OA.5** follows from posterior
optimality for almost every seller of almost every good. -/
theorem proposition5_myopic
    {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] (h : E.IsNashOver ν sg Λ 0 φ a)
    (hseq : ∀ᵐ j ∂ν, ∀ᵐ i, ∃ κ, (M.viewAt j (X j)).IsSequentiallyOptimal
      (E.beliefAt sg Λ a j) 0 (φ j i) κ) :
    ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg Λ a j) 0 (φ j i) := by
  filter_upwards [hseq] with j hj
  have := h.isProbabilityMeasure_beliefAt j
  filter_upwards [hj] with i hi
  obtain ⟨κ, hk⟩ := hi
  exact hk.isOptimalAE le_rfl one_pos

/-- **Proposition OA.5** under condition (i). -/
theorem proposition5_i [FiniteDimensional ℝ F] {μ : Measure Θ}
    [IsProbabilityMeasure μ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg (μ.map fun θ _ ↦ θ) β φ a)
    (hP : E.MeasurablePlay ν sg (μ.map fun θ _ ↦ θ) φ a)
    (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i,
      (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β (φ j i))
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {G : Θ → J → ℝ → F} {C : Θ → J → F →
      ℝ} {R L q : Θ → ℝ}
    (hI : ∀ᵐ θ ∂μ, E.HasIndex θ ν (G θ) (C θ) (R θ) (L θ)) (hL : ∀ θ, 0 ≤ L θ)
    (hm : ∀ᵐ θ ∂μ, ∀ t, AEStronglyMeasurable (HasIndex.units (G θ) (a (fun _ ↦ θ) t).posted) ν)
    (hq : ∀ᵐ θ ∂μ, 0 ≤ q θ ∧ (∀ᵐ j ∂ν, ∀ s s', |C θ j s - C θ j s'| ≤ q θ * ‖s - s'‖) ∧
      L θ * q θ * ν.real univ < 1) :
    ∀ᵐ θ ∂μ, ∃ s,
      (∀ z, nextIndex ν (G θ) (C θ) z = z ↔ z = s) ∧
      Tendsto (fun t ↦ Economy.index ν (G θ) (a (fun _ ↦ θ) t).posted) atTop (𝓝 s) ∧
      (∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a (fun _ ↦ θ) t j i) atTop (𝓝 (C θ j s))) ∧
      Tendsto (fun t ↦ dist₁ ν (a (fun _ ↦ θ) t).posted fun j ↦ C θ j s) atTop (𝓝 0) := by
  filter_upwards [h.ae_tendsto_of_contraction hβ0 hβ1 hP hid hopt hV hI hL hm hq] with θ hθ
  obtain ⟨s, hs⟩ := hθ
  exact ⟨s, hs.fixed, hs.index, hs.asks, hs.posted⟩

/-- **Proposition OA.5** for a scalar index. -/
theorem proposition5_ii {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg (μ.map fun θ _ ↦ θ) β φ a)
    (hP : E.MeasurablePlay ν sg (μ.map fun θ _ ↦ θ) φ a)
    (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i,
      (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β (φ j i))
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {G : Θ → J → ℝ → ℝ} {C : Θ → J → ℝ →
      ℝ} {R L : Θ → ℝ}
    (hI : ∀ᵐ θ ∂μ, E.HasIndex θ ν (G θ) (C θ) (R θ) (L θ)) (hL : ∀ θ, 0 ≤ L θ)
    (hm : ∀ᵐ θ ∂μ, ∀ t, AEStronglyMeasurable (HasIndex.units (G θ) (a (fun _ ↦ θ) t).posted) ν)
    (hc : ∀ᵐ θ ∂μ,
      (∃ q, 0 ≤ q ∧ (∀ᵐ j ∂ν, ∀ s s', |C θ j s - C θ j s'| ≤ q * |s - s'|) ∧
        L θ * q * ν.real univ < 1) ∨
      ∃ I₀ : ℝ × ℝ, (∀ P : M.Posted, Economy.index ν (G θ) P ∈ Icc I₀.1 I₀.2) ∧
        Tendsto
          (fun n ↦ ((indexRange ν (G θ) (C θ))^[n] I₀).2 - ((indexRange ν (G θ) (C θ))^[n] I₀).1)
          atTop (𝓝 0)) :
    ∀ᵐ θ ∂μ, ∃ s, IndexConverges ν (G θ) (C θ) (a fun _ ↦ θ) s :=
  IsNashOver.ae_tendsto_of_indexRange hβ0 hβ1 h hP hid hopt hV hI hL hm hc

omit [MeasurableSpace Θ] in
/-- **Proposition OA.5.** A unique fixed point and almost-everywhere monotonicity of the
composite `g_j ∘ γ_j` suffice for the interval widths to vanish. -/
theorem proposition5_ii_monotone
    {θ : Θ} {G : J → ℝ → ℝ} {C : J → ℝ → ℝ} {R L : ℝ} (h : E.HasIndex θ ν G C R L)
    (hmono : ∀ᵐ j ∂ν, Monotone fun s ↦ G j (C j s)) {s : ℝ}
    (hs : ∀ s', nextIndex ν G C s' = s' ↔ s' = s) {I₀ : ℝ × ℝ} (hI₀ : I₀.1 ≤ I₀.2)
    (h1 : I₀.1 ≤ (indexRange ν G C I₀).1) (h2 : (indexRange ν G C I₀).2 ≤ I₀.2) :
    Tendsto (fun n ↦ ((indexRange ν G C)^[n] I₀).2 - ((indexRange ν G C)^[n] I₀).1) atTop
      (𝓝 0) :=
  HasIndex.tendsto_iterate_of_monotone h hmono hs hI₀ h1 h2

end

/-! ### Online Appendix OA.8: existence -/

section

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Posted → Θ → X j}
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

/-- **Lemma OA.2(i)**: there is a Nash equilibrium if firms are myopic and see what happens to all
firms of their good. They may also see any other function of posted prices and the economy. -/
theorem lemma2_i [Finite Θ] (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → ∀ x ∈ Ioc (0 : ℝ) 1,
      own (E.σ j (Q j x) Q c, E.q j (Q j x) Q c) = own (E.σ j (Q j x) Q c', E.q j (Q j x) Q c'))
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash own hown (fun j a c ↦ sig j a.posted c) Λ 0 φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 :=
  exists_isNash_myopic hcont hsee Λ

/-- **Lemma OA.2(i).** Under (S⁺), myopic sellers see posted prices, their own sales and total
sales of each good. -/
theorem lemma2_i_total_sales [Finite Θ]
    (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ))
      (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash ownS measurable_ownS E.totalSales Λ 0 φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 :=
  exists_isNash_myopic_sales hcont Λ

/-- **Lemma OA.2(ii)**: there is a Nash equilibrium if firms see the demand curve for their good. -/
theorem lemma2_ii [Finite Θ] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → E.v j Q c = E.v j Q c')
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash own hown (fun j a c ↦ sig j a.posted c) Λ β φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 :=
  exists_isNash_demandCurve hβ0 hβ1 hcont hsee Λ

end

/-! ### Online Appendix OA.8: two goods without an equilibrium -/

section

open PostedPrices.LinkedGoods

variable {α β : ℝ} {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

/-- **Proposition OA.6(i).** Under (C), sellers observe posted prices, their own sales and
turnaways. There is no Nash equilibrium for `0 < β < 1` and `0 ≤ α ≤ 1/4`. -/
theorem proposition6_i (hβ0 : 0 < β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4)
    (hΛ : IsLaw α Λ) {φ : ∀ j : Fin 2, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))}
    {a : (ℕ → Bool) → ℕ → market.Asks} :
    ¬ economy.IsAENash ownC measurable_ownC noSignal Λ β φ a :=
  not_isAENash_customers hβ0 hβ1 hα0 hα1 hΛ

/-- **Proposition OA.6(ii).** Under (S⁺), sellers observe posted prices, their own sales and total
sales of each good. For each `1/2 < β < 1`, there is no Nash equilibrium for sufficiently small
`α ≥ 0`. -/
theorem proposition6_ii (hβ : 1 / 2 < β) (hβ1 : β < 1) :
    ∃ α₀ > 0, ∀ α, 0 ≤ α → α ≤ α₀ → ∀ (Λ : Measure (ℕ → Bool)) [IsProbabilityMeasure Λ], IsLaw α Λ →
      ∀ (φ : ∀ j : Fin 2, Firm → PricingRule (market.good j) (market.Obs (Fin 2 → ℝ) ℝ))
        (a : (ℕ → Bool) → ℕ → market.Asks),
        ¬ economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a :=
  not_isAENash_sales hβ hβ1

end

/-! ### Online Appendix OA.8: total sales are public -/

section

open PostedPrices.PublicSales

variable {u α β : ℝ} {hu0 : 0 < u} {hu1 : u ≤ 1}
  {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

/-- **Proposition OA.7(i).** In every equilibrium under (S⁺), almost surely in every period almost
every seller asks `1` and all stock sells in either state. -/
theorem proposition7_i_sales
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs (Unit → ℝ) ℝ)}
    {a : (ℕ → Bool) → ℕ → market.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hΛ : IsLaw u hu0 hu1 α Λ)
    (h : economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a) :
    ∀ᵐ θ ∂Λ, ∀ t j, (∀ᵐ i : Firm, a θ t j i = 1) ∧ ∀ c, economy.x j (a θ t).posted c = 1 :=
  always_ask_one hβ0 hβ1 hΛ h

/-- **Proposition OA.7(i).** If `u ≤ 2 (1 - β)`, always asking `1` is a Nash equilibrium under
(S⁺). -/
theorem proposition7_i_equilibrium
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : u ≤ 2 * (1 - β)) (hΛ : IsLaw u hu0 hu1 α Λ) :
    economy.IsNash ownS measurable_ownS economy.totalSales Λ β
      (Economy.constRules (fun _ ↦ 1) one_mem) fun _ _ ↦ market.constAsks _ one_mem :=
  isNash_one hβ0 hβ1 hu hΛ

/-- **Proposition OA.7(ii).** Under (S), sellers observe posted prices and their own sales. For
`0 < β < 1` and `0 < α ≤ 1/4`, some equilibrium has expected pricing error at most `α` in each
period from period `1` on. -/
theorem proposition7_ii (hβ0 : 0 < β) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (h : IsLaw u hu0 hu1 α Λ) : ∃ (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10))
      (φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit ℝ)),
      economy.IsNash ownS measurable_ownS noSignal Λ β φ (asks δ hδ) ∧
      ∀ t, 1 ≤ t → ∫ θ, economy.Γ (asks δ hδ θ t).posted (θ t) ∂Λ ≤ α :=
  exists_nash_own_sales hβ0 hβ1 hα0 hα1 h

/-- **Proposition OA.7(iii).** If sellers also learn whether they turned any customers away, a
single profile is a Nash equilibrium for every `β ∈ [0,1)`. For `0 ≤ α ≤ 1/4`, its expected
pricing error is at most `α / 2` in every period from period `1` on. -/
theorem proposition7_iii {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {own : ℝ × ℝ → Y} (hown : Measurable own)
    (hinfo : ∀ z z', own z = own z' → z.1 = z'.1 ∧ (0 < z.2 ↔ 0 < z'.2))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]
    (h : IsLaw u hu0 hu1 α Λ) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      (∀ β, 0 ≤ β → β < 1 → economy.IsNash own hown noSignal Λ β φ (asks 0 zero_mem)) ∧
      ∀ t, 1 ≤ t → ∫ θ, economy.Γ (asks 0 zero_mem θ t).posted (θ t) ∂Λ ≤ α / 2 :=
  exists_nash_customers hown hinfo hα0 hα1 h

end

/-! ### Online Appendix OA.8: private information about sales -/

section

open PostedPrices.PrivateSales

variable {β : ℝ} {a : (ℕ → Eco) → ℕ → market.Asks}

/-- **Proposition OA.8(i)** under (S): there is no Nash equilibrium. -/
theorem proposition8_i_sales
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit ℝ)}
    (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) :
    ¬ economy.IsAENash ownS measurable_ownS noSignal law β φ a :=
  not_isAENash_ownS hβ0 hβ1

/-- **Proposition OA.8(i)**. Under (S), (C⁻), or any observation rule satisfying the same
restrictions, a measurable set of firms of positive volume can gain at least `3 / 1000`. -/
theorem proposition8_i_gain
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y}
    {hown : Measurable own} {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y)}
    (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (h : ∀ᵐ θ ∂law, economy.Follows own hown noSignal φ (ae volume) (a θ) θ) :
    ∃ G : Set Firm, MeasurableSet G ∧ 0 < volume G ∧
      ∀ i ∈ G, ∃ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
        ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω ∂(economy.belief noSignal law a ()) +
          3 / 1000 ≤
          ∫ ω, (market.view own hown ()).payoff β ψ [] ω ∂(economy.belief noSignal law a ()) :=
  exists_measurable_gain hβ0 hβ1 hsale hcoarse h

/-- **Proposition OA.8(i)** under (C⁻): there is no Nash equilibrium. -/
theorem proposition8_i_turnaway_indicator
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × Prop))}
    (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) :
    ¬ economy.IsAENash ownCminus measurable_ownCminus noSignal law β φ a :=
  not_isAENash_ownCminus hβ0 hβ1

/-- **Proposition OA.8(ii).** Under (C), sellers see the volume of turnaways. A single profile is
a Nash equilibrium for every `β ∈ [0,1)`. -/
theorem proposition8_ii :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)),
      ∀ β, 0 ≤ β → β < 1 → economy.IsNash ownC measurable_ownC noSignal law β φ asks :=
  exists_nash_customers

end

end CompetitiveEquilibriumStability.OnlineAppendix
