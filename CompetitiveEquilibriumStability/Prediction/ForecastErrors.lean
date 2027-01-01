/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import CompetitiveEquilibriumStability.ForMathlib.ConditionalLaw
public import CompetitiveEquilibriumStability.Learning.MarketBound
public import CompetitiveEquilibriumStability.Prediction.Statistic

/-!
# The pricing error and forecasts of sales and shortages (Online Appendix OA.3)

A seller that has seen the history `h` tries to predict the statistic `X` of equation (OA.5). Let
`ν` be the conditional law of `X` given `h`, and let `e = 1 - ν({X})` be the conditional probability
of values other than the one that occurs. No history needs to have positive probability.

* `View.deviation_prediction` compares the chosen rule with a deviation that predicts `X = u(h)`
  and continues as though the prediction were correct.
* `ae_charge_le`: hence, almost surely, a seller's charge is at most `K e` if `X ≠ 0`, and zero
  otherwise.
* `Economy.IsNashAlong.ae_Γat_le_forecast`: **equation (OA.6)**, almost surely, in every Nash
  equilibrium under (C), `Γ_j^t ≤ K_j ∫ 1{X_i^t ≠ 0} e_{X,i}^t di`.

The bound holds for any jointly measurable version of the conditional laws, even when the state
changes over time. Given jointly measurable rules, `exists_isForecast` supplies such a version
when the extra signal space has a countably generated σ-algebra.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Deviations that depend on what a firm has seen -/

/-- The pricing rule that asks `z f` after a history with the records `f` of `n` periods, and `k`
after all histories of other lengths. -/
def PricingRule.atLength {g : Good} {Obs : Type*} [MeasurableSpace Obs] (n : ℕ)
    (z : (Fin n → ℝ × Obs) → ℝ) (hz : Measurable z) (hzA : ∀ f, z f ∈ g.A) : PricingRule g Obs where
  toFun h := if hn : h.length = n then z fun i ↦ h[i.1]'(by rw [hn]; exact i.2) else g.k
  mem' h := by split_ifs; exacts [hzA _, g.k_mem]
  measurable' m := by
    by_cases hm : m = n
    · subst hm
      simpa using hz
    · simp only [List.length_ofFn, hm, dite_false]
      exact measurable_const

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {V : View g Ω Obs}
  {β : ℝ} {φ : PricingRule g Obs} {n : ℕ}

lemma atLength_hist {z : (Fin n → ℝ × Obs) → ℝ} (hz : Measurable z) (hzA : ∀ f, z f ∈ g.A) (ω : Ω) :
    PricingRule.atLength n z hz hzA (V.hist φ ω n) = z (V.recs φ n ω) :=
  dite_eq_left (length_hist φ ω n)

/-- `View.deviation_ae` in terms of the records of a firm. -/
theorem deviation_recs (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hφ : V.IsOptimalAE μ β φ) {G : Set (Fin n → ℝ × Obs)}
    (hG : MeasurableSet G) {z : (Fin n → ℝ × Obs) → ℝ} (hz : Measurable z) (hzA : ∀ f, z f ∈ g.A)
    {T : ℝ × ℝ × Obs → Obs} (hT : Measurable T) {S : Set Ω} (hS : MeasurableSet S)
    (hTS : ∀ ω, V.recs φ n ω ∈ G → ω ∉ S → V.see n (φ (V.hist φ ω n)) ω =
      T (φ (V.hist φ ω n), z (V.recs φ n ω), V.see n (z (V.recs φ n ω)) ω)) :
    ∫ ω in V.recs φ n ⁻¹' G, V.profit n (z (V.recs φ n ω)) ω ∂μ ≤
      ∫ ω in V.recs φ n ⁻¹' G, V.profit n (φ (V.hist φ ω n)) ω ∂μ +
        β * g.V / (1 - β) * μ.real (V.recs φ n ⁻¹' G ∩ S) := by
  obtain ⟨G', hG', h1⟩ := (measurableSet_information (V := V) (φ := φ)).1 ⟨G, hG, rfl⟩
  have h2 := deviation_ae hβ0 hβ1 hφ hG' (PricingRule.atLength n z hz hzA) hT hS fun ω hω hωS ↦ by
    have hω' : ω ∈ V.recs φ n ⁻¹' G := by rw [h1]; exact hω
    rw [atLength_hist]
    exact hTS ω hω' hωS
  simp only [atLength_hist, ← h1] at h2
  exact h2

/-- **What a prediction can bring.** After the histories with records in `D`, the firm predicts that
`X = u(h)`. It asks `z(h)` instead of its prescribed ask and goes on as if the prediction had been
right, which the rule `T` allows. Suppose that this brings at least `F(h)` more in the current
period if the prediction is right, and at least `H(h)` in any case. Then optimality implies
`p F + (1 - p) (H - β V / (1 - β)) ≤ 0`, where `p` is the conditional probability that the
prediction is right. -/
theorem deviation_prediction (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hφ : V.IsOptimalAE μ β φ) {X : Ω → ℝ}
    (hX : Measurable X) {ν : Kernel (Fin n → ℝ × Obs) ℝ} [IsMarkovKernel ν]
    (hν : IsCondLaw μ (V.recs φ n) X ν) {u z F H : (Fin n → ℝ × Obs) → ℝ} (hu : Measurable u)
    (hz : Measurable z) (hzA : ∀ f, z f ∈ g.A) (hF : Measurable F) (hH : Measurable H) {C : ℝ}
    (hFC : ∀ f, |F f| ≤ C) (hHC : ∀ f, |H f| ≤ C) {T : ℝ × ℝ × Obs → Obs} (hT : Measurable T)
    {D : Set (Fin n → ℝ × Obs)} (hD : MeasurableSet D)
    (hTD : ∀ ω, V.recs φ n ω ∈ D → X ω = u (V.recs φ n ω) → V.see n (φ (V.hist φ ω n)) ω =
      T (φ (V.hist φ ω n), z (V.recs φ n ω), V.see n (z (V.recs φ n ω)) ω))
    (hhit : ∀ ω, V.recs φ n ω ∈ D → X ω = u (V.recs φ n ω) → F (V.recs φ n ω) ≤
      V.profit n (z (V.recs φ n ω)) ω - V.profit n (φ (V.hist φ ω n)) ω)
    (hmiss : ∀ ω, V.recs φ n ω ∈ D → H (V.recs φ n ω) ≤
      V.profit n (z (V.recs φ n ω)) ω - V.profit n (φ (V.hist φ ω n)) ω) :
    ∀ᵐ ω ∂μ, V.recs φ n ω ∈ D → (ν (V.recs φ n ω)).real {u (V.recs φ n ω)} * F (V.recs φ n ω) +
      (1 - (ν (V.recs φ n ω)).real {u (V.recs φ n ω)}) *
        (H (V.recs φ n ω) - β * g.V / (1 - β)) ≤ 0 := by
  have mR := measurable_recs (V := V) φ n
  have hc : 0 ≤ β * g.V / (1 - β) :=
    div_nonneg (mul_nonneg hβ0 g.V_pos.le) (sub_nonneg.2 hβ1.le)
  set c := β * g.V / (1 - β) with hcdef
  refine hν.ae_expected_nonpos mR hX hu hF (hH.sub_const c) (C := C + c)
    (fun f ↦ (hFC f).trans (by linarith)) (fun f ↦ (abs_sub _ _).trans
      (add_le_add (hHC f) (abs_of_nonneg hc).le)) hD fun G hG hGD ↦ ?_
  set S : Set Ω := {ω | X ω = u (V.recs φ n ω)}ᶜ with hSdef
  have mS : MeasurableSet S := (measurableSet_eq_fun hX (hu.comp mR)).compl
  have h1 := deviation_recs hβ0 hβ1 hφ hG hz hzA hT mS fun ω hω hωS ↦
    hTD ω (hGD hω) (not_not.1 hωS)
  have mE : MeasurableSet (V.recs φ n ⁻¹' G) := mR hG
  have i1 : Integrable (fun ω ↦ V.profit n (z (V.recs φ n ω)) ω) μ :=
    integrable_of_bdd (measurable_profit (hz.comp mR) measurable_id _)
      (fun ω ↦ profit_nonneg (hzA _) _ _) fun ω ↦ profit_le (hzA _) _ _
  have i2 : Integrable (fun ω ↦ V.profit n (φ (V.hist φ ω n)) ω) μ :=
    integrable_of_bdd (measurable_profit ((histMeas_hist φ n).ask φ) measurable_id _)
      (fun ω ↦ profit_nonneg (φ.mem _) _ _) fun ω ↦ profit_le (φ.mem _) _ _
  have i3 : Integrable (S.indicator fun _ ↦ c) μ := (integrable_const _).indicator mS
  have i4 : Integrable (fun ω ↦ if X ω = u (V.recs φ n ω) then F (V.recs φ n ω) else
      H (V.recs φ n ω) - c) μ := by
    refine Integrable.of_bound (Measurable.ite mS.of_compl (hF.comp mR)
      ((hH.comp mR).sub_const c)).aestronglyMeasurable (C + c) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact (hFC _).trans (by linarith)
    · exact (abs_sub _ _).trans (add_le_add (hHC _) (abs_of_nonneg hc).le)
  have h2 : ∫ ω in V.recs φ n ⁻¹' G, (if X ω = u (V.recs φ n ω) then F (V.recs φ n ω) else
      H (V.recs φ n ω) - c) ∂μ ≤ ∫ ω in V.recs φ n ⁻¹' G,
        (V.profit n (z (V.recs φ n ω)) ω - V.profit n (φ (V.hist φ ω n)) ω -
          S.indicator (fun _ ↦ c) ω) ∂μ := by
    refine setIntegral_mono_on i4.integrableOn ((i1.sub i2).sub i3).integrableOn mE fun ω hω ↦ ?_
    by_cases h3 : X ω = u (V.recs φ n ω)
    · rw [ite_eq_left h3, indicator_of_notMem (by exact fun h ↦ h h3), sub_zero]
      exact hhit ω (hGD hω) h3
    · rw [ite_eq_right h3, indicator_of_mem (by exact h3)]
      linarith [hmiss ω (hGD hω)]
  have i5 : Integrable (fun ω ↦ V.profit n (z (V.recs φ n ω)) ω -
    V.profit n (φ (V.hist φ ω n)) ω) μ := i1.sub i2
  rw [integral_sub i5.integrableOn i3.integrableOn, integral_sub i1.integrableOn i2.integrableOn,
    integral_indicator mS, setIntegral_const, measureReal_restrict_apply mS, smul_eq_mul,
    inter_comm S] at h2
  linarith

end View

/-! ### The bound for a single seller -/

section Seller

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}

/-- The statistic of equation (OA.5) in period `t`, for a seller of good `j` that follows the rule
`φ`. -/
def readingOf (φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ) (ω : ℕ → M.Cond j X) : ℝ :=
  reading (φ ((M.viewC j X).hist φ ω t)) (pricesOf ω t) (curvesOf ω t)

/-- The charge of a seller of good `j` that follows the rule `φ` in period `t`. -/
def chargeOf (φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ) (ω : ℕ → M.Cond j X) : ℝ :=
  charge (φ ((M.viewC j X).hist φ ω t)) (pricesOf ω t) (curvesOf ω t)

omit [Finite J] in
lemma chargeOf_mem (φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ) (ω : ℕ → M.Cond j X) :
    chargeOf φ t ω ∈ Icc 0 (2 * (M.good j).V + (M.good j).B) :=
  ⟨charge_nonneg _ _, charge_le _ _ (φ.mem _)⟩

omit [Finite J] in
lemma measurable_readingOf (φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ) :
    Measurable (readingOf φ t) :=
  measurable_reading ((View.histMeas_hist φ t).ask φ) (measurable_pricesOf t)
    (measurable_curvesOf t)

variable [MeasurableSingletonClass X] {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))} {t : ℕ}
  {ν : Kernel (Fin t → ℝ × M.Obs X (ℝ × ℝ)) ℝ} [IsMarkovKernel ν]

omit [Finite J] [MeasurableSingletonClass X] in
private lemma ask_eq (ω : ℕ → M.Cond j X) :
    φ (List.ofFn ((M.viewC j X).recs φ t ω)) = φ ((M.viewC j X).hist φ ω t) := by
  rw [View.ofFn_recs]

omit [Finite J] in
private lemma const_add (hβ1 : β < 1) :
    (M.good j).V + β * (M.good j).V / (1 - β) = (M.good j).V / (1 - β) := by
  have : (1 - β) ≠ 0 := by linarith
  field_simp; ring

omit [Finite J] [MeasurableSingletonClass X] in
/-- A seller that predicts that demand exceeds the entire stock by `u > 0` can raise its ask by
almost `b u`. So `b u ≤ (V / (1 - β)) e`, where `e` is the conditional probability of a wrong
prediction. -/
lemma ae_le_of_predict_pos (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hν : IsCondLaw μ ((M.viewC j X).recs φ t) (readingOf φ t) ν)
    {u : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ} (hu : Measurable u) :
    ∀ᵐ ω ∂μ, readingOf φ t ω = u ((M.viewC j X).recs φ t ω) → 0 < readingOf φ t ω →
      M.b * readingOf φ t ω ≤ (M.good j).V / (1 - β) *
        (1 - (ν ((M.viewC j X).recs φ t ω)).real {readingOf φ t ω}) := by
  set V := M.viewC j X
  have hb : 0 < (M.good j).b := (M.good j).b_pos
  have hV := (M.good j).V_pos
  -- increases by `θ b u`, with `θ < 1`
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᵐ ω ∂μ, readingOf φ t ω = u (V.recs φ t ω) →
      0 < readingOf φ t ω → θ * ((M.good j).b * readingOf φ t ω) ≤ (M.good j).V / (1 - β) *
        (1 - (ν (V.recs φ t ω)).real {readingOf φ t ω}) := by
    intro θ hθ0 hθ1
    set y : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ := fun f ↦ φ (List.ofFn f) with hy
    have my : Measurable y := φ.measurable' t
    have hyA : ∀ f, y f ∈ (M.good j).A := fun f ↦ φ.mem _
    set z : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ :=
      fun f ↦ min (y f + θ * ((M.good j).b * max (u f) 0)) (M.good j).abar with hz
    have mz : Measurable z :=
      (my.add (((hu.max measurable_const).const_mul _).const_mul _)).min measurable_const
    have hyz : ∀ f, y f ≤ z f := fun f ↦ le_min
      (le_add_of_nonneg_right (mul_nonneg hθ0.le (mul_nonneg hb.le (le_max_right _ _)))) (hyA f).2
    have hzA : ∀ f, z f ∈ (M.good j).A := fun f ↦ ⟨(hyA f).1.trans (hyz f), min_le_right _ _⟩
    set D : Set (Fin t → ℝ × M.Obs X (ℝ × ℝ)) :=
      {f | 0 < u f} ∩ {f | y f + θ * ((M.good j).b * u f) ≤ (M.good j).abar} with hD
    have mD : MeasurableSet D := (measurableSet_lt measurable_const hu).inter
      (measurableSet_le (my.add ((hu.const_mul _).const_mul _)) measurable_const)
    have hzD : ∀ f ∈ D, z f = y f + θ * ((M.good j).b * u f) := fun f hf ↦ by
      have h1 : 0 < u f := hf.1
      have h2 : y f + θ * ((M.good j).b * u f) ≤ (M.good j).abar := hf.2
      rw [hz]; dsimp only; rw [max_eq_left h1.le, min_eq_left h2]
    let T : ℝ × ℝ × M.Obs X (ℝ × ℝ) → M.Obs X (ℝ × ℝ) := fun p ↦
      (p.2.2.1, p.2.2.2.1, (1, 1 + (p.2.1 - p.1) / (θ * (M.good j).b) - (p.2.2.1 j).supply p.1))
    have mT : Measurable T := by
      have m1 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.2.1 j :=
        (measurable_pi_apply j).comp (by fun_prop)
      have m2 := measurable_supply m1 (measurable_fst (α := ℝ) (β := ℝ × M.Obs X (ℝ × ℝ)))
      exact Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
        (measurable_const.prodMk
          ((((measurable_fst.comp measurable_snd).sub measurable_fst).div_const _
          |>.const_add 1).sub m2)))
    -- the raised ask is below the marginal value if the prediction is right
    have hhit : ∀ ω, V.recs φ t ω ∈ D → readingOf φ t ω = u (V.recs φ t ω) →
        z (V.recs φ t ω) < marginalValue (pricesOf ω t) (curvesOf ω t) ∧
        share (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t) = 1 ∧
        turnedAway (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t) =
          1 + u (V.recs φ t ω) - (pricesOf ω t).supply (y (V.recs φ t ω)) := by
      intro ω hω hX
      have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
      have h0 : 0 < u (V.recs φ t ω) := hω.1
      unfold readingOf at hX
      rw [← hy0] at hX
      rcases reading_cases (pricesOf ω t) (curvesOf ω t) (hyA (V.recs φ t ω)) with h | h | h
      · rw [hX] at h
        refine ⟨?_, h.2.1, h.2.2.2⟩
        have h3 := (curvesOf ω t).le_clearing_of_demand (hyA (V.recs φ t ω)) h0.le h.2.2.1.ge
        rw [hzD _ hω]
        refine lt_of_lt_of_le ?_ (h3.trans (clearing_le_marginalValue _ _))
        have : θ * ((M.good j).b * u (V.recs φ t ω)) < 1 * ((M.good j).b * u (V.recs φ t ω)) :=
          mul_lt_mul_of_pos_right hθ1 (mul_pos hb h0)
        linarith
      · linarith [h.1]
      · linarith [h.1]
    have h1 := View.deviation_prediction (V := V) hβ0 hβ1 hφ (measurable_readingOf φ t) hν hu mz hzA
      (F := fun f ↦ z f - y f) (H := fun f ↦ z f - y f - (M.good j).V) (mz.sub my)
        ((mz.sub my).sub_const _)
      (C := (M.good j).V) (fun f ↦ by
        have h2 := (hzA f).2; have h3 := (hyA f).1; have h4 := hyz f
        rw [abs_of_nonneg (by linarith)]; unfold Good.V; linarith) (fun f ↦ by
        have h2 := (hzA f).2; have h3 := (hyA f).1; have h4 := hyz f
        have h5 : z f - y f ≤ (M.good j).V := by unfold Good.V; linarith
        rw [abs_of_nonpos (by linarith)]; linarith) mT mD (fun ω hω hX ↦ by
        obtain ⟨-, h3, h4⟩ := hhit ω hω hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        rw [← hy0]
        change ((ω t).1, (ω t).2.2, (share (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t),
          turnedAway (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t))) = ((ω t).1, (ω t).2.2,
            (1, 1 + (z (V.recs φ t ω) - y (V.recs φ t ω)) / (θ * (M.good j).b) -
              (pricesOf ω t).supply (y (V.recs φ t ω))))
        rw [h3, h4, hzD _ hω]
        congr 5
        field_simp
        ring) (fun ω hω hX ↦ by
        obtain ⟨h2, -, -⟩ := hhit ω hω hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        have h3 : V.profit t (z (V.recs φ t ω)) ω = z (V.recs φ t ω) - (M.good j).k := by
          change (z (V.recs φ t ω) - (M.good j).k) * share _ (pricesOf ω t) (curvesOf ω t) = _
          rw [share_of_lt h2, mul_one]
        have h4 := View.profit_le_sub (V := V) (φ.mem (V.hist φ ω t)) t ω
        rw [h3, hy0]; linarith) (fun ω hω ↦ by
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        have h3 := View.profit_nonneg (V := V) (hzA (V.recs φ t ω)) t ω
        have h4 := View.profit_le_sub (V := V) (φ.mem (V.hist φ ω t)) t ω
        have h5 := (hzA (V.recs φ t ω)).2
        rw [hy0]; unfold Good.V; linarith)
    filter_upwards [h1] with ω h2 hX h0
    -- if the prediction is right, the raised ask is feasible
    have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
    have h3 : V.recs φ t ω ∈ D := by
      refine ⟨by change 0 < u _; rw [← hX]; exact h0, ?_⟩
      change y _ + θ * ((M.good j).b * u _) ≤ (M.good j).abar
      rw [← hX, hy0]
      unfold readingOf at h0 ⊢
      rcases reading_cases (pricesOf ω t) (curvesOf ω t) (φ.mem (V.hist φ ω t)) with h | h | h
      · have h4 := (curvesOf ω t).le_clearing_of_demand (φ.mem (V.hist φ ω t)) h.1.le h.2.2.1.ge
        have h5 := (curvesOf ω t).clearing_mem_A.2
        have h6 := mul_le_mul_of_nonneg_right hθ1.le (mul_pos hb h.1).le
        linarith
      · linarith [h.1]
      · linarith [h.1]
    have h4 := h2 h3
    rw [← hX] at h4
    have h5 : z (V.recs φ t ω) - y (V.recs φ t ω) = θ * ((M.good j).b * readingOf φ t ω) := by
      rw [hzD _ h3, hX]; ring
    rw [h5] at h4
    rw [← const_add hβ1]
    linarith
  -- let `θ` go to one
  have h1 := ae_all_iff.2 fun m : ℕ ↦ key (1 - 1 / ((m : ℝ) + 2))
    (by rw [sub_pos, div_lt_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    (by linarith [(by positivity : 0 < 1 / ((m : ℝ) + 2))])
  filter_upwards [h1] with ω h2 hX h0
  have h3 : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) * ((M.good j).b * readingOf φ t ω)) atTop
      (𝓝 ((1 - 0) * ((M.good j).b * readingOf φ t ω))) := by
    refine Tendsto.mul_const _ (tendsto_const_nhds.sub ?_)
    have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h4.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  rw [sub_zero, one_mul] at h3
  exact le_of_tendsto' h3 fun m ↦ h2 m hX h0

omit [Finite J] [MeasurableSingletonClass X] in
/-- A seller that predicts that a fraction `-u > 0` of its unit will remain unsold can ask a little
less than `k + κ`, or a little less than its prescribed ask. So `κ (1 - σ) ≤ (V / (1 - β)) e`, where
`e` is the conditional probability of a wrong prediction. -/
lemma ae_le_of_predict_neg (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hν : IsCondLaw μ ((M.viewC j X).recs φ t) (readingOf φ t) ν)
    {u : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ} (hu : Measurable u) :
    ∀ᵐ ω ∂μ, readingOf φ t ω = u ((M.viewC j X).recs φ t ω) → readingOf φ t ω < 0 →
      M.κ * -readingOf φ t ω ≤ (M.good j).V / (1 - β) *
        (1 - (ν ((M.viewC j X).recs φ t ω)).real {readingOf φ t ω}) := by
  set V := M.viewC j X
  have hκ : 0 < (M.good j).κ := (M.good j).κ_pos
  have hκV := (M.good j).κ_le_V
  have hV := (M.good j).V_pos
  have hkκ := (M.good j).le_abar
  set y : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ := fun f ↦ φ (List.ofFn f) with hy
  have my : Measurable y := φ.measurable' t
  have hyA : ∀ f, y f ∈ (M.good j).A := fun f ↦ φ.mem _
  -- the prediction, moved into `[-1, 0]`
  set w : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ := fun f ↦ max (min (u f) 0) (-1) with hw
  have mw : Measurable w := (hu.min measurable_const).max measurable_const
  have hw0 : ∀ f, w f ≤ 0 := fun f ↦ max_le (min_le_right _ _) (by norm_num)
  have hw1 : ∀ f, -1 ≤ w f := fun f ↦ le_max_right _ _
  have hwu : ∀ f, u f < 0 → -1 ≤ u f → w f = u f := fun f h1 h2 ↦ by
    rw [hw]; dsimp only; rw [min_eq_left h1.le, max_eq_left h2]
  -- what the firm sees if the prediction is right
  have hhit : ∀ ω, u (V.recs φ t ω) < 0 → readingOf φ t ω = u (V.recs φ t ω) →
      w (V.recs φ t ω) = u (V.recs φ t ω) ∧
      share (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t) = 1 + w (V.recs φ t ω) ∧
      turnedAway (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t) = 0 ∧
      marginalValue (pricesOf ω t) (curvesOf ω t) ≤ y (V.recs φ t ω) := by
    intro ω h0 hX
    have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
    unfold readingOf at hX
    rw [← hy0] at hX
    have h1 := neg_one_le_reading (pricesOf ω t) (curvesOf ω t) (y := y (V.recs φ t ω))
    rw [hX] at h1
    have h2 := hwu _ h0 h1
    rw [h2]
    rcases reading_cases (pricesOf ω t) (curvesOf ω t) (hyA (V.recs φ t ω)) with h | h | h
    · linarith [h.1]
    · rw [hX] at h; exact ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.2⟩
    · linarith [h.1]
  -- (A) ask a little less than `k + κ`
  have keyA : ∀ ε : ℝ, 0 < ε → 2 * ε ≤ (M.good j).κ → ∀ᵐ ω ∂μ, readingOf φ t ω = u (V.recs φ t ω) →
      readingOf φ t ω < 0 → (M.good j).κ - 2 * ε ≤
        (ν (V.recs φ t ω)).real {readingOf φ t ω} * ((φ (V.hist φ ω t) - (M.good j).k) *
          (1 + readingOf φ t ω)) + (M.good j).V / (1 - β) *
            (1 - (ν (V.recs φ t ω)).real {readingOf φ t ω}) := by
    intro ε hε hεκ
    set z : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ :=
      fun f ↦ (M.good j).k + (M.good j).κ - ε * (2 + w f) with hz
    have mz : Measurable z := measurable_const.sub ((mw.const_add _).const_mul _)
    have hz1 : ∀ f, (M.good j).k + (M.good j).κ - 2 * ε ≤ z f := fun f ↦ by
      have := mul_nonneg hε.le (neg_nonneg.2 (hw0 f)); rw [hz]; dsimp only; linarith
    have hz2 : ∀ f, z f < (M.good j).k + (M.good j).κ := fun f ↦ by
      have := mul_pos hε (by linarith [hw1 f] : 0 < 2 + w f); rw [hz]; dsimp only; linarith
    have hzA : ∀ f, z f ∈ (M.good j).A := fun f ↦ ⟨by linarith [hz1 f], by linarith [hz2 f]⟩
    set D : Set (Fin t → ℝ × M.Obs X (ℝ × ℝ)) := {f | u f < 0} with hD
    have mD : MeasurableSet D := measurableSet_lt hu measurable_const
    let T : ℝ × ℝ × M.Obs X (ℝ × ℝ) → M.Obs X (ℝ × ℝ) := fun p ↦
      (p.2.2.1, p.2.2.2.1, (((M.good j).k + (M.good j).κ - p.2.1) / ε - 1, 0))
    have mT : Measurable T := by
      exact Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
        (Measurable.prodMk (by fun_prop) measurable_const))
    have hprof : ∀ ω, V.profit t (z (V.recs φ t ω)) ω = z (V.recs φ t ω) - (M.good j).k :=
      fun ω ↦ by
      change (z (V.recs φ t ω) - (M.good j).k) * share _ (pricesOf ω t) (curvesOf ω t) = _
      rw [share_eq_one_of_lt_margin _ _ (hz2 _), mul_one]
    have hY : ∀ f, 0 ≤ (y f - (M.good j).k) * (1 + w f) ∧ (y f - (M.good j).k) * (1 + w f) ≤
        (M.good j).V := fun f ↦ by
      have h1 := (hyA f).1
      have h2 : y f - (M.good j).k ≤ (M.good j).V := by have := (hyA f).2; unfold Good.V; linarith
      refine ⟨mul_nonneg (by linarith) (by linarith [hw1 f]), ?_⟩
      exact (mul_le_of_le_one_right (by linarith) (by linarith [hw0 f])).trans h2
    have h1 := View.deviation_prediction (V := V) hβ0 hβ1 hφ (measurable_readingOf φ t) hν hu mz hzA
      (F := fun f ↦ (M.good j).κ - 2 * ε - (y f - (M.good j).k) * (1 + w f)) (H := fun _ ↦
        (M.good j).κ - 2 * ε - (M.good j).V)
      (measurable_const.sub ((my.sub_const _).mul (mw.const_add _))) measurable_const
      (C := (M.good j).V) (fun f ↦ by
        obtain ⟨h2, h3⟩ := hY f
        rw [abs_le]; constructor <;> linarith) (fun f ↦ by
        rw [abs_le]; constructor <;> linarith) mT mD (fun ω hω hX ↦ by
        obtain ⟨-, h3, h4, -⟩ := hhit ω hω hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        rw [← hy0]
        change ((ω t).1, (ω t).2.2, (share (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t),
          turnedAway (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t))) = ((ω t).1, (ω t).2.2,
            (((M.good j).k + (M.good j).κ - z (V.recs φ t ω)) / ε - 1, 0))
        rw [h3, h4]
        congr 3
        rw [hz]; dsimp only; field_simp; ring) (fun ω hω hX ↦ by
        obtain ⟨-, h3, -, -⟩ := hhit ω hω hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        have h4 : V.profit t (φ (V.hist φ ω t)) ω =
            (y (V.recs φ t ω) - (M.good j).k) * (1 + w (V.recs φ t ω)) := by
          rw [← hy0, ← h3]; rfl
        rw [hprof, h4]
        linarith [hz1 (V.recs φ t ω)]) (fun ω hω ↦ by
        have h4 := View.profit_le (V := V) (φ.mem (V.hist φ ω t)) t ω
        rw [hprof]
        change _ ≤ (M.good j).V at h4
        linarith [hz1 (V.recs φ t ω)])
    filter_upwards [h1] with ω h2 hX h0
    have h0' : u (V.recs φ t ω) < 0 := hX ▸ h0
    have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
    have h3 := h2 h0'
    rw [(hhit ω h0' hX).1, ← hX, hy0] at h3
    rw [← const_add hβ1]
    linarith
  -- (B) ask a little less than before
  have keyB : ∀ ε : ℝ, 0 < ε → 2 * ε ≤ (M.good j).κ → ∀ᵐ ω ∂μ, readingOf φ t ω = u (V.recs φ t ω) →
      readingOf φ t ω < 0 → -1 < readingOf φ t ω →
        (ν (V.recs φ t ω)).real {readingOf φ t ω} * ((φ (V.hist φ ω t) - (M.good j).k) *
          -readingOf φ t ω) ≤ 2 * ε + (M.good j).V / (1 - β) *
            (1 - (ν (V.recs φ t ω)).real {readingOf φ t ω}) := by
    intro ε hε hεκ
    set z : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) → ℝ :=
      fun f ↦ max (M.good j).k (y f - ε * (2 + w f)) with hz
    have mz : Measurable z := measurable_const.max (my.sub ((mw.const_add _).const_mul _))
    have hzy : ∀ f, z f ≤ y f := fun f ↦ max_le (hyA f).1 (by
      have := mul_pos hε (by linarith [hw1 f] : 0 < 2 + w f); linarith)
    have hzA : ∀ f, z f ∈ (M.good j).A := fun f ↦ ⟨le_max_left _ _, (hzy f).trans (hyA f).2⟩
    set D : Set (Fin t → ℝ × M.Obs X (ℝ × ℝ)) :=
      {f | u f < 0} ∩ ({f | -1 < u f} ∩ {f | (M.good j).k + (M.good j).κ ≤ y f}) with hD
    have mD : MeasurableSet D := (measurableSet_lt hu measurable_const).inter
      ((measurableSet_lt measurable_const hu).inter (measurableSet_le measurable_const my))
    have hzD : ∀ f ∈ D, z f = y f - ε * (2 + w f) := fun f hf ↦ by
      have h1 : (M.good j).k + (M.good j).κ ≤ y f := hf.2.2
      have h2 := mul_nonneg hε.le (neg_nonneg.2 (hw0 f))
      exact max_eq_right (by linarith)
    let T : ℝ × ℝ × M.Obs X (ℝ × ℝ) → M.Obs X (ℝ × ℝ) := fun p ↦
      (p.2.2.1, p.2.2.2.1, ((p.1 - p.2.1) / ε - 1, 0))
    have mT : Measurable T := by
      exact Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
        (Measurable.prodMk (by fun_prop) measurable_const))
    have hY : ∀ f, 0 ≤ (y f - (M.good j).k) * -w f ∧ (y f - (M.good j).k) * -w f ≤ (M.good j).V :=
      fun f ↦ by
      have h1 := (hyA f).1
      have h2 : y f - (M.good j).k ≤ (M.good j).V := by have := (hyA f).2; unfold Good.V; linarith
      refine ⟨mul_nonneg (by linarith) (by linarith [hw0 f]), ?_⟩
      exact (mul_le_of_le_one_right (by linarith) (by linarith [hw1 f])).trans h2
    have h1 := View.deviation_prediction (V := V) hβ0 hβ1 hφ (measurable_readingOf φ t) hν hu mz hzA
      (F := fun f ↦ (y f - (M.good j).k) * -w f - 2 * ε) (H := fun _ ↦ -(M.good j).V)
      (((my.sub_const _).mul mw.neg).sub_const _) measurable_const
      (C := (M.good j).V) (fun f ↦ by
        obtain ⟨h2, h3⟩ := hY f
        rw [abs_le]; constructor <;> linarith) (fun f ↦ by
        rw [abs_neg, abs_of_pos hV]) mT mD (fun ω hω hX ↦ by
        obtain ⟨-, h3, h4, -⟩ := hhit ω hω.1 hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        rw [← hy0]
        change ((ω t).1, (ω t).2.2, (share (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t),
          turnedAway (y (V.recs φ t ω)) (pricesOf ω t) (curvesOf ω t))) = ((ω t).1, (ω t).2.2,
            ((y (V.recs φ t ω) - z (V.recs φ t ω)) / ε - 1, 0))
        rw [h3, h4, hzD _ hω]
        congr 3
        field_simp; ring) (fun ω hω hX ↦ by
        obtain ⟨h2, h3, -, -⟩ := hhit ω hω.1 hX
        have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
        have h4 : V.profit t (φ (V.hist φ ω t)) ω =
            (y (V.recs φ t ω) - (M.good j).k) * (1 + w (V.recs φ t ω)) := by
          rw [← hy0, ← h3]; rfl
        -- a firm that sells a part of its unit asks the marginal value
        have h5 : y (V.recs φ t ω) = marginalValue (pricesOf ω t) (curvesOf ω t) := by
          refine eq_marginalValue_of_share ?_ ?_
          · rw [h3, h2]; have : -1 < u (V.recs φ t ω) := hω.2.1; linarith
          · rw [h3, h2]; have : u (V.recs φ t ω) < 0 := hω.1; linarith
        have h6 : V.profit t (z (V.recs φ t ω)) ω = z (V.recs φ t ω) - (M.good j).k := by
          change (z (V.recs φ t ω) - (M.good j).k) * share _ (pricesOf ω t) (curvesOf ω t) = _
          rw [share_of_lt, mul_one]
          refine lt_of_lt_of_eq ?_ h5
          rw [hzD _ hω]
          have := mul_pos hε (by linarith [hw1 (V.recs φ t ω)] : 0 < 2 + w (V.recs φ t ω))
          linarith
        rw [h6, h4, hzD _ hω]
        have := mul_nonneg hε.le (neg_nonneg.2 (hw0 (V.recs φ t ω)))
        linarith) (fun ω hω ↦ by
        have h4 := View.profit_le (V := V) (φ.mem (V.hist φ ω t)) t ω
        have h5 := View.profit_nonneg (V := V) (hzA (V.recs φ t ω)) t ω
        change _ ≤ (M.good j).V at h4
        linarith)
    filter_upwards [h1] with ω h2 hX h0 h01
    have h0' : u (V.recs φ t ω) < 0 := hX ▸ h0
    have hy0 : y (V.recs φ t ω) = φ (V.hist φ ω t) := ask_eq ω
    have h3 : V.recs φ t ω ∈ D := by
      refine ⟨h0', by change -1 < u _; rw [← hX]; exact h01, ?_⟩
      exact (margin_le_marginalValue _ _).trans (hhit ω h0' hX).2.2.2
    have h4 := h2 h3
    rw [(hhit ω h0' hX).1, ← hX, hy0] at h4
    rw [← const_add hβ1]
    have h5 : (ν (V.recs φ t ω)).real {readingOf φ t ω} * (2 * ε) ≤ 2 * ε :=
      mul_le_of_le_one_left (by linarith) measureReal_le_one
    linarith
  -- let `ε` go to zero
  have hε : ∀ m : ℕ, 0 < (M.good j).κ / 2 / ((m : ℝ) + 1) ∧ 2 * ((M.good j).κ / 2 / ((m : ℝ) + 1)) ≤
      (M.good j).κ := fun m ↦ by
    refine ⟨by positivity, ?_⟩
    have h1 : (M.good j).κ / 2 / ((m : ℝ) + 1) ≤ (M.good j).κ / 2 :=
      div_le_self (by linarith) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ 2 * ((M.good j).κ / 2 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M.good j).κ
    rw [mul_zero] at h1
    exact h1.congr fun m ↦ by ring
  have hA := ae_all_iff.2 fun m : ℕ ↦ keyA _ (hε m).1 (hε m).2
  have hB := ae_all_iff.2 fun m : ℕ ↦ keyB _ (hε m).1 (hε m).2
  filter_upwards [hA, hB] with ω h1 h2 hX h0
  set r := readingOf φ t ω with hr
  set p := (ν (V.recs φ t ω)).real {r} with hp
  set Δ := (M.good j).V / (1 - β) * (1 - p) with hΔ
  set A := p * (φ (V.hist φ ω t) - (M.good j).k) with hAd
  have hA0 : 0 ≤ A := mul_nonneg measureReal_nonneg (sub_nonneg.2 (φ.mem _).1)
  have hr1 : -1 ≤ r := neg_one_le_reading _ _
  have h3 : (M.good j).κ ≤ A * (1 + r) + Δ := by
    have h5 := (tendsto_const_nhds (x := (M.good j).κ)).sub hlim
    rw [sub_zero] at h5
    refine le_of_tendsto' h5 fun m ↦ ?_
    have := h1 m hX h0; rw [hAd]; linarith
  change (M.good j).κ * -r ≤ Δ
  rcases hr1.lt_or_eq with h4 | h4
  · have h5 : A * -r ≤ Δ := by
      have h6 :
          Tendsto (fun m : ℕ ↦ 2 * ((M.good j).κ / 2 / ((m : ℝ) + 1)) + Δ) atTop (𝓝 (0 + Δ)) :=
        hlim.add_const _
      rw [zero_add] at h6
      refine ge_of_tendsto' h6 fun m ↦ ?_
      have := h2 m hX h0 h4; rw [hAd]; linarith
    rcases le_or_gt A (M.good j).κ with h6 | h6
    · nlinarith
    · nlinarith
  · rw [← h4] at h3 ⊢; linarith

omit [Finite J] [MeasurableSingletonClass X] in
/-- **The bound for a single seller.** Almost surely, the charge of a seller is at most `K` times
the conditional probability of values of the statistic other than the one that occurs, and zero if
the statistic is zero. -/
theorem ae_charge_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hν : IsCondLaw μ ((M.viewC j X).recs φ t) (readingOf φ t) ν) :
    ∀ᵐ ω ∂μ, chargeOf φ t ω ≤ (M.good j).K β * ({ω | readingOf φ t ω ≠ 0}.indicator
      (fun ω ↦ 1 - (ν ((M.viewC j X).recs φ t ω)).real {readingOf φ t ω}) ω) := by
  set V := M.viewC j X
  have hκ := (M.good j).κ_pos
  have hκV := (M.good j).κ_le_V
  have hV := (M.good j).V_pos
  have hb := (M.good j).b_pos
  have hB := (M.good j).B_pos
  have h1β : 0 < 1 - β := by linarith
  have hM : 0 ≤ (M.good j).V / (1 - β) := div_nonneg hV.le h1β.le
  have hC := (M.good j).C_pos
  have hK : (M.good j).K β = (M.good j).C * ((M.good j).V / (1 - β)) := by unfold Good.K; ring
  -- the bound from the bounds for a sale and for a shortage
  have key : ∀ ω : ℕ → M.Cond j X, ∀ e : ℝ, readingOf φ t ω ≠ 0 →
      (0 < readingOf φ t ω → (M.good j).b * readingOf φ t ω ≤ e) →
      (readingOf φ t ω < 0 → (M.good j).κ * -readingOf φ t ω ≤ e) → chargeOf φ t ω ≤
        (M.good j).C * e := by
    intro ω e hne hpos hneg
    unfold chargeOf charge
    unfold readingOf at hne hpos hneg
    rcases reading_cases (pricesOf ω t) (curvesOf ω t) (φ.mem (V.hist φ ω t)) with h | h | h
    · have h1 := hpos h.1
      have h2 : (curvesOf ω t).clearing ≤ φ (V.hist φ ω t) +
          (M.good j).B * reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h3 := (curvesOf ω t).clearing_le_of_demand (φ.mem (V.hist φ ω t))
          (η := reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) + ε / (M.good j).B)
          (by have := h.1; positivity) (by rw [h.2.2.1]; linarith [div_pos hε hB])
        rw [mul_add, mul_div_cancel₀ _ hB.ne'] at h3
        linarith
      have h3 : 0 ≤ reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) := h.1.le
      rw [h.2.1, sub_self, mul_zero, add_zero]
      refine max_le ?_ (mul_nonneg hC.le ((mul_nonneg hb.le h3).trans h1))
      calc _ ≤ (M.good j).B * reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) := by
             linarith
        _ =
          (M.good j).B / (M.good j).b *
            ((M.good j).b * reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t)) := by
            field_simp
        _ ≤ (M.good j).C * e := mul_le_mul (le_max_left _ _) h1 (mul_nonneg hb.le h3) hC.le
    · have h1 := hneg h.1
      rw [max_eq_right (by linarith [h.2.2.2.1]), zero_add, h.2.1]
      have h3 : 0 ≤ -reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) := by linarith [h.1]
      calc _ = ((M.good j).V + (M.good j).B) / (M.good j).κ *
              ((M.good j).κ * -reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hκ.ne']; ring
        _ ≤ (M.good j).C * e := mul_le_mul (le_max_right _ _) h1 (mul_nonneg hκ.le h3) hC.le
    · exact absurd h.1 hne
  -- values with positive conditional probability
  have h1 : ∀ᵐ ω ∂μ, (ν (V.recs φ t ω)).real {readingOf φ t ω} ≠ 0 →
      (0 < readingOf φ t ω → (M.good j).b * readingOf φ t ω ≤ (M.good j).V / (1 - β) *
        (1 - (ν (V.recs φ t ω)).real {readingOf φ t ω})) ∧
      (readingOf φ t ω < 0 → (M.good j).κ * -readingOf φ t ω ≤ (M.good j).V / (1 - β) *
        (1 - (ν (V.recs φ t ω)).real {readingOf φ t ω})) := by
    refine ae_of_forall_prediction fun u hu ↦ ?_
    filter_upwards [ae_le_of_predict_pos hβ0 hβ1 hφ hν hu, ae_le_of_predict_neg hβ0 hβ1 hφ hν hu]
      with ω h2 h3 h4 using ⟨h2 h4, h3 h4⟩
  filter_upwards [h1] with ω h2
  by_cases h0 : readingOf φ t ω = 0
  · rw [indicator_of_notMem (by simpa using h0), mul_zero]
    exact (charge_eq_zero _ _ (φ.mem _) h0).le
  rw [indicator_of_mem (by exact h0), hK, mul_assoc]
  by_cases h3 : (ν (V.recs φ t ω)).real {readingOf φ t ω} = 0
  · -- the bound is trivial if the value has probability zero
    rw [h3, sub_zero, mul_one]
    have h4 : (M.good j).V ≤ (M.good j).V / (1 - β) := by
      rw [le_div_iff₀ h1β]; nlinarith
    refine (key ω (M.good j).V h0 (fun _ ↦ ?_) fun _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left h4 hC.le)
    · have h5 := reading_le (pricesOf ω t) (curvesOf ω t) (φ.mem (V.hist φ ω t))
      rw [le_div_iff₀ hb, mul_comm] at h5
      exact h5
    · have h5 := neg_one_le_reading (pricesOf ω t) (curvesOf ω t) (y := φ (V.hist φ ω t))
      change (M.good j).κ * -reading _ _ _ ≤ _
      nlinarith
  · exact key ω _ h0 (h2 h3).1 (h2 h3).2

end Seller

/-! ### The bound for a market -/

section Markets

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}

omit [Finite J] in
/-- What the sellers of a good have seen depends measurably on the seller and on market
conditions. -/
lemma measurable_recs_joint {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    (hφ : JointlyMeasurable φ) (t : ℕ) :
    Measurable fun x : Firm × (ℕ → M.Cond j X) ↦ (M.viewC j X).recs (φ x.1) t x.2 := by
  obtain ⟨F, hF, hFH⟩ := histMeas_hist_joint hφ t
  have h1 : (fun x : Firm × (ℕ → M.Cond j X) ↦ (M.viewC j X).recs (φ x.1) t x.2) =
      F ∘ Prod.swap := by
    funext x
    exact List.ofFn_injective ((View.ofFn_recs (φ x.1) t x.2).trans (hFH x.swap))
  rw [h1]
  exact hF.comp measurable_swap

omit [Finite J] in
lemma measurable_readingOf_joint {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    (hφ : JointlyMeasurable φ) (t : ℕ) :
    Measurable fun x : Firm × (ℕ → M.Cond j X) ↦ readingOf (φ x.1) t x.2 :=
  measurable_reading ((measurable_pi_apply t).comp ((measurable_askOf hφ).comp measurable_swap))
    ((measurable_pricesOf t).comp measurable_snd) ((measurable_curvesOf t).comp measurable_snd)

omit [Finite J] in
lemma measurable_chargeOf_joint {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    (hφ : JointlyMeasurable φ) (t : ℕ) :
    Measurable fun x : Firm × (ℕ → M.Cond j X) ↦ chargeOf (φ x.1) t x.2 :=
  measurable_charge ((measurable_pi_apply t).comp ((measurable_askOf hφ).comp measurable_swap))
    ((measurable_pricesOf t).comp measurable_snd) ((measurable_curvesOf t).comp measurable_snd)

/-- The kernel `ν` consists of conditional laws of the statistic of equation (OA.5) in period `t`
given what sellers have seen before, one for almost every seller of the good. It is jointly
measurable in the seller and the history. -/
def IsForecast (μ : Measure (ℕ → M.Cond j X)) (φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ)))
    (t : ℕ) (ν : Kernel (Firm × (Fin t → ℝ × M.Obs X (ℝ × ℝ))) ℝ) : Prop :=
  ∀ᵐ i : Firm, IsCondLaw μ ((M.viewC j X).recs (φ i) t) (readingOf (φ i) t) (Kernel.sectR ν i)

/-- With jointly measurable pricing rules and a countably generated extra signal space, the
statistic admits a conditional law jointly measurable in the seller and its history. -/
theorem exists_isForecast [MeasurableSpace.CountablyGenerated X] (μ : Measure (ℕ → M.Cond j X))
    [IsProbabilityMeasure μ] {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    (hφ : JointlyMeasurable φ) (t : ℕ) : ∃ ν, IsMarkovKernel ν ∧ IsForecast μ φ t ν :=
  haveI : MeasurableSpace.CountablyGenerated (Fin t → ℝ × M.Obs X (ℝ × ℝ)) :=
    @countablyGenerated_pi _ _ _ _ fun _ ↦ inferInstance
  exists_isCondLaw_joint volume μ (measurable_recs_joint hφ t) (measurable_readingOf_joint hφ t)

/-- The probability `e_{X,i}^t` that the seller `i` gives, in view of what it has seen before period
`t`, to values of the statistic other than the one that occurs, if the statistic is not zero.
Otherwise zero. -/
def missOf (φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ)
    (ν : Kernel (Firm × (Fin t → ℝ × M.Obs X (ℝ × ℝ))) ℝ) (ω : ℕ → M.Cond j X) (i : Firm) : ℝ :=
  {ω | readingOf (φ i) t ω ≠ 0}.indicator
    (fun ω ↦ 1 - (ν (i, (M.viewC j X).recs (φ i) t ω)).real {readingOf (φ i) t ω}) ω

section Miss

variable {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))} {t : ℕ}
  {ν : Kernel (Firm × (Fin t → ℝ × M.Obs X (ℝ × ℝ))) ℝ} [IsMarkovKernel ν]

omit [Finite J] in
lemma missOf_mem (ω : ℕ → M.Cond j X) (i : Firm) : missOf φ t ν ω i ∈ Icc (0 : ℝ) 1 := by
  unfold missOf
  by_cases h : ω ∈ {ω | readingOf (φ i) t ω ≠ 0}
  · rw [indicator_of_mem h]
    exact ⟨sub_nonneg.2 measureReal_le_one, sub_le_self _ measureReal_nonneg⟩
  · rw [indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

omit [Finite J] in
lemma measurable_missOf (hφ : JointlyMeasurable φ) :
    Measurable fun x : Firm × (ℕ → M.Cond j X) ↦ missOf φ t ν x.2 x.1 := by
  have m1 := measurable_readingOf_joint hφ t
  have m2 : Measurable fun x : Firm × (ℕ → M.Cond j X) ↦ (x.1, (M.viewC j X).recs (φ x.1) t x.2) :=
    measurable_fst.prodMk (measurable_recs_joint hφ t)
  have m3 : Measurable fun q : (Firm × (Fin t → ℝ × M.Obs X (ℝ × ℝ))) × ℝ ↦ ν q.1 {q.2} := by
    have hS : MeasurableSet {r : ((Firm × (Fin t → ℝ × M.Obs X (ℝ × ℝ))) × ℝ) × ℝ | r.2 = r.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkRight ℝ ν) hS
  have h1 : (fun x : Firm × (ℕ → M.Cond j X) ↦ missOf φ t ν x.2 x.1) =
      {x : Firm × (ℕ → M.Cond j X) | readingOf (φ x.1) t x.2 ≠ 0}.indicator fun x ↦
        1 - (ν (x.1, (M.viewC j X).recs (φ x.1) t x.2)).real {readingOf (φ x.1) t x.2} := by
    funext x; rfl
  rw [h1]
  exact (measurable_const.sub ((m3.comp (m2.prodMk m1)).ennreal_toReal)).indicator
    (measurableSet_eq_fun m1 measurable_const).compl

end Miss

end Markets

section Equilibrium

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}

omit [∀ j, MeasurableSingletonClass (X j)] [IsProbabilityMeasure Λ] in
omit [Finite J] in
/-- Almost surely, the pricing error of a market is at most the average charge of its sellers. -/
lemma Economy.IsNashAlong.ae_Γat_le_integral_chargeOf
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (j : J) (t : ℕ) :
    ∀ᵐ θ ∂Λ, E.Γat j (a θ t).posted (θ t) ≤
      ∫ i, chargeOf (φ j i) t (E.truth j (sig j) (a θ) θ) := by
  filter_upwards [h.follows] with θ hθ
  refine ((a θ t j).integral_abs_sub_clearing_le (E.v j (a θ t).posted (θ t))).trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [hθ t j] with i hi
  unfold chargeOf
  rw [hi]
  rfl

/-- **Equation (OA.6).** Let `ν` give the conditional laws of the statistic `X_i^t` given sellers'
histories in a Nash equilibrium under (C). For jointly measurable rules satisfying
`View.IsOptimalAE` for almost every seller, almost surely the pricing error of good `j` is at most
`K_j` times the integral over all its sellers of `1{X_i^t ≠ 0} (1 - ν_i({X_i^t}))`. Sellers with a
zero reading contribute zero. For `β > 0`, optimality implies `View.IsOptimalAE`. -/
theorem Economy.IsNashAlong.ae_Γat_le_forecast (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {j : J}
    (hopt : 0 < β ∨ ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : JointlyMeasurable (φ j)) {t : ℕ}
    {ν : Kernel (Firm × (Fin t → ℝ × M.Obs (X j) (ℝ × ℝ))) ℝ} [IsMarkovKernel ν]
    (hν : IsForecast (E.belief sig Λ a j) (φ j) t ν) :
    ∀ᵐ θ ∂Λ, E.Γat j (a θ t).posted (θ t) ≤
      (M.good j).K β * ∫ i, missOf (φ j) t ν (E.truth j (sig j) (a θ) θ) i := by
  have := h.isProbabilityMeasure_belief j
  set μ := E.belief sig Λ a j with hμ
  have hopt' : ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE μ β (φ j i) := by
    rcases hopt with h0 | h0
    · filter_upwards [h.optimal j] with i hi using hi.isOptimalAE h0 hβ1
    · exact h0
  have h1 : ∀ᵐ i, ∀ᵐ ω ∂μ, chargeOf (φ j i) t ω ≤ (M.good j).K β * missOf (φ j) t ν ω i := by
    filter_upwards [hopt', hν] with i hi hνi
    filter_upwards [ae_charge_le hβ0 hβ1 hi hνi] with ω hω
    simp only [Kernel.sectR_apply] at hω
    exact hω
  have mm := measurable_missOf (ν := ν) hφ
  have mc := measurable_chargeOf_joint hφ t
  have mS : MeasurableSet {x : Firm × (ℕ → M.Cond j (X j)) |
      chargeOf (φ j x.1) t x.2 ≤ (M.good j).K β * missOf (φ j) t ν x.2 x.1} :=
    measurableSet_le mc (mm.const_mul _)
  have h2 : ∀ᵐ ω ∂μ, ∀ᵐ i, chargeOf (φ j i) t ω ≤ (M.good j).K β * missOf (φ j) t ν ω i :=
    (Measure.ae_ae_comm (p := fun i ω ↦ chargeOf (φ j i) t ω ≤
      (M.good j).K β * missOf (φ j) t ν ω i) mS).1 h1
  filter_upwards [ae_of_ae_map (h.aemeasurable_truth j) h2,
    h.ae_Γat_le_integral_chargeOf j t] with θ h3 h4
  refine h4.trans ?_
  set ω := E.truth j (sig j) (a θ) θ
  rw [← integral_const_mul]
  have i1 : Integrable (fun i ↦ chargeOf (φ j i) t ω) volume := by
    refine Integrable.of_bound (mc.comp measurable_prodMk_right).aestronglyMeasurable
      (2 * (M.good j).V + (M.good j).B) (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (chargeOf_mem _ _ _).1]
    exact (chargeOf_mem _ _ _).2
  have i2 : Integrable (fun i ↦ missOf (φ j) t ν ω i) volume := by
    refine Integrable.of_bound (mm.comp measurable_prodMk_right).aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (missOf_mem ω i).1]
    exact (missOf_mem ω i).2
  exact integral_mono_ae i1 (i2.const_mul _) h3

end Equilibrium

end PostedPrices
