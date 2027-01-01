/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Prediction.ForecastErrors

/-!
# The size of a forecast error (Online Appendix OA.3)

When the conditional law of the statistic `X` in equation (OA.5) has no atoms, any point
prediction is wrong almost surely, but the size of the error can still be small. Let `X'` be an
independent draw from that law given the seller's history. Under the assumptions of (OA.7),
including identification of demand curves when `β > 0`, the expected **squared** pricing error
is bounded by a constant times the mean of `|X - X'|` across sellers and states.

* `meanDistance ν`: the expected distance between two independent draws from the law `ν`.
* `lintegral_chargeOf_sq_le`: the bound for the square of the charge of a single seller.
* `Economy.IsNashAlong.lintegral_Γat_sq_le`: **equation (OA.7)**,
  `E[(Γ_j^t)²] ≤ max {B² V_j / (b (1 - β)), V_j (V_j + B)² / (2κ)} ∫ E|X_i^t - X_i^t'| di`.
* `Economy.IsNashAlong.ae_tendsto_Γat_of_summable`: if the right-hand side is summable over dates,
  the pricing error of the market goes to zero almost surely.

The state may change over time. The bound holds for any jointly measurable version of the
conditional laws. For jointly measurable rules and a countably generated extra signal space,
`exists_isForecast` gives such a version.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- The expected distance between two independent draws from the law `ν`. -/
def meanDistance (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂ν ∂ν

@[simp] lemma meanDistance_dirac (x : ℝ) : meanDistance (Measure.dirac x) = 0 := by
  simp [meanDistance]

/-- **Equation (OA.7) for one law.** Suppose a bounded statistic with law `ν` is either
nonnegative or `-1` almost surely. It is nonnegative with probability at least `s₀`, and below
each `s > 0` with probability at least `min 1 (a s)`. The expected charge is bounded by `K` times
the expected absolute difference between two independent draws. -/
theorem integral_charge_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] {a s₀ C c₁ c₂ K : ℝ}
    (ha : 0 < a)
    (hs₀ : 0 < s₀) (h1 : ∀ s > 0, min 1 (a * s) ≤ ν.real (Iio s)) (h2 : s₀ ≤ ν.real (Ici 0))
    (h3 : ∀ᵐ x ∂ν, x = -1 ∨ 0 ≤ x) (hC : ∀ᵐ x ∂ν, |x| ≤ C) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hK₁ : c₁ / a ≤ K) (hK₂ : c₂ / (2 * s₀) ≤ K) :
    ∫ x, (c₁ * max x 0 ^ 2 + c₂ * max (-x) 0) ∂ν ≤ K * ∫ x, ∫ y, |x - y| ∂ν ∂ν := by
  have mU : Measurable fun x : ℝ ↦ max x 0 := by fun_prop
  have mN : Measurable fun x : ℝ ↦ max (-x) 0 := by fun_prop
  have hUC : ∀ᵐ x ∂ν, |max x 0| ≤ C := hC.mono fun x hx ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self x).trans hx) ((abs_nonneg x).trans hx)
  have hNC : ∀ᵐ x ∂ν, |max (-x) 0| ≤ C := hC.mono fun x hx ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs x).trans hx) ((abs_nonneg x).trans hx)
  -- demand beyond the entire stock
  have hU := mul_integral_sq_le (ν := ν) mU (fun x ↦ le_max_right _ _) ha fun s hs ↦ by
    have : {x : ℝ | max x 0 < s} = Iio s := by
      ext x; exact ⟨fun h ↦ lt_of_le_of_lt (le_max_left x 0) h, fun h ↦ max_lt h hs⟩
    rw [this]; exact h1 s hs
  -- the fraction unsold
  have hN01 : ∀ᵐ x ∂ν, max (-x) 0 = 0 ∨ max (-x) 0 = 1 := h3.mono fun x hx ↦ by
    rcases hx with h | h
    · right; rw [h]; norm_num
    · left; exact max_eq_right (by linarith)
  have hNint : ∫ x, max (-x) 0 ∂ν = 1 - ν.real (Ici 0) := by
    have h4 : (fun x : ℝ ↦ max (-x) 0) =ᵐ[ν] (Ici (0 : ℝ))ᶜ.indicator fun _ ↦ 1 := by
      filter_upwards [h3] with x hx
      rcases hx with h | h
      · rw [h, indicator_of_mem (by simp)]; norm_num
      · rw [indicator_of_notMem (by simpa using h)]; exact max_eq_right (by linarith)
    rw [integral_congr_ae h4, integral_indicator measurableSet_Ici.compl, setIntegral_const,
      smul_eq_mul, mul_one, probReal_compl_eq_one_sub measurableSet_Ici]
  have hN := mul_integral_le_of_zero_or_one (ν := ν) mN hN01 (s := s₀) (by rw [hNint]; linarith)
  -- distances add up
  have hsum : ∫ x, ∫ y, |x - y| ∂ν ∂ν =
      (∫ x, ∫ y, |max x 0 - max y 0| ∂ν ∂ν) + ∫ x, ∫ y, |max (-x) 0 - max (-y) 0| ∂ν ∂ν := by
    have habs : ∀ x y : ℝ, |x - y| = |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| := fun x y ↦ by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [max_eq_left hx, max_eq_left hy, max_eq_right (by linarith), max_eq_right (by linarith)]
        simp
      · rw [max_eq_left hx, max_eq_right hy, max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_right hx, max_eq_left hy, max_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rw [max_eq_right hx, max_eq_right hy, max_eq_left (by linarith), max_eq_left (by linarith)]
        simp only [sub_self, abs_zero, zero_add]
        rw [abs_sub_comm]; congr 1; ring
    have inner : ∀ {f : ℝ → ℝ}, Measurable f → (∀ᵐ x ∂ν, |f x| ≤ C) → ∀ x,
        Integrable (fun y ↦ |f x - f y|) ν := fun {f} hf hfC x ↦ by
      refine Integrable.of_bound ((measurable_const.sub hf).abs).aestronglyMeasurable (|f x| + C) ?_
      filter_upwards [hfC] with y hy
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add le_rfl hy)
    have outer : ∀ {f : ℝ → ℝ}, Measurable f → (∀ᵐ x ∂ν, |f x| ≤ C) →
        Integrable (fun x ↦ ∫ y, |f x - f y| ∂ν) ν := fun {f} hf hfC ↦ by
      have m1 : StronglyMeasurable fun p : ℝ × ℝ ↦ |f p.1 - f p.2| :=
        (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).abs).stronglyMeasurable
      refine Integrable.of_bound m1.integral_prod_right'.aestronglyMeasurable (C + C) ?_
      filter_upwards [hfC] with x hx
      have h4 :=
        norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ |f x - f y|) (C := C + C) (by
        filter_upwards [hfC] with y hy
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add hx hy))
      simpa using h4
    rw [← integral_add (outer mU hUC) (outer mN hNC)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_add (inner mU hUC x) (inner mN hNC x)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ habs x y)
  have iU : Integrable (fun x : ℝ ↦ c₁ * max x 0 ^ 2) ν := by
    refine (Integrable.of_bound (mU.pow_const 2).aestronglyMeasurable (C ^ 2) ?_).const_mul _
    filter_upwards [hUC] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have iN : Integrable (fun x : ℝ ↦ c₂ * max (-x) 0) ν :=
    (Integrable.of_bound mN.aestronglyMeasurable C hNC).const_mul _
  rw [integral_add iU iN, integral_const_mul, integral_const_mul, hsum, mul_add]
  refine add_le_add ?_ ?_
  · have h4 : 0 ≤ ∫ x, max x 0 ^ 2 ∂ν := integral_nonneg fun x ↦ by positivity
    calc c₁ * ∫ x, max x 0 ^ 2 ∂ν = c₁ / a * (a * ∫ x, max x 0 ^ 2 ∂ν) := by field_simp
      _ ≤ K * ∫ x, ∫ y, |max x 0 - max y 0| ∂ν ∂ν :=
        mul_le_mul hK₁ hU (mul_nonneg ha.le h4) ((div_nonneg hc₁ ha.le).trans hK₁)
  · have h4 : 0 ≤ ∫ x, max (-x) 0 ∂ν := integral_nonneg fun x ↦ le_max_right _ _
    calc c₂ * ∫ x, max (-x) 0 ∂ν = c₂ / (2 * s₀) * (2 * s₀ * ∫ x, max (-x) 0 ∂ν) := by field_simp
      _ ≤ K * ∫ x, ∫ y, |max (-x) 0 - max (-y) 0| ∂ν ∂ν :=
        mul_le_mul hK₂ hN (mul_nonneg (by positivity) h4)
          ((div_nonneg hc₂ (by positivity)).trans hK₂)

lemma measurable_meanDistance {α : Type*} [MeasurableSpace α] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    Measurable fun a ↦ meanDistance (ν a) := by
  have h1 : Measurable fun p : (α × ℝ) × ℝ ↦ ENNReal.ofReal |p.1.2 - p.2| := by fun_prop
  have h2 : Measurable fun p : α × ℝ ↦ ∫⁻ y, ENNReal.ofReal |p.2 - y| ∂ν p.1 :=
    h1.lintegral_kernel_prod_right' (κ := Kernel.prodMkRight ℝ ν)
  exact h2.lintegral_kernel_prod_right' (κ := ν)

lemma ofReal_integral_abs_sub {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ}
    (hC : ∀ᵐ x ∂ν, |x| ≤ C) :
    ENNReal.ofReal (∫ x, ∫ y, |x - y| ∂ν ∂ν) = meanDistance ν := by
  have m1 : StronglyMeasurable fun p : ℝ × ℝ ↦ |p.1 - p.2| := by
    exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2|).stronglyMeasurable
  have h1 : ∀ x, Integrable (fun y ↦ |x - y|) ν := fun x ↦ by
    refine Integrable.of_bound (by fun_prop) (|x| + C) ?_
    filter_upwards [hC] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add le_rfl hy)
  have h2 : Integrable (fun x ↦ ∫ y, |x - y| ∂ν) ν := by
    refine Integrable.of_bound m1.integral_prod_right'.aestronglyMeasurable (C + C) ?_
    filter_upwards [hC] with x hx
    have h4 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ |x - y|) (C := C + C) (by
      filter_upwards [hC] with y hy
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add hx hy))
    simpa using h4
  rw [ofReal_integral_eq_lintegral_ofReal h2
    (Eventually.of_forall fun x ↦ integral_nonneg fun y ↦ abs_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  exact ofReal_integral_eq_lintegral_ofReal (h1 x) (Eventually.of_forall fun y ↦ abs_nonneg _)

/-- Jensen's inequality for the square of a bounded function. -/
lemma ofReal_sq_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, f x ∈ Icc 0 C) :
    ENNReal.ofReal ((∫ x, f x ∂ν) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν := by
  have i1 : Integrable f ν := by
    refine Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hC x).1]
    exact (hC x).2
  have i2 : Integrable (fun x ↦ f x ^ 2) ν := by
    refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hC x).1 (hC x).2 2
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun x ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := ∫ x, f x ∂ν with hm
  have h2 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  have h3 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x ↦ by ring
  have i3 : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) ν := i2.sub (i1.const_mul _)
  simp only [h3] at h2
  rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul,
    ← hm, integral_const, probReal_univ, one_smul] at h2
  linarith

/-- The constant `max {B² V / (b (1 - β)), V (V + B)² / (2κ)}` of equation (OA.7). -/
def Good.L (g : Good) (β : ℝ) : ℝ :=
  max (g.B ^ 2 * g.V / (g.b * (1 - β))) (g.V * (g.V + g.B) ^ 2 / (2 * g.κ))

/-! ### The bound for a single seller -/

section Seller

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}
  [MeasurableSingletonClass X] {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))} {t : ℕ}
  {ν : Kernel (Fin t → ℝ × M.Obs X (ℝ × ℝ)) ℝ} [IsMarkovKernel ν]

omit [Finite J] [MeasurableSingletonClass X] in
/-- The bound for the square of the charge of a single seller. -/
theorem lintegral_chargeOf_sq_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) (hν : IsCondLaw μ ((M.viewC j X).recs φ t) (readingOf φ t) ν) :
    ∫⁻ ω, ENNReal.ofReal (chargeOf φ t ω ^ 2) ∂μ ≤ ENNReal.ofReal ((M.good j).L β) *
      ∫⁻ ω, meanDistance (ν ((M.viewC j X).recs φ t ω)) ∂μ := by
  have hκ := (M.good j).κ_pos
  have hV := (M.good j).V_pos
  have hb := (M.good j).b_pos
  have hB := (M.good j).B_pos
  have h1β : 0 < 1 - β := by linarith
  set V := M.viewC j X with hVd
  have mR := View.measurable_recs (V := V) φ t
  have mX := measurable_readingOf (M := M) (j := j) (X := X) φ t
  have hyA : ∀ ω, φ (V.hist φ ω t) ∈ (M.good j).A := fun ω ↦ φ.mem _
  set K₀ := (M.good j).V / (1 - β) with hK₀
  have hK₀0 : 0 < K₀ := div_pos hV h1β
  -- events that the seller knows
  have hG : ∀ G : Set (Fin t → ℝ × M.Obs X (ℝ × ℝ)), MeasurableSet G →
      ∃ G', MeasHist t G' ∧ V.recs φ t ⁻¹' G = {ω | V.hist φ ω t ∈ G'} := fun G mG ↦
    (View.measurableSet_information (V := V) (φ := φ)).1 ⟨G, mG, rfl⟩
  -- Lemma 6(ii)
  have h1 : ∀ᵐ ω ∂μ, ∀ q : ℚ, (0 : ℝ) < q →
      min 1 ((M.good j).b / K₀ * q) ≤ (ν (V.recs φ t ω)).real (Iio (q : ℝ)) := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : (0 : ℝ) < q
    · refine (hν.ae_le_real mR mX measurableSet_Iio fun G mG ↦ ?_).mono fun ω h _ ↦ h
      obtain ⟨G', hG', h2⟩ := hG G mG
      have h3 := demand_chance hβ0 hβ1 hφ hid hG' hq
      rw [h2]
      refine le_of_eq_of_le ?_ (h3.trans (measureReal_mono fun ω hω ↦ ⟨hω.1, ?_⟩))
      · congr 2
        change _ = (M.good j).b * (q : ℝ) / K₀
        ring
      · have h4 : (curvesOf ω t).demand (φ (V.hist φ ω t)) < 1 + q := hω.2
        change readingOf φ t ω < q
        unfold readingOf
        rcases reading_cases (pricesOf ω t) (curvesOf ω t) (hyA ω) with h | h | h
        · have := h.2.2.1; linarith
        · linarith [h.1]
        · linarith [h.1]
    · exact Eventually.of_forall fun ω h ↦ absurd h hq
  -- Lemma 6(i)
  have h2 : ∀ᵐ ω ∂μ, (M.good j).κ / (M.good j).V ≤ (ν (V.recs φ t ω)).real (Ici 0) := by
    refine hν.ae_le_real mR mX measurableSet_Ici fun G mG ↦ ?_
    obtain ⟨G', hG', h2⟩ := hG G mG
    rw [h2]
    refine (sold_chance hβ0 hβ1 hφ hid hG').trans (measureReal_mono fun ω hω ↦ ⟨hω.1, ?_⟩)
    have h4 : share (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) = 1 := hω.2
    change 0 ≤ readingOf φ t ω
    unfold readingOf
    rw [reading_eq, h4, sub_self, sub_zero]
    exact le_max_right _ _
  have h3' : ∀ᵐ ω ∂μ, readingOf φ t ω = -1 ∨ 0 ≤ readingOf φ t ω := by
    filter_upwards [ae_sold_zero_or_one hβ0 hβ1 hφ hid t] with ω hω
    change share (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) = 0 ∨
      share (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) = 1 at hω
    unfold readingOf
    rcases reading_cases (pricesOf ω t) (curvesOf ω t) (hyA ω) with h | h | h
    · exact Or.inr h.1.le
    · rcases hω with h4 | h4
      · left; have := h.2.1; linarith
      · have h5 := h.2.1; have h6 := h.1; right; linarith
    · exact Or.inr h.1.ge
  have h3 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂ν (V.recs φ t ω), x = -1 ∨ 0 ≤ x :=
    (hν.ae_iff mR mX (p := fun _ x ↦ x = -1 ∨ 0 ≤ x) (by
      have : {x : (Fin t → ℝ × M.Obs X (ℝ × ℝ)) × ℝ | x.2 = -1 ∨ 0 ≤ x.2} =
          Prod.snd ⁻¹' ({-1} ∪ Ici 0) := by ext x; simp
      rw [this]
      exact measurable_snd ((measurableSet_singleton _).union measurableSet_Ici))).1 h3'
  set C := 1 + (M.good j).V / (M.good j).b with hC
  have h4 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂ν (V.recs φ t ω), |x| ≤ C :=
    (hν.ae_iff mR mX (p := fun _ x ↦ |x| ≤ C)
      (measurableSet_le (measurable_snd.abs) measurable_const)).1
      (Eventually.of_forall fun ω ↦ abs_reading_le _ _ (hyA ω))
  -- the square of the charge in terms of the statistic
  set f : ℝ → ℝ := fun x ↦ (M.good j).B ^ 2 * max x 0 ^ 2 +
    ((M.good j).V + (M.good j).B) ^ 2 * max (-x) 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by
    have : 0 ≤ max (-x) 0 := le_max_right _ _
    rw [hf]; positivity
  have mf : Measurable f := by rw [hf]; fun_prop
  have h5 : ∀ᵐ ω ∂μ, chargeOf φ t ω ^ 2 ≤ f (readingOf φ t ω) := by
    filter_upwards [h3'] with ω hω
    rw [hf]
    dsimp only
    change readingOf φ t ω = -1 ∨ 0 ≤ readingOf φ t ω at hω
    unfold readingOf at hω ⊢
    change (max ((curvesOf ω t).clearing - φ (V.hist φ ω t)) 0 + ((M.good j).V + (M.good j).B) *
      (1 - share (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t))) ^ 2 ≤ _
    set x := reading (φ (V.hist φ ω t)) (pricesOf ω t) (curvesOf ω t) with hx
    have hc := reading_cases (pricesOf ω t) (curvesOf ω t) (hyA ω)
    rw [← hx] at hc
    rcases hc with h | h | h
    · have h6 : (curvesOf ω t).clearing ≤ φ (V.hist φ ω t) + (M.good j).B * x := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h7 := (curvesOf ω t).clearing_le_of_demand (hyA ω) (η := x + ε / (M.good j).B)
          (by have := h.1; positivity) (by rw [h.2.2.1]; linarith [div_pos hε hB])
        rw [mul_add, mul_div_cancel₀ _ hB.ne'] at h7
        linarith
      rw [h.2.1, sub_self, mul_zero, add_zero, max_eq_left h.1.le,
        max_eq_right (show -x ≤ 0 by linarith [h.1]),
        mul_zero, add_zero, ← mul_pow]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith) (mul_nonneg hB.le h.1.le)) 2
    · have h6 : x = -1 := hω.resolve_right (not_le.2 h.1)
      rw [h.2.1, max_eq_right (by linarith [h.2.2.2.1]), h6]
      norm_num
    · rw [h.2.1, max_eq_right (by linarith [h.2.2]), h.1]
      norm_num
  -- the bound for each conditional law
  have h6 : ∀ᵐ ω ∂μ, ∫⁻ x, ENNReal.ofReal (f x) ∂ν (V.recs φ t ω) ≤
      ENNReal.ofReal ((M.good j).L β) * meanDistance (ν (V.recs φ t ω)) := by
    filter_upwards [h1, h2, h3, h4] with ω k1 k2 k3 k4
    have k5 : ∀ s > 0, min 1 ((M.good j).b / K₀ * s) ≤ (ν (V.recs φ t ω)).real (Iio s) := by
      intro s hs
      have k6 : Tendsto (fun r ↦ min 1 ((M.good j).b / K₀ * r)) (𝓝[<] s)
          (𝓝 (min 1 ((M.good j).b / K₀ * s))) :=
        ((continuous_const.min (continuous_const.mul continuous_id)).tendsto s).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto k6 ?_
      filter_upwards [Ioo_mem_nhdsLT hs] with r hr
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr.2
      have hq0 : (0 : ℝ) < q := hr.1.trans hq1
      refine le_trans ?_ ((k1 q hq0).trans (measureReal_mono (Iio_subset_Iio hq2.le)))
      exact min_le_min_left _ (mul_le_mul_of_nonneg_left hq1.le (div_pos hb hK₀0).le)
    have k7 := integral_charge_bound (div_pos hb hK₀0) (div_pos hκ hV) k5 k2 k3 k4
      (sq_nonneg (M.good j).B) (sq_nonneg ((M.good j).V + (M.good j).B)) (K := (M.good j).L β)
      (by
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        rw [hK₀]; field_simp)
      (by
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        field_simp)
    have hL : 0 ≤ (M.good j).L β := le_max_of_le_left (by positivity)
    have k8 : Integrable f (ν (V.recs φ t ω)) := by
      refine Integrable.of_bound mf.aestronglyMeasurable
        ((M.good j).B ^ 2 * C ^ 2 + ((M.good j).V + (M.good j).B) ^ 2 * C) ?_
      filter_upwards [k4] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      have hC0 : 0 ≤ C := (abs_nonneg x).trans hx
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (max_le ((neg_le_abs x).trans hx) hC0) (sq_nonneg _))
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le ((le_abs_self x).trans hx) hC0) 2
    rw [← ofReal_integral_eq_lintegral_ofReal k8 (Eventually.of_forall hf0),
      ← ofReal_integral_abs_sub k4, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal k7
  calc ∫⁻ ω, ENNReal.ofReal (chargeOf φ t ω ^ 2) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (f (readingOf φ t ω)) ∂μ :=
        lintegral_mono_ae (h5.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
    _ = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂ν (V.recs φ t ω) ∂μ :=
        hν.lintegral_eq mR mX (f := fun p ↦ ENNReal.ofReal (f p.2))
          (mf.comp measurable_snd).ennreal_ofReal
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((M.good j).L β) * meanDistance (ν (V.recs φ t ω)) ∂μ :=
        lintegral_mono_ae h6
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Seller

/-! ### The bound for a market -/

section Equilibrium

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}


omit [∀ (j : J), MeasurableSingletonClass (X j)] [IsProbabilityMeasure Λ] [Fintype J] in
/-- By Jensen's inequality, the squared pricing error of a market is at most the average squared
charge. -/
lemma Economy.IsNashAlong.ae_ofReal_Γat_sq_le (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    {j : J}
    (hφ : JointlyMeasurable (φ j)) (t : ℕ) :
    ∀ᵐ θ ∂Λ, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t) ^ 2) ≤
      ∫⁻ i, ENNReal.ofReal (chargeOf (φ j i) t (E.truth j (sig j) (a θ) θ) ^ 2) := by
  have key : ∀ ω : ℕ → M.Cond j (X j), ENNReal.ofReal ((∫ i, chargeOf (φ j i) t ω) ^ 2) ≤
      ∫⁻ i, ENNReal.ofReal (chargeOf (φ j i) t ω ^ 2) := fun ω ↦ by
    have m1 := measurable_chargeOf_joint hφ t
    have m2 : Measurable fun i : Firm ↦ (i, ω) := measurable_id.prodMk measurable_const
    have mc := m1.comp m2
    simp only [Function.comp_def] at mc
    have hC : ∀ i, chargeOf (φ j i) t ω ∈ Icc 0 (2 * (M.good j).V + (M.good j).B) :=
      fun i ↦ chargeOf_mem (φ j i) t ω
    exact ofReal_sq_integral_le (ν := (volume : Measure Firm)) mc hC
  refine (h.ae_Γat_le_integral_chargeOf j t).mono fun θ h1 ↦ ?_
  have h2 := E.Γat_nonneg j (a θ t).posted (θ t)
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h2 h1 2)).trans (key _)

omit [Fintype J] in
/-- The expected average squared charge is bounded by the size of forecast errors. -/
lemma Economy.IsNashAlong.lintegral_sq_chargeOf_le [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {j : J}
    (hid : β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : JointlyMeasurable (φ j)) {t : ℕ}
    {ν : Kernel (Firm × (Fin t → ℝ × M.Obs (X j) (ℝ × ℝ))) ℝ} [IsMarkovKernel ν]
    (hν : IsForecast (E.belief sig Λ a j) (φ j) t ν) :
    ∫⁻ ω, (∫⁻ i, ENNReal.ofReal (chargeOf (φ j i) t ω ^ 2)) ∂(E.belief sig Λ a j) ≤
      ENNReal.ofReal ((M.good j).L β) * ∫⁻ i, ∫⁻ ω,
        meanDistance (ν (i, (M.viewC j (X j)).recs (φ j i) t ω)) ∂(E.belief sig Λ a j) := by
  cases nonempty_fintype J
  have := h.isProbabilityMeasure_belief j
  set μ := E.belief sig Λ a j with hμ
  have hopt' : ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE μ β (φ j i) := by
    rcases hopt with h0 | h0
    · filter_upwards [h.optimal j] with i hi using hi.isOptimalAE h0 hβ1
    · exact h0
  have hid' : Identified μ β := identified_belief hid (h.aemeasurable_truth j)
  have mc : Measurable fun x : (ℕ → M.Cond j (X j)) × Firm ↦
      ENNReal.ofReal (chargeOf (φ j x.2) t x.1 ^ 2) :=
    (((measurable_chargeOf_joint hφ t).comp measurable_swap).pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap mc.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hopt', hν] with i hi hνi
  have h1 := lintegral_chargeOf_sq_le hβ0 hβ1 hi hid' hνi
  simp only [Kernel.sectR_apply] at h1
  exact h1

omit [Fintype J] in
/-- **Equation (OA.7).** In a Nash equilibrium under (C), let sellers be myopic, or let demand
readings identify the demand curve. Then the expected squared pricing error of market `j` in period
`t` is at most a constant times `∫ E|X_i^t - X_i^t'| di`, where `X_i^t'` is an independent copy of
the statistic `X_i^t` given what the seller `i` has seen before trade. Beliefs can be diffuse, and
there is no assumption on the number of clearing prices. -/
theorem Economy.IsNashAlong.lintegral_Γat_sq_le [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {j : J}
    (hid : β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : JointlyMeasurable (φ j)) {t : ℕ}
    {ν : Kernel (Firm × (Fin t → ℝ × M.Obs (X j) (ℝ × ℝ))) ℝ} [IsMarkovKernel ν]
    (hν : IsForecast (E.belief sig Λ a j) (φ j) t ν) :
    ∫⁻ θ, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t) ^ 2) ∂Λ ≤
      ENNReal.ofReal ((M.good j).L β) * ∫⁻ i, ∫⁻ ω,
        meanDistance (ν (i, (M.viewC j (X j)).recs (φ j i) t ω)) ∂(E.belief sig Λ a j) := by
  cases nonempty_fintype J
  refine (lintegral_mono_ae (h.ae_ofReal_Γat_sq_le hφ t)).trans ?_
  refine le_trans (le_of_eq ?_) (h.lintegral_sq_chargeOf_le hβ0 hβ1 hid hopt hφ hν)
  have mc : Measurable fun x : (ℕ → M.Cond j (X j)) × Firm ↦
      ENNReal.ofReal (chargeOf (φ j x.2) t x.1 ^ 2) :=
    (((measurable_chargeOf_joint hφ t).comp measurable_swap).pow_const 2).ennreal_ofReal
  exact (lintegral_map' mc.lintegral_prod_right'.aemeasurable (h.aemeasurable_truth j)).symm

omit [Fintype J] in
/-- If the forecast errors on the right-hand side of equation (OA.7) are summable over dates, the
pricing error of market `j` goes to zero almost surely. -/
theorem Economy.IsNashAlong.ae_tendsto_Γat_of_summable [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {j : J}
    (hid : β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : JointlyMeasurable (φ j))
    {ν : ∀ t, Kernel (Firm × (Fin t → ℝ × M.Obs (X j) (ℝ × ℝ))) ℝ} [∀ t, IsMarkovKernel (ν t)]
    (hν : ∀ t, IsForecast (E.belief sig Λ a j) (φ j) t (ν t))
    (hsum : ∑' t, ∫⁻ i, ∫⁻ ω, meanDistance (ν t (i, (M.viewC j (X j)).recs (φ j i) t ω))
      ∂(E.belief sig Λ a j) ≠ ∞) :
    ∀ᵐ θ ∂Λ, Tendsto (fun t ↦ E.Γat j (a θ t).posted (θ t)) atTop (𝓝 0) := by
  cases nonempty_fintype J
  set μ := E.belief sig Λ a j with hμ
  have mc : ∀ t, Measurable fun ω : ℕ → M.Cond j (X j) ↦
      ∫⁻ i, ENNReal.ofReal (chargeOf (φ j i) t ω ^ 2) := fun t ↦
    Measurable.lintegral_prod_right' (f := fun x : (ℕ → M.Cond j (X j)) × Firm ↦
      ENNReal.ofReal (chargeOf (φ j x.2) t x.1 ^ 2))
      (((measurable_chargeOf_joint hφ t).comp measurable_swap).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ ω, (∑' t, ∫⁻ i, ENNReal.ofReal (chargeOf (φ j i) t ω ^ 2)) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun t ↦ (mc t).aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
      (r := (M.good j).L β)) hsum) ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun t ↦ h.lintegral_sq_chargeOf_le hβ0 hβ1 hid hopt hφ (hν t)
  have h2 := ae_lt_top (Measurable.tsum fun t ↦ mc t) h1
  filter_upwards [ae_of_ae_map (h.aemeasurable_truth j) h2,
    ae_all_iff.2 fun t ↦ h.ae_ofReal_Γat_sq_le hφ t] with θ h3 h4
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h3.ne
  have h6 : Tendsto (fun t ↦ ENNReal.ofReal (E.Γat j (a θ t).posted (θ t) ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le) h4
  have h7 : Tendsto (fun t ↦ E.Γat j (a θ t).posted (θ t) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
    refine this.congr fun t ↦ ?_
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h8 := h7.sqrt
  rw [Real.sqrt_zero] at h8
  exact h8.congr fun t ↦ Real.sqrt_sq (E.Γat_nonneg j _ _)

end Equilibrium

end PostedPrices
