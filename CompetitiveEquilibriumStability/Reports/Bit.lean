/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.ConstantAsks
public import PostedPrices.Equilibrium.States
public import PostedPrices.Equilibrium.Convergence
public import Mathlib.Probability.Distributions.Geometric

/-!
# Knowing that one turns customers away is not enough

Theorem 4(ii) concerns the indicator report (C⁻). A seller observes whether its queue is
positive. In the construction of Appendix B.2 every state gives the same answer at the
prescribed ask. A countable prior can then sustain constant pricing even though every
seller knows that it is charging too little.

## The argument

The clearing price of a good is `Y = p + d r ^ N`, where `N` has the geometric distribution
`ℙ(N = n) = (1 - r) r ^ n`. Fix any rule. As long as the firm asks less than `Y`, it sells its unit
and turns customers away, whatever `Y` is, so that its asks are a fixed sequence `a_t` up to the
first period in which `a_t ≥ Y`. Let `M_t` be the largest of `(a_s - p)⁺`, `s ≤ t`, and let
`F_t = ℙ(Y - p ≤ M_t)`. Then

* the gain over always asking `p` in period `t` is at most `min M_t d ≤ (d / r) F_t` (`geom_gain`),
* the probability that the first crossing is at `a_t = Y` is at most `(1 - r) F_t` (`geom_hit`), and
  in all other cases, the first crossing costs the sale.

So the expected discounted gain is at most `(d / r - (r - β) (p - k)) ∑ β ^ t F_t`. This is
`View.isOptimal_const_geom`. There, the state is the economy `θ` with probability `ξ`, and the
clearing price in `θ` is `p + Δ`.

## Main result

* `Economy.exists_prior_stuck`: Theorem 4(ii), with a common prior,
* `Economy.exists_belief_stuck`: Theorem 4(ii), with subjective beliefs.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### The geometric distribution -/

/-- The distribution `ℙ(N = n) = (1 - r) r ^ n`. -/
def geom (r : unitInterval) : Measure ℕ := geometricMeasure (unitInterval.symm r)

instance (r : unitInterval) : IsProbabilityMeasure (geom r) := by unfold geom; infer_instance

section Geom

variable {r : unitInterval}

lemma geom_singleton (hr : r < 1) (n : ℕ) : (geom r).real {n} = (1 - r) * (r : ℝ) ^ n := by
  have h : unitInterval.symm r ≠ 0 := fun h ↦ hr.ne (by simpa using h)
  rw [geom, geometricMeasure_real_singleton h, unitInterval.coe_symm_eq, sub_sub_cancel, mul_comm]

lemma geom_Ici (hr : r < 1) (n : ℕ) : (geom r).real (Ici n) = (r : ℝ) ^ n := by
  induction n with
  | zero => rw [show Ici 0 = (univ : Set ℕ) by ext; simp, probReal_univ, pow_zero]
  | succ n ih =>
    have h1 : Ici n = {n} ∪ Ici (n + 1) := by
      ext m; simp only [mem_Ici, mem_union, mem_singleton_iff]; omega
    have h2 : (geom r).real (Ici n) = (geom r).real {n} + (geom r).real (Ici (n + 1)) := by
      conv_lhs => rw [h1]
      exact measureReal_union (by simp) measurableSet_Ici
    rw [ih, geom_singleton hr] at h2
    rw [pow_succ]; linarith

variable {d x : ℝ}

/-- The probability `ℙ(d r ^ N ≤ x)`. -/
def geomCdf (r : unitInterval) (d x : ℝ) : ℝ := (geom r).real {n | d * (r : ℝ) ^ n ≤ x}

lemma geomCdf_nonneg : 0 ≤ geomCdf r d x := measureReal_nonneg
lemma geomCdf_le_one : geomCdf r d x ≤ 1 := measureReal_le_one

lemma geomCdf_mono {y : ℝ} (h : x ≤ y) : geomCdf r d x ≤ geomCdf r d y :=
  measureReal_mono fun _ hn ↦ le_trans hn h

lemma geomCdf_zero (hr0 : 0 < r) (hd : 0 < d) : geomCdf r d 0 = 0 := by
  have : {n : ℕ | d * (r : ℝ) ^ n ≤ 0} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact mul_pos hd (pow_pos (by exact_mod_cast hr0) n)
  rw [geomCdf, this, measureReal_empty]

lemma pow_le_geomCdf (hr : r < 1) (hd : 0 < d) {n : ℕ} (h : d * (r : ℝ) ^ n ≤ x) :
    (r : ℝ) ^ n ≤ geomCdf r d x := by
  rw [← geom_Ici hr n]
  refine measureReal_mono fun m hm ↦ le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r.2.1 r.2.2 hm) hd.le

/-- `min x d ≤ (d / r) F(x)`. -/
lemma geom_gain (hr0 : 0 < r) (hr : r < 1) (hd : 0 < d) (hx : 0 ≤ x) :
    min x d ≤ d / r * geomCdf r d x := by
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hdr : d ≤ d / r := by
    rw [le_div_iff₀ hr0']; exact mul_le_of_le_one_right hd.le r.2.2
  rcases hx.eq_or_lt with rfl | hx0
  · rw [min_eq_left hd.le]; exact mul_nonneg (div_pos hd hr0').le geomCdf_nonneg
  rcases le_or_gt d x with h | h
  · have h1 : (1 : ℝ) ≤ geomCdf r d x := by
      simpa using pow_le_geomCdf (n := 0) hr hd (x := x) (by simpa using h)
    rw [min_eq_right h]
    exact hdr.trans (le_mul_of_one_le_right (div_pos hd hr0').le h1)
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx0 hd)
      ((div_le_one hd).2 h.le) hr0' (by exact_mod_cast hr)
    rw [min_eq_left h.le]
    have h1 := pow_le_geomCdf hr hd (n := n + 1) (x := x)
      (by rw [lt_div_iff₀ hd] at hn; linarith)
    have h2 : x ≤ d * (r : ℝ) ^ n := by rw [div_le_iff₀ hd] at hn'; linarith
    calc x ≤ d / r * (r : ℝ) ^ (n + 1) := by rw [pow_succ]; field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_pos hd hr0').le

/-- `ℙ(d r ^ N = x) ≤ (1 - r) F(x)`. -/
lemma geom_hit (hr0 : 0 < r) (hr : r < 1) (hd : 0 < d) :
    (geom r).real {n | d * (r : ℝ) ^ n = x} ≤ (1 - r) * geomCdf r d x := by
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  rcases {n : ℕ | d * (r : ℝ) ^ n = x}.eq_empty_or_nonempty with h | ⟨n, hn⟩
  · rw [h, measureReal_empty]; exact mul_nonneg (by linarith) geomCdf_nonneg
  · have h1 : {n : ℕ | d * (r : ℝ) ^ n = x} = {n} := by
      ext m
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ hn⟩
      exact pow_right_injective₀ hr0' hr'.ne (mul_left_cancel₀ hd.ne' (hm.trans hn.symm))
    rw [h1, geom_singleton hr]
    exact mul_le_mul_of_nonneg_left (pow_le_geomCdf hr hd (le_of_eq hn)) (by linarith)

end Geom

instance instMeasurableSpaceOptionNat : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ ↦ trivial⟩

/-- With probability `ξ` the state is `none`, and otherwise it is a number with the geometric
distribution. -/
def mixture (ξ : unitInterval) (r : unitInterval) : Measure (Option ℕ) :=
  ENNReal.ofReal ξ • Measure.dirac none + ENNReal.ofReal (1 - ξ) • (geom r).map some

instance (ξ r : unitInterval) : IsProbabilityMeasure (mixture ξ r) := by
  have : IsProbabilityMeasure ((geom r).map (some : ℕ → Option ℕ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  refine ⟨?_⟩
  simp only [mixture, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add ξ.2.1 (sub_nonneg.2 ξ.2.2)]; simp

lemma integral_mixture (ξ r : unitInterval) {f : Option ℕ → ℝ} {C : ℝ} (hf : ∀ o, |f o| ≤ C) :
    ∫ o, f o ∂(mixture ξ r) = ξ * f none + (1 - ξ) * ∫ n, f (some n) ∂(geom r) := by
  have hm : Measurable f := measurable_of_countable f
  have : IsProbabilityMeasure ((geom r).map (some : ℕ → Option ℕ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have hi : ∀ (ν : Measure (Option ℕ)) [IsFiniteMeasure ν], Integrable f ν := fun ν _ ↦
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hf)
  rw [mixture, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal ξ.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 ξ.2.2)]
  simp

/-! ### The decision problem of a single firm -/

namespace View

variable {g : Good} {Obs : Type*} [MeasurableSpace Obs] {V : View g (Option ℕ) Obs} {β : ℝ}

/-- The clearing price in each state. -/
def geomPrice (r : unitInterval) (p d Δ : ℝ) : Option ℕ → ℝ
  | none => p + Δ
  | some n => p + d * (r : ℝ) ^ n

variable {r ξ : unitInterval} {p d Δ ℓ : ℝ}

lemma lt_geomPrice (hr0 : 0 < r) (hd : 0 < d) (hΔ : 0 < Δ) (o : Option ℕ) :
    p < geomPrice r p d Δ o := by
  rcases o with _ | n
  · simpa [geomPrice] using hΔ
  · simpa [geomPrice] using mul_pos hd (pow_pos (show (0 : ℝ) < r by exact_mod_cast hr0) n)

lemma geomPrice_le (hd : 0 < d) (hdΔ : d ≤ Δ) (o : Option ℕ) :
    geomPrice r p d Δ o ≤ p + Δ := by
  rcases o with _ | n
  · exact le_rfl
  · have : d * (r : ℝ) ^ n ≤ d := mul_le_of_le_one_right hd.le (pow_le_one₀ r.2.1 r.2.2)
    simp only [geomPrice]; linarith

/-- The largest increase `max_{s < n} (a_s - p)⁺` over `p` among the first `n` asks, if the firm
sells its unit and turns customers away each time. This is what happens in the state `none`, in
which the clearing price is highest, up to the first ask that is not below it. -/
def tests (V : View g (Option ℕ) Obs) (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (tests V ψ h p n) (ψ (V.path ψ none h n) - p)

lemma tests_nonneg (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) :
    0 ≤ tests V ψ h p n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- Before the first crossing, the history is the same as in the state `none`. -/
lemma path_eq_of_tests_lt (hd : 0 < d) (hdΔ : d ≤ Δ)
    (hsee : ∀ t, ∀ z ∈ g.A, ℓ ≤ z → ∀ o o', z < geomPrice r p d Δ o → z < geomPrice r p d Δ o' →
      V.see t z o = V.see t z o')
    (ψ : PricingRule g Obs) (hψ : ∀ l, ℓ ≤ ψ l) (h : List (ℝ × Obs)) {o : Option ℕ} {n : ℕ}
    (hn : p + tests V ψ h p n < geomPrice r p d Δ o) :
    V.path ψ o h n = V.path ψ none h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : ψ (V.path ψ none h n) - p ≤ tests V ψ h p (n + 1) := le_max_right _ _
    have h2 : tests V ψ h p n ≤ tests V ψ h p (n + 1) := le_max_left _ _
    have h3 : ψ (V.path ψ none h n) < geomPrice r p d Δ o := by linarith
    rw [path_succ, path_succ, ih (by linarith),
      hsee _ _ (ψ.mem _) (hψ _) o none h3 (h3.trans_le (geomPrice_le hd hdΔ o))]

/-- The gain in a period, compared with asking `p`. The second term on the right is the lost sale at
the first crossing, unless the firm asks exactly the clearing price. -/
lemma gain_le (hkp : g.k ≤ p) (hr0 : 0 < r) (hd : 0 < d) (hdΔ : d ≤ Δ)
    (hsold : ∀ t, ∀ z ∈ g.A, ∀ o, V.sold t z o = if z ≤ geomPrice r p d Δ o then 1 else 0)
    (hsee : ∀ t, ∀ z ∈ g.A, ℓ ≤ z → ∀ o o', z < geomPrice r p d Δ o → z < geomPrice r p d Δ o' →
      V.see t z o = V.see t z o')
    (ψ : PricingRule g Obs) (hψ : ∀ l, ℓ ≤ ψ l) (h : List (ℝ × Obs)) (o : Option ℕ) (n : ℕ) :
    V.laterProfit ψ h n o - (p - g.k) ≤
      min (tests V ψ h p (n + 1)) (geomPrice r p d Δ o - p) -
        (p - g.k) * ((if geomPrice r p d Δ o - p ≤ tests V ψ h p (n + 1) then 1 else 0) -
          (if geomPrice r p d Δ o - p ≤ tests V ψ h p n then 1 else 0)) +
        (p - g.k) * (if geomPrice r p d Δ o - p = ψ (V.path ψ none h n) - p then 1 else 0) := by
  set Y := geomPrice r p d Δ o with hY
  set a := ψ (V.path ψ none h n) with ha
  have hpY : p < Y := lt_geomPrice hr0 hd (hd.trans_le hdΔ) o
  have hsucc : tests V ψ h p (n + 1) = max (tests V ψ h p n) (a - p) := rfl
  have hm := tests_nonneg (V := V) (p := p) ψ h n
  have hm1 : tests V ψ h p n ≤ tests V ψ h p (n + 1) := le_max_left _ _
  have ham : a - p ≤ tests V ψ h p (n + 1) := le_max_right _ _
  have hprof : ∀ z, V.profit (h.length + n) (ψ z) o =
      (ψ z - g.k) * (if ψ z ≤ Y then 1 else 0) := fun z ↦ by
    rw [profit_eq, hsold _ _ (ψ.mem _)]
  have hle : V.laterProfit ψ h n o ≤ Y - g.k := by
    simp only [laterProfit_eq]; rw [hprof]
    split_ifs with h1
    · linarith
    · linarith
  have hK : 0 ≤ (p - g.k) * (if Y - p = a - p then (1 : ℝ) else 0) :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  by_cases h1 : Y - p ≤ tests V ψ h p n
  · -- after the first crossing
    rw [ite_eq_left h1, ite_eq_left (h1.trans hm1), min_eq_right (h1.trans hm1)]
    linarith
  · rw [ite_eq_right h1]
    have hpath : V.path ψ o h n = V.path ψ none h n :=
      path_eq_of_tests_lt hd hdΔ hsee ψ hψ h (by rw [← hY]; linarith [not_le.1 h1])
    have hnow : V.laterProfit ψ h n o = (a - g.k) * (if a ≤ Y then 1 else 0) := by
      simp only [laterProfit_eq]; rw [hpath, hprof]
    by_cases h2 : Y - p ≤ tests V ψ h p (n + 1)
    · -- the first crossing
      rw [ite_eq_left h2, min_eq_right h2, hnow]
      have h3 : Y ≤ a := by
        rcases le_max_iff.1 (hsucc ▸ h2) with h4 | h4
        · exact absurd h4 h1
        · linarith
      rcases h3.eq_or_lt with h4 | h4
      · rw [ite_eq_left h4.ge, ite_eq_left (by rw [h4])]; linarith
      · rw [ite_eq_right (not_le.2 h4), ite_eq_right (by intro h5; linarith)]; linarith
    · -- before the first crossing
      rw [ite_eq_right h2, hnow]
      have h3 := not_le.1 h2
      rw [ite_eq_left (by linarith), min_eq_left h3.le]
      linarith

lemma integral_sets {ν : Measure ℕ} [IsProbabilityMeasure ν] (c K : ℝ) (A B C : Set ℕ) :
    ∫ i, (c - K * (A.indicator (fun _ ↦ 1) i - B.indicator (fun _ ↦ 1) i) +
      K * C.indicator (fun _ ↦ 1) i) ∂ν = c - K * (ν.real A - ν.real B) + K * ν.real C := by
  have hind : ∀ s : Set ℕ, Integrable (s.indicator fun _ ↦ (1 : ℝ)) ν := fun s ↦
    (integrable_const _).indicator (MeasurableSet.of_discrete)
  have hval : ∀ s : Set ℕ, ∫ i, s.indicator (fun _ ↦ (1 : ℝ)) i ∂ν = ν.real s := fun s ↦ by
    rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  have h1 : Integrable (fun i ↦ K * (A.indicator (fun _ ↦ (1 : ℝ)) i -
      B.indicator (fun _ ↦ (1 : ℝ)) i)) ν := ((hind A).sub (hind B)).const_mul K
  have h2 : Integrable (fun i ↦ c - K * (A.indicator (fun _ ↦ (1 : ℝ)) i -
      B.indicator (fun _ ↦ (1 : ℝ)) i)) ν := (integrable_const c).sub h1
  rw [integral_add h2 ((hind C).const_mul K), integral_sub (integrable_const c) h1,
    integral_const_mul, integral_const_mul, integral_sub (hind A) (hind B), hval, hval, hval]
  simp

/-- Appendix B.2 for a single firm: no rule that never asks less than `ℓ` earns more than always
asking `p` does. The firm sells and sees the same in all states in which its ask is below the
clearing price, provided that the ask is at least `ℓ`. -/
theorem integral_payoff_geom_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hkp : g.k ≤ p) (hr0 : 0 < r) (hr1 : r < 1) (hd : 0 < d) (hdΔ : d ≤ Δ)
    (hC : (1 - ξ) * (d / r - (r - β) * (p - g.k)) + ξ * (Δ / r) ≤ 0)
    (hsold : ∀ t, ∀ z ∈ g.A, ∀ o, V.sold t z o = if z ≤ geomPrice r p d Δ o then 1 else 0)
    (hsee : ∀ t, ∀ z ∈ g.A, ℓ ≤ z → ∀ o o', z < geomPrice r p d Δ o → z < geomPrice r p d Δ o' →
      V.see t z o = V.see t z o') (ψ : PricingRule g Obs) (hψ : ∀ l, ℓ ≤ ψ l)
    (h : List (ℝ × Obs)) :
    ∫ o, V.payoff β ψ h o ∂(mixture ξ r) ≤ (p - g.k) / (1 - β) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hK : 0 ≤ p - g.k := sub_nonneg.2 hkp
  have hξ0 : (0 : ℝ) ≤ ξ := ξ.2.1
  have hξ1 : (0 : ℝ) ≤ 1 - ξ := sub_nonneg.2 ξ.2.2
  have hΔ : 0 < Δ := hd.trans_le hdΔ
  rw [integral_payoff hβ0 hβ1]
  -- the expected gain in a period
  set m := tests V ψ h p with hm
  have hm0 : ∀ n, 0 ≤ m n := tests_nonneg ψ h
  set F : ℕ → ℝ := fun n ↦ geomCdf r d (m n) with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n ↦ geomCdf_nonneg
  have hgain := gain_le (r := r) (Δ := Δ) hkp hr0 hd hdΔ hsold hsee ψ hψ h
  have hsome : ∀ n, ∫ i, V.laterProfit ψ h n (some i) ∂(geom r) - (p - g.k) ≤
      d / r * F (n + 1) - (p - g.k) * (F (n + 1) - F n) + (p - g.k) * ((1 - r) * F (n + 1)) := by
    intro n
    have hmeas : ∀ f : ℕ → ℝ, Measurable f := fun f ↦ measurable_of_countable f
    have hind : ∀ s : Set ℕ, Integrable (s.indicator fun _ ↦ (1 : ℝ)) (geom r) := fun s ↦
      (integrable_const _).indicator (MeasurableSet.of_discrete)
    have hint : Integrable (fun i ↦ V.laterProfit ψ h n (some i)) (geom r) :=
      integrable_of_bdd (hmeas _) (fun i ↦ laterProfit_nonneg _ _ _ _)
        (fun i ↦ laterProfit_le _ _ _ _)
    set a := ψ (V.path ψ none h n) - p with ha
    have hstep : ∀ i : ℕ, V.laterProfit ψ h n (some i) - (p - g.k) ≤
        min (m (n + 1)) d -
          (p - g.k) * ({i | d * (r : ℝ) ^ i ≤ m (n + 1)}.indicator (fun _ ↦ 1) i -
            {i | d * (r : ℝ) ^ i ≤ m n}.indicator (fun _ ↦ 1) i) +
          (p - g.k) * {i | d * (r : ℝ) ^ i = a}.indicator (fun _ ↦ 1) i := by
      intro i
      have h1 := hgain (some i) n
      simp only [geomPrice, add_sub_cancel_left] at h1
      have h2 : min (m (n + 1)) (d * (r : ℝ) ^ i) ≤ min (m (n + 1)) d :=
        min_le_min_left _ (mul_le_of_le_one_right hd.le (pow_le_one₀ r.2.1 r.2.2))
      simp only [indicator_apply, mem_ofPred_eq]
      linarith
    have h1 := integral_mono (hint.sub (integrable_const (p - g.k)))
      (((integrable_const _).sub (((hind _).sub (hind _)).const_mul _)).add ((hind _).const_mul _))
      hstep
    simp only [Pi.sub_apply, Pi.add_apply] at h1
    rw [integral_sub hint (integrable_const _), integral_sets] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := geom_gain hr0 hr1 hd (hm0 (n + 1))
    have h3 : (geom r).real {i | d * (r : ℝ) ^ i = a} ≤ (1 - r) * F (n + 1) := by
      refine (geom_hit hr0 hr1 hd).trans (mul_le_mul_of_nonneg_left (geomCdf_mono ?_)
        (by linarith))
      exact le_max_right _ _
    have h4 := mul_le_mul_of_nonneg_left h3 hK
    simp only [hF, geomCdf] at h2 h4 ⊢
    linarith
  have hnone : ∀ n, V.laterProfit ψ h n none - (p - g.k) ≤ Δ / r * F (n + 1) := by
    intro n
    have h1 := hgain none n
    simp only [geomPrice, add_sub_cancel_left] at h1
    -- before the first crossing the gain is at most `m`, and it is never more than `Δ`
    have h2 : min (m (n + 1)) Δ ≤ Δ / d * min (m (n + 1)) d := by
      have h3 : 1 ≤ Δ / d := (one_le_div hd).2 hdΔ
      rw [mul_min_of_nonneg _ _ (by positivity), div_mul_cancel₀ _ hd.ne']
      exact min_le_min_right _ (le_mul_of_one_le_left (hm0 _) h3)
    have h3 := geom_gain hr0 hr1 hd (hm0 (n + 1))
    have h4 : Δ / d * min (m (n + 1)) d ≤ Δ / r * F (n + 1) := by
      calc _ ≤ Δ / d * (d / r * F (n + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
    refine le_trans ?_ (h2.trans h4)
    -- the lost sale at the first crossing outweighs an exact hit
    have h5 : V.laterProfit ψ h n none ≤ p + Δ - g.k := by
      simp only [laterProfit_eq]; rw [profit_eq, hsold _ _ (ψ.mem _)]
      split_ifs with h6
      · simp only [geomPrice] at h6; linarith
      · linarith
    have h7 : V.laterProfit ψ h n none ≤ p + m (n + 1) - g.k := by
      have h8 : ψ (V.path ψ none h n) - p ≤ m (n + 1) := le_max_right _ _
      have h9 := profit_le_sub (V := V) (ψ.mem (V.path ψ none h n)) (h.length + n) none
      simp only [laterProfit_eq]; linarith
    rw [le_min_iff]; constructor <;> linarith
  -- a bound for the value of the future
  set u : ℕ → ℝ := fun n ↦ ∫ o, V.laterProfit ψ h n o ∂(mixture ξ r) with hu
  have hu_eq : ∀ n, u n = ξ * V.laterProfit ψ h n none +
      (1 - ξ) * ∫ i, V.laterProfit ψ h n (some i) ∂(geom r) := fun n ↦
    integral_mixture ξ r (C := g.V) fun o ↦ by
      rw [abs_of_nonneg (laterProfit_nonneg _ _ _ _)]; exact laterProfit_le _ _ _ _
  set W : ℕ → ℝ := fun n ↦ (p - g.k) / (1 - β) + (1 - ξ) * (p - g.k) * F n with hW
  have hW0 : W 0 = (p - g.k) / (1 - β) := by
    simp only [hW, hF, hm, tests, geomCdf_zero hr0 hd, mul_zero, add_zero]
  rw [← hW0]
  refine tsum_le_of_potential hβ0 (fun n ↦ integral_nonneg fun o ↦ laterProfit_nonneg _ _ _ _)
    (fun n ↦ add_nonneg (div_nonneg hK hβ.le) (mul_nonneg (mul_nonneg hξ1 hK) (hF0 n))) fun n ↦ ?_
  change u n + β * W (n + 1) ≤ W n
  have e1 := mul_le_mul_of_nonneg_left (hnone n) hξ0
  have e2 := mul_le_mul_of_nonneg_left (hsome n) hξ1
  have e3 := mul_nonpos_of_nonpos_of_nonneg hC (hF0 (n + 1))
  have e4 : (p - g.k) / (1 - β) - β * ((p - g.k) / (1 - β)) = p - g.k := by field_simp
  rw [hu_eq]
  simp only [hW]
  linarith

/-! ### Asks that are too low to be worth trying -/

lemma drop_path (φ : PricingRule g Obs) (ω : Option ℕ) (h : List (ℝ × Obs)) (k m : ℕ) :
    (V.path φ ω h (k + m)).drop m = V.path φ ω h k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, path_succ, List.drop_succ_cons, ih]

open Classical in
/-- The rule that follows `ψ` until `ψ` asks less than `ℓ` for the first time, not counting the
first `N` periods, and asks `p` from then on. -/
def switchLow (ψ : PricingRule g Obs) (N : ℕ) (ℓ p : ℝ) (hp : p ∈ g.A) : PricingRule g Obs where
  toFun h := if (∃ m ≤ h.length, N ≤ h.length - m ∧ ψ (h.drop m) < ℓ) ∨ ψ h < ℓ then p else ψ h
  mem' h := by split_ifs <;> [exact hp; exact ψ.mem h]
  measurable' n := by
    have hid : HistMeas n fun f : Fin n → ℝ × Obs ↦ List.ofFn f := ⟨id, measurable_id, fun _ ↦ rfl⟩
    refine Measurable.ite ?_ measurable_const (hid.ask ψ)
    rw [ofPred_or]
    refine MeasurableSet.union ?_ (measurableSet_lt (hid.ask ψ) measurable_const)
    have : {f : Fin n → ℝ × Obs | ∃ m ≤ (List.ofFn f).length, N ≤ (List.ofFn f).length - m ∧
        ψ ((List.ofFn f).drop m) < ℓ} =
        ⋃ m ∈ {m | m ≤ n ∧ N ≤ n - m}, {f | ψ ((List.ofFn f).drop m) < ℓ} := by
      ext f; simp only [List.length_ofFn, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun m _ ↦
      measurableSet_lt ((RepeatedProblem.histMeas_drop hid m).ask ψ) measurable_const

lemma le_switchLow {ψ : PricingRule g Obs} {N : ℕ} {hp : p ∈ g.A} (hℓ : ℓ ≤ p)
    (l : List (ℝ × Obs)) : ℓ ≤ switchLow ψ N ℓ p hp l := by
  simp only [switchLow]
  split_ifs with h
  · exact hℓ
  · exact not_lt.1 fun h1 ↦ h (Or.inr h1)


/-- Switching to `p` for good instead of asking less than `ℓ` for the first time does not reduce
profits, whatever the state is, if an ask below `ℓ` costs more than one can ever gain by what one
learns. -/
lemma payoff_le_switchLow (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : p ∈ g.A) (hr0 : 0 < r) (hd : 0 < d)
    (hdΔ : d ≤ Δ)
    (hlow : ∀ z ∈ g.A, z < ℓ → z - g.k + β * Δ / (1 - β) ≤ p - g.k)
    (hsold : ∀ t, ∀ z ∈ g.A, ∀ o, V.sold t z o = if z ≤ geomPrice r p d Δ o then 1 else 0)
    (ψ : PricingRule g Obs) (h : List (ℝ × Obs)) (o : Option ℕ) :
    V.payoff β ψ h o ≤ V.payoff β (switchLow ψ h.length ℓ p hp) h o := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hΔ : 0 < Δ := hd.trans_le hdΔ
  have hK : 0 ≤ p - g.k := sub_nonneg.2 hp.1
  set χ := switchLow ψ h.length ℓ p hp with hχ
  -- the rule asks `p` if and only if there has been an ask below `ℓ`
  have happ : ∀ (φ : PricingRule g Obs) n, χ (V.path φ o h n) =
      if ∃ m ≤ n, ψ (V.path φ o h m) < ℓ then p else ψ (V.path φ o h n) := by
    intro φ n
    have h1 : ((∃ m ≤ (V.path φ o h n).length, h.length ≤ (V.path φ o h n).length - m ∧
        ψ ((V.path φ o h n).drop m) < ℓ) ∨ ψ (V.path φ o h n) < ℓ) ↔
        ∃ m ≤ n, ψ (V.path φ o h m) < ℓ := by
      rw [length_path]
      constructor
      · rintro (⟨m, h1, h2, h3⟩ | h2)
        · refine ⟨n - m, Nat.sub_le _ _, ?_⟩
          have h4 := drop_path (V := V) φ o h (n - m) m
          rw [Nat.sub_add_cancel (by omega)] at h4
          rwa [← h4]
        · exact ⟨n, le_rfl, h2⟩
      · rintro ⟨m, h2, h3⟩
        refine Or.inl ⟨n - m, by omega, by omega, ?_⟩
        have h4 := drop_path (V := V) φ o h m (n - m)
        rw [Nat.add_sub_cancel' h2] at h4
        rwa [h4]
    simp only [hχ, switchLow, h1]
  -- before the first ask below `ℓ`, the histories are the same
  have hpath : ∀ n, (∀ m < n, ¬ ψ (V.path ψ o h m) < ℓ) → V.path χ o h n = V.path ψ o h n := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro h1
      have h2 := ih fun m hm ↦ h1 m (hm.trans (Nat.lt_succ_self n))
      have h3 : χ (V.path χ o h n) = ψ (V.path ψ o h n) := by
        rw [h2, happ, ite_eq_right]
        rintro ⟨m, hm, h4⟩
        exact h1 m (Nat.lt_succ_of_le hm) h4
      rw [path_succ, path_succ, h3, h2]
  by_cases hlo : ∃ n, ψ (V.path ψ o h n) < ℓ
  swap
  · push Not at hlo
    rw [payoff_eq, payoff_eq]
    refine le_of_eq (tsum_congr fun n ↦ ?_)
    have h1 := hpath n fun m _ ↦ not_lt.2 (hlo m)
    simp only [laterProfit_eq]
    rw [h1, happ, ite_eq_right]
    rintro ⟨m, -, h4⟩
    exact not_lt.2 (hlo m) h4
  classical
  set N := Nat.find hlo with hN
  have hN1 : ψ (V.path ψ o h N) < ℓ := Nat.find_spec hlo
  have hN2 : ∀ m < N, ¬ ψ (V.path ψ o h m) < ℓ := fun m hm ↦ Nat.find_min hlo hm
  have hprof : ∀ t, ∀ z ∈ g.A, V.profit t z o =
      (z - g.k) * (if z ≤ geomPrice r p d Δ o then 1 else 0) :=
    fun t z hz ↦ by rw [profit_eq, hsold _ _ hz]
  have hpp : ∀ t, V.profit t p o = p - g.k := fun t ↦ by
    rw [hprof t p hp, ite_eq_left (lt_geomPrice hr0 hd hΔ o).le, mul_one]
  -- the highest profit of a period
  have hmax : ∀ n, V.laterProfit ψ h n o ≤ p + Δ - g.k := fun n ↦ by
    simp only [laterProfit_eq]
    rw [hprof _ _ (ψ.mem _)]
    have h1 := geomPrice_le (r := r) (p := p) hd hdΔ o
    split_ifs with h2 <;> linarith
  -- from the first ask below `ℓ` on, the modified rule asks `p`
  have hafter : ∀ n, N ≤ n → V.laterProfit χ h n o = p - g.k := by
    intro n hn
    simp only [laterProfit_eq]
    have h1 : ∃ m ≤ n, ψ (V.path χ o h m) < ℓ := ⟨N, hn, by rwa [hpath N hN2]⟩
    rw [happ, ite_eq_left h1, hpp]
  have hbefore : ∀ n < N, V.laterProfit χ h n o = V.laterProfit ψ h n o := by
    intro n hn
    simp only [laterProfit_eq]
    rw [hpath n fun m hm ↦ hN2 m (hm.trans hn), happ, ite_eq_right]
    rintro ⟨m, hm, h4⟩
    exact hN2 m (hm.trans_lt hn) h4
  -- the value of following the modified rule, up to the first ask below `ℓ`
  set u : ℕ → ℝ := fun n ↦ V.laterProfit χ h n o with hu
  have hsum : ∀ n, Summable fun i ↦ β ^ i * u (n + i) := fun n ↦ by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (pow_nonneg hβ0 i) (laterProfit_nonneg _ _ _ _))
      (fun i ↦ mul_le_mul_of_nonneg_left (laterProfit_le _ _ _ _) (pow_nonneg hβ0 i))
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right g.V)
  set U : ℕ → ℝ := fun n ↦ ∑' i, β ^ i * u (n + i) with hU
  have hU1 : ∀ n, U n = u n + β * U (n + 1) := fun n ↦ by
    simp only [hU]
    rw [(hsum n).tsum_eq_zero_add, pow_zero, one_mul, add_zero, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun i ↦ by rw [pow_succ, show n + (i + 1) = n + 1 + i by ring]; ring
  have hUN : U N = (p - g.k) / (1 - β) := by
    simp only [hU, hu]
    rw [tsum_congr fun i ↦ by rw [hafter (N + i) (Nat.le_add_right _ _)], tsum_mul_right,
      tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]
  have hU0 : V.payoff β χ h o = U 0 := by
    rw [payoff_eq]
    exact tsum_congr fun i ↦ by simp only [hu, zero_add]
  set W : ℕ → ℝ := fun n ↦ if n ≤ N then U n else (p + Δ - g.k) / (1 - β) with hW
  have hW0 : W 0 = U 0 := by simp [hW]
  rw [hU0, ← hW0, payoff_eq]
  refine tsum_le_of_potential hβ0 (fun n ↦ laterProfit_nonneg _ _ _ _) (fun n ↦ ?_) fun n ↦ ?_
  · simp only [hW]
    split_ifs
    · exact tsum_nonneg fun i ↦ mul_nonneg (pow_nonneg hβ0 i) (laterProfit_nonneg _ _ _ _)
    · exact div_nonneg (by linarith) hβ.le
  · rcases lt_trichotomy n N with h1 | h1 | h1
    · simp only [hW]
      rw [ite_eq_left h1.le, ite_eq_left (Nat.succ_le_of_lt h1), hU1 n, ← hbefore n h1]
    · simp only [hW]
      rw [ite_eq_left h1.le, ite_eq_right (by omega), h1, hUN]
      have h2 : V.laterProfit ψ h N o ≤ ψ (V.path ψ o h N) - g.k := profit_le_sub (ψ.mem _) _ _
      have h3 := hlow _ (ψ.mem (V.path ψ o h N)) hN1
      have h4 : (p - g.k) / (1 - β) - β * ((p + Δ - g.k) / (1 - β)) =
          p - g.k - β * Δ / (1 - β) := by field_simp; ring
      linarith
    · simp only [hW]
      rw [ite_eq_right (not_le.2 h1), ite_eq_right (by omega)]
      have h4 : (p + Δ - g.k) / (1 - β) - β * ((p + Δ - g.k) / (1 - β)) = p + Δ - g.k := by
        field_simp
      linarith [hmax n]

/-- Appendix B.2 for a single firm: always asking `p` is optimal. All that the firm sees at asks
from `ℓ` on is whether the clearing price is higher. Asks below `ℓ` may tell it anything, but they
are too expensive. -/
theorem isOptimal_const_geom_of_low (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : p ∈ g.A) (hr0 : 0 < r) (hr1 : r < 1) (hd : 0 < d) (hdΔ : d ≤ Δ) (hℓ : ℓ ≤ p)
    (hlow : ∀ z ∈ g.A, z < ℓ → z - g.k + β * Δ / (1 - β) ≤ p - g.k)
    (hC : (1 - ξ) * (d / r - (r - β) * (p - g.k)) + ξ * (Δ / r) ≤ 0)
    (hsold : ∀ t, ∀ z ∈ g.A, ∀ o, V.sold t z o = if z ≤ geomPrice r p d Δ o then 1 else 0)
    (hsee : ∀ t, ∀ z ∈ g.A, ℓ ≤ z → ∀ o o', z < geomPrice r p d Δ o → z < geomPrice r p d Δ o' →
      V.see t z o = V.see t z o') :
    V.IsOptimal (mixture ξ r) β (PricingRule.const p hp) := by
  have hΔ : 0 < Δ := hd.trans_le hdΔ
  have hpY := fun o ↦ lt_geomPrice (p := p) hr0 hd hΔ o
  rw [isOptimal_iff_setIntegral]
  intro h hh ψ
  -- the firm learns nothing by asking `p`
  have hhist : ∀ o o' t, V.hist (PricingRule.const p hp) o t =
      V.hist (PricingRule.const p hp) o' t := by
    intro o o' t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hist_succ, hist_succ, ih, PricingRule.const_apply, hsee t p hp hℓ o o' (hpY o) (hpY o')]
  have hE : V.event (PricingRule.const p hp) h = univ := by
    obtain ⟨o₀, ho₀⟩ : (V.event (PricingRule.const p hp) h).Nonempty := by
      by_contra hcon
      exact hh (by rw [not_nonempty_iff_eq_empty.1 hcon, measure_empty])
    refine eq_univ_of_forall fun o ↦ ?_
    change V.hist _ o _ = h
    rw [hhist o o₀]; exact ho₀
  rw [hE, Measure.restrict_univ]
  -- the rule earns `p - k` in every period
  have hconst : ∫ o, V.payoff β (PricingRule.const p hp) h o ∂(mixture ξ r) =
      (p - g.k) / (1 - β) := by
    have : ∀ o, V.payoff β (PricingRule.const p hp) h o = (p - g.k) / (1 - β) := by
      intro o
      have h1 : ∀ n, V.laterProfit (PricingRule.const p hp) h n o = p - g.k := fun n ↦ by
        simp only [laterProfit_eq]
        rw [PricingRule.const_apply, profit_eq, hsold _ _ hp, ite_eq_left (hpY o).le, mul_one]
      simp only [payoff_eq]
      simp only [h1]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]
    simp only [this, integral_const, probReal_univ, one_smul]
  rw [hconst]
  refine (integral_mono (integrable_payoff hβ0 hβ1 _ ψ h) (integrable_payoff hβ0 hβ1 _ _ h)
    fun o ↦ payoff_le_switchLow hβ0 hβ1 hp hr0 hd hdΔ hlow hsold ψ h o).trans ?_
  exact integral_payoff_geom_le hβ0 hβ1 hp.1 hr0 hr1 hd hdΔ hC hsold hsee _ (le_switchLow hℓ) h

/-- Appendix B.2 for a single firm: always asking `p` is optimal. -/
theorem isOptimal_const_geom (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : p ∈ g.A) (hr0 : 0 < r) (hr1 : r < 1) (hd : 0 < d) (hdΔ : d ≤ Δ)
    (hC : (1 - ξ) * (d / r - (r - β) * (p - g.k)) + ξ * (Δ / r) ≤ 0)
    (hsold : ∀ t, ∀ z ∈ g.A, ∀ o, V.sold t z o = if z ≤ geomPrice r p d Δ o then 1 else 0)
    (hsee : ∀ t, ∀ z ∈ g.A, ∀ o o', z < geomPrice r p d Δ o → z < geomPrice r p d Δ o' →
      V.see t z o = V.see t z o') :
    V.IsOptimal (mixture ξ r) β (PricingRule.const p hp) :=
  isOptimal_const_geom_of_low (ℓ := g.k) hβ0 hβ1 hp hr0 hr1 hd hdΔ hp.1
    (fun _ hz h ↦ absurd h (not_lt.2 hz.1)) hC hsold fun t z hz _ ↦ hsee t z hz


end View

/-! ### Countably many economies -/

namespace Economy

variable {J : Type*} {M : Market J} {Θ Θ' : Type*}

/-- The economies of two families taken together. -/
def sum (E : Economy M Θ) (E' : Economy M Θ') : Economy M (Θ ⊕ Θ') where
  v j P := Sum.elim (E.v j P) (E'.v j P)

instance [MeasurableSpace Θ] [MeasurableSpace Θ'] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass Θ'] : MeasurableSingletonClass (Θ ⊕ Θ') := ⟨by
  rintro (θ | θ)
  · rw [← image_singleton]; exact (measurableSet_singleton θ).inl_image
  · rw [← image_singleton]; exact (measurableSet_singleton θ).inr_image⟩

/-- The economies with the clearing prices `p_j + d_j r ^ n`, whatever posted prices are, and linear
demand curves. -/
def geomFamily (r : unitInterval) {p d : J → ℝ} (hpκ : ∀ j, M.k j + M.κ ≤ p j) (hd : ∀ j, 0 ≤ d j)
    (hA : ∀ j, p j + d j ≤ M.abar j) : Economy M ℕ where
  v j _ n := DemandCurve.linear (p j + d j * (r : ℝ) ^ n) M.b
    ⟨by have := mul_nonneg (hd j) (pow_nonneg r.2.1 n); change M.k j + M.κ ≤ _; linarith [hpκ j],
      by
        have := mul_le_of_le_one_right (hd j) (pow_le_one₀ r.2.1 r.2.2 (n := n))
        change _ ≤ M.abar j; linarith [hA j]⟩ ⟨le_rfl, M.b_le_B⟩

@[simp] lemma c_geomFamily {r : unitInterval} {p d : J → ℝ} {hpκ : ∀ j, M.k j + M.κ ≤ p j}
    {hd : ∀ j, 0 ≤ d j} {hA : ∀ j, p j + d j ≤ M.abar j} (j : J) (P : M.Posted) (n : ℕ) :
    (geomFamily r hpκ hd hA).c j P n = p j + d j * (r : ℝ) ^ n := by
  simp only [c, DemandCurve.clearing, geomFamily]
  exact DemandCurve.linear_one

section Stuck

variable [Fintype J] {E : Economy M Θ} {β : ℝ} {r ξ : unitInterval} {p d : J → ℝ} {θ : Θ}

/-- The economy `θ` for the state `none`, and an economy of the family `geomFamily` for all
others. -/
def geomState (θ : Θ) : Option ℕ → Θ ⊕ ℕ
  | none => Sum.inl θ
  | some n => Sum.inr n

variable {hpκ : ∀ j, M.k j + M.κ ≤ p j} {hd0 : ∀ j, 0 ≤ d j} {hA : ∀ j, p j + d j ≤ M.abar j}

omit [Fintype J] in
lemma cu_geomState (j : J) (o : Option ℕ) :
    (E.sum (geomFamily r hpκ hd0 hA)).cu p (geomState θ o) j =
      View.geomPrice r (p j) (d j) (E.cu p θ j - p j) o := by
  rcases o with _ | n
  · simp only [View.geomPrice, add_sub_cancel]; rfl
  · exact c_geomFamily (hpκ := hpκ) (hd := hd0) (hA := hA) j (M.uni p) n

omit [Fintype J] in
/-- There is excess demand at `p` in all economies that firms consider possible. -/
lemma Z_geomState_pos (hp : p ∈ M.A) (hr0 : 0 < r) (hd : ∀ j, 0 < d j)
    (hΔ : ∀ j, d j ≤ E.cu p θ j - p j) (j : J) (o : Option ℕ) :
    0 < (E.sum (geomFamily r hpκ hd0 hA)).Z j p (geomState θ o) := by
  rw [Z_pos_iff _ hp, cu_geomState]
  exact View.lt_geomPrice hr0 (hd j) ((hd j).trans_le (hΔ j)) o

omit [Fintype J] in
/-- Always asking `p` is optimal under the common prior. -/
lemma isOptimal_geomState [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : p ∈ M.A) (hr0 : 0 < r)
    (hr1 : r < 1)
    (hd : ∀ j, 0 < d j) (hΔ : ∀ j, d j ≤ E.cu p θ j - p j)
    (hC : ∀ j, (1 - ξ) * (d j / r - (r - β) * (p j - M.k j)) + ξ * ((E.cu p θ j - p j) / r) ≤ 0)
    (j : J) :
    ((M.view (X := Unit) ownCminus measurable_ownCminus j).comap
      (fun o ↦ (E.sum (geomFamily r hpκ hd0 hA)).truth j (noSignal j) (fun _ ↦ M.constAsks p hp)
        fun _ ↦ geomState θ o) (measurable_of_countable _)).IsOptimal
      (mixture ξ r) β (PricingRule.const (p j) (hp j)) := by
  cases nonempty_fintype J
  set E' := E.sum (geomFamily r hpκ hd0 hA) with hE'
  have hZ : ∀ o, 0 ≤ E'.Z j p (geomState θ o) := fun o ↦ (Z_geomState_pos hp hr0 hd hΔ j o).le
  have hsold : ∀ z o, E'.σ j z (M.uni p) (geomState θ o) =
      if z ≤ View.geomPrice r (p j) (d j) (E.cu p θ j - p j) o then 1 else 0 := fun z o ↦ by
    rw [E'.sales_uni_of_Z_nonneg hp (hZ o), hE', cu_geomState]
  have haway : ∀ z ∈ (M.good j).A, ∀ o, z < View.geomPrice r (p j) (d j) (E.cu p θ j - p j) o →
      0 < E'.q j z (M.uni p) (geomState θ o) := fun z hz o ho ↦ by
    refine (turnedAway_pos_iff _ _ hz).2 (lt_of_lt_of_eq ho ?_)
    have := (E'.uniform_sold hp (hZ o)).2.1
    rw [← cu_geomState (E := E) (θ := θ) (hpκ := hpκ) (hd0 := hd0) (hA := hA), ← hE']
    exact this.symm
  refine View.isOptimal_const_geom (Δ := E.cu p θ j - p j) hβ0 hβ1 (hp j) hr0 hr1 (hd j)
    (hΔ j) (hC j) ?_ ?_
  · intro t z _ o
    simp only [View.sold, View.comap, Market.view, truth, Market.posted_constAsks]
    exact hsold z o
  · intro t z hz o o' ho ho'
    simp only [View.comap, Market.view, truth, Market.posted_constAsks, ownCminus]
    refine congrArg (fun y ↦ ((M.uni p, ((), y)) : M.Obs Unit (ℝ × Prop))) (Prod.ext ?_ ?_)
    · have h1 := hsold z o
      have h2 := hsold z o'
      rw [ite_eq_left ho.le] at h1
      rw [ite_eq_left ho'.le] at h2
      exact h1.trans h2.symm
    · exact propext ⟨fun _ ↦ haway z hz o' ho', fun _ ↦ haway z hz o ho⟩

omit [Fintype J] in
/-- One small probability `ξ` of the economy `θ` works for all goods. -/
lemma exists_mixture [Finite J] (hneg : ∀ j, d j / r - (r - β) * (p j - M.k j) < 0) :
    ∃ ξ : unitInterval, 0 < ξ ∧ ξ < 1 ∧
      ∀ j, (1 - ξ) * (d j / r - (r - β) * (p j - M.k j)) + ξ * ((E.cu p θ j - p j) / r) ≤ 0 := by
  cases nonempty_fintype J
  have h1 : ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ j, (1 - ξ) * (d j / r - (r - β) * (p j - M.k j)) +
      ξ * ((E.cu p θ j - p j) / r) < 0 := by
    refine eventually_all.2 fun j ↦ ?_
    have hc : Continuous fun ξ : ℝ ↦ (1 - ξ) * (d j / r - (r - β) * (p j - M.k j)) +
      ξ * ((E.cu p θ j - p j) / r) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const
      (by simpa using hneg j)
  obtain ⟨ξ, hξ, hξ0, hξ1⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨⟨ξ, hξ0.le, hξ1.le⟩, hξ0, hξ1, fun j ↦ (hξ j).le⟩

end Stuck

variable [Fintype J] {E : Economy M Θ} {β : ℝ}

omit [Fintype J] in
/-- **Theorem 4(ii), common prior.** Begin with strict shortages in every market at feasible
prices with margins of at least `κ`. Enlarge the state space by countably many permanent
alternatives. For each discount factor the prior can put positive mass on the given state and
support constant asks at these prices in Nash equilibrium under (C⁻). Every possible state has
strict shortages at these asks. -/
theorem exists_prior_stuck [Finite J] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ : Θ} {p : J → ℝ} (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j)
    (hZ : ∀ j, 0 < E.Z j p θ) :
    ∃ (E₁ : Economy M ℕ) (μ : Measure (Θ ⊕ ℕ)), IsProbabilityMeasure μ ∧ μ {Sum.inl θ} ≠ 0 ∧
      μ (insert (Sum.inl θ) (range Sum.inr))ᶜ = 0 ∧
      (∀ θ' ∈ insert (Sum.inl θ) (range Sum.inr), ∀ j, 0 < (E.sum E₁).Z j p θ') ∧
      (E.sum E₁).IsNash ownCminus measurable_ownCminus noSignal (μ.map fun θ' _ ↦ θ') β
        (constRules p hp) (fun _ _ ↦ M.constAsks p hp) := by
  cases nonempty_fintype J
  have hc : ∀ j, p j < E.cu p θ j := fun j ↦ (E.Z_pos_iff hp).1 (hZ j)
  have hkp : ∀ j, 0 < p j - M.k j := fun j ↦ by
    have := hpκ j; have := M.κ_pos; linarith
  -- the parameters
  obtain ⟨r', hr0', hr1'⟩ := exists_between hβ1
  have hr0 : 0 < r' := hβ0.trans_lt hr0'
  set r : unitInterval := ⟨r', hr0.le, hr1'.le⟩ with hr
  set d : J → ℝ := fun j ↦ min (E.cu p θ j - p j) (r' * (r' - β) * (p j - M.k j)) / 2 with hd
  have hrβ : 0 < r' * (r' - β) := mul_pos hr0 (sub_pos.2 hr0')
  have hdpos : ∀ j, 0 < d j := fun j ↦
    half_pos (lt_min (sub_pos.2 (hc j)) (mul_pos hrβ (hkp j)))
  have hdΔ : ∀ j, d j ≤ E.cu p θ j - p j := fun j ↦
    (half_le_self (lt_min (sub_pos.2 (hc j)) (mul_pos hrβ (hkp j))).le).trans (min_le_left _ _)
  have hneg : ∀ j, d j / (r : ℝ) - ((r : ℝ) - β) * (p j - M.k j) < 0 := fun j ↦ by
    have h1 : d j < r' * (r' - β) * (p j - M.k j) :=
      (half_lt_self (lt_min (sub_pos.2 (hc j)) (mul_pos hrβ (hkp j)))).trans_le (min_le_right _ _)
    rw [sub_neg, div_lt_iff₀ (show (0 : ℝ) < r from hr0)]
    calc d j < r' * (r' - β) * (p j - M.k j) := h1
      _ = _ := by simp only [hr]; ring
  have hA : ∀ j, p j + d j ≤ M.abar j := fun j ↦ by
    have h1 : E.cu p θ j ≤ M.abar j := (E.cu_mem_A p θ j).2
    linarith [hdΔ j]
  obtain ⟨ξ, hξ0, hξ1, hC⟩ := exists_mixture (E := E) (θ := θ) (β := β) (r := r) hneg
  set E₁ : Economy M ℕ := geomFamily r hpκ (fun j ↦ (hdpos j).le) hA with hE₁
  -- the prior
  have hg : Measurable (geomState θ : Option ℕ → Θ ⊕ ℕ) := measurable_of_countable _
  have hrange : ∀ o : Option ℕ, geomState θ o ∈ insert (Sum.inl θ) (range Sum.inr) := by
    rintro (_ | n)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_range_self n)
  have hZ' : ∀ j o, 0 < (E.sum E₁).Z j p (geomState θ o) := fun j o ↦
    Z_geomState_pos hp hr0 hdpos hdΔ j o
  refine ⟨E₁, (mixture ξ r).map (geomState θ),
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : mixture ξ r {none} = 0 := measure_mono_null (fun o ho ↦ by
      rw [mem_singleton_iff.1 ho]; rfl) (le_antisymm ((Measure.le_map_apply hg.aemeasurable _).trans
        h0.le) zero_le)
    simp only [mixture, add_apply, smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at h1
    rcases h1.1 with h2 | h2
    · exact absurd (ENNReal.ofReal_eq_zero.1 h2) (not_le.2 hξ0)
    · simp at h2
  · have hcount : (insert (Sum.inl θ) (range Sum.inr) : Set (Θ ⊕ ℕ)).Countable :=
      (countable_range _).insert _
    rw [Measure.map_apply hg hcount.measurableSet.compl]
    convert measure_empty (μ := mixture ξ r)
    exact eq_empty_of_forall_notMem fun o ho ↦ ho (hrange o)
  · rintro _ (rfl | ⟨n, rfl⟩) j
    · exact hZ' j none
    · exact hZ' j (some n)
  · have hconst : Measurable fun (θ' : Θ ⊕ ℕ) (_ : ℕ) ↦ θ' :=
      measurable_pi_iff.2 fun _ ↦ measurable_id
    rw [Measure.map_map hconst hg]
    refine isNash_of_countable hβ0 hβ1 (Eventually.of_forall fun η t j ↦
      Eventually.of_forall fun i ↦ rfl) fun j i ↦ ?_
    exact isOptimal_geomState hβ0 hβ1 hp hr0 hr1' hdpos hdΔ hC j

omit [Fintype J] in
/-- **Theorem 4(ii), subjective beliefs.** At the specified prices all goods are in strict excess
demand and each margin is at least `κ`. For each discount factor, countably supported beliefs can
make constant asks optimal under (C⁻) while giving the true path positive mass. Sellers know that
the clearing price exceeds their ask at every date. -/
theorem exists_belief_stuck [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ : Θ} {p : J → ℝ}
    (hp : p ∈ M.A)
    (hpκ : ∀ j, M.k j + M.κ ≤ p j) (hZ : ∀ j, 0 < E.Z j p θ) :
    ∃ Q : ∀ j, Measure (ℕ → M.Cond j Unit), (∀ j, IsProbabilityMeasure (Q j)) ∧
      -- the asks follow the rules, and the truth has a positive probability
      E.Follows ownCminus measurable_ownCminus noSignal (constRules p hp) ⊤
        (fun _ ↦ M.constAsks p hp) (fun _ ↦ θ) ∧
      (∀ j, Q j {E.truth j (noSignal j) (fun _ ↦ M.constAsks p hp) fun _ ↦ θ} ≠ 0) ∧
      -- the rules are optimal
      (∀ j i, (M.view ownCminus measurable_ownCminus j).IsOptimal (Q j) β
        (constRules (X := fun _ ↦ Unit) p hp j i)) ∧
      -- customers are turned away in every period, and firms are certain that their price is too
      -- low
      (∀ j, 0 < E.q j (p j) (M.uni p) θ) ∧
      (∀ j, ∃ S : Set (ℕ → M.Cond j Unit), S.Countable ∧ Q j Sᶜ = 0 ∧
        ∀ ω ∈ S, ∀ t, (ω t).1 = M.uni p ∧ p j < (ω t).2.1.clearing) := by
  cases nonempty_fintype J
  let : MeasurableSpace Θ := ⊤
  have : MeasurableSingletonClass Θ := ⟨fun _ ↦ trivial⟩
  obtain ⟨E₁, μ, hμ, hμθ, hsupp, hZ', hnash⟩ := exists_prior_stuck hβ0 hβ1 hp hpκ hZ
  have hconst : Measurable fun (θ' : Θ ⊕ ℕ) (_ : ℕ) ↦ θ' :=
    measurable_pi_iff.2 fun _ ↦ measurable_id
  have : IsProbabilityMeasure (μ.map fun (θ' : Θ ⊕ ℕ) (_ : ℕ) ↦ θ') :=
    (Measure.isProbabilityMeasure_map_iff hconst.aemeasurable).2 inferInstance
  refine ⟨fun j ↦ (E.sum E₁).belief noSignal (μ.map fun θ' _ ↦ θ') (fun _ _ ↦ M.constAsks p hp) j,
    fun j ↦ hnash.isProbabilityMeasure_belief j,
    fun t j ↦ Eventually.of_forall fun i ↦ rfl, fun j h0 ↦ hμθ ?_,
    fun j i ↦ hnash.optimal j i, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 := hnash.le_belief (fun _ ↦ Sum.inl θ) j
    have h2 : μ {Sum.inl θ} ≤ (μ.map fun (θ' : Θ ⊕ ℕ) (_ : ℕ) ↦ θ') {fun _ ↦ Sum.inl θ} :=
      (measure_mono fun θ' hθ' ↦ by rw [mem_singleton_iff.1 hθ']; rfl).trans
        (Measure.le_map_apply hconst.aemeasurable _)
    exact le_antisymm ((h2.trans h1).trans h0.le) zero_le
  · rw [(E.uniform_outcome hp θ j).2]; exact lt_max_of_lt_left (hZ j)
  · set f : Θ ⊕ ℕ → ℕ → M.Cond j Unit := fun θ' ↦
      (E.sum E₁).truth j (noSignal j) (fun _ ↦ M.constAsks p hp) fun _ ↦ θ' with hf
    have hcount : (insert (Sum.inl θ) (range Sum.inr) : Set (Θ ⊕ ℕ)).Countable :=
      (countable_range _).insert _
    refine ⟨f '' insert (Sum.inl θ) (range Sum.inr), hcount.image f, ?_, ?_⟩
    · change (E.sum E₁).belief noSignal (μ.map fun θ' _ ↦ θ') (fun _ _ ↦ M.constAsks p hp) j _ = 0
      rw [belief_map hconst (hnash.aemeasurable_truth j), Measure.map_apply_of_aemeasurable (f := f)
        ((hnash.aemeasurable_truth j).comp_measurable hconst) (hcount.image f).measurableSet.compl]
      have hsub : f ⁻¹' (f '' insert (Sum.inl θ) (range Sum.inr))ᶜ ⊆
          (insert (Sum.inl θ) (range Sum.inr))ᶜ := by
        intro θ' hθ'
        rw [mem_compl_iff]
        exact fun hmem ↦ hθ' (mem_image_of_mem f hmem)
      exact measure_mono_null hsub hsupp
    · rintro _ ⟨θ', hθ', rfl⟩ t
      refine ⟨Market.posted_constAsks hp, ?_⟩
      have h1 := (Z_pos_iff _ hp).1 (hZ' θ' hθ' j)
      simp only [hf, truth, Market.posted_constAsks]
      exact h1

end Economy

end PostedPrices
