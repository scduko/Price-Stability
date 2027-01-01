/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional laws and predictions

General facts on conditional laws of real random variables, which Sections 4.4 and 4.5 use.

* `IsCondLaw μ R X ν`: the kernel `ν` is a conditional law of `X` given `R` under `μ`.
* `exists_isCondLaw_joint`: a family of random variables that depends measurably on a parameter `i`
  has conditional laws that are jointly measurable in `i` and in what one conditions on.
* `IsCondLaw.ae_expected_nonpos`: from inequalities between integrals over all events that `R`
  reveals to an inequality between conditional expectations, for payoffs that depend on whether a
  prediction `u(R)` of `X` is correct.
* `ae_of_forall_prediction`: what holds, for each measurable prediction, whenever it is correct,
  holds almost surely if the value that occurs has positive conditional probability. The reason is
  that the quantiles at rational probabilities enumerate the atoms of a law.
* `mul_integral_sq_le`, `mul_integral_le_of_zero_or_one`: lower bounds for the expected distance
  between two independent draws from the same law.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-! ### Conditional laws -/

/-- The kernel `ν` is a conditional law of `X` given `R` under `μ`. -/
def IsCondLaw (μ : Measure Ω) (R : Ω → α) (X : Ω → ℝ) (ν : Kernel α ℝ) : Prop :=
  μ.map R ⊗ₘ ν = μ.map fun ω ↦ (R ω, X ω)

lemma isCondLaw_condDistrib (μ : Measure Ω) [IsFiniteMeasure μ] {R : Ω → α} (hR : Measurable R)
    {X : Ω → ℝ} (hX : Measurable X) : IsCondLaw μ R X (condDistrib X R μ) :=
  compProd_map_condDistrib hR.aemeasurable hX.aemeasurable

/-- If `X` is independent of `R`, its conditional law is its distribution. -/
lemma IsCondLaw.ae_eq_of_indep {μ : Measure Ω}
    [IsFiniteMeasure μ] {R : Ω → α} {X : Ω → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (h : IsCondLaw μ R X ν) (hR : Measurable R) {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : μ.map (fun ω ↦ (R ω, X ω)) = (μ.map R).prod m) : ∀ᵐ ω ∂μ, ν (R ω) = m := by
  have h1 : μ.map R ⊗ₘ ν = μ.map R ⊗ₘ Kernel.const α m := by
    rw [Measure.compProd_const, ← hm]; exact h
  have h2 := Kernel.ae_eq_of_compProd_eq h1
  exact (ae_of_ae_map hR.aemeasurable h2).mono fun ω hω ↦ by rw [hω, Kernel.const_apply]

/-- Countable products of countably generated measurable spaces are countably generated. -/
lemma countablyGenerated_pi {ι : Type*} [Countable ι] {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    [∀ i, MeasurableSpace.CountablyGenerated (γ i)] :
    MeasurableSpace.CountablyGenerated (∀ i, γ i) := by
  refine ⟨⋃ i, preimage (fun f : ∀ i, γ i ↦ f i) '' MeasurableSpace.countableGeneratingSet (γ i),
    countable_iUnion fun i ↦ MeasurableSpace.countable_countableGeneratingSet.image _, ?_⟩
  rw [← MeasurableSpace.iSup_generateFrom]
  refine iSup_congr fun i ↦ ?_
  rw [← MeasurableSpace.comap_generateFrom, MeasurableSpace.generateFrom_countableGeneratingSet]

/-- Random variables that depend measurably on a parameter have jointly measurable conditional
laws. -/
theorem exists_isCondLaw_joint {I : Type*} [MeasurableSpace I] (l : Measure I)
    [IsProbabilityMeasure l]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [MeasurableSpace.CountablyGenerated α] {R : I → Ω → α}
    (hR : Measurable fun p : I × Ω ↦ R p.1 p.2) {X : I → Ω → ℝ}
    (hX : Measurable fun p : I × Ω ↦ X p.1 p.2) :
    ∃ ν : Kernel (I × α) ℝ, IsMarkovKernel ν ∧ ∀ᵐ i ∂l, IsCondLaw μ (R i) (X i)
    (Kernel.sectR ν i) := by
  have hIR : Measurable fun p : I × Ω ↦ (p.1, R p.1 p.2) := measurable_fst.prodMk hR
  set ν := condDistrib (fun p : I × Ω ↦ X p.1 p.2) (fun p ↦ (p.1, R p.1 p.2)) (l.prod μ) with hν
  refine ⟨ν, inferInstance, ?_⟩
  -- the laws of random variables that depend on `i` are kernels
  have key : ∀ {γ : Type _} [MeasurableSpace γ] {f : I × Ω → γ}, Measurable f →
      Measurable fun i ↦ μ.map fun ω ↦ f (i, ω) := by
    intro γ _ f hf
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have : (fun i ↦ (μ.map fun ω ↦ f (i, ω)) s) = fun i ↦ μ (Prod.mk i ⁻¹' (f ⁻¹' s)) := by
      funext i
      exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
    rw [this]
    exact measurable_measure_prodMk_left (hf hs)
  let κR : Kernel I α := ⟨fun i ↦ μ.map fun ω ↦ R i ω, key hR⟩
  let κ : Kernel I (α × ℝ) := ⟨fun i ↦ μ.map fun ω ↦ (R i ω, X i ω), key (hR.prodMk hX)⟩
  have : IsMarkovKernel κR := ⟨fun i ↦ (Measure.isProbabilityMeasure_map_iff
    (hR.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  have : IsMarkovKernel κ := ⟨fun i ↦ (Measure.isProbabilityMeasure_map_iff
    ((hR.prodMk hX).comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  have h1 : l ⊗ₘ κR = (l.prod μ).map fun p ↦ (p.1, R p.1 p.2) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hIR hs, Measure.prod_apply (hIR hs)]
    refine lintegral_congr fun i ↦ ?_
    exact Measure.map_apply (hR.comp measurable_prodMk_left) (measurable_prodMk_left hs)
  have h2 : l ⊗ₘ κ = (l.prod μ).map fun p ↦ (p.1, R p.1 p.2, X p.1 p.2) := by
    have h3 := measurable_fst.prodMk (hR.prodMk hX)
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply h3 hs, Measure.prod_apply (h3 hs)]
    refine lintegral_congr fun i ↦ ?_
    exact Measure.map_apply ((hR.prodMk hX).comp measurable_prodMk_left) (measurable_prodMk_left hs)
  have h3 : l ⊗ₘ (κR ⊗ₖ ν) = l ⊗ₘ κ := by
    rw [← Measure.compProd_assoc', h1, hν,
      compProd_map_condDistrib hIR.aemeasurable hX.aemeasurable,
        Measure.map_map (MeasurableEquiv.measurable _) (hIR.prodMk hX), h2]
    rfl
  filter_upwards [Kernel.ae_eq_of_compProd_eq h3] with i hi
  rw [Kernel.compProd_apply_eq_compProd_sectR] at hi
  exact hi

namespace IsCondLaw

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → α} {X : Ω → ℝ} {ν : Kernel α ℝ}
  [IsMarkovKernel ν]

lemma ae_iff (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X) {p : α → ℝ → Prop}
    (hp : MeasurableSet {x : α × ℝ | p x.1 x.2}) :
    (∀ᵐ ω ∂μ, p (R ω) (X ω)) ↔ ∀ᵐ ω ∂μ, ∀ᵐ x ∂ν (R ω), p (R ω) x := by
  have h1 := ae_map_iff (μ := μ) (hR.prodMk hX).aemeasurable hp
  rw [← h, Measure.ae_compProd_iff hp] at h1
  refine h1.symm.trans (ae_map_iff hR.aemeasurable ?_)
  have h2 : {a | ∀ᵐ x ∂ν a, p a x} = {a | ν a (Prod.mk a ⁻¹' {x : α × ℝ | p x.1 x.2}ᶜ) = 0} := by
    ext a; exact Iff.rfl
  rw [h2]
  exact Kernel.measurable_kernel_prodMk_left hp.compl (measurableSet_singleton 0)

lemma lintegral_eq (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X)
    {f : α × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (R ω, X ω) ∂μ = ∫⁻ ω, ∫⁻ x, f (R ω, x) ∂ν (R ω) ∂μ := by
  have h1 : ∫⁻ ω, f (R ω, X ω) ∂μ = ∫⁻ x, f x ∂(μ.map fun ω ↦ (R ω, X ω)) :=
    (lintegral_map hf (hR.prodMk hX)).symm
  rw [h1, ← h, Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' hR]

/-- Integrals over events that `R` reveals, by conditioning on `R`. -/
lemma setIntegral_eq (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X) {f : α × ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) {G : Set α} (hG : MeasurableSet G) :
    ∫ ω in R ⁻¹' G, f (R ω, X ω) ∂μ = ∫ a in G, ∫ x, f (a, x) ∂ν a ∂μ.map R := by
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have h1 : ∫ ω in R ⁻¹' G, f (R ω, X ω) ∂μ =
      ∫ x in G ×ˢ univ, f x ∂(μ.map fun ω ↦ (R ω, X ω)) := by
    rw [setIntegral_map (hG.prod MeasurableSet.univ) hf.aestronglyMeasurable
      (hR.prodMk hX).aemeasurable]
    congr 2
    ext ω; simp
  rw [h1, ← h, Measure.setIntegral_compProd hG MeasurableSet.univ]
  · simp only [Measure.restrict_univ]
  · exact (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hfC)).integrableOn

/-- If the integral of `f(R, X)` over `{R ∈ G}` is nonpositive for every measurable subset `G` of
`D`, its conditional expectation given `R` is nonpositive almost surely on `{R ∈ D}`. -/
lemma ae_integral_nonpos (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X)
    {f : α × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) {D : Set α}
    (hD : MeasurableSet D)
    (hint : ∀ G, MeasurableSet G → G ⊆ D → ∫ ω in R ⁻¹' G, f (R ω, X ω) ∂μ ≤ 0) :
    ∀ᵐ ω ∂μ, R ω ∈ D → ∫ x, f (R ω, x) ∂ν (R ω) ≤ 0 := by
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  set ψ : α → ℝ := fun a ↦ ∫ x, f (a, x) ∂ν a with hψ
  have mψ : Measurable ψ := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := ν)).measurable
  have hψC : ∀ a, |ψ a| ≤ C := fun a ↦ by
    have := norm_integral_le_of_norm_le_const (μ := ν a) (f := fun x ↦ f (a, x)) (C := C)
      (Eventually.of_forall fun x ↦ hfC (a, x))
    simpa [Real.norm_eq_abs] using this
  have iψ : Integrable ψ (μ.map R) :=
    Integrable.of_bound mψ.aestronglyMeasurable C (Eventually.of_forall hψC)
  set G := D ∩ {a | 0 < ψ a} with hG
  have mG : MeasurableSet G := hD.inter (measurableSet_lt measurable_const mψ)
  have h1 := hint G mG inter_subset_left
  rw [h.setIntegral_eq hR hX hf hfC mG] at h1
  have h2 : (μ.map R) G = 0 := by
    by_contra hcon
    have h3 := (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' mG).2 (Eventually.of_forall fun a ha ↦ ha.2.le)) iψ.integrableOn).2
      (lt_of_lt_of_le (pos_iff_ne_zero.2 hcon)
        (measure_mono fun a ha ↦ ⟨ne_of_gt ha.2, ha⟩))
    exact absurd h1 (not_le.2 h3)
  have h3 : ∀ᵐ a ∂μ.map R, a ∉ G := measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [ae_of_ae_map hR.aemeasurable h3] with ω h4 h5
  by_contra hcon
  exact h4 ⟨h5, not_le.1 hcon⟩

/-- **Payoff from a prediction.** Predicting `X = u(R)` pays `F(R)` if correct and `H(R)`
otherwise. If its integral over `{R ∈ G}` is nonpositive for every measurable subset `G` of `D`,
the conditional expected payoff given `R` is nonpositive almost surely on `{R ∈ D}`. -/
theorem ae_expected_nonpos (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X)
    {u F H : α → ℝ} (hu : Measurable u) (hF : Measurable F) (hH : Measurable H) {C : ℝ}
    (hFC : ∀ a, |F a| ≤ C) (hHC : ∀ a, |H a| ≤ C) {D : Set α} (hD : MeasurableSet D)
    (hint : ∀ G, MeasurableSet G → G ⊆ D →
      ∫ ω in R ⁻¹' G, (if X ω = u (R ω) then F (R ω) else H (R ω)) ∂μ ≤ 0) :
    ∀ᵐ ω ∂μ, R ω ∈ D → (ν (R ω)).real {u (R ω)} * F (R ω) +
      (1 - (ν (R ω)).real {u (R ω)}) * H (R ω) ≤ 0 := by
  have hf : Measurable fun x : α × ℝ ↦ if x.2 = u x.1 then F x.1 else H x.1 :=
    Measurable.ite (measurableSet_eq_fun measurable_snd (hu.comp measurable_fst))
      (hF.comp measurable_fst) (hH.comp measurable_fst)
  filter_upwards [h.ae_integral_nonpos hR hX hf (C := C)
    (fun x ↦ by split_ifs; exacts [hFC _, hHC _]) hD hint] with ω h1 h2
  refine le_of_eq_of_le ?_ (h1 h2)
  have h3 : (fun x ↦ if x = u (R ω) then F (R ω) else H (R ω)) =
      fun x ↦ H (R ω) + ({u (R ω)} : Set ℝ).indicator (fun _ ↦ F (R ω) - H (R ω)) x := by
    funext x
    by_cases hx : x = u (R ω)
    · rw [ite_eq_left hx, indicator_of_mem (by exact hx)]; ring
    · rw [ite_eq_right hx, indicator_of_notMem (by exact hx), add_zero]
  rw [h3,
    integral_add (integrable_const _) ((integrable_const _).indicator (measurableSet_singleton _)),
      integral_const, probReal_univ, one_smul, integral_indicator (measurableSet_singleton _),
    setIntegral_const, smul_eq_mul]
  ring

/-- If the probability of `X ∈ S` conditional on any event `{R ∈ G}` of positive probability is at
least `c`, then the conditional law of `X` given `R` assigns probability at least `c` to `S`
almost surely. -/
theorem ae_le_real (h : IsCondLaw μ R X ν) (hR : Measurable R) (hX : Measurable X) {S : Set ℝ}
    (hS : MeasurableSet S) {c : ℝ}
    (hint : ∀ G, MeasurableSet G → c * μ.real (R ⁻¹' G) ≤ μ.real (R ⁻¹' G ∩ X ⁻¹' S)) :
    ∀ᵐ ω ∂μ, c ≤ (ν (R ω)).real S := by
  have hf : Measurable fun x : α × ℝ ↦ c - S.indicator (fun _ ↦ (1 : ℝ)) x.2 :=
    measurable_const.sub ((measurable_const.indicator hS).comp measurable_snd)
  have h1 := h.ae_integral_nonpos hR hX hf (C := |c| + 1) (fun x ↦ ?_) MeasurableSet.univ
    fun G hG _ ↦ ?_
  · filter_upwards [h1] with ω h2
    have h3 := h2 (mem_univ _)
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hS), integral_const,
      probReal_univ, one_smul, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at h3
    linarith
  · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    by_cases hx : x.2 ∈ S
    · rw [indicator_of_mem hx, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  · have h2 := hint G hG
    have h3 : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ)) (X ω) = (X ⁻¹' S).indicator (fun _ ↦ 1) ω :=
      fun ω ↦ rfl
    simp only [h3]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hX hS)), integral_const,
      integral_indicator (hX hS), setIntegral_const, measureReal_restrict_apply (hX hS),
      measureReal_restrict_apply_univ, smul_eq_mul, smul_eq_mul, mul_one, inter_comm]
    linarith

end IsCondLaw

/-! ### The atoms of a kernel -/

/-- The `r`-quantile of the law `ν a`. -/
def kernelQuantile (ν : Kernel α ℝ) (r : ℝ) (a : α) : ℝ := sInf {x | r ≤ (ν a).real (Iic x)}

section Quantile

variable {ν : Kernel α ℝ} [IsMarkovKernel ν]

lemma kernelQuantile_lt_iff {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (a : α) (x : ℝ) :
    kernelQuantile ν r a < x ↔ ∃ y : ℚ, (y : ℝ) < x ∧ r ≤ (ν a).real (Iic (y : ℝ)) := by
  have hmono : Monotone fun x ↦ (ν a).real (Iic x) :=
    fun x y h ↦ measureReal_mono (Iic_subset_Iic.2 h)
  have hne : {x | r ≤ (ν a).real (Iic x)}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop (ν a)).eventually (lt_mem_nhds h1)).exists
    exact ⟨x, by rw [mem_ofPred_eq, ← cdf_eq_real]; exact hx.le⟩
  have hbdd : BddBelow {x | r ≤ (ν a).real (Iic x)} := by
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot (ν a)).eventually (gt_mem_nhds h0)).exists
    refine ⟨z, fun x hx ↦ ?_⟩
    by_contra hcon
    rw [cdf_eq_real] at hz
    exact absurd (hx.trans (hmono (not_le.1 hcon).le)) (not_le.2 hz)
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (csInf_lt_iff hbdd hne).1 h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hyx
    exact ⟨q, hq2, hy.trans (hmono hq1.le)⟩
  · rintro ⟨y, hyx, hy⟩
    exact (csInf_le hbdd hy).trans_lt hyx

lemma measurable_kernelQuantile {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Measurable (kernelQuantile ν r) := by
  refine measurable_of_Iio fun x ↦ ?_
  have : kernelQuantile ν r ⁻¹' Iio x =
      ⋃ y : ℚ, {a | (y : ℝ) < x ∧ r ≤ (ν a).real (Iic (y : ℝ))} := by
    ext a
    simp only [mem_preimage, mem_Iio, kernelQuantile_lt_iff h0 h1, mem_iUnion, mem_ofPred_eq]
  rw [this]
  refine MeasurableSet.iUnion fun y ↦ ?_
  have h2 : MeasurableSet {a | r ≤ (ν a).real (Iic (y : ℝ))} :=
    measurableSet_le measurable_const (ν.measurable_coe measurableSet_Iic).ennreal_toReal
  by_cases hy : (y : ℝ) < x
  · simpa only [hy, true_and] using h2
  · simp only [hy, false_and, ofPred_false, MeasurableSet.empty]

/-- Every atom is a quantile at a rational probability. -/
lemma exists_kernelQuantile_eq {a : α} {x : ℝ} (hx : (ν a).real {x} ≠ 0) :
    ∃ r : ℚ, (0 : ℝ) < r ∧ (r : ℝ) < 1 ∧ kernelQuantile ν r a = x := by
  have h0 : 0 < (ν a).real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
  have h1 : (ν a).real (Iic x) = (ν a).real (Iio x) + (ν a).real {x} := by
    rw [← measureReal_union (by simp) (measurableSet_singleton _), Iio_union_right]
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (ν a).real (Iio x) < (ν a).real (Iic x) by linarith)
  refine ⟨r, measureReal_nonneg.trans_lt hr1, hr2.trans_le measureReal_le_one, ?_⟩
  refine IsLeast.csInf_eq ⟨hr2.le, fun y hy ↦ ?_⟩
  by_contra hcon
  have h2 : (ν a).real (Iic y) ≤ (ν a).real (Iio x) :=
    measureReal_mono fun z hz ↦ lt_of_le_of_lt hz (not_le.1 hcon)
  exact absurd (hy.trans h2) (not_le.2 hr1)

/-- **Countably many predictions are enough.** Suppose that for each measurable prediction `u(R)`,
almost surely, `p` holds if the prediction is correct. Then almost surely, `p` holds if the value of
`X` that occurs has positive conditional probability. -/
theorem ae_of_forall_prediction {μ : Measure Ω} {R : Ω → α} {X : Ω → ℝ} {p : Ω → Prop}
    (hp : ∀ u : α → ℝ, Measurable u → ∀ᵐ ω ∂μ, X ω = u (R ω) → p ω) :
    ∀ᵐ ω ∂μ, (ν (R ω)).real {X ω} ≠ 0 → p ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ r : ℚ, (0 : ℝ) < r → (r : ℝ) < 1 → X ω = kernelQuantile ν r (R ω) → p ω := by
    refine ae_all_iff.2 fun r ↦ ?_
    by_cases h0 : (0 : ℝ) < r
    · by_cases h1 : (r : ℝ) < 1
      · filter_upwards [hp _ (measurable_kernelQuantile (ν := ν) h0 h1)] with ω h2 _ _ h3
          using h2 h3
      · exact Eventually.of_forall fun ω _ h2 ↦ absurd h2 h1
    · exact Eventually.of_forall fun ω h2 ↦ absurd h2 h0
  filter_upwards [h1] with ω h2 h3
  obtain ⟨r, hr0, hr1, hr⟩ := exists_kernelQuantile_eq (ν := ν) h3
  exact h2 r hr0 hr1 hr.symm

end Quantile

/-! ### The expected distance between two independent draws -/

section Spread

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]

/-- The expected distance is twice the expected positive part. -/
lemma integral_abs_sub_eq {U : E → ℝ} (hU : Measurable U) {C : ℝ} (hC : ∀ᵐ x ∂ν, |U x| ≤ C) :
    ∫ x, ∫ y, |U x - U y| ∂ν ∂ν = 2 * ∫ x, ∫ y, max (U x - U y) 0 ∂ν ∂ν := by
  have hb : ∀ᵐ p ∂(ν.prod ν), |U p.1| ≤ C ∧ |U p.2| ≤ C :=
    (Measure.quasiMeasurePreserving_fst.ae hC).and (Measure.quasiMeasurePreserving_snd.ae hC)
  have m1 : Measurable fun p : E × E ↦ U p.1 := hU.comp measurable_fst
  have m2 : Measurable fun p : E × E ↦ U p.2 := hU.comp measurable_snd
  have i1 : Integrable (fun p : E × E ↦ max (U p.1 - U p.2) 0) (ν.prod ν) := by
    refine Integrable.of_bound ((m1.sub m2).max measurable_const).aestronglyMeasurable (C + C) ?_
    filter_upwards [hb] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ ?_ <;> linarith [abs_le.1 hp.1, abs_le.1 hp.2, abs_nonneg (U p.1), hp.1,
      (abs_le.1 hp.1).2, (abs_le.1 hp.2).1]
  have i2 : Integrable (fun p : E × E ↦ max (U p.2 - U p.1) 0) (ν.prod ν) := i1.swap
  have h1 : ∀ x y, |U x - U y| = max (U x - U y) 0 + max (U y - U x) 0 := fun x y ↦ by
    rcases le_total (U x) (U y) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have h2 : ∫ p, |U p.1 - U p.2| ∂(ν.prod ν) = ∫ x, ∫ y, |U x - U y| ∂ν ∂ν := by
    refine integral_prod _ ?_
    simp only [h1]
    exact i1.add i2
  have h3 : ∫ p, max (U p.2 - U p.1) 0 ∂(ν.prod ν) = ∫ p, max (U p.1 - U p.2) 0 ∂(ν.prod ν) :=
    integral_prod_swap (fun p : E × E ↦ max (U p.1 - U p.2) 0)
  rw [← h2, ← integral_prod _ i1]
  simp only [h1]
  rw [integral_add i1 i2, h3]
  ring

/-- Suppose that `U ≥ 0` is below `s` with at least the probability `min 1 (a s)`, for every
`s > 0`. Then `a` times the second moment of `U` is at most the expected distance between two
independent draws. -/
theorem mul_integral_sq_le {U : E → ℝ} (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) {a : ℝ} (ha : 0 < a)
    (h : ∀ s > 0, min 1 (a * s) ≤ ν.real {x | U x < s}) :
    a * ∫ x, U x ^ 2 ∂ν ≤ ∫ x, ∫ y, |U x - U y| ∂ν ∂ν := by
  -- `U` is below `1 / a`
  have h1 : ∀ᵐ x ∂ν, U x < 1 / a := by
    have h2 := h (1 / a) (by positivity)
    rw [mul_one_div_cancel ha.ne', min_self] at h2
    exact (prob_compl_eq_zero_iff (measurableSet_lt hU measurable_const)).2
      (by rw [← ofReal_measureReal, le_antisymm measureReal_le_one h2, ENNReal.ofReal_one])
  have hC : ∀ᵐ x ∂ν, |U x| ≤ 1 / a := h1.mono fun x hx ↦ by rw [abs_of_nonneg (hU0 x)]; exact hx.le
  -- the inner integral by the layer cake formula
  have h2 : ∀ u, 0 ≤ u → u < 1 / a → a * u ^ 2 / 2 ≤ ∫ y, max (u - U y) 0 ∂ν := by
    intro u hu0 hu
    have i1 : Integrable (fun y ↦ max (u - U y) 0) ν := by
      refine Integrable.of_bound
        ((measurable_const.sub hU).max measurable_const).aestronglyMeasurable u
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hU0 y]) hu0
    rw [i1.integral_eq_integral_meas_lt (Eventually.of_forall fun y ↦ le_max_right _ _)]
    have hset : ∀ t > 0, {y | t < max (u - U y) 0} = {y | U y < u - t} := fun t ht ↦ by
      ext y
      simp only [mem_ofPred_eq, lt_max_iff]
      constructor
      · rintro (h3 | h3) <;> linarith
      · intro h3; left; linarith
    have h4 : ∫ t in (0 : ℝ)..u, a * (u - t) = a * u ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun t ↦ t)]
      simp only [sub_self, sub_zero, integral_id]
      ring
    rw [← h4, intervalIntegral.integral_of_le hu0]
    have hanti : AntitoneOn (fun t ↦ ν.real {y | t < max (u - U y) 0}) (Ioi 0) :=
      fun s _ t _ hst ↦ measureReal_mono fun y hy ↦ lt_of_le_of_lt hst hy
    have hzero : ∀ t ∈ Ioi u, ν.real {y | t < max (u - U y) 0} = 0 := fun t ht ↦ by
      have : {y | t < max (u - U y) 0} = ∅ := by
        rw [hset t (hu0.trans_lt ht)]
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have ht : u < t := ht
        linarith [hU0 y]
      rw [this, measureReal_empty]
    have i2 : IntegrableOn (fun t ↦ ν.real {y | t < max (u - U y) 0}) (Ioc 0 u) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun t ↦ ?_)
      · exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
          (hanti.mono Ioc_subset_Ioi_self)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have h5 : ∫ t in Ioi (0 : ℝ), ν.real {y | t < max (u - U y) 0} =
        ∫ t in Ioc 0 u, ν.real {y | t < max (u - U y) 0} := by
      rw [← Ioc_union_Ioi_eq_Ioi hu0,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i2
        ((integrableOn_congr_fun hzero measurableSet_Ioi).2 integrableOn_zero),
        setIntegral_congr_fun measurableSet_Ioi hzero]
      simp
    rw [h5, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self)
      (i2.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun t ht ↦ ?_
    rw [hset t ht.1]
    refine le_trans ?_ (h (u - t) (by linarith [ht.2]))
    refine le_min ?_ le_rfl
    rw [lt_div_iff₀ ha] at hu
    nlinarith [ht.1, ht.2]
  rw [integral_abs_sub_eq hU hC, ← integral_const_mul, ← integral_const_mul]
  have m1 : Measurable fun p : E × E ↦ max (U p.1 - U p.2) 0 :=
    ((hU.comp measurable_fst).sub (hU.comp measurable_snd)).max measurable_const
  refine integral_mono_ae ?_ ?_ ?_
  · refine Integrable.of_bound ((hU.pow_const 2).const_mul a).aestronglyMeasurable
      (a * (1 / a) ^ 2) ?_
    filter_upwards [h1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU0 x) hx.le 2) ha.le
  · refine Integrable.of_bound
      ((m1.stronglyMeasurable.integral_prod_right').const_mul 2).aestronglyMeasurable
        (2 * (1 / a)) ?_
    filter_upwards [h1] with x hx
    have h3 : 0 ≤ ∫ y, max (U x - U y) 0 ∂ν := integral_nonneg fun y ↦ le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h4 :=
      norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ max (U x - U y) 0) (C := 1 / a)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hU0 y]) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg h3, probReal_univ, mul_one] at h4
    exact h4
  · filter_upwards [h1] with x hx
    have := h2 (U x) (hU0 x) hx
    linarith

/-- If `N` is zero or one, and zero with at least the probability `s`, then `2 s` times its mean is
at most the expected distance between two independent draws. -/
theorem mul_integral_le_of_zero_or_one {N : E → ℝ} (hN : Measurable N)
    (h01 : ∀ᵐ x ∂ν, N x = 0 ∨ N x = 1) {s : ℝ} (hs : s ≤ 1 - ∫ x, N x ∂ν) :
    2 * s * ∫ x, N x ∂ν ≤ ∫ x, ∫ y, |N x - N y| ∂ν ∂ν := by
  have hC : ∀ᵐ x ∂ν, |N x| ≤ 1 := h01.mono fun x hx ↦ by rcases hx with h | h <;> simp [h]
  have iN : Integrable N ν := Integrable.of_bound hN.aestronglyMeasurable 1 hC
  have h0 : 0 ≤ ∫ x, N x ∂ν := integral_nonneg_of_ae (h01.mono fun x hx ↦ by
    rcases hx with h | h <;> simp [h])
  rw [integral_abs_sub_eq hN hC]
  have h1 : ∫ x, ∫ y, max (N x - N y) 0 ∂ν ∂ν = ∫ x, N x * (1 - ∫ y, N y ∂ν) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h01] with x hx
    have h2 : ∫ y, max (N x - N y) 0 ∂ν = ∫ y, N x * (1 - N y) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [h01] with y hy
      rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
    rw [h2, integral_const_mul, integral_sub (integrable_const _) iN, integral_const, probReal_univ,
      one_smul]
  rw [h1, integral_mul_const]
  nlinarith [mul_le_mul_of_nonneg_left hs h0]

end Spread

end PostedPrices
