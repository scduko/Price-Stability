/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.States
public import PostedPrices.Equilibrium.ConstantAsks

/-!
# Optimality after almost every history

With a diffuse prior, each realised nonempty history can have probability zero. Sections 4.4
and 4.5 use regular conditional distributions (`IsPosterior`) given the observations before
period `t` (`View.past`). Sequential optimality requires optimal continuations under these
posteriors almost surely at each date. This implies optimality at every history of positive
probability. The converse can fail, as illustrated in `PostedPricesTest.Diffuse`.

`View.exists_isSequentiallyOptimal_of_split` constructs posteriors in a model with two
independent state components. After the first period, the observed history identifies the
first component and a countably valued statistic of the second.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- `κ` is a regular conditional distribution for `μ` given the events in `m`. -/
structure IsPosterior {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    (κ : Ω → Measure Ω) : Prop where
  prob : ∀ ω, IsProbabilityMeasure (κ ω)
  measurable : ∀ s, MeasurableSet s → Measurable[m] fun ω ↦ κ ω s
  lintegral : ∀ A s, MeasurableSet[m] A → MeasurableSet s → ∫⁻ ω in A, κ ω s ∂μ = μ (A ∩ s)

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  (V : View g Ω Obs) {β : ℝ}

/-- The observations before period `t` of a seller that follows `φ`. -/
def observed (φ : PricingRule g Obs) (t : ℕ) (ω : Ω) : Fin t → Obs :=
  fun s ↦ V.see s (φ (V.hist φ ω s)) ω

/-- The events that a seller that follows `φ` knows at the start of period `t`. -/
@[instance_reducible]
def past (φ : PricingRule g Obs) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (V.observed φ t) inferInstance

variable {V}

lemma measurable_observed (φ : PricingRule g Obs) (t : ℕ) : Measurable (V.observed φ t) :=
  measurable_pi_iff.2 fun s ↦
    (V.measurable_see s).comp (((histMeas_hist φ s).ask φ).prodMk measurable_id)

lemma past_le (φ : PricingRule g Obs) (t : ℕ) : V.past φ t ≤ ‹MeasurableSpace Ω› :=
  (measurable_observed φ t).comap_le

/-- For a fixed rule and date, two states give the same history of asks and observations exactly
when their observation sequences agree. -/
lemma hist_eq_iff {φ : PricingRule g Obs} {ω ω' : Ω} {t : ℕ} :
    V.hist φ ω t = V.hist φ ω' t ↔ V.observed φ t ω = V.observed φ t ω' := by
  induction t with
  | zero => simp only [hist_zero, true_iff]; exact funext fun s ↦ s.elim0
  | succ t ih =>
    constructor
    · intro h
      funext s
      rcases Fin.eq_castSucc_or_eq_last s with ⟨s, rfl⟩ | rfl
      · rw [hist_succ, hist_succ, List.cons.injEq] at h
        exact congrFun (ih.1 h.2) s
      · rw [hist_succ, hist_succ, List.cons.injEq, Prod.mk.injEq] at h
        exact h.1.2
    · intro h
      have h1 : V.hist φ ω t = V.hist φ ω' t :=
        ih.2 (funext fun s ↦ congrFun h s.castSucc)
      have h2 := congrFun h (Fin.last t)
      simp only [observed, Fin.val_last] at h2
      rw [hist_succ, hist_succ, h2, h1]

variable (V)

/-- Following `φ` from the history `h` on is optimal for the belief `ν` about the state. -/
def OptimalAt (ν : Measure Ω) (β : ℝ) (φ : PricingRule g Obs) (h : List (ℝ × Obs)) : Prop :=
  ∀ ψ : PricingRule g Obs, ∫ ω, V.payoff β ψ h ω ∂ν ≤ ∫ ω, V.payoff β φ h ω ∂ν

/-- The posterior beliefs `κ t ω` in period `t` make the pricing rule `φ` *sequentially
optimal*: they are regular conditional distributions of the state given what the seller has
observed, and in every period and after almost every history, `φ` maximises expected
discounted profit from then on. -/
structure IsSequentiallyOptimal (μ : Measure Ω) (β : ℝ) (φ : PricingRule g Obs)
    (κ : ℕ → Ω → Measure Ω) : Prop where
  posterior : ∀ t, IsPosterior (V.past φ t) μ (κ t)
  optimal : ∀ t, ∀ᵐ ω₀ ∂μ, V.OptimalAt (κ t ω₀) β φ (V.hist φ ω₀ t)

variable {V}

/-- On an atom of positive probability of the observed σ-algebra, the posterior equals the prior
conditioned on that atom. -/
lemma _root_.PostedPrices.IsPosterior.eq_cond [MeasurableSingletonClass Obs] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} {t : ℕ} {κ : Ω → Measure Ω}
    (hκ : IsPosterior (V.past φ t) μ κ) {ω₀ : Ω} {E : Set Ω}
    (hE : E = {ω | V.observed φ t ω = V.observed φ t ω₀}) (h0 : μ E ≠ 0) : κ ω₀ = μ[|E] := by
  have hEp : MeasurableSet[V.past φ t] E :=
    ⟨{V.observed φ t ω₀}, measurableSet_singleton _, by rw [hE]; rfl⟩
  have hEm : MeasurableSet E := past_le φ t _ hEp
  refine Measure.ext fun s hs ↦ ?_
  -- the posterior probability of `s` is constant on `E`
  have hconst : ∀ ω ∈ E, κ ω s = κ ω₀ s := by
    obtain ⟨T, -, hT⟩ := hκ.measurable s hs (measurableSet_singleton (κ ω₀ s))
    intro ω hω
    have h1 : ω₀ ∈ V.observed φ t ⁻¹' T := by rw [hT]; rfl
    have h2 : ω ∈ V.observed φ t ⁻¹' T := by
      rw [hE] at hω
      rw [mem_preimage, show V.observed φ t ω = V.observed φ t ω₀ from hω]; exact h1
    rw [hT] at h2; exact h2
  have h1 := hκ.lintegral E s hEp hs
  rw [setLIntegral_congr_fun hEm hconst, setLIntegral_const] at h1
  rw [ProbabilityTheory.cond_apply hEm, ← h1, mul_comm (κ ω₀ s), ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-- Sequential optimality implies optimality after all histories of positive probability. -/
theorem IsSequentiallyOptimal.isOptimal [MeasurableSingletonClass Obs] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : PricingRule g Obs} {κ : ℕ → Ω → Measure Ω}
    (h : V.IsSequentiallyOptimal μ β φ κ) : V.IsOptimal μ β φ := by
  intro l hl ψ
  have hκ := h.posterior l.length
  have hopt := h.optimal l.length
  obtain ⟨ω₀, hω₀, hω₀l⟩ : ∃ ω₀, V.OptimalAt (κ l.length ω₀) β φ (V.hist φ ω₀ l.length) ∧
      ω₀ ∈ V.event φ l := by
    by_contra hcon
    push Not at hcon
    have hsub : V.event φ l ⊆ {ω₀ | ¬ V.OptimalAt (κ l.length ω₀) β φ (V.hist φ ω₀ l.length)} :=
      fun ω hω hω' ↦ hcon ω hω' hω
    exact hl (measure_mono_null hsub (ae_iff.1 hopt))
  have hh : V.hist φ ω₀ l.length = l := hω₀l
  have hE : V.event φ l = {ω | V.observed φ l.length ω = V.observed φ l.length ω₀} := by
    ext ω
    change V.hist φ ω l.length = l ↔ _
    conv_lhs => rw [← hh]
    rw [length_hist]; exact hist_eq_iff
  have h1 := hω₀ ψ
  rw [hh, hκ.eq_cond hE hl] at h1
  exact h1

/-- For almost every state, the posterior probability of each neighbourhood of that state tends
to one. -/
def _root_.PostedPrices.Concentrates [TopologicalSpace Ω] (μ : Measure Ω)
    (κ : ℕ → Ω → Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ U ∈ 𝓝 ω, Tendsto (fun t ↦ κ t ω U) atTop (𝓝 1)

/-! ### A sufficient condition -/

/-- Integrating the probability of `B` conditional on the countably valued `R` over `{s | R s ∈
K′}` gives the probability of its intersection with `B`. -/
lemma lintegral_cond_fiber {S K : Type*} [MeasurableSpace S] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ν : Measure S) [IsProbabilityMeasure ν] {R : S → K}
    (hR : Measurable R) (K' : Set K) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ s in R ⁻¹' K', ν[|R ⁻¹' {R s}] B ∂ν = ν (R ⁻¹' K' ∩ B) := by
  have hfib : ∀ k, MeasurableSet (R ⁻¹' {k}) := fun k ↦ hR (measurableSet_singleton k)
  have hU : ∀ B' : Set S, R ⁻¹' K' ∩ B' = ⋃ k : K', R ⁻¹' {k.1} ∩ B' := by
    intro B'; ext s; simp
  have hU' : R ⁻¹' K' = ⋃ k : K', R ⁻¹' {k.1} := by ext s; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : K' ↦ R ⁻¹' {k.1}) := fun k k' hkk' ↦
    disjoint_left.2 fun s hs hs' ↦ hkk' (Subtype.ext (hs.symm.trans hs'))
  rw [hU B, measure_iUnion (fun k k' hkk' ↦ (hdisj hkk').mono inter_subset_left inter_subset_left)
    (fun k ↦ (hfib _).inter hB), hU', lintegral_iUnion (fun k ↦ hfib _) hdisj]
  refine tsum_congr fun k ↦ ?_
  rw [setLIntegral_congr_fun (g := fun _ ↦ ν[|R ⁻¹' {k.1}] B) (hfib _)
    (fun s hs ↦ by rw [show R s = k.1 from hs]), setLIntegral_const,
    ProbabilityTheory.cond_apply (hfib _)]
  by_cases h0 : ν (R ⁻¹' {k.1}) = 0
  · rw [h0, mul_zero, measure_mono_null inter_subset_left h0]
  · rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- The state is a function `f (s₁, s₂)` of two independent random variables. In period `t`, the
history of a seller that follows `φ` shows `s₁` and the value `R s₂` of a function with
countably many values, and nothing else. Then the posterior of the seller is such that it
knows `s₁`, and `s₂` has the conditional distribution given `R s₂`. -/
lemma exists_posterior_of_split {S₁ S₂ K : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {ν₁ : Measure S₁} {ν₂ : Measure S₂}
    [IsProbabilityMeasure ν₂] {f : S₁ × S₂ → Ω} (hf : Measurable f) {φ : PricingRule g Obs} {t : ℕ}
    {R : S₂ → K} (hR : Measurable R) {ρ₁ : (Fin t → Obs) → S₁} (hρ₁ : Measurable ρ₁)
    {ρ₂ : (Fin t → Obs) → K} (hρ₂ : Measurable ρ₂) (h₁ : ∀ s, ρ₁ (V.observed φ t (f s)) = s.1)
    (h₂ : ∀ s, ρ₂ (V.observed φ t (f s)) = R s.2)
    (hhist : ∀ s₁ s₂ s₂', R s₂ = R s₂' → V.hist φ (f (s₁, s₂)) t = V.hist φ (f (s₁, s₂')) t)
    (hpos : ∀ᵐ s₂ ∂ν₂, ν₂ (R ⁻¹' {R s₂}) ≠ 0) :
    ∃ κ, IsPosterior (V.past φ t) ((ν₁.prod ν₂).map f) κ ∧
      ∀ᵐ s ∂(ν₁.prod ν₂), κ (f s) = (ν₂[|R ⁻¹' {R s.2}]).map fun s₂ ↦ f (s.1, s₂) := by
  classical
  have hsec : ∀ s₁, Measurable fun s₂ ↦ f (s₁, s₂) := fun s₁ ↦ hf.comp measurable_prodMk_left
  have hfib : ∀ k, MeasurableSet (R ⁻¹' {k}) := fun k ↦ hR (measurableSet_singleton k)
  have hprob : ∀ k, ν₂ (R ⁻¹' {k}) ≠ 0 → IsProbabilityMeasure (ν₂[|R ⁻¹' {k}]) := fun k hk ↦
    cond_isProbabilityMeasure hk
  -- the posterior as a function of what the seller knows
  let ν' : K → Measure S₂ := fun k ↦ if ν₂ (R ⁻¹' {k}) = 0 then ν₂ else ν₂[|R ⁻¹' {k}]
  have hν' : ∀ k, IsProbabilityMeasure (ν' k) := fun k ↦ by
    by_cases hk : ν₂ (R ⁻¹' {k}) = 0
    · simp only [ν', hk, ite_true]; infer_instance
    · simp only [ν', hk, ite_false]; exact hprob k hk
  let κ : Ω → Measure Ω := fun ω ↦
    (ν' (ρ₂ (V.observed φ t ω))).map fun s₂ ↦ f (ρ₁ (V.observed φ t ω), s₂)
  have hκf : ∀ s, κ (f s) = (ν' (R s.2)).map fun s₂ ↦ f (s.1, s₂) := fun s ↦ by
    simp only [κ, h₁, h₂]
  refine ⟨κ, ⟨fun ω ↦ ?_, fun B hB ↦ ?_, fun A B hA hB ↦ ?_⟩, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (hsec _).aemeasurable).2 inferInstance
  · -- the posterior is a function of what the seller has observed
    have h3 : Measurable fun z : S₁ × K ↦ ν' z.2 ((fun s₂ ↦ f (z.1, s₂)) ⁻¹' B) := by
      refine measurable_from_prod_countable_left fun k ↦ ?_
      exact measurable_measure_prodMk_left (ν := ν' k) (hf hB)
    have h4 : (fun ω ↦ κ ω B) = (fun o ↦ ν' (ρ₂ o) ((fun s₂ ↦ f (ρ₁ o, s₂)) ⁻¹' B)) ∘
        V.observed φ t := by
      funext ω
      simp only [κ, Function.comp_apply]
      rw [Measure.map_apply (hsec _) hB]
    rw [h4]
    exact (h3.comp (hρ₁.prodMk hρ₂)).comp (comap_measurable _)
  · -- averages of the posterior
    obtain ⟨A', hA', rfl⟩ := hA
    have hAm : MeasurableSet (V.observed φ t ⁻¹' A') := measurable_observed φ t hA'
    have hκm : Measurable fun ω ↦ κ ω B := by
      have h3 : Measurable fun z : S₁ × K ↦ ν' z.2 ((fun s₂ ↦ f (z.1, s₂)) ⁻¹' B) := by
        refine measurable_from_prod_countable_left fun k ↦ ?_
        exact measurable_measure_prodMk_left (ν := ν' k) (hf hB)
      have h4 : (fun ω ↦ κ ω B) = (fun o ↦ ν' (ρ₂ o) ((fun s₂ ↦ f (ρ₁ o, s₂)) ⁻¹' B)) ∘
          V.observed φ t := by
        funext ω
        simp only [κ, Function.comp_apply]
        rw [Measure.map_apply (hsec _) hB]
      rw [h4]
      exact (h3.comp (hρ₁.prodMk hρ₂)).comp (measurable_observed φ t)
    rw [setLIntegral_map hAm hκm hf, Measure.map_apply hf (hAm.inter hB),
      ← lintegral_indicator (hf hAm),
        lintegral_prod (fun s ↦ (f ⁻¹' (V.observed φ t ⁻¹' A')).indicator
        (fun s ↦ κ (f s) B) s) ((hκm.comp hf).indicator (hf hAm)).aemeasurable,
      Measure.prod_apply (hf (hAm.inter hB))]
    refine lintegral_congr fun s₁ ↦ ?_
    -- for given `s₁`, the event is a union of fibers of `R`
    let K' : Set K := {k | ∃ s₂, R s₂ = k ∧ f (s₁, s₂) ∈ V.observed φ t ⁻¹' A'}
    have hK' : ∀ s₂, f (s₁, s₂) ∈ V.observed φ t ⁻¹' A' ↔ R s₂ ∈ K' := by
      intro s₂
      refine ⟨fun h ↦ ⟨s₂, rfl, h⟩, ?_⟩
      rintro ⟨s₂', h3, h4⟩
      have h5 := hist_eq_iff.1 (hhist s₁ s₂' s₂ h3)
      rw [mem_preimage] at h4 ⊢; rwa [← h5]
    have h6 :
        (fun s₂ ↦ (f ⁻¹' (V.observed φ t ⁻¹' A')).indicator (fun s ↦ κ (f s) B) (s₁, s₂)) =ᵐ[ν₂]
        (R ⁻¹' K').indicator fun s₂ ↦ ν₂[|R ⁻¹' {R s₂}] ((fun s₂ ↦ f (s₁, s₂)) ⁻¹' B) := by
      filter_upwards [hpos] with s₂ hs₂
      by_cases h7 : R s₂ ∈ K'
      · rw [indicator_of_mem (show (s₁, s₂) ∈ f ⁻¹' (V.observed φ t ⁻¹' A') from (hK' s₂).2 h7),
          indicator_of_mem (show s₂ ∈ R ⁻¹' K' from h7), hκf, Measure.map_apply (hsec _) hB]
        simp only [ν', hs₂, ite_false]
      · rw [indicator_of_notMem (show (s₁, s₂) ∉ f ⁻¹' (V.observed φ t ⁻¹' A')
          from fun h ↦ h7 ((hK' s₂).1 h)), indicator_of_notMem (show s₂ ∉ R ⁻¹' K' from h7)]
    rw [lintegral_congr_ae h6, lintegral_indicator (hR MeasurableSet.of_discrete),
      lintegral_cond_fiber ν₂ hR K' (hsec s₁ hB)]
    congr 1
    ext s₂
    exact and_congr (hK' s₂).symm Iff.rfl
  · have h3 : ∀ᵐ s ∂(ν₁.prod ν₂), ν₂ (R ⁻¹' {R s.2}) ≠ 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).ae hpos
    filter_upwards [h3] with s hs
    rw [hκf]; simp only [ν', hs, ite_false]

/-- In period `0`, the posterior is the prior. -/
lemma isPosterior_zero {μ : Measure Ω} [IsProbabilityMeasure μ] (φ : PricingRule g Obs) :
    IsPosterior (V.past φ 0) μ fun _ ↦ μ where
  prob _ := inferInstance
  measurable _ _ := measurable_const
  lintegral A s hA hs := by
    obtain ⟨A', -, rfl⟩ := hA
    rcases Set.eq_empty_or_nonempty A' with rfl | ⟨o, ho⟩
    · simp
    · have h1 : V.observed φ 0 ⁻¹' A' = univ := eq_univ_of_forall fun ω ↦ by
        rw [mem_preimage, Subsingleton.elim (V.observed φ 0 ω) o]; exact ho
      rw [h1]; simp

lemma comap_laterProfit {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω' → Ω} {hf : Measurable f}
    (φ : PricingRule g Obs) (h : List (ℝ × Obs)) (n : ℕ) (ω' : Ω') :
    (V.comap f hf).laterProfit φ h n ω' = V.laterProfit φ h n (f ω') := by
  simp only [laterProfit_eq]; rw [comap_path]; rfl

/-- After the history `h`, following `ψ` is the same as following the rule that switches from `φ` to
`ψ` once `h` has occurred. -/
lemma laterProfit_eq_splice [MeasurableSingletonClass Obs] (φ ψ : PricingRule g Obs)
    {h : List (ℝ × Obs)} {ω : Ω} (hω : V.hist φ ω h.length = h) (n : ℕ) :
    V.laterProfit ψ h n ω = V.profit (h.length + n)
      (splice φ ψ h (V.hist (splice φ ψ h) ω (h.length + n))) ω := by
  have h1 : V.hist (splice φ ψ h) ω h.length = h := (hist_splice_of_le ω le_rfl).trans hω
  obtain ⟨h3, h4⟩ := path_splice (V := V) φ ψ h ω n
  simp only [laterProfit_eq]
  rw [hist_add, h1, h4, splice_of_suffix h3]

section Split

variable [MeasurableSingletonClass Obs] {S₁ S₂ K : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {ν₁ : Measure S₁} {ν₂ : Measure S₂} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {f : S₁ × S₂ → Ω} {φ : PricingRule g Obs} {R : ℕ → S₂ → K}

omit [IsProbabilityMeasure ν₁] [MeasurableSingletonClass Obs] in
/-- Fix `s₁`. If `R m s₂` determines the history under every rule and the prescribed ask
maximises current expected profit on each fibre of positive probability, it dominates every
rule in integrated profit over any union of fibres. -/
lemma setIntegral_profit_le (hf : Measurable f) (hR : ∀ t, Measurable (R t)) {m : ℕ} {s₁ : S₁}
    (hhist : ∀ (ψ : PricingRule g Obs) s₂ s₂', R m s₂ = R m s₂' →
      V.hist ψ (f (s₁, s₂)) m = V.hist ψ (f (s₁, s₂')) m)
    (hbest : ∀ s₂, ∀ y ∈ g.A, ∫ z in R m ⁻¹' {R m s₂}, V.profit m y (f (s₁, z)) ∂ν₂ ≤
      ∫ z in R m ⁻¹' {R m s₂}, V.profit m (φ (V.hist φ (f (s₁, s₂)) m)) (f (s₁, z)) ∂ν₂)
    (K' : Set K) (ψ : PricingRule g Obs) :
    ∫ z in R m ⁻¹' K', V.profit m (ψ (V.hist ψ (f (s₁, z)) m)) (f (s₁, z)) ∂ν₂ ≤
      ∫ z in R m ⁻¹' K', V.profit m (φ (V.hist φ (f (s₁, z)) m)) (f (s₁, z)) ∂ν₂ := by
  have hsec : Measurable fun s₂ ↦ f (s₁, s₂) := hf.comp measurable_prodMk_left
  have hfib : ∀ k, MeasurableSet (R m ⁻¹' {k}) := fun k ↦ hR m (measurableSet_singleton k)
  have hU : R m ⁻¹' K' = ⋃ k : K', R m ⁻¹' {k.1} := by ext s; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : K' ↦ R m ⁻¹' {k.1}) := fun k k' hkk' ↦
    disjoint_left.2 fun s hs hs' ↦ hkk' (Subtype.ext (hs.symm.trans hs'))
  have hint : ∀ ρ : PricingRule g Obs,
      Integrable (fun z ↦ V.profit m (ρ (V.hist ρ (f (s₁, z)) m)) (f (s₁, z))) ν₂ := fun ρ ↦
    integrable_of_bdd (measurable_profit (((histMeas_hist ρ m).ask ρ).comp hsec) hsec m)
      (fun _ ↦ profit_nonneg (ρ.mem _) _ _) (fun _ ↦ profit_le (ρ.mem _) _ _)
  have e := fun ρ ↦ hasSum_integral_iUnion (fun k : K' ↦ hfib k.1) hdisj (hint ρ).integrableOn
  simp only [← hU] at e
  refine hasSum_le (fun k ↦ ?_) (e ψ) (e φ)
  rcases (R m ⁻¹' {k.1}).eq_empty_or_nonempty with he | ⟨s₂, hs₂⟩
  · simp [he]
  have hs₂ : R m s₂ = k.1 := hs₂
  have hconst : ∀ ρ : PricingRule g Obs,
      ∫ z in R m ⁻¹' {k.1}, V.profit m (ρ (V.hist ρ (f (s₁, z)) m)) (f (s₁, z)) ∂ν₂ =
        ∫ z in R m ⁻¹' {k.1}, V.profit m (ρ (V.hist ρ (f (s₁, s₂)) m)) (f (s₁, z)) ∂ν₂ := fun ρ ↦
    setIntegral_congr_fun (hfib _) fun z hz ↦ by
      simp only [hhist ρ z s₂ ((show R m z = k.1 from hz).trans hs₂.symm)]
  rw [hconst, hconst, ← hs₂]
  exact hbest s₂ _ (ψ.mem _)

/-- **A sufficient condition for sequential optimality.** The state embeds independent
components `(s₁, s₂)`. For `t ≥ 1`, observations under `φ` recover `s₁` and a countably
valued statistic `R t s₂`. These statistics refine over time, and the pair determines
histories under any rule. If `φ` maximises current expected profit initially under the prior
and subsequently on every such fibre, there exist posteriors making `φ` sequentially
optimal. At each `t ≥ 1` they condition on the pair almost surely. -/
theorem exists_isSequentiallyOptimal_of_split (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfe : MeasurableEmbedding f)
    (hR : ∀ t, Measurable (R t))
    (hmono : ∀ t t' s s', t ≤ t' → R t' s = R t' s' → R t s = R t s')
    (hhist : ∀ (ψ : PricingRule g Obs) t s₁ s₂ s₂', R t s₂ = R t s₂' →
      V.hist ψ (f (s₁, s₂)) t = V.hist ψ (f (s₁, s₂')) t)
    (hpos : ∀ t, ∀ᵐ s₂ ∂ν₂, ν₂ (R t ⁻¹' {R t s₂}) ≠ 0)
    (hknow : ∀ t, 1 ≤ t → ∃ ρ₁ : (Fin t → Obs) → S₁, Measurable ρ₁ ∧ ∃ ρ₂ : (Fin t → Obs) → K,
      Measurable ρ₂ ∧ ∀ s, ρ₁ (V.observed φ t (f s)) = s.1 ∧ ρ₂ (V.observed φ t (f s)) = R t s.2)
    (h0 : ∀ y ∈ g.A, ∫ s, V.profit 0 y (f s) ∂(ν₁.prod ν₂) ≤
      ∫ s, V.profit 0 (φ []) (f s) ∂(ν₁.prod ν₂))
    (hbest : ∀ t, 1 ≤ t → ∀ s₁ s₂, ∀ y ∈ g.A,
      ∫ z in R t ⁻¹' {R t s₂}, V.profit t y (f (s₁, z)) ∂ν₂ ≤
        ∫ z in R t ⁻¹' {R t s₂}, V.profit t (φ (V.hist φ (f (s₁, s₂)) t)) (f (s₁, z)) ∂ν₂) :
    ∃ κ, V.IsSequentiallyOptimal ((ν₁.prod ν₂).map f) β φ κ ∧ ∀ t, 1 ≤ t →
      ∀ᵐ s ∂(ν₁.prod ν₂), κ t (f s) = (ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂) := by
  classical
  have hf := hfe.measurable
  have hsec : ∀ s₁, Measurable fun s₂ ↦ f (s₁, s₂) := fun s₁ ↦ hf.comp measurable_prodMk_left
  have hμ : IsProbabilityMeasure ((ν₁.prod ν₂).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  -- posteriors
  have hex : ∀ t, 1 ≤ t → ∃ κ, IsPosterior (V.past φ t) ((ν₁.prod ν₂).map f) κ ∧
      ∀ᵐ s ∂(ν₁.prod ν₂), κ (f s) = (ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂) := by
    intro t ht
    obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hρ⟩ := hknow t ht
    exact exists_posterior_of_split hf (hR t) hρ₁ hρ₂ (fun s ↦ (hρ s).1) (fun s ↦ (hρ s).2)
      (hhist φ t) (hpos t)
  let κ : ℕ → Ω → Measure Ω := fun t ↦
    if ht : 1 ≤ t then (hex t ht).choose else fun _ ↦ (ν₁.prod ν₂).map f
  have hκ : ∀ t, 1 ≤ t → IsPosterior (V.past φ t) ((ν₁.prod ν₂).map f) (κ t) ∧
      ∀ᵐ s ∂(ν₁.prod ν₂), κ t (f s) = (ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂) := by
    intro t ht
    simp only [κ, ht, dite_true]
    exact (hex t ht).choose_spec
  have hκ0 : κ 0 = fun _ ↦ (ν₁.prod ν₂).map f := by simp [κ]
  refine ⟨κ, ⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun t ht ↦ (hκ t ht).2⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [hκ0]; exact isPosterior_zero φ
    · exact (hκ t ht).1
  have key := fun (m : ℕ) (hm : 1 ≤ m) (s₁ : S₁) ↦ setIntegral_profit_le (V := V) (ν₂ := ν₂) hf hR
    (fun ψ ↦ hhist ψ m s₁) (hbest m hm s₁)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · -- period 0
    rw [hκ0]
    refine Eventually.of_forall fun _ ψ ↦ ?_
    rw [hist_zero, integral_payoff hβ0 hβ1, integral_payoff hβ0 hβ1]
    refine (summable_integral_laterProfit hβ0 hβ1 _ ψ []).tsum_le_tsum (fun n ↦
      mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 n))
        (summable_integral_laterProfit hβ0 hβ1 _ φ [])
    have e : ∀ ρ : PricingRule g Obs, ∫ ω, V.laterProfit ρ [] n ω ∂((ν₁.prod ν₂).map f) =
        ∫ s, V.profit n (ρ (V.hist ρ (f s) n)) (f s) ∂(ν₁.prod ν₂) := fun ρ ↦ by
      rw [integral_map hf.aemeasurable (measurable_laterProfit ρ [] n).aestronglyMeasurable]
      simp only [laterProfit_nil]
    rw [e, e]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hist_zero]; exact h0 _ (ψ.mem _)
    · have hint : ∀ ρ : PricingRule g Obs,
          Integrable (fun s ↦ V.profit n (ρ (V.hist ρ (f s) n)) (f s)) (ν₁.prod ν₂) := fun ρ ↦
        integrable_of_bdd (measurable_profit (((histMeas_hist ρ n).ask ρ).comp hf) hf n)
          (fun _ ↦ profit_nonneg (ρ.mem _) _ _) (fun _ ↦ profit_le (ρ.mem _) _ _)
      rw [integral_prod _ (hint ψ), integral_prod _ (hint φ)]
      refine integral_mono (hint ψ).integral_prod_left (hint φ).integral_prod_left fun s₁ ↦ ?_
      simpa using key n hn s₁ univ ψ
  · -- later periods
    rw [hfe.ae_map_iff]
    filter_upwards [(hκ t ht).2] with s hs ψ
    obtain ⟨s₁, s₂⟩ := s
    set h := V.hist φ (f (s₁, s₂)) t with hh
    have hlen : h.length = t := length_hist _ _ _
    set F : Set S₂ := R t ⁻¹' {R t s₂} with hF
    have hFm : MeasurableSet F := hR t (measurableSet_singleton _)
    have hhF : ∀ z ∈ F, V.hist φ (f (s₁, z)) h.length = h := fun z hz ↦ by
      rw [hlen]; exact hhist φ t s₁ z s₂ hz
    have e : ∀ ρ : PricingRule g Obs, ∫ ω, V.payoff β ρ h ω ∂(κ t (f (s₁, s₂))) =
        ((ν₂ F)⁻¹).toReal * ∫ z in F, V.payoff β ρ h (f (s₁, z)) ∂ν₂ := fun ρ ↦ by
      rw [hs, integral_map (hsec s₁).aemeasurable
        (measurable_payoff hβ0 hβ1 ρ h).aestronglyMeasurable]
      unfold ProbabilityTheory.cond
      rw [integral_smul_measure, smul_eq_mul]
    rw [e, e]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have e' : ∀ ρ : PricingRule g Obs, ∫ z in F, V.payoff β ρ h (f (s₁, z)) ∂ν₂ =
        ∑' n, β ^ n * ∫ z in F, V.laterProfit ρ h n (f (s₁, z)) ∂ν₂ := fun ρ ↦
      integral_payoff (V := V.comap _ (hsec s₁)) hβ0 hβ1 (ν₂.restrict F) ρ h |> fun h ↦ by
        simpa only [comap_payoff, comap_laterProfit] using h
    have e'' : ∀ ρ : PricingRule g Obs,
        Summable fun n ↦ β ^ n * ∫ z in F, V.laterProfit ρ h n (f (s₁, z)) ∂ν₂ := fun ρ ↦
      summable_integral_laterProfit (V := V.comap _ (hsec s₁)) hβ0 hβ1 (ν₂.restrict F) ρ h |>
        fun h ↦ by simpa only [comap_laterProfit] using h
    rw [e', e']
    refine (e'' ψ).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 n)) (e'' φ)
    have hK' : F = R (t + n) ⁻¹' (R (t + n) '' F) := by
      ext z
      refine ⟨fun hz ↦ mem_image_of_mem _ hz, ?_⟩
      rintro ⟨z', hz', hzz'⟩
      exact (hmono t (t + n) z' z (Nat.le_add_right _ _) hzz').symm.trans hz'
    have k1 := key (t + n) (by omega) s₁ (R (t + n) '' F) (splice φ ψ h)
    rw [← hK'] at k1
    have e1 : ∀ z ∈ F, V.laterProfit ψ h n (f (s₁, z)) = V.profit (t + n)
        (splice φ ψ h (V.hist (splice φ ψ h) (f (s₁, z)) (t + n))) (f (s₁, z)) := fun z hz ↦ by
      rw [laterProfit_eq_splice φ ψ (hhF z hz) n, hlen]
    have e2 : ∀ z ∈ F, V.laterProfit φ h n (f (s₁, z)) = V.profit (t + n)
        (φ (V.hist φ (f (s₁, z)) (t + n))) (f (s₁, z)) := fun z hz ↦ by
      simp only [laterProfit_eq]
      have := hhF z hz
      rw [hlen] at this ⊢
      rw [hist_add, this]
    rw [setIntegral_congr_fun hFm e1, setIntegral_congr_fun hFm e2]
    exact k1

omit [IsProbabilityMeasure ν₁] [MeasurableSingletonClass Obs] [Countable K] in
/-- Under the posteriors of `exists_isSequentiallyOptimal_of_split`, beliefs concentrate if what
the seller knows confines the state to small neighbourhoods. -/
lemma concentrates_of_split [TopologicalSpace Ω] {ν₂ : Measure S₂} [IsProbabilityMeasure ν₂]
    (hfe : MeasurableEmbedding f) (hR : ∀ t, Measurable (R t))
    (hpos : ∀ t, ∀ᵐ s₂ ∂ν₂, ν₂ (R t ⁻¹' {R t s₂}) ≠ 0) {κ : ℕ → Ω → Measure Ω}
    (hκ : ∀ t, 1 ≤ t → ∀ᵐ s ∂(ν₁.prod ν₂),
      κ t (f s) = (ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂))
    (hconc : ∀ s, ∀ U ∈ 𝓝 (f s), ∀ᶠ t in atTop, ∀ s₂, R t s₂ = R t s.2 → f (s.1, s₂) ∈ U) :
    Concentrates ((ν₁.prod ν₂).map f) κ := by
  unfold Concentrates
  rw [hfe.ae_map_iff]
  have h1 : ∀ᵐ s ∂(ν₁.prod ν₂), ∀ t, 1 ≤ t →
      κ t (f s) = (ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂) :=
    ae_all_iff.2 fun t ↦ by
      by_cases ht : 1 ≤ t
      · simpa [ht] using hκ t ht
      · simp [ht]
  have h2 : ∀ᵐ s ∂(ν₁.prod ν₂), ∀ t, ν₂ (R t ⁻¹' {R t s.2}) ≠ 0 :=
    ae_all_iff.2 fun t ↦ (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).ae (hpos t)
  filter_upwards [h1, h2] with s hs hs' U hU
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hconc s U hU, eventually_ge_atTop 1] with t ht ht1
  have hsec : Measurable fun s₂ ↦ f (s.1, s₂) := hfe.measurable.comp measurable_prodMk_left
  have hF : MeasurableSet (R t ⁻¹' {R t s.2}) := hR t (measurableSet_singleton _)
  have : IsProbabilityMeasure (ν₂[|R t ⁻¹' {R t s.2}]) := cond_isProbabilityMeasure (hs' t)
  have : IsProbabilityMeasure ((ν₂[|R t ⁻¹' {R t s.2}]).map fun s₂ ↦ f (s.1, s₂)) :=
    (Measure.isProbabilityMeasure_map_iff hsec.aemeasurable).2 inferInstance
  rw [hs t ht1]
  refine le_antisymm ?_ prob_le_one
  refine le_trans ?_ (Measure.le_map_apply hsec.aemeasurable U)
  have h3 : (ν₂[|R t ⁻¹' {R t s.2}]) (R t ⁻¹' {R t s.2}) = 1 := by
    rw [ProbabilityTheory.cond_apply hF, inter_self,
      ENNReal.inv_mul_cancel (hs' t) (measure_ne_top _ _)]
  have hsub : R t ⁻¹' {R t s.2} ⊆ (fun s₂ ↦ f (s.1, s₂)) ⁻¹' U := fun s₂ hs₂ ↦ ht s₂ hs₂
  rw [← h3]
  exact measure_mono hsub

end Split

end View

end PostedPrices
