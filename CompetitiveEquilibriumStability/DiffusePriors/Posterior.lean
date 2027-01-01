/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Continuation
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
import PostedPrices.Equilibrium.States
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# From sequential optimality to eventwise continuation optimality

In Sections 4.4 and 4.5 sellers maximise profit at almost every history under a regular
conditional distribution. This implies eventwise continuation optimality for every discount
factor in `[0,1)`. At zero the discounted switch argument cannot cancel the discount factor.
The proof integrates the difference in continuation payoffs under the joint distribution
of the observed history and the state.
-/

open MeasureTheory Set ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-- Integrate a function of a known record and the state by first drawing the state
from the posterior. This also applies to a restricted event known at that date. -/
private lemma IsPosterior.integrate_record {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {κ : Ω → Measure Ω} (hκ : IsPosterior m μ κ)
    {X : Type*} [MeasurableSpace X] {R : Ω → X} (hR : Measurable[m] R)
    {A : Set Ω} (hA : MeasurableSet[m] A) {f : X × Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (R ω, ω)) (μ.restrict A)) :
    ∫ ω in A, f (R ω, ω) ∂μ = ∫ ω in A, ∫ y, f (R ω, y) ∂κ ω ∂μ := by
  let K : Kernel Ω Ω :=
    ⟨κ, Measure.measurable_measure.2 fun s hs ↦ (hκ.measurable s hs).mono hm le_rfl⟩
  have : IsMarkovKernel K := ⟨hκ.prob⟩
  let ν := μ.restrict A
  let D : Ω → X × Ω := fun ω ↦ (R ω, ω)
  let U : Ω × Ω → X × Ω := fun p ↦ (R p.1, p.2)
  have hRm : Measurable R := hR.mono hm le_rfl
  have hD : Measurable D := hRm.prodMk measurable_id
  have hU : Measurable U := (hRm.comp measurable_fst).prodMk measurable_snd
  have law : (ν ⊗ₘ K).map U = ν.map D := by
    refine Measure.ext_prod ?_
    intro s t hs ht
    rw [Measure.map_apply hU (hs.prod ht), Measure.map_apply hD (hs.prod ht)]
    change (μ.restrict A ⊗ₘ K) ((R ⁻¹' s) ×ˢ t) = μ.restrict A ((R ⁻¹' s) ∩ t)
    rw [Measure.compProd_apply_prod (hRm hs) ht, Measure.restrict_restrict (hRm hs),
      Measure.restrict_apply ((hRm hs).inter ht), inter_right_comm (R ⁻¹' s) t A]
    exact hκ.lintegral _ _ ((hR hs).inter hA) ht
  have hu : Integrable (f ∘ U) (ν ⊗ₘ K) := by
    rw [← integrable_map_measure hf.aestronglyMeasurable hU.aemeasurable, law,
      integrable_map_measure hf.aestronglyMeasurable hD.aemeasurable]
    exact hi
  calc
    _ = ∫ z, f z ∂ν.map D := (integral_map hD.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, (f ∘ U) p ∂(ν ⊗ₘ K) := by
      rw [← law]
      exact integral_map hU.aemeasurable hf.aestronglyMeasurable
    _ = _ := Measure.integral_compProd hu

namespace View

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Good} {Obs : Type*} [MeasurableSpace Obs] {V : View g Ω Obs}
  {φ : PricingRule g Obs} {β : ℝ}

/-- The past observations determine the past actions measurably. -/
private lemma recs_measurable_of_observed {Y : Type*} [MeasurableSpace Y] {r : Y → Ω}
    {t : ℕ} (h : Measurable (V.observed φ t ∘ r)) :
    Measurable (V.recs φ t ∘ r) := by
  have aux : HistMeas t fun y ↦ V.hist φ (r y) t := by
    induction t with
    | zero => exact HistMeas.const []
    | succ n ih =>
      have hprev : Measurable (V.observed φ n ∘ r) :=
        measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.castSucc).comp h
      simp only [hist_succ]
      exact HistMeas.cons (((ih hprev).ask φ).prodMk
        ((measurable_pi_apply (Fin.last n)).comp h)) (ih hprev)
  obtain ⟨F, hF, eq⟩ := aux
  have e : V.recs φ t ∘ r = F :=
    funext fun y ↦ List.ofFn_injective ((ofFn_recs φ t (r y)).trans (eq y))
  rwa [e]

/-- Posterior optimality implies the eventwise inequalities even in the myopic case. -/
theorem IsSequentiallyOptimal.isOptimalAE (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {κ : ℕ → Ω → Measure Ω} (h : V.IsSequentiallyOptimal μ β φ κ) :
    V.IsOptimalAE μ β φ := by
  intro t G hG ψ
  let X := Fin t → ℝ × Obs
  let R := V.recs φ t
  let A := {ω | V.hist φ ω t ∈ G}
  have hR : Measurable[V.past φ t] R :=
    @recs_measurable_of_observed _ _ _ _ _ V φ Ω (V.past φ t) id t
      (comap_measurable (V.observed φ t))
  have hA : MeasurableSet[V.past φ t] A := by
    have e : A = R ⁻¹' {r : X | List.ofFn r ∈ G} := by
      ext ω
      change V.hist φ ω t ∈ G ↔ List.ofFn (V.recs φ t ω) ∈ G
      rw [ofFn_recs]
    rw [e]
    exact hR hG
  let F (ρ : PricingRule g Obs) (p : X × Ω) := V.payoff β ρ (List.ofFn p.1) p.2
  have hF (ρ : PricingRule g Obs) : Measurable (F ρ) := by
    have hhist : HistMeas t (fun p : X × Ω ↦ List.ofFn p.1) :=
      ⟨Prod.fst, measurable_fst, fun _ ↦ rfl⟩
    have hm := measurable_payoff_of (V := V.comap Prod.snd measurable_snd) hβ0 hβ1 ρ hhist
    simpa only [comap_payoff] using hm
  have hi (ρ : PricingRule g Obs) : Integrable (fun ω ↦ F ρ (R ω, ω)) (μ.restrict A) := by
    simp only [F, R, ofFn_recs]
    exact integrable_payoff_of hβ0 hβ1 _ ρ (histMeas_hist φ t)
  have e (ρ : PricingRule g Obs) (ω y : Ω) :
      F ρ (R ω, y) = V.payoff β ρ (V.hist φ ω t) y := by
    simp only [F, R, ofFn_recs]
  have step := (h.posterior t).integrate_record (past_le φ t) hR hA
    (f := fun p ↦ F φ p - F ψ p) ((hF φ).sub (hF ψ)) ((hi φ).sub (hi ψ))
  simp only [e] at step
  have hi' (ρ : PricingRule g Obs) := hi ρ
  simp only [e] at hi'
  rw [integral_sub (hi' φ) (hi' ψ)] at step
  apply sub_nonneg.mp
  rw [step]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (h.optimal t)] with ω hω
  have := (h.posterior t).prob ω
  rw [integral_sub (integrable_payoff hβ0 hβ1 _ φ _) (integrable_payoff hβ0 hβ1 _ ψ _)]
  exact sub_nonneg.mpr (hω ψ)

/-- If the posterior is specified on a primitive state space, transport the eventwise
inequality to the induced distribution of market conditions. -/
theorem IsSequentiallyOptimal.isOptimalAE_map (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {f : S → Ω} {hf : Measurable f} {κ : ℕ → S → Measure S}
    (h : (V.comap f hf).IsSequentiallyOptimal ν β φ κ) :
    V.IsOptimalAE (ν.map f) β φ := by
  intro t G hG ψ
  have hH := histMeas_hist (V := V) φ t
  have hA := hG.preimage hH
  rw [setIntegral_map hA (measurable_payoff_of hβ0 hβ1 ψ hH).aestronglyMeasurable hf.aemeasurable,
    setIntegral_map hA (measurable_payoff_of hβ0 hβ1 φ hH).aestronglyMeasurable hf.aemeasurable]
  have opt := h.isOptimalAE hβ0 hβ1 t G hG ψ
  simp only [comap_hist, comap_payoff] at opt
  exact opt

end View

/-- With a single permanent state draw, a posterior on states gives continuation optimality
under the seller's belief over market conditions. The measurability premise is supplied by
`Economy.IsNashAlong.aemeasurable_truth`. -/
theorem Economy.IsSequentiallyOptimal.isOptimalAE {J : Type*} {M : Market J} {S : Type*}
    [MeasurableSpace S] {E : Economy M S} {X : J → Type*} {Y : Type*}
    [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y] {own : ℝ × ℝ → Y} {hown : Measurable own}
    {sig : ∀ j, M.Asks → S → X j} {μ : Measure S} [IsFiniteMeasure μ] {β : ℝ}
    {a : (ℕ → S) → ℕ → M.Asks} {j : J} {φ : PricingRule (M.good j) (M.Obs (X j) Y)}
    {κ : ℕ → S → Measure S} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsSequentiallyOptimal own hown sig μ β a j φ κ)
    (hT : AEMeasurable (fun η ↦ E.truth j (sig j) (a η) η) (μ.map fun s _ ↦ s)) :
    (M.view own hown j).IsOptimalAE (E.belief sig (μ.map fun s _ ↦ s) a j) β φ := by
  obtain ⟨hf, hs⟩ := h
  have hm : Measurable (fun s : S ↦ fun _ : ℕ ↦ s) := measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [Economy.belief_map hm hT]
  exact hs.isOptimalAE_map hβ0 hβ1

end PostedPrices
