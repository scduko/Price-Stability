/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Resampling after an observation

If an independent random update preserves the law of the state and leaves the observation
unchanged, it also preserves almost every conditional law of the state given the observation.
-/

open MeasureTheory Set ProbabilityTheory

public section

namespace ProbabilityTheory

variable {S X U : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace X] [MeasurableSpace U] {μ : Measure S} [IsFiniteMeasure μ] {R : S → X}

/-- A draw from the conditional law agrees with the given observation. -/
lemma condDistrib_ae_observation [MeasurableEq X] (hR : Measurable R) :
    ∀ᵐ s ∂μ, ∀ᵐ s' ∂condDistrib id R μ (R s), R s' = R s := by
  refine ae_of_ae_map hR.aemeasurable (Measure.ae_ae_of_ae_compProd
    (p := fun z : X × S ↦ R z.2 = z.1) ?_)
  rw [compProd_map_condDistrib hR.aemeasurable aemeasurable_id,
    ae_map_iff (p := fun z : X × S ↦ R z.2 = z.1) (hR.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst)]
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- An independent update preserving both the prior and the observed data preserves the
posterior. The exceptional set is independent of any function later integrated against it. -/
theorem condDistrib_map_update (hR : Measurable R) {ν : Measure U} [IsProbabilityMeasure ν]
    {f : S × U → S} (hf : Measurable f) (hlaw : (μ.prod ν).map f = μ)
    (hinv : ∀ p, R (f p) = R p.1) :
    ∀ᵐ s ∂μ, ((condDistrib id R μ (R s)).prod ν).map f = condDistrib id R μ (R s) := by
  let K := condDistrib id R μ
  let L := K ×ₖ Kernel.const X ν
  let g : S × U → X × S × U := fun p ↦ (R p.1, p)
  have hg : Measurable g := (hR.comp measurable_fst).prodMk measurable_id
  have aux : μ.map R ⊗ₘ L = (μ.prod ν).map g := by
    refine Measure.ext_prod₃ ?_
    intro a b c ha hb hc
    have e : g ⁻¹' (a ×ˢ b ×ˢ c) = ((R ⁻¹' a) ∩ b) ×ˢ c := by
      ext p
      simp only [g, mem_preimage, mem_prod, mem_inter_iff, and_assoc]
    rw [Measure.map_apply hg (ha.prod (hb.prod hc)), e, Measure.prod_prod,
      Measure.compProd_apply_prod ha (hb.prod hc)]
    simp only [L, Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod]
    rw [lintegral_mul_const _ (K.measurable_coe hb),
      ← Measure.compProd_apply_prod ha hb]
    unfold K
    rw [compProd_map_condDistrib hR.aemeasurable aemeasurable_id,
      Measure.map_apply (hR.prodMk measurable_id) (ha.prod hb)]
    rfl
  have he : K =ᵐ[μ.map R] L.map f := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hR measurable_id ?_
    rw [Measure.compProd_map hf, aux, Measure.map_map (measurable_id.prodMap hf) hg]
    conv_lhs => rw [← hlaw, Measure.map_map (hR.prodMk measurable_id) hf]
    exact congrArg (Measure.map · (μ.prod ν)) (funext fun p ↦ Prod.ext (hinv p) rfl)
  filter_upwards [ae_of_ae_map hR.aemeasurable he] with s hs
  rw [Kernel.map_apply _ hf, show L = K ×ₖ Kernel.const X ν from rfl, Kernel.prod_apply,
    Kernel.const_apply] at hs
  exact hs.symm

end ProbabilityTheory
