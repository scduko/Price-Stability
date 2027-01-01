/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.ForMathlib.ConditionalResampling
public import CompetitiveEquilibriumStability.OnlineAppendix.QueuePrices

/-!
# Learning a queue without learning future draws

For Proposition OA.3, condition on the observations up to the start of a period. Resampling
any future test coordinate leaves all these observations unchanged. Almost every posterior
therefore admits the same integration over a fresh draw as the prior, simultaneously for all
future tests and independently of the strategy used after the history.
-/

open MeasureTheory Set ProbabilityTheory Filter

@[expose] public noncomputable section

namespace PostedPrices.QueueInformation

variable {j : Fin 2} {d : ℝ} {ν : Measure State} {k : Fin 2 × ℕ}

/-- Given current information, the indicated draw can be replaced by an independent copy. -/
def Fresh (ν : Measure State) (k : Fin 2 × ℕ) : Prop :=
  (ν.prod (volume : Measure unitInterval)).map (fun p ↦ Function.update p.1 k p.2) = ν

lemma fresh_prior (k : Fin 2 × ℕ) : Fresh prior k :=
  Measure.infinitePi_map_update (fun _ ↦ volume) k

lemma Fresh.integral [IsProbabilityMeasure ν] (h : Fresh ν k) {f : State → ℝ}
    (hf : Measurable f) (hi : Integrable f ν) :
    ∫ s, f s ∂ν = ∫ s, ∫ u : unitInterval, f (Function.update s k u) ∂volume ∂ν := by
  let g : State × unitInterval → State := fun p ↦ Function.update p.1 k p.2
  have hg : Measurable g := measurable_update_prod k
  have he : (ν.prod volume).map g = ν := h
  have h1 : Integrable (f ∘ g) (ν.prod volume) :=
    (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).1 (he.symm ▸ hi)
  calc
    _ = ∫ p, (f ∘ g) p ∂ν.prod volume := by
      rw [Function.comp_def, ← integral_map hg.aemeasurable hf.aestronglyMeasurable, he]
    _ = _ := integral_prod _ h1

lemma Fresh.integral_next_draw [IsProbabilityMeasure ν] {n : ℕ} (h : Fresh ν (j, n)) :
    ∫ s, next (draw s j n) ∂ν = 7 / 4 := by
  have hm : Measurable (fun s ↦ next (draw s j n)) := measurable_next.comp (measurable_draw j n)
  have hi : Integrable (fun s ↦ next (draw s j n)) ν := by
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun s ↦ ?_)
    obtain ⟨h1, h2⟩ := next_mem (draw s j n)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ next (draw s j n))]
    exact h2
  rw [h.integral hm hi]
  simp only [draw, Function.update_self, integral_next, integral_const, probReal_univ, one_smul]

variable (hd : Admissible d)

/-- Regular conditional distribution of the whole state, given the recorded observations. -/
def posterior (j : Fin 2) (t : ℕ) (s : State) : Measure State :=
  let R := (problem hd j).observed (rule d j) t
  condDistrib id R prior (R s)

theorem isPosterior (j : Fin 2) (t : ℕ) :
    IsPosterior ((problem hd j).past (rule d j) t) prior (posterior hd j t) where
  prob _ := by unfold posterior; infer_instance
  measurable _ hs := measurable_condDistrib hs
  lintegral _ _ hA hs := setLIntegral_condDistrib_of_measurableSet
    (View.measurable_observed (rule d j) t) aemeasurable_id hs hA

/-- The posterior generates the recorded history almost surely. For every later test the
seller's fresh draw still has the replacement property. -/
theorem ae_posterior (j : Fin 2) (t : ℕ) :
    ∀ᵐ s ∂prior,
      (∀ᵐ s' ∂posterior hd j t s,
        (problem hd j).hist (rule d j) s' t = (problem hd j).hist (rule d j) s t) ∧
      ∀ r, t ≤ r → r % 2 = (j : ℕ) → Fresh (posterior hd j t s) (j, r / 2) := by
  let R := (problem hd j).observed (rule d j) t
  have hR : Measurable R := View.measurable_observed _ _
  refine Filter.Eventually.and ?_ (ae_all_iff.2 fun r ↦ ?_)
  · filter_upwards [condDistrib_ae_observation (μ := prior) hR] with s hs
    exact hs.mono fun _ he ↦ View.hist_eq_iff.2 he
  by_cases h : t ≤ r ∧ r % 2 = (j : ℕ)
  · have hinv : ∀ p : State × unitInterval, R (Function.update p.1 (j, r / 2) p.2) = R p.1 := by
      intro p
      apply View.hist_eq_iff.1
      unfold problem
      rw [View.comap_hist, View.comap_hist]
      exact Market.view_hist_congr (rule d j) fun l hl ↦
        path_congr hd h.2 (fun k hk ↦ Function.update_of_ne hk _ _) (hl.trans_le h.1)
    exact (condDistrib_map_update hR (measurable_update_prod (j, r / 2))
      (fresh_prior _) hinv).mono fun _ hs _ _ ↦ hs
  · exact Eventually.of_forall fun _ h1 h2 ↦ (h ⟨h1, h2⟩).elim

end PostedPrices.QueueInformation
