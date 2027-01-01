/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProductMeasure

/-!
# Replacing one of many independent draws

`MeasureTheory.Measure.infinitePi_map_update`: if one coordinate of a family of independent random
variables is replaced by an independent copy, the distribution of the family does not change. So the
expected value of a function of the family can be computed by first integrating over a single
coordinate.
-/

open MeasureTheory Set

@[expose] public section

namespace MeasureTheory.Measure

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

lemma _root_.measurable_update_prod (k : ι) :
    Measurable fun p : (∀ i, X i) × X k ↦ Function.update p.1 k p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  rcases eq_or_ne i k with rfl | h
  · simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Replacing the draw `k` by an independent one does not change the distribution. -/
theorem infinitePi_map_update (π : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (π i)] (k : ι) :
    ((infinitePi π).prod (π k)).map (fun p ↦ Function.update p.1 k p.2) = infinitePi π := by
  refine eq_infinitePi _ fun I B hB ↦ ?_
  rw [map_apply (measurable_update_prod k)
    (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ hB i)]
  have h1 : (fun p : (∀ i, X i) × X k ↦ Function.update p.1 k p.2) ⁻¹' (I : Set ι).pi B =
      ((I.erase k : Finset ι) : Set ι).pi B ×ˢ (if k ∈ I then B k else univ) := by
    ext ⟨s, x⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi ↦ by simpa [Function.update_of_ne hi.1] using h i hi.2, ?_⟩
      split_ifs with ht
      · simpa using h k ht
      · trivial
    · rintro ⟨h2, h3⟩ i hi
      rcases eq_or_ne i k with rfl | hne
      · simpa [hi] using h3
      · simpa [Function.update_of_ne hne] using h2 i ⟨hne, hi⟩
  rw [h1, prod_prod, infinitePi_pi _ fun i _ ↦ hB i]
  split_ifs with ht
  · rw [mul_comm, Finset.mul_prod_erase I (fun i ↦ π i (B i)) ht]
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem ht]

/-- The expected value of a function of independent draws, computed by integrating over the draw `k`
first. -/
theorem integral_infinitePi_update (π : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (π i)] (k : ι)
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) (hint : Integrable f (infinitePi π)) :
    ∫ s, f s ∂(infinitePi π) = ∫ s, ∫ x, f (Function.update s k x) ∂(π k) ∂(infinitePi π) := by
  have hm := measurable_update_prod (X := X) k
  have h1 : Integrable (fun p : (∀ i, X i) × X k ↦ f (Function.update p.1 k p.2))
      ((infinitePi π).prod (π k)) := by
    rw [← infinitePi_map_update π k] at hint
    exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).1 hint
  conv_lhs => rw [← infinitePi_map_update π k, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ h1

end MeasureTheory.Measure
