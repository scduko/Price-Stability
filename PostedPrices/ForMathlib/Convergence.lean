/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Convergence to the zero set of a lower semicontinuous function

If the error tends to zero, compactness and lower semicontinuity imply convergence to its zero set.
-/

open Filter Set Topology

@[expose] public section

/-- If a lower semicontinuous function `f ≥ 0` on a compact space goes to zero along a filter, then
the points converge to the set of zeros of `f`: they are eventually in each of its
neighbourhoods. -/
theorem LowerSemicontinuous.tendsto_nhdsSet {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter ι} {f : X → ℝ} (hf : LowerSemicontinuous f) (h0 : ∀ x, 0 ≤ f x) {u : ι → X}
    (hu : Tendsto (fun i ↦ f (u i)) l (𝓝 0)) : Tendsto u l (𝓝ˢ {x | f x = 0}) := by
  intro U hU
  obtain ⟨O, hO, hWO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU
  change ∀ᶠ i in l, u i ∈ U
  rcases Oᶜ.eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun i ↦ hOU ?_
    by_contra hcon
    exact (he ▸ (show u i ∈ Oᶜ from hcon) : u i ∈ (∅ : Set X))
  obtain ⟨x₀, hx₀, hmin⟩ := (hf.lowerSemicontinuousOn Oᶜ).exists_isMinOn hne
    hO.isClosed_compl.isCompact
  have hpos : 0 < f x₀ := lt_of_le_of_ne (h0 _) fun h ↦ hx₀ (hWO h.symm)
  filter_upwards [hu.eventually (gt_mem_nhds hpos)] with i hi
  refine hOU ?_
  by_contra hcon
  exact absurd (hmin hcon) (not_le.2 hi)
