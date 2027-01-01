/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Planar rotations and global solutions of differential equations

Two auxiliary facts for the price cycles in Scarf's example (Section 6).

* `exists_solution_of_compactSupport`: a continuously differentiable vector field with compact
  support has a solution for all times from every starting point;
* `exists_quarter_turn`, `exists_return`: if `u' = -a v` and `v' = b u` with coefficients `a` and
  `b` that are bounded below by a positive number, then `(u, v)` turns round the origin and crosses
  the positive `u`-axis again and again.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open Set Filter Topology Metric
open scoped Manifold NNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- A continuously differentiable vector field with compact support has a solution for all times. -/
theorem exists_solution_of_compactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (F (γ t)) t := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF.continuous
  obtain ⟨K, hK⟩ := hF.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  set L : ℝ≥0 := ⟨C, hC0⟩ + 1 with hL
  have hL0 : (0 : ℝ) < L := by
    rw [hL]; exact add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) one_pos
  have hε : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
  have hsec : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, F y⟩ : TangentBundle 𝓘(ℝ, E) E)) := contMDiff_vectorSpace_iff_contDiff.2 hF
  have huni : ∀ y : E, ∃ γ : ℝ → E, γ 0 = y ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ F (Ioo (-(1 / (L : ℝ))) (1 / L)) := by
    intro y
    have hPL : IsPicardLindelof (fun _ ↦ F) (⟨0, by constructor <;> linarith⟩ :
        Icc (-(1 / (L : ℝ))) (1 / L))
        y 1 0 L K := by
      refine IsPicardLindelof.of_time_independent (fun z _ ↦ (hC z).trans ?_)
        (hK.lipschitzOnWith) ?_
      · rw [hL]; exact (le_add_of_nonneg_right zero_le_one)
      · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero]
        rw [mul_one_div_cancel hL0.ne']
    obtain ⟨γ, h0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨γ, h0, fun t ht ↦ ?_⟩
    have h1 : HasDerivAt γ (F (γ t)) t :=
      (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 h1)).hasMFDerivWithinAt
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (v := F) hsec hε huni x
  exact ⟨γ, h0, fun t ↦ hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 (hγ t))⟩

/-! ### Rotation in the plane -/

/-- `u' = -a v` and `v' = b u` from time `0` on, with coefficients of at least `c`. -/
structure IsRotation (c : ℝ) (u v a b : ℝ → ℝ) : Prop where
  hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (-(a t * v t)) (Ici 0) t
  hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (b t * u t) (Ici 0) t
  ha : ∀ t, 0 ≤ t → c ≤ a t
  hb : ∀ t, 0 ≤ t → c ≤ b t

namespace IsRotation

variable {c : ℝ} {u v a b : ℝ → ℝ}

lemma turn (h : IsRotation c u v a b) : IsRotation c v (fun t ↦ -u t) b a where
  hu t ht := by simpa using h.hv t ht
  hv t ht := (h.hu t ht).neg.congr_deriv (neg_neg _)
  ha := h.hb
  hb := h.ha

/-- In the quadrant `u > 0`, `v ≥ 0`, the point moves to the positive `v`-axis in finite time. -/
theorem exists_quarter_turn (h : IsRotation c u v a b) (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s)
    (hus : 0 < u s)
    (hvs : 0 ≤ v s) : ∃ s', s < s' ∧ u s' = 0 ∧ 0 < v s' := by
  have hcu : ContinuousOn u (Ici 0) := fun t ht ↦ (h.hu t ht).continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun t ht ↦ (h.hv t ht).continuousWithinAt
  have hsub : ∀ {r r' : ℝ}, 0 ≤ r → Icc r r' ⊆ Ici 0 := fun hr t ht ↦ hr.trans ht.1
  have hvinc : ∀ {r r' : ℝ}, s ≤ r → (∀ t ∈ Ico r r', 0 < u t) → StrictMonoOn v (Icc r r') := by
    intro r r' hr hpos
    have hr0 := hs.trans hr
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcv.mono (hsub hr0)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hr0.trans_lt ht.1
    rw [((h.hv t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).deriv]
    exact mul_pos (hc.trans_le (h.hb t ht0.le)) (hpos t ⟨ht.1.le, ht.2⟩)
  -- `u` has a zero after `s`
  have hzero : ∃ t, s ≤ t ∧ u t ≤ 0 := by
    by_contra hne
    push Not at hne
    have h1 : v s < v (s + 1) :=
      hvinc le_rfl (fun t ht ↦ hne t ht.1) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    set d := v (s + 1) with hd
    have hd0 : 0 < d := hvs.trans_lt h1
    have h2 : ∀ t, s + 1 ≤ t → d ≤ v t := fun t ht ↦
      (hvinc (by linarith) (fun r hr ↦ hne r (by linarith [hr.1]))).monotoneOn ⟨le_rfl,
        ht⟩ ⟨ht, le_rfl⟩ ht
    have hcd : 0 < c * d := mul_pos hc hd0
    set T := s + 1 + u (s + 1) / (c * d) with hT
    have hT1 : s + 1 ≤ T := by
      rw [hT]; linarith [div_pos (hne (s + 1) (by linarith)) hcd]
    -- `u + c d t` does not increase
    have h3 : AntitoneOn (fun t ↦ u t + c * d * t) (Icc (s + 1) T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((hcu.mono (hsub (by linarith))).add (by fun_prop)) (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (((h.hu t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).differentiableAt.add
          (by fun_prop)).differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h4 :=
          ((h.hu t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).add ((hasDerivAt_id t).const_mul (c * d))
        rw [show (fun t ↦ u t + c * d * t) = u + fun y ↦ c * d * id y from rfl, h4.deriv]
        have h5 := h2 t ht.1.le
        have h6 := h.ha t ht0.le
        nlinarith [mul_le_mul h6 h5 hd0.le (hc.le.trans h6)]
    have h4 := h3 ⟨le_rfl, hT1⟩ ⟨hT1, le_rfl⟩ hT1
    have h5 := hne T (by linarith)
    have h6 : c * d * T = c * d * (s + 1) + u (s + 1) := by
      rw [hT, mul_add, mul_div_cancel₀ _ hcd.ne']
    simp only [h6] at h4
    linarith
  obtain ⟨t₁, ht₁, hut₁⟩ := hzero
  -- the first zero
  set A := Icc s t₁ ∩ u ⁻¹' Iic 0 with hA
  have hAc : IsCompact A := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hcu.mono (hsub hs)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hut₁⟩
  have hτ := hAc.sInf_mem hAne
  set τ := sInf A with hτdef
  have hbefore : ∀ t ∈ Ico s τ, 0 < u t := fun t ht ↦ by
    by_contra h1
    exact absurd (csInf_le hAc.bddBelow ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, not_lt.1 h1⟩) (not_le.2 ht.2)
  have hsτ : s < τ := lt_of_le_of_ne hτ.1.1 fun h1 ↦ by
    have : u τ ≤ 0 := hτ.2
    rw [← h1] at this; linarith
  have h1 : 0 ≤ u τ := by
    have h2 : ContinuousWithinAt u (Ico s τ) τ :=
      (hcu τ (hs.trans hsτ.le)).mono fun t ht ↦ hs.trans ht.1
    have : (𝓝[Ico s τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsτ.ne]; exact ⟨hsτ.le, le_rfl⟩
    refine ge_of_tendsto h2.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hbefore t ht).le
  exact ⟨τ, hsτ, le_antisymm hτ.2 h1,
    hvs.trans_lt (hvinc le_rfl hbefore ⟨le_rfl, hsτ.le⟩ ⟨hsτ.le, le_rfl⟩ hsτ)⟩

/-- A point that is not the origin crosses the positive `u`-axis at some later date. -/
theorem exists_return (h : IsRotation c u v a b) (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s)
    (hne : u s ≠ 0 ∨ v s ≠ 0) :
    ∃ s', s < s' ∧ 0 < u s' ∧ v s' = 0 := by
  have h2 := h.turn
  have h3 := h2.turn
  have h4 := h3.turn
  -- from the fourth quadrant
  have q4 : ∀ r, 0 ≤ r → v r < 0 → 0 ≤ u r → ∃ s', r < s' ∧ 0 < u s' ∧ v s' = 0 :=
    fun r hr hv hu ↦ by
    obtain ⟨s', e1, e2, e3⟩ :=
      h4.exists_quarter_turn hc hr (s := r) (by simpa using hv) (by simpa using hu)
    exact ⟨s', e1, by simpa using e3, by simpa using e2⟩
  have q3 : ∀ r, 0 ≤ r → u r < 0 → v r ≤ 0 → ∃ s', r < s' ∧ 0 < u s' ∧ v s' = 0 :=
    fun r hr hu hv ↦ by
    obtain ⟨s', e1, e2, e3⟩ :=
      h3.exists_quarter_turn hc hr (s := r) (by simpa using hu) (by simpa using hv)
    obtain ⟨s'', e4, e5⟩ :=
      q4 s' (hr.trans e1.le) (by simpa using e3) (by simpa using (neg_eq_zero.1 e2).ge)
    exact ⟨s'', e1.trans e4, e5⟩
  have q2 : ∀ r, 0 ≤ r → 0 < v r → u r ≤ 0 → ∃ s', r < s' ∧ 0 < u s' ∧ v s' = 0 :=
    fun r hr hv hu ↦ by
    obtain ⟨s', e1, e2, e3⟩ := h2.exists_quarter_turn hc hr (s := r) hv (by simpa using hu)
    obtain ⟨s'', e4, e5⟩ := q3 s' (hr.trans e1.le) (by simpa using e3) e2.le
    exact ⟨s'', e1.trans e4, e5⟩
  rcases lt_trichotomy (u s) 0 with hu | hu | hu
  · rcases le_or_gt (v s) 0 with hv | hv
    · exact q3 s hs hu hv
    · exact q2 s hs hv hu.le
  · rcases lt_trichotomy (v s) 0 with hv | hv | hv
    · exact q4 s hs hv hu.ge
    · exact absurd hv (hne.resolve_left (not_not.2 hu))
    · exact q2 s hs hv hu.le
  · rcases lt_or_ge (v s) 0 with hv | hv
    · exact q4 s hs hv hu.le
    · obtain ⟨s', e1, e2, e3⟩ := h.exists_quarter_turn hc hs hu hv
      obtain ⟨s'', e4, e5⟩ := q2 s' (hs.trans e1.le) e3 e2.le
      exact ⟨s'', e1.trans e4, e5⟩

end IsRotation

end PostedPrices
