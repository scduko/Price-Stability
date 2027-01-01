/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Market.PriceSpace
public import MathEconLib.ForMathlib.Schauder

/-!
# A fixed-point theorem for posted prices

Posted prices for a good form a convex compact subset of `L¹(0,1]`. So a continuous map from a
finite product of such sets into itself has a fixed point, by the Schauder fixed-point theorem of
MathEconLib. This is used in Step 3 of the proof of Lemma OA.2.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace PostedPrice

variable {g : Good}

/-- The space `L¹(0,1]`. -/
abbrev L1 : Type := Lp ℝ 1 (volume.restrict (Ioc (0 : ℝ) 1))

lemma memLp (P : PostedPrice g) : MemLp P 1 (volume.restrict (Ioc (0 : ℝ) 1)) :=
  memLp_one_iff_integrable.2 P.integrableOn

/-- Posted prices as elements of `L¹(0,1]`. -/
def toL1 (P : PostedPrice g) : L1 := P.memLp.toLp P

lemma isometry_toL1 : Isometry (toL1 : PostedPrice g → L1) := by
  refine Isometry.of_dist_eq fun P P' ↦ ?_
  rw [dist_eq_norm, toL1, toL1, ← MemLp.toLp_sub, Lp.norm_toLp,
    eLpNorm_one_eq_lintegral_eNorm (P.integrableOn.sub P'.integrableOn).aestronglyMeasurable,
    dist_def]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrableOn_sub _ _).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]

/-- A convex combination of posted prices. -/
def mix (P P' : PostedPrice g) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    PostedPrice g where
  toFun x := s * P x + t * P' x
  mono' x y h := add_le_add (mul_le_mul_of_nonneg_left (P.mono h) hs)
    (mul_le_mul_of_nonneg_left (P'.mono h) ht)
  leftCts' x := ((P.leftCts x).const_mul s).add ((P'.leftCts x).const_mul t)
  mem' x := by
    have := convex_Icc g.k g.abar (P.mem x) (P'.mem x) hs ht hst
    exact this
  eq_low' x hx := by rw [P.eq_low hx, P'.eq_low hx, ← add_mul, hst, one_mul]
  eq_high' x hx := by rw [P.eq_high hx, P'.eq_high hx]

lemma convex_range_toL1 : Convex ℝ (range (toL1 : PostedPrice g → L1)) := by
  rintro _ ⟨P, rfl⟩ _ ⟨P', rfl⟩ s t hs ht hst
  refine ⟨mix P P' s t hs ht hst, ?_⟩
  rw [toL1, toL1, toL1, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  rfl

/-- A continuous map from a product of spaces of posted prices into itself has a fixed
point. -/
theorem exists_fixedPoint {C : Type*} {G : C → Good}
    (F : (∀ c, PostedPrice (G c)) → ∀ c, PostedPrice (G c)) (hF : Continuous F) :
    ∃ P, F P = P := by
  let e : (∀ c, PostedPrice (G c)) → C → L1 := fun P c ↦ (P c).toL1
  have he : Continuous e :=
    continuous_pi fun c ↦ isometry_toL1.continuous.comp (continuous_apply c)
  have hinj : Function.Injective e := fun P P' h ↦
    funext fun c ↦ isometry_toL1.injective (congrFun h c)
  have hemb : IsEmbedding e := (he.isClosedEmbedding hinj).isEmbedding
  let K : Set (C → L1) := range e
  have hK : IsCompact K := isCompact_range he
  have hK' : Convex ℝ K := by
    have : K = {f | ∀ c, f c ∈ range (toL1 : PostedPrice (G c) → L1)} := by
      ext f
      constructor
      · rintro ⟨P, rfl⟩ c; exact ⟨P c, rfl⟩
      · intro h
        choose P hP using h
        exact ⟨P, funext hP⟩
    rw [this]
    intro f hf f' hf' s t hs ht hst c
    exact convex_range_toL1 (hf c) (hf' c) hs ht hst
  let E : (∀ c, PostedPrice (G c)) ≃ₜ K := hemb.toHomeomorph
  obtain ⟨x, hx⟩ := Continuous.exists_fixedPt_of_isConvex_isCompact hK hK'
    (range_nonempty e) (f := fun x ↦ E (F (E.symm x)))
    (E.continuous.comp (hF.comp E.symm.continuous))
  refine ⟨E.symm x, ?_⟩
  have := congrArg E.symm hx
  rwa [E.symm_apply_apply] at this

end PostedPrice

end PostedPrices
