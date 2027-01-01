/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Extensions.ContinuumGoods

/-!
# An index for prices across a continuum of goods (Online Appendix OA.7.1–OA.7.2)

An index that aggregates prices across a continuum of goods need not be continuous in the
product topology. The existence theorem `Economy.nonempty_W_of_continuous` then need not apply.
Here the clearing price `C j s` depends on posted prices through a finite-dimensional index

  `s = ∫_J ∫_0^1 G j (P j x) dx dν(j)`.

The measure `ν` on goods is finite. It need not be a probability measure or give individual goods
zero weight. The aggregate pricing error `Γ_ν(P)` integrates the pricing error of each good with
respect to `ν`. The Online Appendix writes `γ_j` for `C j`, `g_j` for `G j`, `ξ(P)` for
`index ν G P`, and `𝒯` for `nextIndex ν G C`.

**Proposition OA.4** consists of the following statements:

* `Economy.HasIndex.isCompact_fixedPoints`, `Economy.HasIndex.nonempty_fixedPoints`: the set `F` of
  fixed points of `𝒯` is compact and not empty;
* `Economy.HasIndex.mem_W_iff`, `Economy.HasIndex.ae_Γat_eq_zero_iff`: the competitive profiles are
  the prices `C j s` for `s` in `F`. The first statement is about profiles that are competitive for
  every good, and the second is about those that are competitive for almost every good;
* `Economy.HasIndex.enorm_index_sub_le`: the inequality `‖ξ(P) - 𝒯(ξ(P))‖ ≤ L Γ_ν(P)`;
* `Economy.HasIndex.tendsto_infDist₁` shows that if aggregate pricing error tends to zero, the
  distance `dist₁` from posted prices to the set of competitive profiles tends to zero.
* `Economy.HasIndex.existsUnique_of_contraction`, `Economy.HasIndex.dist₁_le_of_contraction`: if
  `C j` is Lipschitz with constant `q` for almost every good and `ρ = L q ν(J) < 1`, there is
  exactly one competitive profile. The distance to it is at most `Γ_ν(P) / (1 - ρ)`.

The learning results in OA.7.2 use the bounds from
`CompetitiveEquilibriumStability.Extensions.ContinuumGoods`:

* `Economy.HasIndex.tendsto_of_foresees`: convergence to the competitive set if almost all firms of
  almost all goods price optimally and end up sure of what they will see;
* `Economy.HasIndex.tendsto_of_isNashOver`: convergence in a Nash equilibrium, for every economy
  that has a positive probability.

The online appendix supposes that the lengths `V_j` of the price ranges are integrable, and so do
we. In `Economy.HasIndex`, the bounds on `G j` and `C j` hold for every good, and not only for
almost every good. Every finite-dimensional normed space is allowed for the index, and not only a
Euclidean space.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.7.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [MeasurableSpace J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The index of posted prices. Integrate `G l (P l x)` over units `x ∈ (0,1]` of each good `l`,
then integrate over goods with respect to `ν`. -/
def index (ν : Measure J) (G : J → ℝ → F) (P : M.Posted) : F :=
  ∫ l, (∫ x in Ioc (0 : ℝ) 1, G l (P l x)) ∂ν

/-- In the economy `θ`, the clearing price of every good `j` is `C j s`, where `s` is the index of
posted prices for the function `G`. The function `G` is bounded by `R` and Lipschitz with constant
`L`. -/
structure HasIndex (E : Economy M Θ) (θ : Θ) (ν : Measure J) (G : J → ℝ → F) (C : J → F → ℝ)
    (R L : ℝ) : Prop where
  clearing : ∀ j P, E.c j P θ = C j (index ν G P)
  mem : ∀ j s, C j s ∈ (M.good j).A
  continuous : ∀ j, Continuous (C j)
  bound : ∀ l, ∀ y ∈ (M.good l).A, ‖G l y‖ ≤ R
  lipschitz : ∀ l, ∀ y ∈ (M.good l).A, ∀ y' ∈ (M.good l).A, ‖G l y - G l y'‖ ≤ L * |y - y'|
  measurable_C : ∀ s, AEMeasurable (fun l ↦ C l s) ν
  measurable_G : ∀ s, AEStronglyMeasurable (fun l ↦ G l (C l s)) ν

/-- The distance `∫_J ∫_0^1 |P_j(x) - p_j| dx dν(j)` between posted prices `P` and the uniform
prices `p`. -/
def dist₁ (ν : Measure J) (P : M.Posted) (p : J → ℝ) : ℝ≥0∞ :=
  ∫⁻ j, ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 1, |P j x - p j|) ∂ν

/-- The index of the clearing prices if the index of posted prices is `s`. -/
def nextIndex (ν : Measure J) (G : J → ℝ → F) (C : J → F → ℝ) (s : F) : F := ∫ l, G l (C l s) ∂ν

namespace HasIndex

variable [CompleteSpace F] {θ : Θ} {ν : Measure J} {G : J → ℝ → F} {C : J → F → ℝ} {R L : ℝ}

omit [MeasurableSpace J] [NormedSpace ℝ F] [CompleteSpace F] in
lemma continuousOn_of_lipschitz {l : J}
    (h : ∀ y ∈ (M.good l).A, ∀ y' ∈ (M.good l).A, ‖G l y - G l y'‖ ≤ L * |y - y'|) :
    ContinuousOn (G l) (M.good l).A := by
  have : LipschitzOnWith (Real.toNNReal L) (G l) (M.good l).A :=
    LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact (h y hy y' hy').trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
  exact this.continuousOn

omit [CompleteSpace F] in
/-- `G l` of a posted price is integrable over the units of good `l`. -/
lemma integrable_units (h : E.HasIndex θ ν G C R L) (P : M.Posted) (l : J) :
    IntegrableOn (fun x ↦ G l (P l x)) (Ioc (0 : ℝ) 1) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) := ⟨by simp⟩
  refine Integrable.of_bound ?_ R (Eventually.of_forall fun x ↦ h.bound l _ ((P l).mem x))
  have hc := continuousOn_of_lipschitz (h.lipschitz l)
  have hA : MeasurableSet (M.good l).A := measurableSet_Icc
  -- extend `G l` from the interval `A` to a continuous function
  have h1 : Continuous fun y ↦ G l (M.clamp l y) :=
    hc.comp_continuous (M.continuous_clamp l) fun y ↦ M.clamp_mem l y
  have h2 : (fun x ↦ G l (P l x)) = (fun y ↦ G l (M.clamp l y)) ∘ P l := by
    funext x; simp only [Function.comp_apply, M.clamp_of_mem ((P l).mem x)]
  rw [h2]
  exact h1.comp_aestronglyMeasurable (P l).measurable.aestronglyMeasurable

omit [CompleteSpace F] in
lemma norm_units_le (h : E.HasIndex θ ν G C R L) (P : M.Posted) (l : J) :
    ‖∫ x in Ioc (0 : ℝ) 1, G l (P l x)‖ ≤ R := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (by simp)
    fun x _ ↦ h.bound l _ ((P l).mem x)
  simpa using this

/-- For the prices of a single good, the index differs from that of the clearing price by at most
`L` times the pricing error. -/
lemma norm_units_sub_le (h : E.HasIndex θ ν G C R L) (P : M.Posted) (l : J) :
    ‖(∫ x in Ioc (0 : ℝ) 1, G l (P l x)) - G l (E.c l P θ)‖ ≤ L * E.Γat l P θ := by
  have h1 : G l (E.c l P θ) = ∫ _ in Ioc (0 : ℝ) 1, G l (E.c l P θ) := by simp
  rw [h1, ← integral_sub (h.integrable_units P l) (integrable_const _)]
  unfold Γat
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun x ↦
    h.lipschitz l _ ((P l).mem x) _ (E.c_mem_A l P θ))
  have h2 : Integrable (fun x ↦ |P l x - PostedPrice.uniform (E.c l P θ) (E.c_mem_A l P θ) x|)
      (volume.restrict (Ioc (0 : ℝ) 1)) := PostedPrice.integrableOn_sub _ _
  refine (h2.congr ?_).const_mul _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [PostedPrice.uniform_apply (E.c_mem_A l P θ) hx]

lemma index_uni {p : J → ℝ} (hp : p ∈ M.A) : index ν G (M.uni p) = ∫ l, G l (p l) ∂ν := by
  unfold index
  refine integral_congr_ae (Eventually.of_forall fun l ↦ ?_)
  have h1 : ∫ x in Ioc (0 : ℝ) 1, G l (M.uni p l x) = ∫ _ in Ioc (0 : ℝ) 1, G l (p l) :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      simp only [Market.uni_apply_apply (hp l) hx]
  simp only [h1]
  simp

/-- **Proposition OA.4: competitive profiles are fixed points of the index.** -/
theorem mem_W_iff (h : E.HasIndex θ ν G C R L) {p : J → ℝ} :
    p ∈ E.W θ ↔ ∃ s, nextIndex ν G C s = s ∧ ∀ j, p j = C j s := by
  constructor
  · rintro ⟨hp, hc⟩
    have h1 : ∀ j, p j = C j (index ν G (M.uni p)) := fun j ↦ by rw [← h.clearing, hc j]
    refine ⟨index ν G (M.uni p), ?_, h1⟩
    unfold nextIndex
    rw [index_uni hp] at h1 ⊢
    exact integral_congr_ae (Eventually.of_forall fun l ↦ by simp only [← h1 l])
  · rintro ⟨s, hs, hps⟩
    have hp : p ∈ M.A := fun j ↦ by rw [hps j]; exact h.mem j s
    refine ⟨hp, fun j ↦ ?_⟩
    rw [h.clearing, index_uni hp, hps j]
    congr 1
    refine Eq.trans ?_ hs
    exact integral_congr_ae (Eventually.of_forall fun l ↦ by simp only [hps l])

/-- If there is a single fixed point, there is a single competitive equilibrium. -/
lemma W_eq_singleton (h : E.HasIndex θ ν G C R L) {s : F}
    (hs : ∀ s', nextIndex ν G C s' = s' ↔ s' = s) : E.W θ = {fun j ↦ C j s} := by
  ext p
  rw [h.mem_W_iff, mem_singleton_iff]
  constructor
  · rintro ⟨s', hs', hp⟩
    funext j; rw [hp j, (hs s').1 hs']
  · rintro rfl
    exact ⟨s, (hs s).2 rfl, fun _ ↦ rfl⟩

/-- **Proposition OA.4: competitive profiles are fixed points of the index**, for profiles that are
uniform within almost every market and clear almost every market. These are the profiles for which
almost all pricing errors are zero. -/
theorem ae_Γat_eq_zero_iff (h : E.HasIndex θ ν G C R L) (P : M.Posted) :
    (∀ᵐ j ∂ν, E.Γat j P θ = 0) ↔
      ∃ s, nextIndex ν G C s = s ∧ ∀ᵐ j ∂ν, P j = PostedPrice.uniform (C j s) (h.mem j s) := by
  constructor
  · intro h0
    refine ⟨index ν G P, integral_congr_ae ?_, ?_⟩
    · filter_upwards [h0] with j hj
      have h1 := h.norm_units_sub_le P j
      rw [hj, mul_zero, norm_le_zero_iff, sub_eq_zero, h.clearing] at h1
      exact h1.symm
    · filter_upwards [h0] with j hj
      rw [Γat_eq_dist, dist_eq_zero] at hj
      exact hj.trans (Market.uniform_congr _ (h.clearing j P).symm).symm
  · rintro ⟨s, hs, hP⟩
    have h1 : index ν G P = s := by
      refine Eq.trans (integral_congr_ae ?_) hs
      filter_upwards [hP] with j hj
      have h2 : ∫ x in Ioc (0 : ℝ) 1, G j (P j x) = ∫ _ in Ioc (0 : ℝ) 1, G j (C j s) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          simp only [hj, PostedPrice.uniform_apply (h.mem j s) hx]
      rw [h2]; simp
    filter_upwards [hP] with j hj
    rw [Γat_eq_dist, dist_eq_zero, hj]
    exact Market.uniform_congr _ (by rw [h.clearing, h1])

variable [IsFiniteMeasure ν]

omit [CompleteSpace F] in
lemma integrable_G (h : E.HasIndex θ ν G C R L) (s : F) : Integrable (fun l ↦ G l (C l s)) ν :=
  Integrable.of_bound (h.measurable_G s) R (Eventually.of_forall fun l ↦ h.bound l _ (h.mem l s))

omit [CompleteSpace F] in
lemma continuous_nextIndex (h : E.HasIndex θ ν G C R L) : Continuous (nextIndex ν G C) :=
  continuous_of_dominated (fun s ↦ h.measurable_G s) (bound := fun _ ↦ R)
    (fun s ↦ Eventually.of_forall fun l ↦ h.bound l _ (h.mem l s)) (integrable_const _)
    (Eventually.of_forall fun l ↦ (continuousOn_of_lipschitz (h.lipschitz l)).comp_continuous
      (h.continuous l) fun s ↦ h.mem l s)

omit [CompleteSpace F] in
lemma norm_nextIndex_le (h : E.HasIndex θ ν G C R L) (s : F) :
    ‖nextIndex ν G C s‖ ≤ R * ν.real univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall fun l ↦ h.bound l _ (h.mem l s))

omit [CompleteSpace F] in
lemma norm_index_le (h : E.HasIndex θ ν G C R L) (P : M.Posted) :
    ‖index ν G P‖ ≤ R * ν.real univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall fun l ↦ h.norm_units_le P l)

/-- The posted index differs from the index of the clearing prices by at most `L` times the average
pricing error. -/
lemma enorm_index_sub_le (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {P : M.Posted}
    (hm : AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P l x)) ν) :
    ‖index ν G P - nextIndex ν G C (index ν G P)‖ₑ ≤
      ENNReal.ofReal L * ∫⁻ l, ENNReal.ofReal (E.Γat l P θ) ∂ν := by
  have h1 : Integrable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P l x)) ν :=
    Integrable.of_bound hm R (Eventually.of_forall fun l ↦ h.norm_units_le P l)
  have h2 : index ν G P - nextIndex ν G C (index ν G P) =
      ∫ l, ((∫ x in Ioc (0 : ℝ) 1, G l (P l x)) - G l (C l (index ν G P))) ∂ν :=
    (integral_sub h1 (h.integrable_G _)).symm
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun l ↦ ?_)
  rw [← ENNReal.ofReal_mul hL, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← h.clearing l P]
  exact h.norm_units_sub_le P l

omit [CompleteSpace F] in
/-- If `C j` is Lipschitz with constant `q` for almost every good, then `𝒯` satisfies a Lipschitz
bound with constant `L q ν(J)`. -/
lemma norm_nextIndex_sub_le (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ}
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖) (s s' : F) :
    ‖nextIndex ν G C s - nextIndex ν G C s'‖ ≤ L * q * ν.real univ * ‖s - s'‖ := by
  unfold nextIndex
  rw [← integral_sub (h.integrable_G s) (h.integrable_G s')]
  refine (norm_integral_le_of_norm_le_const (C := L * (q * ‖s - s'‖)) ?_).trans_eq (by ring)
  filter_upwards [hq] with l hl
  exact (h.lipschitz l _ (h.mem l s) _ (h.mem l s')).trans (mul_le_mul_of_nonneg_left (hl s s') hL)

omit [CompleteSpace F] in
/-- **Uniqueness.** If `C j` is Lipschitz with constant `q` for almost every good and
`L q ν(J) < 1`, any two fixed points of the index map coincide. -/
theorem unique_of_contraction (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ}
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖)
    (hsmall : L * q * ν.real univ < 1) {s s' : F} (hs : nextIndex ν G C s = s)
    (hs' : nextIndex ν G C s' = s') : s = s' := by
  have h1 := h.norm_nextIndex_sub_le hL hq s s'
  rw [hs, hs'] at h1
  by_contra hne
  have h2 : 0 < ‖s - s'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

variable [FiniteDimensional ℝ F]

omit [CompleteSpace F] in
/-- **Proposition OA.4: the map `𝒯` has a fixed point**, by Brouwer's theorem. -/
theorem nonempty_fixedPoints (h : E.HasIndex θ ν G C R L) :
    {s | nextIndex ν G C s = s}.Nonempty := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ProperSpace F := FiniteDimensional.proper_real F
  have hR : 0 ≤ R * ν.real univ := (norm_nonneg _).trans (h.norm_nextIndex_le 0)
  obtain ⟨s, -, hs⟩ := h.continuous_nextIndex.continuousOn.exists_fixedPt_of_isConvex_isCompact
    (isCompact_closedBall (0 : F) (R * ν.real univ)) (convex_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self hR⟩ fun s _ ↦ by
      rw [mem_closedBall_zero_iff]; exact h.norm_nextIndex_le s
  exact ⟨s, hs⟩

omit [CompleteSpace F] in
/-- **Proposition OA.4: the set of fixed points is compact.** -/
theorem isCompact_fixedPoints (h : E.HasIndex θ ν G C R L) :
    IsCompact {s | nextIndex ν G C s = s} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ProperSpace F := FiniteDimensional.proper_real F
  refine (isCompact_closedBall (0 : F) (R * ν.real univ)).of_isClosed_subset
    (isClosed_eq h.continuous_nextIndex continuous_id) fun s hs ↦ ?_
  rw [mem_closedBall_zero_iff, ← show nextIndex ν G C s = s from hs]
  exact h.norm_nextIndex_le s

omit [CompleteSpace F] in
/-- **Existence with a price index.** A competitive equilibrium exists. -/
theorem nonempty_W (h : E.HasIndex θ ν G C R L) : (E.W θ).Nonempty := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨s, hs⟩ := h.nonempty_fixedPoints
  exact ⟨fun j ↦ C j s, h.mem_W_iff.2 ⟨s, hs, fun _ ↦ rfl⟩⟩

omit [CompleteSpace F] in
/-- **Proposition OA.4.** If `C j` is Lipschitz with constant `q` for almost every good and
`L q ν(J) < 1`, there is exactly one fixed point and exactly one competitive equilibrium. -/
theorem existsUnique_of_contraction (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ}
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖) (hsmall : L * q * ν.real univ < 1) :
    ∃ s, (∀ s', nextIndex ν G C s' = s' ↔ s' = s) ∧ E.W θ = {fun j ↦ C j s} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨s, hs⟩ := h.nonempty_fixedPoints
  have h1 : ∀ s', nextIndex ν G C s' = s' ↔ s' = s := fun s' ↦
    ⟨fun hs' ↦ h.unique_of_contraction hL hq hsmall hs' hs, by rintro rfl; exact hs⟩
  exact ⟨s, h1, h.W_eq_singleton h1⟩

omit [CompleteSpace F] in
/-- If the aggregate pricing error goes to zero, the index of posted prices is almost a fixed
point. -/
lemma tendsto_index_sub_nextIndex (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun t ↦ index ν G (P t) - nextIndex ν G C (index ν G (P t))) atTop (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  have h2 := ENNReal.Tendsto.const_mul hP (Or.inr (ENNReal.ofReal_ne_top (r := L)))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun t ↦ h.enorm_index_sub_le hL (hm t)

omit [CompleteSpace F] in
/-- If the aggregate pricing error goes to zero, every sequence of periods has a subsequence along
which the index converges to a fixed point. -/
lemma exists_tendsto_index (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) {τ : ℕ → ℕ}
    (hτ : Tendsto τ atTop atTop) :
    ∃ s, nextIndex ν G C s = s ∧ ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun n ↦ index ν G (P (τ (r n)))) atTop (𝓝 s) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨s, -, r, hr, hs⟩ := (isCompact_closedBall (0 : F) (R * ν.real univ)).tendsto_subseq
    (x := fun n ↦ index ν G (P (τ n))) fun n ↦ mem_closedBall_zero_iff.2 (h.norm_index_le _)
  refine ⟨s, ?_, r, hr, hs⟩
  have h1 := (h.tendsto_index_sub_nextIndex hL hm hP).comp (hτ.comp hr.tendsto_atTop)
  have h2 :
      Tendsto (fun n ↦ index ν G (P (τ (r n))) - nextIndex ν G C (index ν G (P (τ (r n))))) atTop
      (𝓝 (s - nextIndex ν G C s)) := hs.sub ((h.continuous_nextIndex.tendsto s).comp hs)
  exact (sub_eq_zero.1 (tendsto_nhds_unique h2 h1)).symm

omit [CompleteSpace F] in
/-- If the aggregate pricing error goes to zero, the index of posted prices converges to
the set of equilibrium indices. -/
theorem tendsto_index (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun t ↦ index ν G (P t)) atTop (𝓝ˢ {s | nextIndex ν G C s = s}) := by
  refine tendsto_of_subseq_tendsto fun τ hτ ↦ ?_
  obtain ⟨s, hs, r, -, h1⟩ := h.exists_tendsto_index hL hm hP hτ
  exact ⟨r, h1.mono_right (nhds_le_nhdsSet hs)⟩

omit [CompleteSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure ν] in
/-- The distance to the profile `C j s` is at most the aggregate pricing error plus the integral
over goods of the absolute change in clearing price as the index changes from `index ν G P` to
`s`. -/
lemma dist₁_le (h : E.HasIndex θ ν G C R L) (P : M.Posted) (s : F) :
    dist₁ ν P (fun j ↦ C j s) ≤ (∫⁻ j, ENNReal.ofReal (E.Γat j P θ) ∂ν) +
      ∫⁻ j, ENNReal.ofReal |C j (index ν G P) - C j s| ∂ν := by
  have hm' : AEMeasurable (fun j ↦ ENNReal.ofReal |C j (index ν G P) - C j s|) ν :=
    (measurable_abs.comp_aemeasurable ((h.measurable_C _).sub (h.measurable_C _))).ennreal_ofReal
  rw [← lintegral_add_right' _ hm']
  refine lintegral_mono fun j ↦ ?_
  dsimp only
  rw [← ENNReal.ofReal_add (E.Γat_nonneg _ _ _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint : ∀ {y : ℝ} (hy : y ∈ (M.good j).A),
      Integrable (fun x ↦ |P j x - y|) (volume.restrict (Ioc (0 : ℝ) 1)) := fun {y} hy ↦ by
    have h2 : Integrable (fun x ↦ |P j x - PostedPrice.uniform y hy x|)
      (volume.restrict (Ioc (0 : ℝ) 1)) := PostedPrice.integrableOn_sub _ _
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [PostedPrice.uniform_apply hy hx]
  have h7 : |C j (index ν G P) - C j s| =
      ∫ _ in Ioc (0 : ℝ) 1, |C j (index ν G P) - C j s| := by simp
  unfold Γat
  rw [h7, ← integral_add (hint (E.c_mem_A j _ θ)) (integrable_const _)]
  refine integral_mono (hint (h.mem j s))
    ((hint (E.c_mem_A j _ θ)).add (integrable_const _)) fun x ↦ ?_
  simp only [h.clearing j P]
  exact abs_sub_le _ _ _

omit [CompleteSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure ν] in
/-- If the aggregate pricing error goes to zero and the index converges to `s`, prices converge to
`C j s`. -/
lemma tendsto_dist₁_of_index (h : E.HasIndex θ ν G C R L)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤)
    {P : ℕ → M.Posted}
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) {s : F}
    (hs : Tendsto (fun t ↦ index ν G (P t)) atTop (𝓝 s)) :
    Tendsto (fun t ↦ dist₁ ν (P t) fun j ↦ C j s) atTop (𝓝 0) := by
  have h3 :
      Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal |C j (index ν G (P t)) - C j s| ∂ν) atTop (𝓝 0) := by
    refine tendsto_lintegral_zero_of_dominated hV
      (fun t j ↦ ENNReal.ofReal_le_ofReal ?_) (Eventually.of_forall fun j ↦ ?_)
    · have h4 := h.mem j (index ν G (P t))
      have h5 := h.mem j s
      rw [abs_le]; unfold Good.V
      exact ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
    · have h4 := ((((h.continuous j).tendsto s).comp hs).sub_const (C j s)).abs
      rw [sub_self, abs_zero] at h4
      have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using h5
  have h6 := hP.add h3
  rw [add_zero] at h6
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ ↦ zero_le)
    fun t ↦ h.dist₁_le (P t) s

omit [CompleteSpace F] in
/-- **Proposition OA.4: convergence to the set of competitive profiles.** If the aggregate pricing
error goes to zero, the distance between posted prices and the set of competitive equilibria goes to
zero. There may be several equilibria. -/
theorem tendsto_infDist₁ (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ⨅ p ∈ E.W θ, dist₁ ν (P t) p) atTop (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  refine tendsto_of_subseq_tendsto fun τ hτ ↦ ?_
  obtain ⟨s, hs, r, hr, h1⟩ := h.exists_tendsto_index hL hm hP hτ
  refine ⟨r, ?_⟩
  have h2 := h.tendsto_dist₁_of_index hV (P := fun n ↦ P (τ (r n)))
    (hP.comp (hτ.comp hr.tendsto_atTop)) h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun n ↦ iInf₂_le (fun j ↦ C j s) (h.mem_W_iff.2 ⟨s, hs, fun _ ↦ rfl⟩)

omit [CompleteSpace F] in
/-- **Convergence with a price index.** Suppose `V_j` is integrable, aggregate pricing error tends
to zero and `s` is the unique fixed point. Then the index tends to `s`, the competitive profile is
unique and posted prices converge to it in `dist₁`. -/
theorem tendsto_prices (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {P : ℕ → M.Posted}
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P t l x)) ν)
    (hP : Tendsto (fun t ↦ ∫⁻ l, ENNReal.ofReal (E.Γat l (P t) θ) ∂ν) atTop (𝓝 0)) {s : F}
    (hs : ∀ s', nextIndex ν G C s' = s' ↔ s' = s) :
    E.W θ = {fun j ↦ C j s} ∧ Tendsto (fun t ↦ index ν G (P t)) atTop (𝓝 s) ∧
      Tendsto (fun t ↦ dist₁ ν (P t) fun j ↦ C j s) atTop (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h1 : Tendsto (fun t ↦ index ν G (P t)) atTop (𝓝 s) := by
    have h2 := h.tendsto_index hL hm hP
    rwa [show {s' | nextIndex ν G C s' = s'} = {s} by ext s'; exact hs s', nhdsSet_singleton] at h2
  exact ⟨h.W_eq_singleton hs, h1, h.tendsto_dist₁_of_index hV hP h1⟩

omit [CompleteSpace F] in
/-- **Proposition OA.4.** Let `C j` be Lipschitz with constant `q` for almost every good, and let
`ρ = L q ν(J) < 1`. At the fixed point `s`, the distance from posted prices to the competitive
profile `C j s` is at most the aggregate pricing error divided by `1 - ρ`. -/
theorem dist₁_le_of_contraction (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖)
    (hsmall : L * q * ν.real univ < 1) {s : F} (hs : nextIndex ν G C s = s) {P : M.Posted}
    (hm : AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l (P l x)) ν) :
    dist₁ ν P (fun j ↦ C j s) ≤
      (∫⁻ j, ENNReal.ofReal (E.Γat j P θ) ∂ν) / ENNReal.ofReal (1 - L * q * ν.real univ) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set ρ := L * q * ν.real univ with hρ
  set I := ∫⁻ j, ENNReal.ofReal (E.Γat j P θ) ∂ν with hI
  set r := ‖index ν G P - s‖ with hr
  have hρ1 : 0 < 1 - ρ := sub_pos.2 hsmall
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hρ1).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  by_cases hItop : I = ⊤
  · rw [hItop]; exact le_top
  -- the index is close to the fixed point
  have h1 : (1 - ρ) * r ≤ L * I.toReal := by
    have h2 : ‖index ν G P - nextIndex ν G C (index ν G P)‖ ≤ L * I.toReal := by
      have h3 := h.enorm_index_sub_le hL hm
      rw [← ofReal_norm, ← hI, ← ENNReal.ofReal_toReal hItop,
        ← ENNReal.ofReal_mul hL] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL ENNReal.toReal_nonneg)).1 h3
    have h4 := h.norm_nextIndex_sub_le hL hq (index ν G P) s
    rw [hs] at h4
    have h5 := norm_sub_le_norm_sub_add_norm_sub (index ν G P) (nextIndex ν G C (index ν G P)) s
    linarith
  have h6 : ∫⁻ j, ENNReal.ofReal |C j (index ν G P) - C j s| ∂ν ≤
      ENNReal.ofReal (q * r * ν.real univ) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hq0 (norm_nonneg _)), ofReal_measureReal, ← lintegral_const]
    exact lintegral_mono_ae (hq.mono fun l hl ↦ ENNReal.ofReal_le_ofReal (hl _ _))
  refine (mul_le_mul_left ((h.dist₁_le P s).trans (add_le_add_right h6 _)) _).trans ?_
  rw [← hI]
  have h7 : 0 ≤ q * r * ν.real univ :=
    mul_nonneg (mul_nonneg hq0 (norm_nonneg _)) measureReal_nonneg
  conv_lhs => rw [← ENNReal.ofReal_toReal hItop]
  conv_rhs => rw [← ENNReal.ofReal_toReal hItop]
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg h7,
    ← ENNReal.ofReal_mul (add_nonneg ENNReal.toReal_nonneg h7)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq0 (measureReal_nonneg (μ := ν) (s := univ)))
  nlinarith [h8]

variable {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sg : ∀ j, M.Posted → Θ → X j}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))} {a : ℕ → M.Asks}
  {β : ℝ} {Q : ∀ j, Firm → Measure (ℕ → (M.single j).Cond () (X j))}
  [∀ j i, IsProbabilityMeasure (Q j i)]

omit [CompleteSpace F] in
/-- **Learning with a continuum of goods and a price index** (OA.7.2). Let
the economy always be `θ`. If almost all firms of almost all goods price optimally and end up sure
of what they will see, prices converge to the set of competitive equilibria. -/
theorem tendsto_of_foresees (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤)
    (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a (fun _ ↦ θ) j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i)) (hfore : ∀ᵐ j ∂ν, ∀ᵐ i,
      (M.viewAt j (X j)).Foresees (Q j i) (φ j i) (E.truthAt sg a (fun _ ↦ θ) j))
    (hm : ∀ t, AEStronglyMeasurable (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l ((a t).posted l x)) ν) :
    Tendsto (fun t ↦ ⨅ p ∈ E.W θ, dist₁ ν (a t).posted p) atTop (𝓝 0) :=
  h.tendsto_infDist₁ hL hV hm
    (tendsto_lintegral_Γat_of_integrable (θ := fun _ ↦ θ) hβ0 hβ1 hV hfol hopt hfore)

omit [CompleteSpace F] [∀ j i, IsProbabilityMeasure (Q j i)] in
/-- **Nash equilibria with a continuum of goods and a price index** (OA.7.2). In a Nash
equilibrium, prices converge to the set of competitive equilibria in every
permanent economy `θ` that has a positive probability. -/
theorem tendsto_of_isNashOver [MeasurableSpace Θ] {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) (hN : E.IsNashOver ν sg Λ β φ a)
    (hθ : Λ {fun _ ↦ θ} ≠ 0)
    (hm : ∀ t, AEStronglyMeasurable
      (fun l ↦ ∫ x in Ioc (0 : ℝ) 1, G l ((a (fun _ ↦ θ) t).posted l x)) ν) :
    Tendsto (fun t ↦ ⨅ p ∈ E.W θ, dist₁ ν (a (fun _ ↦ θ) t).posted p) atTop (𝓝 0) :=
  h.tendsto_infDist₁ hL hV hm (hN.tendsto_lintegral_Γat hβ0 hβ1 hV hθ)

end HasIndex

/-! ### An example -/

/-- The economy with linear demand curves and the clearing prices `C j s`, where `s` is the index of
posted prices for the function `G`. -/
def indexEconomy (M : Market J) (ν : Measure J) (G : J → ℝ → F) (C : J → F → ℝ)
    (hC : ∀ j s, C j s ∈ Icc (M.k j + M.κ) (M.abar j)) : Economy M Unit where
  v j P _ := DemandCurve.linear (C j (index ν G P)) M.b (hC j _) ⟨le_rfl, M.b_le_B⟩

/-- For any family of continuous functions `C j` that depends measurably on `j`, there is an economy
with these clearing prices, where the index is the average price of all goods. -/
theorem hasIndex_indexEconomy (ν : Measure J) (C : J → ℝ → ℝ)
    (hC : ∀ j s, C j s ∈ Icc (M.k j + M.κ) (M.abar j)) (hcont : ∀ j, Continuous (C j))
    (hmeas : ∀ s, Measurable fun j ↦ C j s) {R : ℝ} (hR : ∀ j, M.abar j ≤ R) :
    (indexEconomy M ν (fun _ y ↦ y) C hC).HasIndex () ν (fun _ y ↦ y) C R 1 where
  clearing j P := by
    simp only [c, DemandCurve.clearing, indexEconomy]
    exact DemandCurve.linear_one
  mem j s := ⟨by linarith [(hC j s).1, M.κ_pos, show (M.good j).k = M.k j from rfl], (hC j s).2⟩
  continuous := hcont
  bound l y hy := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((M.k_nonneg l).trans hy.1)]
    exact hy.2.trans (hR l)
  lipschitz _ _ _ _ _ := by rw [one_mul, Real.norm_eq_abs]
  measurable_C s := (hmeas s).aemeasurable
  measurable_G s := (hmeas s).aestronglyMeasurable

end Economy

end PostedPrices
