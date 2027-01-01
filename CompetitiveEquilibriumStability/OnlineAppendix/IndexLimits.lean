/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import CompetitiveEquilibriumStability.OnlineAppendix.PriceIndex

/-!
# Limits of price indices along a given path (Online Appendix OA.7.3)

Consider one sequence of asks, with the index and clearing prices of
`CompetitiveEquilibriumStability.OnlineAppendix.PriceIndex`. Apart from measurability, the key
hypothesis is `Economy.AsksFollowIndex`. For almost every good and almost every seller,
the liminf and limsup of asks fall within the limiting range of that good's clearing prices.

* `Economy.HasIndex.tendsto_of_contraction` uses condition (i) of Proposition OA.5. For almost
  every good the clearing price is Lipschitz in the index with a common constant `q` satisfying
  `L q ν(J) < 1`.
* `Economy.indexRange` is the map `Ψ` on intervals in condition (ii).
* `Economy.HasIndex.tendsto_of_indexRange` uses condition (ii). Starting from an interval
  containing all possible scalar indices, the widths of the iterated intervals tend to zero.
* `Economy.HasIndex.tendsto_iterate_of_monotone` proves this last property for a nonempty initial
  interval containing its image when `s ↦ G j (C j s)` is nondecreasing for almost every good
  and the index map has a unique fixed point.

The proofs compare units at the same quantile at different dates. The distribution identity
(1) translates the assumption on asks into one on posted prices (`tendsto_gap_of_tendsto`).
Integrability of the price range lengths `V_j` is needed only to obtain convergence in `dist₁`.
The index and almost every seller's ask converge under the other assumptions.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.7.3.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Limits of asks and posted prices -/

/-- If `c` converges, everything whose limits lie between those of `c` converges to the same
limit. -/
lemma LimitsBetween.tendsto {c y : ℕ → ℝ} (h : LimitsBetween c y) {l : ℝ}
    (hc : Tendsto c atTop (𝓝 l)) :
    Tendsto y atTop (𝓝 l) := by
  refine tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z', hz1, hz2⟩ := exists_between hz
    obtain ⟨C, hC1, hC2⟩ := exists_between hz2
    exact ((h C).1 ((hc.eventually (lt_mem_nhds hC2)).mono fun t ht ↦ ht.le) z' hC1).mono
      fun t ht ↦ hz1.trans_le ht
  · obtain ⟨z', hz1, hz2⟩ := exists_between hz
    obtain ⟨C, hC1, hC2⟩ := exists_between hz1
    exact ((h C).2 ((hc.eventually (gt_mem_nhds hC1)).mono fun t ht ↦ ht.le) z' hC2).mono
      fun t ht ↦ ht.trans_lt hz2

/-- The property depends only on what happens in the end. -/
lemma LimitsBetween.congr {c c' y : ℕ → ℝ} (h : LimitsBetween c y) (hc : c =ᶠ[atTop] c') :
    LimitsBetween c' y := fun C ↦
  ⟨fun h1 ↦ (h C).1 (h1.mp (hc.mono fun _ ht h2 ↦ ht.trans_ge h2)),
    fun h1 ↦ (h C).2 (h1.mp (hc.mono fun _ ht h2 ↦ ht.trans_le h2))⟩

/-- Let the clearing price be a continuous function `c` of an index `s`, and let the index converge
to the compact set `S`. Then the distance between `y` and the range of clearing prices for the
indices in `S` goes to zero. -/
lemma LimitsBetween.tendsto_gapFun {F : Type*} [TopologicalSpace F] {c : F → ℝ} (hc : Continuous c)
    {S : Set F}
    (hS : IsCompact S) {s : ℕ → F} (hs : Tendsto s atTop (𝓝ˢ S)) {y : ℕ → ℝ}
    (h : LimitsBetween (fun t ↦ c (s t)) y) :
    Tendsto (fun t ↦ gapFun (sInf (c '' S)) (sSup (c '' S)) (y t)) atTop (𝓝 0) := by
  have hK := hS.image hc
  set m := sInf (c '' S) with hm
  set m' := sSup (c '' S) with hm'
  refine tendsto_order.2 ⟨fun z hz ↦ Eventually.of_forall fun t ↦ hz.trans_le (gapFun_nonneg _ _ _),
    fun ε hε ↦ ?_⟩
  have h1 : ∀ᶠ t in atTop, s t ∈ c ⁻¹' Ioo (m - ε / 8) (m' + ε / 8) := by
    refine hs ((isOpen_Ioo.preimage hc).mem_nhdsSet.2 fun x hx ↦ ⟨?_, ?_⟩)
    · linarith [csInf_le hK.bddBelow (mem_image_of_mem c hx)]
    · linarith [le_csSup hK.bddAbove (mem_image_of_mem c hx)]
  have h2 := (h (m - ε / 8)).1 (h1.mono fun t ht ↦ ht.1.le) (m - ε / 4) (by linarith)
  have h3 := (h (m' + ε / 8)).2 (h1.mono fun t ht ↦ ht.2.le) (m' + ε / 4) (by linarith)
  filter_upwards [h2, h3] with t h4 h5
  have h6 : max (y t - m') 0 ≤ ε / 4 := max_le (by linarith) (by linarith)
  have h7 : max (m - y t) 0 ≤ ε / 4 := max_le (by linarith) (by linarith)
  unfold gapFun
  linarith

/-- Two numbers differ by at most the length of an interval, plus their distances to it. -/
lemma abs_sub_le_gapFun {l u y y' : ℝ} : |y - y'| ≤ (u - l) + gapFun l u y + gapFun l u y' := by
  have h1 := le_max_left (y - u) 0
  have h2 := le_max_right (y - u) 0
  have h3 := le_max_left (l - y) 0
  have h4 := le_max_right (l - y) 0
  have h5 := le_max_left (y' - u) 0
  have h6 := le_max_right (y' - u) 0
  have h7 := le_max_left (l - y') 0
  have h8 := le_max_right (l - y') 0
  unfold gapFun
  rw [abs_le]
  constructor <;> linarith

/-- The point of the interval that is closest to `y` is at the distance `gapFun l u y`. -/
lemma exists_abs_sub_eq_gapFun {l u : ℝ} (hlu : l ≤ u) (y : ℝ) : ∃ y' ∈ Icc l u, |y - y'| =
    gapFun l u y := by
  rcases le_total y l with h | h
  · refine ⟨l, ⟨le_rfl, hlu⟩, ?_⟩
    unfold gapFun
    rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rcases le_total y u with h' | h'
    · exact ⟨y, ⟨h, h'⟩, by rw [gapFun_eq_zero h h', sub_self, abs_zero]⟩
    · refine ⟨u, ⟨hlu, le_rfl⟩, ?_⟩
      unfold gapFun
      rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

lemma gap_nonneg {g : Good} (l u : ℝ) (P : PostedPrice g) : 0 ≤ gap l u P :=
  integral_nonneg fun _ ↦ gapFun_nonneg _ _ _

/-- For an interval that consists of one point, the gap is the average distance to this point. -/
lemma gap_self {g : Good} (c : ℝ) (P : PostedPrice g) : gap c c P = ∫ x in Ioc (0 : ℝ) 1,
    |P x - c| := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨y, hy, h⟩ := exists_abs_sub_eq_gapFun (le_refl c) (P x)
  dsimp only
  rw [← h, le_antisymm hy.2 hy.1]

namespace Economy

variable {J : Type*} [MeasurableSpace J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {F : Type*} [NormedAddCommGroup F] {θ : Θ} {ν : Measure J} {G : J → ℝ → F}
  {C : J → F → ℝ} {R L : ℝ} {a : ℕ → M.Asks}

variable (ν C) in
/-- The range bound of Online Appendix OA.7.3: for almost every good and almost every firm of this
good, all limits of the firm's asks lie between the lower and the upper limit of the clearing price
of the good, which is `C j (s t)` if the index is `s t`. -/
def AsksFollowIndex (s : ℕ → F) (a : ℕ → M.Asks) : Prop :=
  ∀ᵐ j ∂ν, ∀ᵐ i : Firm, LimitsBetween (fun t ↦ C j (s t)) (fun t ↦ a t j i)

/-- If the index converges to a compact set, the distance between posted prices and the range of the
corresponding clearing prices goes to zero, for almost every good. -/
lemma AsksFollowIndex.ae_tendsto_gap {s : ℕ → F} (h : AsksFollowIndex ν C s a)
    (hC : ∀ j, Continuous (C j)) {S : Set F}
    (hS : IsCompact S) (hs : Tendsto s atTop (𝓝ˢ S)) :
    ∀ᵐ j ∂ν, Tendsto (fun t ↦ gap (sInf (C j '' S)) (sSup (C j '' S)) ((a t).posted j)) atTop
      (𝓝 0) := by
  filter_upwards [h] with j hj
  exact tendsto_gap_of_tendsto (y := fun i t ↦ a t j i)
    (fun t ↦ ⟨a t j, rfl, Eventually.of_forall fun i ↦ rfl⟩) (hj.mono fun i hi ↦
      hi.tendsto_gapFun (hC j) hS hs)

variable [NormedSpace ℝ F]

namespace HasIndex

/-- The contribution of good `l` to the index. -/
abbrev units (G : J → ℝ → F) (P : M.Posted) (l : J) : F := ∫ x in Ioc (0 : ℝ) 1, G l (P l x)

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- The contributions of a good to the index under two posted schedules, if both are close to the
same interval. -/
lemma norm_units_sub_units_le (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L) (P P' : M.Posted) (l : J)
    (m m' : ℝ) :
    ‖units G P l - units G P' l‖ ≤ L * ((m' - m) + gap m m' (P l) + gap m m' (P' l)) := by
  have i1 := integrableOn_gapFun m m' (P l)
  have i2 := integrableOn_gapFun m m' (P' l)
  have h1 : L * ((m' - m) + gap m m' (P l) + gap m m' (P' l)) =
      ∫ x in Ioc (0 : ℝ) 1, L * ((m' - m) + gapFun m m' (P l x) + gapFun m m' (P' l x)) := by
    have i3 : IntegrableOn (fun x ↦ (m' - m) + gapFun m m' (P l x)) (Ioc (0 : ℝ) 1) :=
      (integrable_const _).add i1
    rw [integral_const_mul, integral_add i3 i2, integral_add (integrable_const _) i1]
    simp [gap]
  rw [units, units, ← integral_sub (h.integrable_units P l) (h.integrable_units P' l), h1]
  refine norm_integral_le_of_norm_le ((((integrable_const _).add i1).add i2).const_mul L)
    (Eventually.of_forall fun x ↦ ?_)
  exact (h.lipschitz l _ ((P l).mem x) _ ((P' l).mem x)).trans
    (mul_le_mul_of_nonneg_left abs_sub_le_gapFun hL)

/-- The contribution of a good to the index is close to `G l y` if posted prices are close to
`y`. -/
lemma norm_units_sub_apply_le (h : E.HasIndex θ ν G C R L) (P : M.Posted) (l : J) {y : ℝ}
    (hy : y ∈ (M.good l).A) : ‖units G P l - G l y‖ ≤ L * gap y y (P l) := by
  have h1 : G l y = ∫ _ in Ioc (0 : ℝ) 1, G l y := by simp
  rw [units, h1, ← integral_sub (h.integrable_units P l) (integrable_const _), gap,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_gapFun y y (P l)).const_mul L)
    (Eventually.of_forall fun x ↦ ?_)
  refine (h.lipschitz l _ ((P l).mem x) _ hy).trans_eq ?_
  obtain ⟨y', hy', h2⟩ := exists_abs_sub_eq_gapFun (le_refl y) (P l x)
  rw [← h2, le_antisymm hy'.2 hy'.1]

variable [IsFiniteMeasure ν]

/-- **Conclusion of Proposition OA.5.** Under `AsksFollowIndex`, if the index converges to `s`,
then `s` is a fixed point and almost every seller of almost every good `j` has asks converging to
`C j s`. If `V_j` is integrable, posted prices converge in `dist₁` to that profile. -/
theorem tendsto_of_index (h : E.HasIndex θ ν G C R L)
    (hm : ∀ t, AEStronglyMeasurable (units G (a t).posted) ν)
    (ha : AsksFollowIndex ν C (fun t ↦ index ν G (a t).posted) a) {s : F}
    (hs : Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 s)) :
    nextIndex ν G C s = s ∧ (∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a t j i) atTop (𝓝 (C j s))) ∧
      (∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤ →
        Tendsto (fun t ↦ dist₁ ν (a t).posted fun j ↦ C j s) atTop (𝓝 0)) := by
  have h1 : ∀ᵐ j ∂ν, Tendsto (fun t ↦ gap (C j s) (C j s) ((a t).posted j)) atTop (𝓝 0) := by
    have h2 :=
      ha.ae_tendsto_gap h.continuous (isCompact_singleton (x := s)) (by rwa [nhdsSet_singleton])
    simpa only [image_singleton, csInf_singleton, csSup_singleton] using h2
  refine ⟨?_, ?_, fun hV ↦ ?_⟩
  · refine tendsto_nhds_unique ?_ hs
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ R) hm (integrable_const _)
      (fun t ↦ Eventually.of_forall fun l ↦ h.norm_units_le _ l) ?_
    filter_upwards [h1] with l hl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := hl.const_mul L
    rw [mul_zero] at h3
    exact squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ h.norm_units_sub_apply_le _ l (h.mem l s))
      h3
  · filter_upwards [ha] with j hj
    filter_upwards [hj] with i hi
    exact hi.tendsto (((h.continuous j).tendsto s).comp hs)
  · refine tendsto_lintegral_zero_of_dominated hV (fun t j ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have h2 : ∀ x, |(a t).posted j x - C j s| ≤ (M.good j).V := fun x ↦ by
        have h4 := ((a t).posted j).mem x
        have h5 := h.mem j s
        rw [abs_le]; unfold Good.V
        exact ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
      have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
        (f := fun x ↦ |(a t).posted j x - C j s|) (C := (M.good j).V) (by simp)
        fun x _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact h2 x
      rw [Real.norm_eq_abs] at h3
      simpa using (le_abs_self _).trans h3
    · filter_upwards [h1] with j hj
      simp only [gap_self] at hj
      have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp hj
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using h5

/-! ### Condition (i): a contraction -/

omit [CompleteSpace F] in
/-- The index converges to the set of its limit points, which is compact and not empty. -/
lemma clusterPts_index [FiniteDimensional ℝ F] (h : E.HasIndex θ ν G C R L) (P : ℕ → M.Posted) :
    IsCompact {u | MapClusterPt u atTop fun t ↦ index ν G (P t)} ∧
      {u | MapClusterPt u atTop fun t ↦ index ν G (P t)}.Nonempty ∧
      Tendsto (fun t ↦ index ν G (P t)) atTop
        (𝓝ˢ {u | MapClusterPt u atTop fun t ↦ index ν G (P t)}) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have hK := isCompact_closedBall (0 : F) (R * ν.real univ)
  have h1 : ∀ t, index ν G (P t) ∈ Metric.closedBall (0 : F) (R * ν.real univ) := fun t ↦
    mem_closedBall_zero_iff.2 (h.norm_index_le _)
  refine ⟨hK.of_isClosed_subset isClosed_setOfPred_clusterPt fun u hu ↦ ?_, ?_, ?_⟩
  · exact Metric.isClosed_closedBall.mem_of_mapClusterPt hu (Eventually.of_forall h1)
  · obtain ⟨u, -, hu⟩ :=
      hK.exists_mapClusterPt_of_frequently (l := atTop) (Eventually.of_forall h1).frequently
    exact ⟨u, hu⟩
  · exact hK.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall h1) fun u _ hu ↦ hu

omit [CompleteSpace F] in
/-- **Proposition OA.5(i).** Given `AsksFollowIndex`, a common Lipschitz bound `q` on clearing
prices for almost every good and `L q ν(J) < 1` imply convergence of the index and of individual
asks almost everywhere. Integrability of `V_j` also gives convergence in `dist₁`. -/
theorem tendsto_of_contraction [FiniteDimensional ℝ F] (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hm : ∀ t, AEStronglyMeasurable (units G (a t).posted) ν)
    (ha : AsksFollowIndex ν C (fun t ↦ index ν G (a t).posted) a) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ᵐ l ∂ν, ∀ s s', |C l s - C l s'| ≤ q * ‖s - s'‖) (hsmall : L * q * ν.real univ < 1) :
    ∃ s, (∀ s', nextIndex ν G C s' = s' ↔ s' = s) ∧
      Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 s) ∧
      (∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a t j i) atTop (𝓝 (C j s))) ∧
      (∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤ →
        Tendsto (fun t ↦ dist₁ ν (a t).posted fun j ↦ C j s) atTop (𝓝 0)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨hS, hSne, hSt⟩ := h.clusterPts_index fun t ↦ (a t).posted
  set S := {u | MapClusterPt u atTop fun t ↦ index ν G (a t).posted} with hSdef
  have hgap := ha.ae_tendsto_gap h.continuous hS hSt
  set D := Metric.diam S with hD
  -- the length of the range of clearing prices
  have hosc : ∀ᵐ l ∂ν, sSup (C l '' S) - sInf (C l '' S) ≤ q * D := by
    filter_upwards [hq] with l hl
    obtain ⟨u, hu, hu'⟩ := (hS.image (h.continuous l)).sSup_mem (hSne.image _)
    obtain ⟨v, hv, hv'⟩ := (hS.image (h.continuous l)).sInf_mem (hSne.image _)
    rw [← hu', ← hv']
    refine (le_abs_self _).trans ((hl u v).trans (mul_le_mul_of_nonneg_left ?_ hq0))
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hS.isBounded hu hv
  -- two limit points
  have key : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ L * q * ν.real univ * D := by
    intro u hu v hv
    obtain ⟨τ, hτ, hτu⟩ := MapClusterPt.tendsto_subseq hu
    obtain ⟨σ, hσ, hσv⟩ := MapClusterPt.tendsto_subseq hv
    set w : ℕ → J → ℝ := fun n l ↦
      max (‖units G (a (τ n)).posted l - units G (a (σ n)).posted l‖ - L * (q * D)) 0 with hw
    have mw : ∀ n, AEStronglyMeasurable (w n) ν := fun n ↦
      (((((hm _).sub (hm _)).norm).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    have hD0 : 0 ≤ L * (q * D) := mul_nonneg hL (mul_nonneg hq0 Metric.diam_nonneg)
    have bw : ∀ n l, ‖w n l‖ ≤ 2 * R := fun n l ↦ by
      have h1 := h.norm_units_le (a (τ n)).posted l
      have h2 := h.norm_units_le (a (σ n)).posted l
      have h3 := norm_sub_le (units G (a (τ n)).posted l) (units G (a (σ n)).posted l)
      have h4 := (norm_nonneg _).trans h1
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by linarith)
    have iw : ∀ n, Integrable (w n) ν := fun n ↦
      Integrable.of_bound (mw n) (2 * R) (Eventually.of_forall (bw n))
    have hw0 : Tendsto (fun n ↦ ∫ l, w n l ∂ν) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _, 0 ∂ν by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R) mw (integrable_const _)
        (fun n ↦ Eventually.of_forall (bw n)) ?_
      filter_upwards [hgap, hosc] with l h1 h2
      have h3 := ((h1.comp hτ.tendsto_atTop).add (h1.comp hσ.tendsto_atTop)).const_mul L
      rw [add_zero, mul_zero] at h3
      refine squeeze_zero (fun n ↦ le_max_right _ _) (fun n ↦ ?_) h3
      have h4 := h.norm_units_sub_units_le hL (a (τ n)).posted (a (σ n)).posted l
        (sInf (C l '' S)) (sSup (C l '' S))
      have h5 := mul_le_mul_of_nonneg_left h2 hL
      have h6 := gap_nonneg (sInf (C l '' S)) (sSup (C l '' S)) ((a (τ n)).posted l)
      have h7 := gap_nonneg (sInf (C l '' S)) (sSup (C l '' S)) ((a (σ n)).posted l)
      simp only [Function.comp_apply]
      refine max_le ?_ (mul_nonneg hL (add_nonneg h6 h7))
      rw [mul_add, mul_add] at h4
      rw [mul_add]
      linarith
    have h1 : ∀ n, dist (index ν G (a (τ n)).posted) (index ν G (a (σ n)).posted) ≤
        (∫ l, w n l ∂ν) + L * q * ν.real univ * D := fun n ↦ by
      have iu : ∀ t, Integrable (units G (a t).posted) ν := fun t ↦
        Integrable.of_bound (hm t) R (Eventually.of_forall fun l ↦ h.norm_units_le _ l)
      have h2 : index ν G (a (τ n)).posted - index ν G (a (σ n)).posted =
        ∫ l, (units G (a (τ n)).posted l - units G (a (σ n)).posted l) ∂ν :=
        (integral_sub (iu _) (iu _)).symm
      rw [dist_eq_norm, h2]
      have h3 : (∫ l, w n l ∂ν) + L * q * ν.real univ * D = ∫ l, (w n l + L * (q * D)) ∂ν := by
        rw [integral_add (iw n) (integrable_const _), integral_const, smul_eq_mul]; ring
      rw [h3]
      refine norm_integral_le_of_norm_le ((iw n).add (integrable_const _))
        (Eventually.of_forall fun l ↦ ?_)
      have :=
        le_max_left (‖units G (a (τ n)).posted l - units G (a (σ n)).posted l‖ - L * (q * D)) 0
      simp only [hw]
      linarith
    have h2 := (hw0.add_const (L * q * ν.real univ * D))
    rw [zero_add] at h2
    exact le_of_tendsto_of_tendsto' (hτu.dist hσv) h2 h1
  -- there is only one limit point
  have hD0 : D = 0 := by
    have h1 : D ≤ L * q * ν.real univ * D :=
      Metric.diam_le_of_forall_dist_le
        (mul_nonneg (mul_nonneg (mul_nonneg hL hq0) measureReal_nonneg)
        Metric.diam_nonneg) key
    have h2 : 0 ≤ D := Metric.diam_nonneg
    nlinarith
  obtain ⟨s, hs⟩ := hSne
  have hSs : S = {s} := by
    ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [mem_singleton_iff.1 hu]; exact hs⟩
    have h1 := key u hu s hs
    rw [hD0, mul_zero] at h1
    exact dist_le_zero.1 h1
  rw [hSs, nhdsSet_singleton] at hSt
  obtain ⟨h1, h2, h3⟩ := h.tendsto_of_index hm ha hSt
  exact ⟨s,
    fun s' ↦ ⟨fun hs' ↦ h.unique_of_contraction hL hq hsmall hs' h1, by rintro rfl; exact h1⟩,
      hSt, h2, h3⟩

end HasIndex

/-! ### Condition (ii): a number as the index, and intervals that shrink -/

/-- The map `Ψ` in condition (ii) of Proposition OA.5. For indices in the interval from `I.1` to
`I.2`, take the lowest and the highest value `G j (C j s)` of each good, and integrate over
goods. -/
def indexRange (ν : Measure J) (G : J → ℝ → ℝ) (C : J → ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  (∫ j, sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) ∂ν, ∫ j,
  sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) ∂ν)

namespace HasIndex

variable {G : J → ℝ → ℝ} {C : J → ℝ → ℝ}

lemma continuous_comp (h : E.HasIndex θ ν G C R L) (j : J) : Continuous fun s ↦ G j (C j s) :=
  (continuousOn_of_lipschitz (h.lipschitz j)).comp_continuous (h.continuous j) fun s ↦ h.mem j s

lemma isCompact_image (h : E.HasIndex θ ν G C R L) (I : ℝ × ℝ) (j : J) :
    IsCompact ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) := isCompact_Icc.image (h.continuous_comp j)

lemma sInf_mem (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) (j : J) :
    ∃ s ∈ Icc I.1 I.2, G j (C j s) = sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) :=
  (h.isCompact_image I j).sInf_mem ((nonempty_Icc.2 hI).image _)

lemma sSup_mem (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) (j : J) :
    ∃ s ∈ Icc I.1 I.2, G j (C j s) = sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) :=
  (h.isCompact_image I j).sSup_mem ((nonempty_Icc.2 hI).image _)

lemma sInf_le (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (j : J) {s : ℝ} (hs : s ∈ Icc I.1 I.2) :
    sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) ≤ G j (C j s) :=
  csInf_le (h.isCompact_image I j).bddBelow (mem_image_of_mem _ hs)

lemma le_sSup (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (j : J) {s : ℝ} (hs : s ∈ Icc I.1 I.2) :
    G j (C j s) ≤ sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) :=
  le_csSup (h.isCompact_image I j).bddAbove (mem_image_of_mem _ hs)

variable [IsFiniteMeasure ν]

/-- The lowest and the highest values are integrable over goods. They are measurable because they
can be computed from a countable dense set of indices. -/
lemma integrable_extrema (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) :
    Integrable (fun j ↦ sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2)) ν ∧
      Integrable (fun j ↦ sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2)) ν := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc I.1 I.2)
  have := hD.to_subtype
  have h1 : ∀ j, sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) =
      ⨅ s : D, G j (C j ((s : Icc I.1 I.2) : ℝ)) := fun j ↦ by
    rw [sInf_image']
    exact (hDd.ciInf' (f := fun s : Icc I.1 I.2 ↦ G j (C j s))
      ((h.continuous_comp j).comp continuous_subtype_val)).symm
  have h2 : ∀ j, sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) =
      ⨆ s : D, G j (C j ((s : Icc I.1 I.2) : ℝ)) := fun j ↦ by
    rw [sSup_image']
    exact (hDd.ciSup' (f := fun s : Icc I.1 I.2 ↦ G j (C j s))
      ((h.continuous_comp j).comp continuous_subtype_val)).symm
  constructor
  · refine Integrable.of_bound ?_ R (Eventually.of_forall fun j ↦ ?_)
    · simp only [h1]
      exact (AEMeasurable.iInf fun s : D ↦
        (h.measurable_G (s : Icc I.1 I.2)).aemeasurable).aestronglyMeasurable
    · obtain ⟨s, -, hs⟩ := h.sInf_mem hI j
      rw [← hs]; exact h.bound j _ (h.mem j s)
  · refine Integrable.of_bound ?_ R (Eventually.of_forall fun j ↦ ?_)
    · simp only [h2]
      exact (AEMeasurable.iSup fun s : D ↦
        (h.measurable_G (s : Icc I.1 I.2)).aemeasurable).aestronglyMeasurable
    · obtain ⟨s, -, hs⟩ := h.sSup_mem hI j
      rw [← hs]; exact h.bound j _ (h.mem j s)

/-- The map `Ψ` preserves inclusion. -/
lemma indexRange_mono (h : E.HasIndex θ ν G C R L) {I I' : ℝ × ℝ} (hI : I.1 ≤ I.2) (h1 : I'.1 ≤ I.1)
    (h2 : I.2 ≤ I'.2) :
    (indexRange ν G C I').1 ≤ (indexRange ν G C I).1 ∧ (indexRange ν G C I).2 ≤
      (indexRange ν G C I').2 := by
  have hI' : I'.1 ≤ I'.2 := h1.trans (hI.trans h2)
  constructor
  · refine integral_mono (h.integrable_extrema hI').1 (h.integrable_extrema hI).1 fun j ↦ ?_
    exact csInf_le_csInf (h.isCompact_image I' j).bddBelow ((nonempty_Icc.2 hI).image _)
      (image_mono (Icc_subset_Icc h1 h2))
  · refine integral_mono (h.integrable_extrema hI).2 (h.integrable_extrema hI').2 fun j ↦ ?_
    exact csSup_le_csSup (h.isCompact_image I' j).bddAbove ((nonempty_Icc.2 hI).image _)
      (image_mono (Icc_subset_Icc h1 h2))

/-- The index of the clearing prices for an index in the interval `I` lies in `Ψ(I)`. -/
lemma nextIndex_mem_indexRange (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} {s : ℝ}
    (hs : s ∈ Icc I.1 I.2) :
    nextIndex ν G C s ∈ Icc (indexRange ν G C I).1 (indexRange ν G C I).2 :=
  ⟨integral_mono (h.integrable_extrema (hs.1.trans hs.2)).1 (h.integrable_G s) fun j ↦
    h.sInf_le j hs,
    integral_mono (h.integrable_G s) (h.integrable_extrema (hs.1.trans hs.2)).2 fun j ↦
      h.le_sSup j hs⟩

lemma indexRange_le (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) :
    (indexRange ν G C I).1 ≤ (indexRange ν G C I).2 :=
  let h1 := h.nextIndex_mem_indexRange (left_mem_Icc.2 hI)
  h1.1.trans h1.2

omit [IsFiniteMeasure ν] in
/-- The contribution of a good to the index is almost between the lowest and the highest value on
`I`, if posted prices are close to the range of clearing prices for the indices in `I`. -/
lemma units_mem (h : E.HasIndex θ ν G C R L) {I : ℝ × ℝ} (hI : I.1 ≤ I.2)
    (P : M.Posted) (l : J) :
    sInf ((fun s ↦ G l (C l s)) '' Icc I.1 I.2) -
        L * gap (sInf (C l '' Icc I.1 I.2)) (sSup (C l '' Icc I.1 I.2)) (P l) ≤ units G P l ∧
      units G P l ≤ sSup ((fun s ↦ G l (C l s)) '' Icc I.1 I.2) +
        L * gap (sInf (C l '' Icc I.1 I.2)) (sSup (C l '' Icc I.1 I.2)) (P l) := by
  set m := sInf (C l '' Icc I.1 I.2) with hm
  set m' := sSup (C l '' Icc I.1 I.2) with hm'
  have himg : C l '' Icc I.1 I.2 = Icc m m' :=
    ContinuousOn.image_Icc hI (h.continuous l).continuousOn
  have hmm : m ≤ m' := nonempty_Icc.1 (himg ▸ (nonempty_Icc.2 hI).image _)
  have key : ∀ x, sInf ((fun s ↦ G l (C l s)) '' Icc I.1 I.2) - L * gapFun m m' (P l x) ≤
      G l (P l x) ∧
      G l (P l x) ≤ sSup ((fun s ↦ G l (C l s)) '' Icc I.1 I.2) + L * gapFun m m' (P l x) :=
    fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := exists_abs_sub_eq_gapFun hmm (P l x)
    rw [← himg] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have h1 := h.lipschitz l _ ((P l).mem x) _ (h.mem l s)
    rw [hyx, Real.norm_eq_abs, abs_le] at h1
    have h2 := h.sInf_le l hs
    have h3 := h.le_sSup l hs
    constructor <;> linarith [h1.1, h1.2]
  have i1 := (integrableOn_gapFun m m' (P l)).const_mul L
  have i2 := h.integrable_units P l
  have e1 : ∀ c, c - L * gap m m' (P l) = ∫ x in Ioc (0 : ℝ) 1, (c - L * gapFun m m' (P l x)) :=
    fun c ↦ by
    rw [integral_sub (integrable_const _) i1, integral_const_mul]; simp [gap]
  have e2 : ∀ c, c + L * gap m m' (P l) = ∫ x in Ioc (0 : ℝ) 1, (c + L * gapFun m m' (P l x)) :=
    fun c ↦ by
    rw [integral_add (integrable_const _) i1, integral_const_mul]; simp [gap]
  rw [e1, e2]
  exact ⟨integral_mono ((integrable_const _).sub i1) i2 fun x ↦ (key x).1,
    integral_mono i2 ((integrable_const _).add i1) fun x ↦ (key x).2⟩

/-- If the index converges to the interval `I`, all its limit points are in `Ψ(I)`. -/
lemma mem_indexRange_of_clusterPt (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hm : ∀ t, AEStronglyMeasurable (units G (a t).posted) ν)
    (ha : AsksFollowIndex ν C (fun t ↦ index ν G (a t).posted) a) {I : ℝ × ℝ} (hI : I.1 ≤ I.2)
    (hs : Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝ˢ (Icc I.1 I.2))) {u : ℝ}
    (hu : MapClusterPt u atTop fun t ↦ index ν G (a t).posted) :
    u ∈ Icc (indexRange ν G C I).1 (indexRange ν G C I).2 := by
  have hgap := ha.ae_tendsto_gap h.continuous isCompact_Icc hs
  have iu : ∀ t, Integrable (units G (a t).posted) ν := fun t ↦
    Integrable.of_bound (hm t) R (Eventually.of_forall fun l ↦ h.norm_units_le _ l)
  obtain ⟨i1, i2⟩ := h.integrable_extrema hI
  obtain ⟨τ, hτ, hτu⟩ := MapClusterPt.tendsto_subseq hu
  -- the excess over a bound that holds in the limit
  have key : ∀ f : ℕ → J → ℝ, (∀ t, Integrable (f t) ν) → (∀ t j, |f t j| ≤ 2 * R) →
      (∀ᵐ j ∂ν, ∀ t, f t j ≤
        L * gap (sInf (C j '' Icc I.1 I.2)) (sSup (C j '' Icc I.1 I.2)) ((a t).posted j)) →
      ∀ x, Tendsto (fun n ↦ ∫ j, f (τ n) j ∂ν) atTop (𝓝 x) → x ≤ 0 := by
    intro f hf hfR hfg x hx
    have h1 : Tendsto (fun t ↦ ∫ j, max (f t j) 0 ∂ν) atTop (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, 0 ∂ν) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R)
        (fun t ↦ (hf t).aestronglyMeasurable.sup aestronglyMeasurable_const) (integrable_const _)
        (fun t ↦ Eventually.of_forall fun j ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hfR t j)) ((abs_nonneg _).trans (hfR t j))
      · filter_upwards [hgap, hfg] with j h2 h3
        have h4 := h2.const_mul L
        rw [mul_zero] at h4
        exact squeeze_zero (fun t ↦ le_max_right _ _)
          (fun t ↦ max_le (h3 t) (mul_nonneg hL (gap_nonneg _ _ _))) h4
    refine le_of_tendsto_of_tendsto' hx (h1.comp hτ.tendsto_atTop) fun n ↦ ?_
    exact integral_mono (hf _) ((hf _).sup (integrable_const 0)) fun j ↦ le_max_left _ _
  have b1 : ∀ t j, |units G (a t).posted j| ≤ R := fun t j ↦ h.norm_units_le _ j
  have b2 : ∀ j s, |G j (C j s)| ≤ R := fun j s ↦ h.bound j _ (h.mem j s)
  constructor
  · have h1 := key (fun t j ↦ sInf ((fun s ↦ G j (C j s)) '' Icc I.1 I.2) - units G (a t).posted j)
      (fun t ↦ i1.sub (iu t)) (fun t j ↦ ?_) (Eventually.of_forall fun j t ↦ ?_)
      ((indexRange ν G C I).1 - u) ?_
    · linarith
    · obtain ⟨s, -, hs⟩ := h.sInf_mem hI j
      rw [← hs]
      exact (abs_sub _ _).trans (by linarith [b1 t j, b2 j s])
    · linarith [(h.units_mem hI (a t).posted j).1]
    · refine (hτu.const_sub (indexRange ν G C I).1).congr fun n ↦ ?_
      exact (integral_sub i1 (iu _)).symm
  · have h1 := key (fun t j ↦ units G (a t).posted j - sSup ((fun s ↦ G j (C j s)) '' Icc I.1 I.2))
      (fun t ↦ (iu t).sub i2) (fun t j ↦ ?_) (Eventually.of_forall fun j t ↦ ?_)
      (u - (indexRange ν G C I).2) ?_
    · linarith
    · obtain ⟨s, -, hs⟩ := h.sSup_mem hI j
      rw [← hs]
      exact (abs_sub _ _).trans (by linarith [b1 t j, b2 j s])
    · linarith [(h.units_mem hI (a t).posted j).2]
    · refine (hτu.sub_const (indexRange ν G C I).2).congr fun n ↦ ?_
      exact (integral_sub (iu _) i2).symm

/-- **Proposition OA.5(ii).** Given `AsksFollowIndex`, start with an interval containing all
attainable indices. If its iterates have vanishing widths, the index and individual asks converge
almost everywhere to the fixed point and associated prices. Integrability of `V_j` gives
convergence in `dist₁`. -/
theorem tendsto_of_indexRange (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hm : ∀ t, AEStronglyMeasurable (units G (a t).posted) ν)
    (ha : AsksFollowIndex ν C (fun t ↦ index ν G (a t).posted) a) {I₀ : ℝ × ℝ}
    (hI₀ : ∀ P : M.Posted, index ν G P ∈ Icc I₀.1 I₀.2)
    (hshrink : Tendsto (fun n ↦ ((indexRange ν G C)^[n] I₀).2 - ((indexRange ν G C)^[n] I₀).1)
      atTop (𝓝 0)) :
    ∃ s, (∀ s', nextIndex ν G C s' = s' ↔ s' = s) ∧
      Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 s) ∧
      (∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a t j i) atTop (𝓝 (C j s))) ∧
      (∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤ →
        Tendsto (fun t ↦ dist₁ ν (a t).posted fun j ↦ C j s) atTop (𝓝 0)) := by
  obtain ⟨hS, hSne, hSt⟩ := h.clusterPts_index fun t ↦ (a t).posted
  set S := {u | MapClusterPt u atTop fun t ↦ index ν G (a t).posted} with hSdef
  set I : ℝ × ℝ := (sInf S, sSup S) with hIdef
  have hlo : I.1 ∈ S := hS.sInf_mem hSne
  have hhi : I.2 ∈ S := hS.sSup_mem hSne
  have hSI : S ⊆ Icc I.1 I.2 := fun u hu ↦ ⟨csInf_le hS.bddBelow hu, le_csSup hS.bddAbove hu⟩
  have hI : I.1 ≤ I.2 := (hSI hlo).2
  have hSt' : Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝ˢ (Icc I.1 I.2)) :=
    hSt.mono_right (nhdsSet_mono hSI)
  have hmem := fun u (hu : u ∈ S) ↦ h.mem_indexRange_of_clusterPt hL hm ha hI hSt' (u := u) hu
  -- limit points are in all intervals
  have hsub : ∀ n, ((indexRange ν G C)^[n] I₀).1 ≤ I.1 ∧ I.2 ≤ ((indexRange ν G C)^[n] I₀).2 := by
    intro n
    induction n with
    | zero =>
      have h1 : ∀ u ∈ S, u ∈ Icc I₀.1 I₀.2 := fun u hu ↦
        isClosed_Icc.mem_of_mapClusterPt hu (Eventually.of_forall fun t ↦ hI₀ _)
      exact ⟨(h1 _ hlo).1, (h1 _ hhi).2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := h.indexRange_mono hI ih.1 ih.2
      exact ⟨h1.1.trans (hmem _ hlo).1, (hmem _ hhi).2.trans h1.2⟩
  have heq : I.2 = I.1 := by
    refine le_antisymm (sub_nonpos.1 (ge_of_tendsto' hshrink fun n ↦ ?_)) hI
    linarith [(hsub n).1, (hsub n).2]
  have hs : Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 I.1) := by
    rwa [heq, Icc_self, nhdsSet_singleton] at hSt'
  obtain ⟨h1, h2, h3⟩ := h.tendsto_of_index hm ha hs
  refine ⟨I.1, fun s' ↦ ⟨fun hs' ↦ ?_, by rintro rfl; exact h1⟩, hs, h2, h3⟩
  -- fixed points are in all intervals
  have h4 : ∀ n, s' ∈ Icc ((indexRange ν G C)^[n] I₀).1 ((indexRange ν G C)^[n] I₀).2 := by
    intro n
    induction n with
    | zero =>
      have h5 := hI₀ (M.uni fun j ↦ C j s')
      rwa [index_uni fun j ↦ h.mem j s', show ∫ l, G l (C l s') ∂ν = s' from hs'] at h5
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hs']
      exact h.nextIndex_mem_indexRange ih
  have h5 : |s' - I.1| ≤ 0 := by
    refine ge_of_tendsto' hshrink fun n ↦ ?_
    have h6 := hsub n
    have h7 := h4 n
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)

omit [IsFiniteMeasure ν] in
/-- For a function that is nondecreasing for almost every good, the end points of `Ψ(I)` are the
values of `𝒯` at the end points of `I`. -/
lemma indexRange_of_monotone (hmono : ∀ᵐ j ∂ν, Monotone fun s ↦ G j (C j s)) {I : ℝ × ℝ}
    (hI : I.1 ≤ I.2) :
    indexRange ν G C I = (nextIndex ν G C I.1, nextIndex ν G C I.2) := by
  refine Prod.ext (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [hmono] with j hj using (hj.monotoneOn _).sInf_image_Icc hI
  · filter_upwards [hmono] with j hj using (hj.monotoneOn _).sSup_image_Icc hI

/-- **The last statement of Proposition OA.5.** If `s ↦ G j (C j s)` is nondecreasing for almost
every good, and `𝒯` has a single fixed point, the intervals in condition (ii) shrink to a point. The
first interval `I₀` must contain its image under `Ψ`. -/
theorem tendsto_iterate_of_monotone (h : E.HasIndex θ ν G C R L)
    (hmono : ∀ᵐ j ∂ν, Monotone fun s ↦ G j (C j s)) {s : ℝ}
    (hs : ∀ s', nextIndex ν G C s' = s' ↔ s' = s) {I₀ : ℝ × ℝ} (hI₀ : I₀.1 ≤ I₀.2)
    (h1 : I₀.1 ≤ (indexRange ν G C I₀).1) (h2 : (indexRange ν G C I₀).2 ≤ I₀.2) :
    Tendsto (fun n ↦ ((indexRange ν G C)^[n] I₀).2 - ((indexRange ν G C)^[n] I₀).1) atTop
      (𝓝 0) := by
  have mT : Monotone (nextIndex ν G C) := fun x y hxy ↦
    integral_mono_ae (h.integrable_G x) (h.integrable_G y) (hmono.mono fun j hj ↦ hj hxy)
  rw [indexRange_of_monotone hmono hI₀] at h1 h2
  dsimp only at h1 h2
  have hit : ∀ n, ((indexRange ν G C)^[n] I₀) =
      ((nextIndex ν G C)^[n] I₀.1, (nextIndex ν G C)^[n] I₀.2) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, indexRange_of_monotone hmono (mT.iterate n hI₀),
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have m1 := mT.monotone_iterate_of_le_map h1
  have m2 := mT.antitone_iterate_of_map_le h2
  have b1 : BddAbove (range fun n ↦ (nextIndex ν G C)^[n] I₀.1) :=
    ⟨I₀.2, by rintro _ ⟨n, rfl⟩; exact (mT.iterate n hI₀).trans (m2 (Nat.zero_le n))⟩
  have b2 : BddBelow (range fun n ↦ (nextIndex ν G C)^[n] I₀.2) :=
    ⟨I₀.1, by rintro _ ⟨n, rfl⟩; exact (m1 (Nat.zero_le n)).trans (mT.iterate n hI₀)⟩
  have t1 := tendsto_atTop_ciSup m1 b1
  have t2 := tendsto_atTop_ciInf m2 b2
  have e1 := (hs _).1 (isFixedPt_of_tendsto_iterate t1 h.continuous_nextIndex.continuousAt)
  have e2 := (hs _).1 (isFixedPt_of_tendsto_iterate t2 h.continuous_nextIndex.continuousAt)
  rw [e1] at t1
  rw [e2] at t2
  have h3 := t2.sub t1
  rw [sub_self] at h3
  simpa only [hit] using h3

/-- **Condition (ii) for a nondecreasing index.** Under `AsksFollowIndex`, suppose
`s ↦ G j (C j s)` is nondecreasing for almost every good and `𝒯` has a unique fixed point `s`. The
index tends to `s` and almost every seller of almost every good `j` has asks converging to
`C j s`. If `V_j` is integrable, posted prices converge in `dist₁` to that profile. -/
theorem tendsto_of_monotone (h : E.HasIndex θ ν G C R L) (hL : 0 ≤ L)
    (hm : ∀ t, AEStronglyMeasurable (units G (a t).posted) ν)
    (ha : AsksFollowIndex ν C (fun t ↦ index ν G (a t).posted) a)
    (hmono : ∀ᵐ j ∂ν, Monotone fun s ↦ G j (C j s)) {s : ℝ}
    (hs : ∀ s', nextIndex ν G C s' = s' ↔ s' = s) :
    Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 s) ∧
      (∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a t j i) atTop (𝓝 (C j s))) ∧
      (∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤ →
        Tendsto (fun t ↦ dist₁ ν (a t).posted fun j ↦ C j s) atTop (𝓝 0)) := by
  set I₀ : ℝ × ℝ := (-(R * ν.real univ), R * ν.real univ) with hI₀
  have h1 : ∀ P : M.Posted, index ν G P ∈ Icc I₀.1 I₀.2 := fun P ↦ abs_le.1 (h.norm_index_le P)
  have h2 : I₀.1 ≤ I₀.2 := (h1 (a 0).posted).1.trans (h1 (a 0).posted).2
  have h3 : ∀ s, nextIndex ν G C s ∈ Icc I₀.1 I₀.2 := fun s ↦ abs_le.1 (h.norm_nextIndex_le s)
  have h4 := h.tendsto_iterate_of_monotone hmono hs h2
    (by rw [indexRange_of_monotone hmono h2]; exact (h3 _).1)
    (by rw [indexRange_of_monotone hmono h2]; exact (h3 _).2)
  obtain ⟨s', h5, h6⟩ := h.tendsto_of_indexRange hL hm ha h1 h4
  have h7 : s' = s := (hs s').1 ((h5 s').2 rfl)
  rwa [h7] at h6

end HasIndex

end Economy

end PostedPrices
