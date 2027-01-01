/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import PostedPrices.Market.Asks

/-!
# The space of posted prices

`PostedPrice g` carries the metric `∫₀¹ |P(x) - P'(x)| dx` of the paper, in which it is compact. The
paper cites Helly's selection theorem; here compactness is derived from Tychonoff's theorem for the
monotone functions with the product topology and an explicit bound for the metric in terms of
finitely many values.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

namespace PostedPrice

variable {g : PriceBounds}

lemma integrableOn (P : PostedPrice g) : IntegrableOn P (Ioc 0 1) volume :=
  Measure.integrableOn_of_bounded (M := max |g.k| |g.abar|) (by simp)
    P.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ abs_le_max_abs_abs (P.k_le x) (P.le_abar x))

lemma integrableOn_sub (P P' : PostedPrice g) :
    IntegrableOn (fun x ↦ |P x - P' x|) (Ioc 0 1) volume :=
  (P.integrableOn.sub P'.integrableOn).abs

lemma abs_sub_le_V (P P' : PostedPrice g) (x : ℝ) : |P x - P' x| ≤ g.V := by
  rw [abs_le]
  have := P.mem x; have := P'.mem x
  unfold PriceBounds.V
  constructor <;> linarith [P.k_le x, P.le_abar x, P'.k_le x, P'.le_abar x]

instance : Dist (PostedPrice g) := ⟨fun P P' ↦ ∫ x in Ioc (0 : ℝ) 1, |P x - P' x|⟩

lemma dist_def (P P' : PostedPrice g) : dist P P' = ∫ x in Ioc (0 : ℝ) 1, |P x - P' x| := rfl

lemma eq_of_ae_eq {P P' : PostedPrice g}
    (h : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), P x = P' x) : P = P' := by
  refine ext_Ioc fun x hx ↦ ?_
  have h1 : ∃ᶠ y in 𝓝[<] x, P y = P' y := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx.1).1 hU
    have h2 : (Ioo (max l 0) x) ⊆ Ioc (0 : ℝ) 1 := fun y hy ↦
      ⟨(le_max_right _ _).trans_lt hy.1, hy.2.le.trans hx.2⟩
    have h3 : ∀ᵐ y ∂(volume.restrict (Ioo (max l 0) x)), P y = P' y :=
      ae_mono (Measure.restrict_mono h2 le_rfl) h
    have h4 : volume (Ioo (max l 0) x) ≠ 0 := by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
      exact max_lt hl hx.1
    rw [ae_restrict_iff' measurableSet_Ioo] at h3
    by_contra hcon
    push Not at hcon
    refine h4 (measure_mono_null (fun y hy ↦ ?_) h3)
    intro hy'
    exact hcon y (hlU ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩) (hy' hy)
  have t1 : Tendsto P (𝓝[<] x) (𝓝 (P x)) :=
    (P.leftCts x).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have t2 : Tendsto P' (𝓝[<] x) (𝓝 (P' x)) :=
    (P'.leftCts x).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  exact tendsto_nhds_unique_of_frequently_eq t1 t2 h1

instance : MetricSpace (PostedPrice g) where
  dist_self P := by simp [dist_def]
  dist_comm P P' := by simp only [dist_def, abs_sub_comm]
  dist_triangle P P' P'' := by
    simp only [dist_def]
    rw [← integral_add (integrableOn_sub _ _) (integrableOn_sub _ _)]
    exact integral_mono (integrableOn_sub _ _)
      ((integrableOn_sub _ _).add (integrableOn_sub _ _)) fun x ↦ abs_sub_le _ _ _
  eq_of_dist_eq_zero := by
    intro P P' h
    rw [dist_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (integrableOn_sub _ _)] at h
    refine eq_of_ae_eq ?_
    filter_upwards [h] with x hx
    exact sub_eq_zero.1 (abs_eq_zero.1 hx)

lemma dist_uniform {p p' : ℝ} (hp : p ∈ g.A) (hp' : p' ∈ g.A) :
    dist (uniform p hp) (uniform p' hp') = |p - p'| := by
  have h : ∫ x in Ioc (0 : ℝ) 1, |uniform p hp x - uniform p' hp' x| =
      ∫ _ in Ioc (0 : ℝ) 1, |p - p'| :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      simp only [uniform_apply hp hx, uniform_apply hp' hx]
  rw [dist_def, h]
  simp

/-! ### Compactness -/

/-- The nondecreasing functions with values in `A_j`, with the topology of pointwise
convergence. -/
def MonoFun (g : PriceBounds) : Set (ℝ → ℝ) := {f | Monotone f ∧ ∀ x, f x ∈ g.A}

lemma isCompact_monoFun : IsCompact (MonoFun g) := by
  have h1 : IsCompact (pi univ fun _ : ℝ ↦ g.A) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun f hf x _ ↦ hf.2 x
  have e : (MonoFun g) = {f : ℝ → ℝ | Monotone f} ∩ {f : ℝ → ℝ | ∀ x, f x ∈ g.A} := by
    ext f; rfl
  rw [e]
  refine IsClosed.inter ?_ ?_
  · have : {f : ℝ → ℝ | Monotone f} = ⋂ x, ⋂ y, ⋂ (_ : x ≤ y), {f | f x ≤ f y} := by
      ext f; simp [Monotone]
    rw [this]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  · have : {f : ℝ → ℝ | ∀ x, f x ∈ g.A} = ⋂ x, {f | f x ∈ g.A} := by ext f; simp
    rw [this]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_apply x)

lemma bddAbove_image_Iio (f : MonoFun g) (x : ℝ) : BddAbove (f.1 '' Iio x) :=
  ⟨g.abar, by rintro _ ⟨z, _, rfl⟩; exact (f.2.2 z).2⟩

/-- The left limits of a nondecreasing function. -/
def regFun (f : MonoFun g) (x : ℝ) : ℝ := sSup (f.1 '' Iio x)

lemma regFun_mono (f : MonoFun g) : Monotone (regFun f) := fun _ y hxy ↦
  csSup_le_csSup (bddAbove_image_Iio f y) (nonempty_Iio.image _) (image_mono (Iio_subset_Iio hxy))

lemma regFun_leftCts (f : MonoFun g) (x : ℝ) : ContinuousWithinAt (regFun f) (Iic x) x := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, hcz⟩ := exists_lt_of_lt_csSup (nonempty_Iio.image _) hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz)] with y hy
    exact hcz.trans_le (le_csSup (bddAbove_image_Iio f y) ⟨z, hy, rfl⟩)
  · filter_upwards [self_mem_nhdsWithin] with y hy using (regFun_mono f hy).trans_lt hc

lemma regFun_mem (f : MonoFun g) (x : ℝ) : regFun f x ∈ g.A :=
  ⟨(f.2.2 (x - 1)).1.trans (le_csSup (bddAbove_image_Iio f x) ⟨x - 1, by simp, rfl⟩),
    csSup_le (nonempty_Iio.image _) (by rintro _ ⟨z, _, rfl⟩; exact (f.2.2 z).2)⟩

/-- The left-continuous version of a nondecreasing function. -/
def reg (f : MonoFun g) : PostedPrice g :=
  ofIoc (regFun f) ((regFun_mono f).monotoneOn _)
    (fun x _ ↦ (regFun_leftCts f x).mono Ioc_subset_Iic_self) (fun x _ ↦ regFun_mem f x)

lemma reg_le (f : MonoFun g) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : reg f x ≤ f.1 x := by
  rw [reg, ofIoc_apply hx]
  exact csSup_le (nonempty_Iio.image _) (by rintro _ ⟨z, hz, rfl⟩; exact f.2.1 (le_of_lt hz))

lemma le_reg (f : MonoFun g) {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y < x) :
    f.1 y ≤ reg f x := by
  rw [reg, ofIoc_apply hx]
  exact le_csSup (bddAbove_image_Iio f x) ⟨y, hy, rfl⟩

lemma reg_surjective : Function.Surjective (reg : MonoFun g → PostedPrice g) := by
  intro P
  refine ⟨⟨P, P.mono, P.mem⟩, ext_Ioc fun x hx ↦ ?_⟩
  refine le_antisymm (reg_le _ hx) (P.le_of_forall_lt hx.1 fun y _ hy ↦ ?_)
  exact le_reg ⟨P, P.mono, P.mem⟩ hx hy

/-- The distance of two posted price functions is controlled by the distance of the underlying
nondecreasing functions at finitely many points. -/
lemma dist_reg_le (f h : MonoFun g) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : ∀ i ∈ Finset.range n, |f.1 ((i + 1 : ℕ) / n) - h.1 ((i + 1 : ℕ) / n)| ≤ ε) :
    dist (reg f) (reg h) ≤ ε + 2 * g.V / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let x : ℕ → ℝ := fun i ↦ (i : ℝ) / n
  have hxm : Monotone x := fun i j hij ↦ by
    simp only [x]; gcongr
  have hint : ∀ i ∈ Finset.range n, ∫ z in Ioc (x i) (x (i + 1)), |reg f z - reg h z| ≤
      (1 / n) * (ε + (f.1 (x (i + 1)) - f.1 (x i)) + (h.1 (x (i + 1)) - h.1 (x i))) := by
    intro i hi
    have hi1 : (i + 1 : ℕ) ≤ n := Finset.mem_range.1 hi
    have hx0 : 0 ≤ x i := by positivity
    have hx1 : x (i + 1) ≤ 1 := by
      simp only [x]; rw [div_le_one hn']; exact_mod_cast hi1
    have hlen : x (i + 1) - x i = 1 / n := by
      simp only [x]; push_cast; field_simp; ring
    have hb : ∀ z ∈ Ioc (x i) (x (i + 1)), ‖|reg f z - reg h z|‖ ≤
        ε + (f.1 (x (i + 1)) - f.1 (x i)) + (h.1 (x (i + 1)) - h.1 (x i)) := by
      intro z hz
      have hz1 : z ∈ Ioc (0 : ℝ) 1 := ⟨hx0.trans_lt hz.1, hz.2.trans hx1⟩
      rw [Real.norm_eq_abs, abs_abs]
      have a1 := (reg_le f hz1).trans (f.2.1 hz.2)
      have a2 := (reg_le h hz1).trans (h.2.1 hz.2)
      have a3 := le_reg f hz1 hz.1
      have a4 := le_reg h hz1 hz.1
      have a5 := abs_le.1 (hε i hi)
      rw [abs_le]
      constructor <;> linarith [a5.1, a5.2]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (x i) (x (i + 1)))
      (by simp) hb
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.2 (hxm i.le_succ)), hlen] at this
    linarith
  have hsum : dist (reg f) (reg h) =
      ∑ i ∈ Finset.range n, ∫ z in Ioc (x i) (x (i + 1)), |reg f z - reg h z| := by
    rw [dist_def]
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n) (a := x)
      (f := fun z ↦ |reg f z - reg h z|) (fun i hi ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hxm i.le_succ)]
        refine (integrableOn_sub (reg f) (reg h)).mono_set (Ioc_subset_Ioc (by positivity) ?_)
        simp only [x]; rw [div_le_one hn']; exact_mod_cast hi)
    have h2 : x 0 = 0 := by simp [x]
    have h3 : x n = 1 := by simp only [x]; exact div_self hn'.ne'
    rw [h2, h3, intervalIntegral.integral_of_le zero_le_one] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_of_le (hxm i.le_succ)
  rw [hsum]
  refine (Finset.sum_le_sum hint).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i ↦ f.1 (x i)), Finset.sum_range_sub (fun i ↦ h.1 (x i))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have b1 : f.1 (x n) - f.1 (x 0) ≤ g.V := by
    unfold PriceBounds.V; linarith [(f.2.2 (x n)).2, (f.2.2 (x 0)).1]
  have b2 : h.1 (x n) - h.1 (x 0) ≤ g.V := by
    unfold PriceBounds.V; linarith [(h.2.2 (x n)).2, (h.2.2 (x 0)).1]
  calc 1 / (n : ℝ) * (n * ε + (f.1 (x n) - f.1 (x 0)) + (h.1 (x n) - h.1 (x 0)))
      ≤ 1 / n * (n * ε + g.V + g.V) := by gcongr
    _ = ε + 2 * g.V / n := by field_simp; ring

lemma continuous_reg : Continuous (reg : MonoFun g → PostedPrice g) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * g.V / (ε / 2))
  have hn0 : (0 : ℝ) < n := (div_pos (by linarith [g.V_pos]) (by linarith)).trans hn
  have hn1 : 0 < n := by exact_mod_cast hn0
  have h1 : ∀ᶠ h : MonoFun g in 𝓝 f, ∀ i ∈ Finset.range n,
      |h.1 ((i + 1 : ℕ) / n) - f.1 ((i + 1 : ℕ) / n)| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have h2 : Continuous fun h : MonoFun g ↦ |h.1 ((i + 1 : ℕ) / n) - f.1 ((i + 1 : ℕ) / n)| :=
      (((continuous_apply _).comp continuous_subtype_val).sub continuous_const).abs
    have h3 := h2.tendsto f
    simp only [sub_self, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1] with h hh
  have h2 := dist_reg_le h f hn1 (ε := ε / 4) fun i hi ↦ (hh i hi).le
  have h3 : 2 * g.V / n < ε / 2 := by
    rw [div_lt_iff₀ (by linarith)] at hn
    rw [div_lt_iff₀ hn0]; linarith
  linarith

/-- The set of posted prices is compact (Section 2.1). -/
instance : CompactSpace (PostedPrice g) := by
  have : CompactSpace (MonoFun g) := isCompact_iff_compactSpace.1 isCompact_monoFun
  exact reg_surjective.compactSpace continuous_reg

instance : Nonempty (PostedPrice g) := ⟨uniform g.k g.k_mem⟩

/-! ### The Borel sets -/

/-- Each price is a Borel function of the posted prices. -/
lemma measurable_eval_borel (x : ℝ) : Measurable[borel _] fun P : PostedPrice g ↦ P x := by
  let : MeasurableSpace (PostedPrice g) := borel _
  have : BorelSpace (PostedPrice g) := ⟨rfl⟩
  rcases le_or_gt x 0 with hx | hx
  · simp only [fun P : PostedPrice g ↦ P.eq_low hx]; exact measurable_const
  wlog hx1 : x ≤ 1 generalizing x with H
  · simp only [fun P : PostedPrice g ↦ P.eq_high (not_le.1 hx1).le]
    exact H 1 one_pos le_rfl
  -- averages over short intervals to the left of `x` are continuous and converge
  let y : ℕ → ℝ := fun n ↦ x - x / (n + 1)
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ by
    simp only [y]
    have : x / (n + 1) ≤ x := div_le_self hx.le (by linarith [n.cast_nonneg (α := ℝ)])
    linarith
  have hyx : ∀ n, y n < x := fun n ↦ by
    simp only [y]; have : 0 < x / (n + 1) := by positivity
    linarith
  have hylim : Tendsto y atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [y] using h1.const_sub x
  have hsub : ∀ n, Ioc (y n) x ⊆ Ioc (0 : ℝ) 1 := fun n ↦ Ioc_subset_Ioc (hy0 n) hx1
  let avg : ℕ → PostedPrice g → ℝ := fun n P ↦ (x - y n)⁻¹ * ∫ z in Ioc (y n) x, P z
  have hcont : ∀ n, Continuous (avg n) := by
    intro n
    refine continuous_const.mul ?_
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun P P' ↦ ?_)
    have h1 := integral_sub (P.integrableOn.mono_set (hsub n)) (P'.integrableOn.mono_set (hsub n))
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_def]
    refine (congrArg abs h1.symm).le.trans ?_
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_set (integrableOn_sub P P')
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (hsub n))
  refine measurable_of_tendsto_metrizable (fun n ↦ (hcont n).measurable) (tendsto_pi_nhds.2 ?_)
  intro P
  have hlow : ∀ n, P (y n) ≤ avg n P := by
    intro n
    have hpos : 0 < x - y n := sub_pos.2 (hyx n)
    have h1 : (x - y n) * P (y n) ≤ ∫ z in Ioc (y n) x, P z := by
      have h2 : ∫ _ in Ioc (y n) x, P (y n) = (x - y n) * P (y n) := by
        simp [hpos.le, measureReal_def]
      rw [← h2]
      exact setIntegral_mono_on (by simp) (P.integrableOn.mono_set (hsub n)) measurableSet_Ioc
        fun z hz ↦ P.mono hz.1.le
    calc P (y n) = (x - y n)⁻¹ * ((x - y n) * P (y n)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
  have hupp : ∀ n, avg n P ≤ P x := by
    intro n
    have hpos : 0 < x - y n := sub_pos.2 (hyx n)
    have h1 : ∫ z in Ioc (y n) x, P z ≤ (x - y n) * P x := by
      have h2 : ∫ _ in Ioc (y n) x, P x = (x - y n) * P x := by
        simp [hpos.le, measureReal_def]
      rw [← h2]
      exact setIntegral_mono_on (P.integrableOn.mono_set (hsub n)) (by simp) measurableSet_Ioc
        fun z hz ↦ P.mono hz.2
    calc avg n P ≤ (x - y n)⁻¹ * ((x - y n) * P x) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
      _ = P x := by field_simp
  have h3 : Tendsto (fun n ↦ P (y n)) atTop (𝓝 (P x)) :=
    (P.leftCts x).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hylim, Eventually.of_forall fun n ↦ (hyx n).le⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds hlow hupp

/-- The σ-algebra on posted prices is generated by the prices of the single units. By
`PostedPrice.borelSpace`, these are the Borel sets. -/
instance : MeasurableSpace (PostedPrice g) :=
  MeasurableSpace.comap (fun P : PostedPrice g ↦ (P : ℝ → ℝ)) inferInstance

lemma measurable_eval (x : ℝ) : Measurable fun P : PostedPrice g ↦ P x :=
  (measurable_pi_apply x).comp (comap_measurable _)

lemma measurable_iff {α : Type*} [MeasurableSpace α] {f : α → PostedPrice g} :
    Measurable f ↔ ∀ x, Measurable fun a ↦ f a x := by
  rw [measurable_comap_iff, measurable_pi_iff]; rfl

lemma lt_apply_iff (P : PostedPrice g) (x c : ℝ) : c < P x ↔ ∃ q : ℚ, (q : ℝ) < x ∧ c < P q := by
  constructor
  · intro h
    have h1 : ∀ᶠ y in 𝓝[<] x, c < P y :=
      ((P.leftCts x).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)).eventually (lt_mem_nhds h)
    obtain ⟨l, hl, hlU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (mem_Iio.1 hl)
    exact ⟨q, hq2, hlU ⟨hq1, hq2⟩⟩
  · rintro ⟨q, hq, h⟩
    exact h.trans_le (P.mono hq.le)

/-- The price of a unit is jointly measurable in posted prices and the unit. -/
lemma measurable_uncurry : Measurable fun p : PostedPrice g × ℝ ↦ p.1 p.2 := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun p : PostedPrice g × ℝ ↦ p.1 p.2) ⁻¹' Ioi c =
      {p | ∃ q : ℚ, (q : ℝ) < p.2 ∧ c < p.1 q} := by
    ext p; exact p.1.lt_apply_iff p.2 c
  rw [this, measurableSet_setOfPred]
  refine Measurable.exists fun q ↦ Measurable.and ?_ ?_
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd)
  · exact measurableSet_setOfPred.1
      (measurableSet_lt measurable_const ((measurable_eval _).comp measurable_fst))

lemma measurable_apply₂ {α : Type*} [MeasurableSpace α] {f : α → PostedPrice g} {h : α → ℝ}
    (hf : Measurable f) (hh : Measurable h) : Measurable fun a ↦ f a (h a) :=
  measurable_uncurry.comp (hf.prodMk hh)

lemma ext_rat {P P' : PostedPrice g} (h : ∀ q : ℚ, P q = P' q) : P = P' := by
  ext x
  refine le_antisymm ?_ ?_ <;>
  · by_contra hlt
    rw [not_le, lt_apply_iff] at hlt
    obtain ⟨q, hq, hlt⟩ := hlt
    first
    | rw [h q] at hlt; exact absurd (P'.mono hq.le) (not_le.2 hlt)
    | rw [← h q] at hlt; exact absurd (P.mono hq.le) (not_le.2 hlt)

instance : MeasurableSingletonClass (PostedPrice g) := by
  refine ⟨fun P ↦ ?_⟩
  have : ({P} : Set (PostedPrice g)) = ⋂ q : ℚ, {P' | P' q = P q} := by
    ext P'; simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h q ↦ by rw [h], ext_rat⟩
  rw [this]
  exact MeasurableSet.iInter fun q ↦ measurableSet_eq_fun (measurable_eval _) measurable_const

lemma measurable_dist_right (P₀ : PostedPrice g) :
    Measurable fun P : PostedPrice g ↦ dist P P₀ := by
  simp only [dist_def]
  have : StronglyMeasurable (Function.uncurry fun (P : PostedPrice g) (x : ℝ) ↦ |P x - P₀ x|) :=
    ((measurable_uncurry.sub (P₀.measurable.comp measurable_snd)).abs).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- The σ-algebra on posted prices consists of the Borel sets. -/
instance borelSpace : BorelSpace (PostedPrice g) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine MeasurableSpace.comap_le_iff_le_map.2 ?_
    have : Measurable[borel _] (fun P : PostedPrice g ↦ (P : ℝ → ℝ)) :=
      @Measurable.of_eval _ _ _ (borel _) _ _ fun x ↦ measurable_eval_borel x
    exact this
  · classical
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : PostedPrice g × ℚ ↦
        if Metric.ball p.1 p.2 ⊆ U then Metric.ball p.1 (p.2 : ℝ) else ∅)
      (fun p ↦ by split_ifs; exacts [Metric.isOpen_ball, isOpen_empty])
    have hU' : U = ⋃ p ∈ T, (if Metric.ball p.1 p.2 ⊆ U then Metric.ball p.1 (p.2 : ℝ) else ∅) := by
      rw [hTU]
      ext P
      simp only [mem_iUnion]
      constructor
      · intro hP
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU P hP
        obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
        refine ⟨(P, q), ?_⟩
        rw [ite_eq_left ((Metric.ball_subset_ball hqε.le).trans hball)]
        exact Metric.mem_ball_self hq0
      · rintro ⟨p, hp⟩
        split_ifs at hp with h
        · exact h hp
        · exact absurd hp (notMem_empty _)
    rw [hU']
    refine MeasurableSet.biUnion hT fun p _ ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_dist_right p.1) measurable_const
    · exact MeasurableSet.empty

end PostedPrice

/-! ### Demand curves -/

namespace ValueCurve

/-- The σ-algebra on value curves is generated by the values at single points. -/
instance : MeasurableSpace ValueCurve :=
  MeasurableSpace.comap (fun v : ValueCurve ↦ (v : ℝ → ℝ)) inferInstance

lemma measurable_eval (x : ℝ) : Measurable fun v : ValueCurve ↦ v x :=
  (measurable_pi_apply x).comp (comap_measurable _)

lemma measurable_iff {α : Type*} [MeasurableSpace α] {f : α → ValueCurve} :
    Measurable f ↔ ∀ x, 0 < x → Measurable fun a ↦ f a x := by
  rw [measurable_comap_iff, measurable_pi_iff]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  rcases le_or_gt x 0 with h0 | h0
  · have : (fun a ↦ ((fun v : ValueCurve ↦ (v : ℝ → ℝ)) ∘ f) a x) = fun _ ↦ 0 :=
      funext fun a ↦ (f a).eq_zero h0
    rw [this]; exact measurable_const
  · exact h x h0

lemma lt_apply_iff (v : ValueCurve) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    c < v x ↔ ∃ q : ℚ, x < q ∧ c < v q := by
  constructor
  · intro h
    have h1 : ∀ᶠ y in 𝓝[>] x, c < v y :=
      ((v.continuousAt hx).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
    obtain ⟨y, hy, hxy⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    exact ⟨q, hq1, hy.trans_le (v.le_of_le (hx.trans hq1) hq2.le)⟩
  · rintro ⟨q, hq, h⟩
    exact h.trans_le (v.le_of_le hx hq.le)

lemma ext_rat {v v' : ValueCurve} (h : ∀ q : ℚ, v q = v' q) : v = v' := by
  refine ext_Ioi fun x hx ↦ ?_
  refine le_antisymm ?_ ?_ <;>
  · by_contra hlt
    rw [not_le, lt_apply_iff _ hx] at hlt
    obtain ⟨q, hq, h1⟩ := hlt
    first
    | exact absurd (v'.le_of_le hx hq.le) (not_le.2 (by rwa [h q] at h1))
    | exact absurd (v.le_of_le hx hq.le) (not_le.2 (by rwa [← h q] at h1))

instance : MeasurableSingletonClass ValueCurve := by
  refine ⟨fun v ↦ ?_⟩
  have : ({v} : Set ValueCurve) = ⋂ q : ℚ, {v' | v' q = v q} := by
    ext v'; simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h q ↦ by rw [h], ext_rat⟩
  rw [this]
  exact MeasurableSet.iInter fun q ↦ measurableSet_eq_fun (measurable_eval _) measurable_const

end ValueCurve

namespace DemandCurve

/-- The restriction of a demand curve to `(0,∞)` as a continuous function. -/
def toContinuousMap (v : DemandCurve g) : C(Ioi (0 : ℝ), ℝ) :=
  ⟨fun x ↦ v x, continuousOn_iff_continuous_domRestrict.1 v.cont⟩

/-- Convergence of inverse demand is locally uniform on the positive quantity axis. -/
instance : TopologicalSpace (DemandCurve g) :=
  TopologicalSpace.induced toContinuousMap inferInstance

/-- The σ-algebra on demand curves is generated by the values at single points. By
`DemandCurve.borelSpace`, these are the Borel sets. -/
instance : MeasurableSpace (DemandCurve g) :=
  MeasurableSpace.comap (fun v : DemandCurve g ↦ (v : ℝ → ℝ)) inferInstance

lemma measurable_eval (x : ℝ) : Measurable fun v : DemandCurve g ↦ v x :=
  (measurable_pi_apply x).comp (comap_measurable _)

lemma measurable_toValueCurve : Measurable (toValueCurve : DemandCurve g → ValueCurve) :=
  ValueCurve.measurable_iff.2 fun x _ ↦ measurable_eval x

lemma measurable_iff {α : Type*} [MeasurableSpace α] {f : α → DemandCurve g} :
    Measurable f ↔ ∀ x, 0 < x → Measurable fun a ↦ f a x := by
  rw [measurable_comap_iff, measurable_pi_iff]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  rcases le_or_gt x 0 with h0 | h0
  · simp only [Function.comp_def, fun a ↦ (f a).eq_zero h0]; exact measurable_const
  · exact h x h0

/-- The σ-algebra on demand curves consists of the Borel sets. -/
instance borelSpace : BorelSpace (DemandCurve g) := by
  refine ⟨?_⟩
  have h1 : borel (DemandCurve g) = (borel C(Ioi (0 : ℝ), ℝ)).comap toContinuousMap :=
    borel_comap
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [h1, ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine le_antisymm ?_ ?_
  · have key : ∀ x : ℝ, Measurable[⨆ x : Ioi (0 : ℝ), MeasurableSpace.comap toContinuousMap
        (MeasurableSpace.comap (fun f : C(Ioi (0 : ℝ), ℝ) ↦ f x) (borel ℝ))]
        fun v : DemandCurve g ↦ v x := by
      intro x
      rcases le_or_gt x 0 with h0 | h0
      · have : (fun v : DemandCurve g ↦ v x) = fun _ ↦ 0 := funext fun v ↦ v.eq_zero h0
        rw [this]; exact measurable_const
      · rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ)]
        refine le_trans ?_ (le_iSup (fun x : Ioi (0 : ℝ) ↦
          MeasurableSpace.comap (toContinuousMap (g := g))
            (MeasurableSpace.comap (fun f ↦ f x) (borel ℝ))) ⟨x, h0⟩)
        rw [MeasurableSpace.comap_comp]
        exact le_rfl
    exact measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ key)
  · refine iSup_le fun x ↦ ?_
    rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := ℝ)]
    exact (measurable_eval (x : ℝ)).comap_le

lemma ext_rat {v v' : DemandCurve g} (h : ∀ q : ℚ, v q = v' q) : v = v' :=
  toValueCurve_injective (ValueCurve.ext_rat h)

instance : MeasurableSingletonClass (DemandCurve g) := by
  refine ⟨fun v ↦ ?_⟩
  have : ({v} : Set (DemandCurve g)) = ⋂ q : ℚ, {v' | v' q = v q} := by
    ext v'; simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h q ↦ by rw [h], ext_rat⟩
  rw [this]
  exact MeasurableSet.iInter fun q ↦ measurableSet_eq_fun (measurable_eval _) measurable_const

end DemandCurve

/-! ### What happens to a seller is measurable in the market condition and the ask -/

section Measurability

variable {α : Type*} [MeasurableSpace α] {y : α → ℝ}

section

variable {g : PriceBounds} {P : α → PostedPrice g}

lemma lt_supply_iff (P : PostedPrice g) (y c : ℝ) :
    c < P.supply y ↔ c < 0 ∨ ∃ q : ℚ, (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ c < q ∧ P q ≤ y := by
  constructor
  · intro h
    rcases lt_or_ge c 0 with h0 | h0
    · exact Or.inl h0
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have hq : (q : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨h0.trans_lt hq1, hq2.le.trans (P.supply_le_one y)⟩
      exact Or.inr ⟨q, hq, hq1, (P.le_supply_iff hq).1 hq2.le⟩
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · exact h.trans_le (P.supply_nonneg y)
    · exact h1.trans_le ((P.le_supply_iff hq).2 h2)

lemma lt_supplyBelow_iff (P : PostedPrice g) (y c : ℝ) :
    c < P.supplyBelow y ↔ c < 0 ∨ ∃ q : ℚ, (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ c < q ∧ P q < y := by
  constructor
  · intro h
    rcases lt_or_ge c 0 with h0 | h0
    · exact Or.inl h0
    · right
      by_contra hcon
      push Not at hcon
      refine absurd h (not_lt.2 ?_)
      refine P.supplyBelow_le h0 fun x hx ↦ ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx.1
      have := hcon q ⟨h0.trans_lt hq1, hq2.le.trans hx.2⟩ hq1
      exact absurd (this.trans (P.mono hq2.le)) (not_le.2 hlt)
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · exact h.trans_le (P.supplyBelow_nonneg y)
    · exact h1.trans_le (P.le_supplyBelow hq.2 fun x hx ↦ (P.mono hx.2.le).trans_lt h2)

lemma lt_sales_iff_rat (P : PostedPrice g) (v : ValueCurve) (c : ℝ) :
    c < sales P v ↔ c < 0 ∨ ∃ q : ℚ, (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ c < q ∧ P q ≤ v q := by
  constructor
  · intro h
    rcases lt_or_ge c 0 with h0 | h0
    · exact Or.inl h0
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have hq : (q : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨h0.trans_lt hq1, hq2.le.trans (sales_le_one P v)⟩
      exact Or.inr ⟨q, hq, hq1, (le_sales_iff hq).1 hq2.le⟩
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · exact h.trans_le (sales_nonneg P v)
    · exact h1.trans_le ((le_sales_iff hq).2 h2)

lemma lt_marginalValue_iff_rat (P : PostedPrice g) (v : ValueCurve) (c : ℝ) :
    c < marginalValue P v ↔ ∃ q : ℚ, sales P v < q ∧ c < v q := by
  constructor
  · intro h
    obtain ⟨x, hx1, -, hx2⟩ := exists_gt_of_lt_marginalValue h (lt_add_one (sales P v))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx1
    exact ⟨q, hq1, hx2.trans_le (v.le_of_le ((sales_nonneg P v).trans_lt hq1) hq2.le)⟩
  · rintro ⟨q, hq, h⟩
    exact h.trans_le (apply_le_marginalValue hq)

lemma measurable_supply (hP : Measurable P) (hy : Measurable y) :
    Measurable fun a ↦ (P a).supply (y a) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun a ↦ (P a).supply (y a)) ⁻¹' Ioi c = {a | c < 0 ∨ ∃ q : ℚ, (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧
      c < q ∧ P a q ≤ y a} := by
    ext a; exact lt_supply_iff _ _ _
  rw [this, measurableSet_setOfPred]
  exact measurable_const.or (Measurable.exists fun q ↦ measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_le ((PostedPrice.measurable_eval _).comp hP) hy))))

lemma measurable_supplyBelow (hP : Measurable P) (hy : Measurable y) :
    Measurable fun a ↦ (P a).supplyBelow (y a) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun a ↦ (P a).supplyBelow (y a)) ⁻¹' Ioi c = {a | c < 0 ∨ ∃ q : ℚ,
      (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ c < q ∧ P a q < y a} := by
    ext a; exact lt_supplyBelow_iff _ _ _
  rw [this, measurableSet_setOfPred]
  exact measurable_const.or (Measurable.exists fun q ↦ measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt ((PostedPrice.measurable_eval _).comp hP) hy))))

namespace ValueCurve

variable {w : α → ValueCurve}

lemma measurable_sales (hP : Measurable P) (hw : Measurable w) :
    Measurable fun a ↦ sales (P a) (w a) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun a ↦ sales (P a) (w a)) ⁻¹' Ioi c = {a | c < 0 ∨ ∃ q : ℚ,
      (q : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ c < q ∧ P a q ≤ w a q} := by
    ext a; exact lt_sales_iff_rat _ _ _
  rw [this, measurableSet_setOfPred]
  exact measurable_const.or (Measurable.exists fun q ↦ measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_le ((PostedPrice.measurable_eval _).comp hP)
      ((measurable_eval _).comp hw)))))

lemma measurable_marginalValue (hP : Measurable P) (hw : Measurable w) :
    Measurable fun a ↦ marginalValue (P a) (w a) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun a ↦ marginalValue (P a) (w a)) ⁻¹' Ioi c =
      {a | ∃ q : ℚ, sales (P a) (w a) < q ∧ c < w a q} := by
    ext a; exact lt_marginalValue_iff_rat _ _ _
  rw [this, measurableSet_setOfPred]
  exact Measurable.exists fun q ↦ (measurableSet_setOfPred.1 (measurableSet_lt
    (measurable_sales hP hw) measurable_const)).and (measurableSet_setOfPred.1
      (measurableSet_lt measurable_const ((measurable_eval _).comp hw)))

lemma measurable_tieShare (hP : Measurable P) (hw : Measurable w) :
    Measurable fun a ↦ tieShare (P a) (w a) := by
  have hm := measurable_marginalValue hP hw
  have h1 := measurable_supply hP hm
  have h2 := measurable_supplyBelow hP hm
  exact Measurable.ite (measurableSet_eq_fun (h1.sub h2) measurable_const) measurable_const
    (((measurable_sales hP hw).sub h2).div (h1.sub h2))

/-- The share that a seller sells is jointly measurable in its ask and the market condition. -/
lemma measurable_share (hy : Measurable y) (hP : Measurable P) (hw : Measurable w) :
    Measurable fun a ↦ share (y a) (P a) (w a) := by
  have hm := measurable_marginalValue hP hw
  exact Measurable.ite (measurableSet_lt hy hm) measurable_const
    (Measurable.ite (measurableSet_eq_fun hy hm) (measurable_tieShare hP hw) measurable_const)

end ValueCurve

end

variable {P : α → PostedPrice g} {v : α → DemandCurve g}

lemma measurable_sales (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ sales (P a) (v a) :=
  ValueCurve.measurable_sales hP (DemandCurve.measurable_toValueCurve.comp hv)

lemma measurable_marginalValue (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ marginalValue (P a) (v a) :=
  ValueCurve.measurable_marginalValue hP (DemandCurve.measurable_toValueCurve.comp hv)

lemma measurable_tieShare (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ tieShare (P a) (v a) :=
  ValueCurve.measurable_tieShare hP (DemandCurve.measurable_toValueCurve.comp hv)

/-- The share that a seller sells is jointly measurable in its ask and the market condition. -/
lemma measurable_share (hy : Measurable y) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ share (y a) (P a) (v a) :=
  ValueCurve.measurable_share hy hP (DemandCurve.measurable_toValueCurve.comp hv)

lemma lt_demand_iff (v : DemandCurve g) (y c : ℝ) :
    c < v.demand y ↔ c < 0 ∨ ((¬ ∀ n : ℕ, y ≤ v (n + 1)) ∧
      ∃ q : ℚ, 0 < (q : ℝ) ∧ c < q ∧ y ≤ v q) := by
  by_cases hb : ∀ n : ℕ, y ≤ v (n + 1)
  · have h1 : v.demand y = 0 := by
      refine Real.sSup_of_not_bddAbove ?_
      rintro ⟨M, hM⟩
      obtain ⟨n, hn⟩ := exists_nat_gt M
      have h1 := hM (show ((n : ℝ) + 1) ∈ {x : ℝ | 0 < x ∧ y ≤ v x} from ⟨by positivity, hb n⟩)
      linarith
    simp [h1, hb]
  · simp only [hb, not_false_eq_true, true_and]
    push Not at hb
    obtain ⟨n, hn⟩ := hb
    have hbdd : BddAbove {x : ℝ | 0 < x ∧ y ≤ v x} := by
      refine ⟨n + 1, fun x hx ↦ ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      have := v.le_of_le (show (0 : ℝ) < n + 1 by positivity) hlt.le
      linarith [hx.2]
    constructor
    · intro h
      rcases lt_or_ge c 0 with h0 | h0
      · exact Or.inl h0
      · right
        have hne : {x : ℝ | 0 < x ∧ y ≤ v x}.Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty] at hne
          rw [DemandCurve.demand, hne, Real.sSup_empty] at h
          exact absurd h (not_lt.2 h0)
        obtain ⟨x, hx, hcx⟩ := exists_lt_of_lt_csSup hne h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcx
        have hq0 := h0.trans_lt hq1
        exact ⟨q, hq0, hq1, hx.2.trans (v.le_of_le hq0 hq2.le)⟩
    · rintro (h | ⟨q, hq, h1, h2⟩)
      · exact h.trans_le (v.demand_nonneg y)
      · exact h1.trans_le (le_csSup hbdd ⟨hq, h2⟩)

lemma measurable_demand (hy : Measurable y) (hv : Measurable v) :
    Measurable fun a ↦ (v a).demand (y a) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : (fun a ↦ (v a).demand (y a)) ⁻¹' Ioi c = {a | c < 0 ∨ ((¬ ∀ n : ℕ, y a ≤ v a (n + 1)) ∧
      ∃ q : ℚ, 0 < (q : ℝ) ∧ c < q ∧ y a ≤ v a q)} := by
    ext a; exact lt_demand_iff _ _ _
  rw [this, measurableSet_setOfPred]
  have hv' : ∀ x, Measurable fun a ↦ v a x := fun x ↦ (DemandCurve.measurable_eval x).comp hv
  exact measurable_const.or ((Measurable.forall fun n ↦
    measurableSet_setOfPred.1 (measurableSet_le hy (hv' _))).not.and
      (Measurable.exists fun q ↦ measurable_const.and (measurable_const.and
        (measurableSet_setOfPred.1 (measurableSet_le hy (hv' _))))))

/-- The volume of turnaways is jointly measurable in the ask and the market condition. -/
lemma measurable_turnedAway (hy : Measurable y) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun a ↦ turnedAway (y a) (P a) (v a) :=
  ((measurable_demand hy hv).sub (measurable_supply hP hy)).max measurable_const

end Measurability

end PostedPrices
