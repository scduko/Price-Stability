/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Order.Separable
public import CompetitiveEquilibriumStability.DiffusePriors.HighAsks

/-!
# A common belief within a market

Sellers of good `j` share a belief `μ` about market conditions. Almost every seller's rule is
optimal in the sense of `View.IsOptimalAE`. Under `μ`, almost surely the posted prices of good
`j` agree with those induced by these rules in every period. Individual asks may differ.

This file prepares the proof of Lemma OA.1. Almost surely, for almost every seller, the
clearing prices `c` and the seller's asks `a` satisfy

`liminf c ≤ liminf a ≤ limsup a ≤ limsup c`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Counting periods -/

lemma eventually_not_iff_count {e : ℕ → Prop} (t₀ : ℕ) :
    (∀ᶠ t in atTop, ¬ e t) ↔ ∃ m, ∀ T, count e t₀ T ≤ m := by
  classical
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun T ↦ ?_⟩
    calc count e t₀ T ≤ (Finset.range N).card := by
          refine Finset.card_le_card fun t ht ↦ ?_
          rw [Finset.mem_range]
          by_contra hcon
          exact hN t (not_lt.1 hcon) (Finset.mem_filter.1 ht).2
      _ = N := Finset.card_range N
  · rintro ⟨m, hm⟩
    by_contra h
    have h1 : ∃ᶠ t in atTop, e t := fun h2 ↦ h h2
    obtain ⟨T, hT⟩ := exists_count_ge h1 t₀ (m + 1)
    have := hm T
    omega

lemma frequently_iff_count {e : ℕ → Prop} (t₀ : ℕ) :
    (∃ᶠ t in atTop, e t) ↔ ∀ n, ∃ T, n ≤ count e t₀ T := by
  refine ⟨fun h n ↦ exists_count_ge h t₀ n, fun h h1 ↦ ?_⟩
  obtain ⟨m, hm⟩ := (eventually_not_iff_count t₀).1 h1
  obtain ⟨T, hT⟩ := h (m + 1)
  have h2 : count e t₀ T ≤ m := hm T
  omega

/-! ### Interchanging "almost every" -/

lemma ae_ae_swap {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α}
    {ν : Measure γ} [SFinite μ] [SFinite ν] {p : α → γ → Prop}
    (h : NullMeasurableSet {x : α × γ | p x.1 x.2} (μ.prod ν)) (h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y := by
  obtain ⟨t, ht, hts⟩ := h
  have h2 : ∀ᵐ x ∂μ.prod ν, x ∈ t ↔ p x.1 x.2 := (eventuallyEqSet_iff.1 hts).mono fun x hx ↦ hx.symm
  have h3 : ∀ᵐ x ∂ν.prod μ, x.swap ∈ t ↔ p x.2 x.1 := by
    have h4 : Measurable (Prod.swap : γ × α → α × γ) := measurable_swap
    rw [← Measure.prod_swap] at h2
    exact ae_of_ae_map h4.aemeasurable h2
  have h4 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∈ t := by
    filter_upwards [h1, Measure.ae_ae_of_ae_prod h3] with y h5 h6
    filter_upwards [h5, h6] with x h7 h8 using h8.2 h7
  have h5 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ t :=
    (Measure.ae_ae_comm (p := fun x y ↦ (x, y) ∈ t) (by simpa using ht)).2 h4
  filter_upwards [h5, Measure.ae_ae_of_ae_prod h2] with x h6 h7
  filter_upwards [h6, h7] with y h8 h9 using h9.1 h8

/-! ### The market -/

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}
  {μ : Measure (ℕ → M.Cond j X)} {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

omit [Finite J] in
/-- The asks of the firms that follow the rules `φ`, given the market conditions `ω`. -/
def askOf (φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (ω : ℕ → M.Cond j X) (i : Firm)
    (t : ℕ) : ℝ := φ i ((M.viewC j X).hist (φ i) ω t)

/-- The posted prices of good `j` along `ω`. -/
abbrev pricesOf (ω : ℕ → M.Cond j X) (t : ℕ) : PostedPrice (M.good j) := (ω t).1 j

/-- The demand curves of good `j` along `ω`. -/
abbrev curvesOf (ω : ℕ → M.Cond j X) (t : ℕ) : DemandCurve (M.good j) := (ω t).2.1

variable (β μ φ) in
/-- The firms of good `j` have the common belief `μ` about market conditions, almost all of their
rules are optimal, and according to `μ`, posted prices are those that these rules lead to. -/
structure CommonBelief : Prop where
  optimal : ∀ᵐ i : Firm, (M.viewC j X).IsOptimalAE μ β (φ i)
  identified : Identified μ β
  /-- Asks have a jointly measurable version under the product of `μ` and seller volume. -/
  measurable : AEMeasurable (fun x : (ℕ → M.Cond j X) × Firm ↦ askOf φ x.1 x.2) (μ.prod volume)
  consistent : ∀ᵐ ω ∂μ, ∀ t, ∃ a : AskProfile (M.good j), a.posted = pricesOf ω t ∧
    ∀ᵐ i : Firm, a i = askOf φ ω i t

omit [Finite J] in
lemma measurable_pricesOf (t : ℕ) : Measurable fun ω : ℕ → M.Cond j X ↦ pricesOf ω t :=
  (measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply t))

omit [Finite J] in
lemma measurable_curvesOf (t : ℕ) : Measurable fun ω : ℕ → M.Cond j X ↦ curvesOf ω t :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))

omit [Finite J] in
lemma measurable_clearingOf (t : ℕ) : Measurable fun ω : ℕ → M.Cond j X ↦ (curvesOf ω t).clearing :=
  (DemandCurve.measurable_eval 1).comp (measurable_curvesOf t)

omit [Finite J] in
lemma measurable_information_prices (ψ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (t : ℕ) :
    Measurable[(M.viewC j X).information ψ (t + 1)] fun ω ↦ pricesOf ω t :=
  ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).comp
    (View.measurable_information_see (V := M.viewC j X) ψ t)

/-- An event that depends only on the posted prices before period `t`, which all firms know. -/
def IsPublic (t : ℕ) (G : Set (ℕ → M.Cond j X)) : Prop :=
  ∀ ψ, MeasurableSet[(M.viewC j X).information ψ t] G

/-- Periods with many high asks are public. -/
abbrev markedOf (z d : ℝ) (ω : ℕ → M.Cond j X) (t : ℕ) : Prop := Marked z d (pricesOf ω) t

omit [Finite J] in
lemma measurable_count_marked (z d : ℝ) (t₀ t : ℕ) :
    Measurable fun ω : ℕ → M.Cond j X ↦ count (markedOf z d ω) t₀ t :=
  measurable_count fun s _ ↦
    measurableSet_marked (P := fun ω ↦ pricesOf ω) z d (measurable_pricesOf s)

omit [Finite J] in
lemma measurable_count_clearing (C : ℝ) (t₀ t : ℕ) :
    Measurable fun ω : ℕ → M.Cond j X ↦ count (fun t ↦ C < (curvesOf ω t).clearing) t₀ t :=
  measurable_count fun s _ ↦ measurableSet_lt measurable_const (measurable_clearingOf s)

omit [Finite J] in
lemma measurable_hits (z d C : ℝ) (t₀ n T : ℕ) :
    Measurable fun ω : ℕ → M.Cond j X ↦ hits z d C t₀ n (pricesOf ω) (curvesOf ω) T := by
  refine measurable_count fun s _ ↦ ?_
  have h1 : MeasurableSet {ω : ℕ → M.Cond j X | count (markedOf z d ω) t₀ s < n} :=
    measurableSet_lt (measurable_count_marked z d t₀ s) measurable_const
  have h2 : MeasurableSet {ω : ℕ → M.Cond j X | (curvesOf ω s).clearing ≤ C} :=
    measurableSet_le (measurable_clearingOf s) measurable_const
  have h3 : MeasurableSet {ω : ℕ → M.Cond j X | z < marginalValue (pricesOf ω s) (curvesOf ω s)} :=
    measurableSet_lt measurable_const (measurable_marginalValue (measurable_pricesOf s)
      (measurable_curvesOf s))
  convert h1.inter (h2.inter h3) using 1
  ext ω; exact Iff.rfl

lemma hits_le {g : Good} (z d C : ℝ) (t₀ n T : ℕ) (P : ℕ → PostedPrice g) (v : ℕ → DemandCurve g)
    (hd : d ≤ (z - C) / g.B) : hits z d C t₀ n P v T ≤ n := by
  refine (count_le_of_imp (e' := fun t ↦ Marked z d P t ∧ count (Marked z d P) t₀ t < n)
    (fun t ht ↦ ⟨?_, ht.1⟩) t₀ T).trans ?_
  · obtain ⟨h1, h2⟩ := le_above_of_lt_marginal ht.2.1 ht.2.2 hd
    exact h1.trans h2
  · rw [card_filter_count_lt]; exact min_le_left _ _

namespace CommonBelief

variable [MeasurableSingletonClass X] [IsProbabilityMeasure μ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : CommonBelief β μ φ) {z d C : ℝ}

omit [Finite J] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
lemma askOf_mem (ω : ℕ → M.Cond j X) (i : Firm) (t : ℕ) : askOf φ ω i t ∈ (M.good j).A :=
  (φ i).mem _

include h

omit [Finite J] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
lemma ae_aemeasurable : ∀ᵐ ω ∂μ, AEMeasurable (askOf φ ω) volume := by
  filter_upwards [h.consistent] with ω hω
  refine aemeasurable_pi_iff.2 fun t ↦ ?_
  obtain ⟨a, -, ha⟩ := hω t
  exact a.aemeasurable.congr ha

omit [Finite J] [MeasurableSingletonClass X] in
/-- Fubini's theorem for bounded functions of market conditions and a firm's asks. -/
lemma integral_swap {f : (ℕ → M.Cond j X) → (ℕ → ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
    {K : ℝ} (hK : ∀ ω i, |f ω (askOf φ ω i)| ≤ K) :
    Integrable (fun ω ↦ ∫ i : Firm, f ω (askOf φ ω i)) μ ∧
      ∫ ω, (∫ i : Firm, f ω (askOf φ ω i)) ∂μ = ∫ i : Firm, (∫ ω, f ω (askOf φ ω i) ∂μ) := by
  have h1 : Integrable (Function.uncurry fun ω i ↦ f ω (askOf φ ω i)) (μ.prod volume) := by
    refine Integrable.of_bound ?_ K (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hK x.1 x.2)
    exact (hf.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk h.measurable)).aestronglyMeasurable
  exact ⟨h1.integral_prod_left, integral_integral_swap h1⟩

include hβ0 hβ1

omit [Finite J] [MeasurableSingletonClass X] in
open Classical in
/-- Undercutting does not pay for any firm, summed over firms and periods. -/
lemma undercut_sum (hz : z ∈ (M.good j).A) (hd : d ≤ (z - C) / (M.good j).B) {t₀ : ℕ}
    {G : Set (ℕ → M.Cond j X)} (hG : IsPublic t₀ G) (n m T : ℕ) :
    ∫ ω in G, ((if count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m then
        (z - (M.good j).k) * d * hits z d C t₀ n (pricesOf ω) (curvesOf ω) T else 0) -
      (M.good j).V * (m + 1) - ∑ t ∈ Finset.Ico t₀ T,
        (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then excess z (pricesOf ω t) else 0))
        ∂μ ≤ 0 := by
  have mG : MeasurableSet G := ((M.viewC j X).information (PricingRule.const _ hz)).le t₀ _ (hG _)
  set f : (ℕ → M.Cond j X) → (ℕ → ℝ) → ℝ := fun ω y ↦ G.indicator (fun ω ↦ ∑ t ∈ Finset.Ico t₀ T,
    if Selected z d t₀ n m (pricesOf ω) (curvesOf ω) y t then
      gain z (y t) (pricesOf ω t) (curvesOf ω t) else 0) ω with hf
  have mf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ ∑ t ∈ Finset.Ico t₀ T,
        if Selected z d t₀ n m (pricesOf x.1) (curvesOf x.1) x.2 t then
          gain z (x.2 t) (pricesOf x.1 t) (curvesOf x.1 t) else 0 := by
      have mP : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ pricesOf x.1 t := fun t ↦
        (measurable_pricesOf t).comp measurable_fst
      have mv : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ curvesOf x.1 t := fun t ↦
        (measurable_curvesOf t).comp measurable_fst
      have my : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ x.2 t := fun t ↦
        (measurable_pi_apply t).comp measurable_snd
      refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_selected z d (P := fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ pricesOf x.1)
          (v := fun x ↦ curvesOf x.1) (y := fun x ↦ x.2) (fun s _ ↦ mP s)
          (fun s _ ↦ measurable_share (my s) (mP s) (mv s)) fun s _ ↦ my s
      · exact measurable_gain z (mP t) (mv t) (my t)
    exact h1.indicator (measurable_fst mG)
  have hK : ∀ ω i, |f ω (askOf φ ω i)| ≤ ((Finset.Ico t₀ T).card : ℝ) * (M.good j).V := fun ω i ↦ by
    simp only [hf]
    have hV := (M.good j).V_pos
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ (M.good j).V) fun t _ ↦ ?_).trans (by simp))
      split_ifs
      · exact abs_gain_le hz (askOf_mem ω i t)
      · rw [abs_zero]; exact hV.le
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  obtain ⟨i1, h1⟩ := h.integral_swap mf hK
  -- no firm gains
  have h2 : ∫ i : Firm, ∫ ω, f ω (askOf φ ω i) ∂μ ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [h.optimal] with i hi
    set q : ℕ → Set (ℕ → M.Cond j X) := fun t ↦
      G ∩ {ω | Selected z d t₀ n m (pricesOf ω) (curvesOf ω) (askOf φ ω i) t} with hq
    have mq : ∀ t, t₀ ≤ t → MeasurableSet[(M.viewC j X).information (φ i) t] (q t) := fun t ht ↦ by
      refine MeasurableSet.inter (((M.viewC j X).information (φ i)).mono ht _ (hG (φ i))) ?_
      refine measurableSet_selected (m0 := (M.viewC j X).information (φ i) t) z d
        (P := fun ω ↦ pricesOf ω) (v := fun ω ↦ curvesOf ω) (y := fun ω ↦ askOf φ ω i)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) fun s hs ↦ ?_
      · exact (measurable_information_prices (φ i) s).mono
          (((M.viewC j X).information (φ i)).mono hs) le_rfl
      · exact (measurable_information_sold s).mono
          (((M.viewC j X).information (φ i)).mono hs) le_rfl
      · exact (View.measurable_information_ask (φ i) s).mono
          (((M.viewC j X).information (φ i)).mono hs) le_rfl
    have h3 : ∀ ω, f ω (askOf φ ω i) = ∑ t ∈ Finset.Ico t₀ T, (q t).indicator (fun ω ↦
        (M.viewC j X).profit t z ω -
          (M.viewC j X).profit t (φ i ((M.viewC j X).hist (φ i) ω t)) ω) ω := fun ω ↦ by
      simp only [hf]
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hs : Selected z d t₀ n m (pricesOf ω) (curvesOf ω) (askOf φ ω i) t
        · have hq' : ω ∈ q t := ⟨hω, hs⟩
          rw [ite_eq_left hs, indicator_of_mem hq']; rfl
        · have hq' : ω ∉ q t := fun h ↦ hs h.2
          rw [ite_eq_right hs, indicator_of_notMem hq']
      · rw [indicator_of_notMem hω]
        refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
        have hq' : ω ∉ q t := fun h ↦ hω h.1
        rw [indicator_of_notMem hq']
    simp only [h3]
    have iq : ∀ t ∈ Finset.Ico t₀ T, Integrable ((q t).indicator fun ω ↦
        (M.viewC j X).profit t z ω -
          (M.viewC j X).profit t (φ i ((M.viewC j X).hist (φ i) ω t)) ω) μ := fun t ht ↦
      ((View.integrable_profit μ hz t).sub (integrable_profit_hist (φ i) t)).indicator
        (((M.viewC j X).information (φ i)).le t _ (mq t (Finset.mem_Ico.1 ht).1))
    rw [integral_finsetSum _ iq]
    refine Finset.sum_nonpos fun t ht ↦ ?_
    exact undercut_le hβ0 hβ1 hi h.identified (mq t (Finset.mem_Ico.1 ht).1) hz
      fun ω hω ↦ hω.2.2.2.le
  -- the bound along paths
  rw [← integral_indicator mG]
  by_cases iL : Integrable (G.indicator fun ω ↦
      ((if count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m then
        (z - (M.good j).k) * d * hits z d C t₀ n (pricesOf ω) (curvesOf ω) T else 0) -
      (M.good j).V * (m + 1) - ∑ t ∈ Finset.Ico t₀ T,
        (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then
          excess z (pricesOf ω t) else 0))) μ
  swap
  · rw [integral_undef iL]
  refine le_trans (integral_mono_ae iL i1 ?_) (h1.le.trans h2)
  filter_upwards [h.consistent, h.ae_aemeasurable] with ω h3 h4
  simp only [hf]
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω]
    exact sum_gain_ge hz hd h3 h4 fun i t ↦ askOf_mem ω i t
  · simp only [indicator_of_notMem hω, integral_zero, le_refl]

omit h hβ0 hβ1 in
omit [Finite J] [MeasurableSingletonClass X] in
lemma integrable_hits (z d C : ℝ) (t₀ n T : ℕ) (hd : d ≤ (z - C) / (M.good j).B) :
    Integrable (fun ω : ℕ → M.Cond j X ↦ (hits z d C t₀ n (pricesOf ω) (curvesOf ω) T : ℝ)) μ := by
  refine Integrable.of_bound (measurable_from_top.comp
    (measurable_hits z d C t₀ n T)).aestronglyMeasurable n (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hits_le z d C t₀ n T _ _ hd

omit h hβ0 hβ1 in
omit [Finite J] [MeasurableSingletonClass X] in
lemma integrable_above (z : ℝ) (t : ℕ) :
    Integrable (fun ω : ℕ → M.Cond j X ↦ above z (pricesOf ω t)) μ := by
  refine Integrable.of_bound (measurable_above z (measurable_pricesOf t)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (above_nonneg _ _)]
  exact above_le_one _ _

end CommonBelief

/-- The excess of prices over `z` is at most the greatest profit. -/
lemma excess_le_V {g : Good} {z : ℝ} (hz : g.k ≤ z) (P : PostedPrice g) : excess z P ≤ g.V := by
  have h1 : IntegrableOn (fun x ↦ max (P x - z) 0) (Ioc 0 1) :=
    (P.integrableOn.sub (integrable_const z)).sup (integrable_const 0)
  have h2 : excess z P ≤ ∫ _ in Ioc (0 : ℝ) 1, g.V :=
    integral_mono h1 (integrable_const g.V) fun x ↦ (max_le
      (by have := (P.mem x).2; unfold Good.V; linarith) g.V_pos.le : max (P x - z) 0 ≤ g.V)
  simpa using h2

lemma setIntegral_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x in S, (f x - g x - h x) ∂μ = ∫ x in S, f x ∂μ - ∫ x in S, g x ∂μ - ∫ x in S, h x ∂μ := by
  have h1 : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
  rw [integral_sub h1.integrableOn hh.integrableOn, integral_sub hf.integrableOn hg.integrableOn]

namespace CommonBelief

variable [MeasurableSingletonClass X] [IsProbabilityMeasure μ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : CommonBelief β μ φ) {z d C : ℝ}

omit [Finite J] [MeasurableSingletonClass X] in
lemma integrable_excess (hz : (M.good j).k ≤ z) (t : ℕ) :
    Integrable (fun ω : ℕ → M.Cond j X ↦ excess z (pricesOf ω t)) μ := by
  refine Integrable.of_bound (measurable_excess z (measurable_pricesOf t)).aestronglyMeasurable
    (M.good j).V (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nonneg _ _)]
  exact excess_le_V hz _

omit [MeasurableSingletonClass X] in
omit [Finite J] in
lemma measurableSet_few (C : ℝ) (t₀ m : ℕ) : MeasurableSet
    {ω : ℕ → M.Cond j X | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} := by
  have : {ω : ℕ → M.Cond j X | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} =
      ⋂ T, {ω | count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} := by ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun T ↦ measurableSet_le (measurable_count_clearing C t₀ T)
    measurable_const

include h hβ0 hβ1

omit [Finite J] [MeasurableSingletonClass X] in
open Classical in
/-- The first of the two bounds: periods in which undercutting is worthwhile cannot be too many. -/
lemma hits_le_excess (hz : z ∈ (M.good j).A) (hd0 : 0 ≤ d)
    (hd : d ≤ (z - C) / (M.good j).B) {t₀ : ℕ}
    {G : Set (ℕ → M.Cond j X)} (hG : IsPublic t₀ G) (n m T : ℕ) :
    (z - (M.good j).k) * d *
        ∫ ω in G ∩ {ω | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m},
          (hits z d C t₀ n (pricesOf ω) (curvesOf ω) T : ℝ) ∂μ ≤
      (M.good j).V * (m + 1) + ∫ ω in G, ∑ t ∈ Finset.Ico t₀ T,
        (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then excess z (pricesOf ω t) else 0)
          ∂μ := by
  have mG : MeasurableSet G := ((M.viewC j X).information (PricingRule.const _ hz)).le t₀ _ (hG _)
  have hV := (M.good j).V_pos
  have key := h.undercut_sum hβ0 hβ1 hz hd hG n m T
  have mc : MeasurableSet {ω : ℕ → M.Cond j X |
      count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} :=
    measurableSet_le (measurable_count_clearing C t₀ T) measurable_const
  have i1 : Integrable (fun ω : ℕ → M.Cond j X ↦
      if count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m then
        (z - (M.good j).k) * d * hits z d C t₀ n (pricesOf ω) (curvesOf ω) T else 0) μ := by
    refine (((integrable_hits z d C t₀ n T hd).const_mul
      ((z - (M.good j).k) * d)).indicator mc).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_ofPred_eq]
  have i2 : Integrable (fun ω : ℕ → M.Cond j X ↦ ∑ t ∈ Finset.Ico t₀ T,
      (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then
        excess z (pricesOf ω t) else 0)) μ := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have mm : MeasurableSet {ω : ℕ → M.Cond j X |
        count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t} :=
      (measurableSet_lt (measurable_count_marked z d t₀ t) measurable_const).inter
        (measurableSet_marked (P := fun ω ↦ pricesOf ω) z d (measurable_pricesOf t))
    refine ((integrable_excess hz.1 t).indicator mm).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_ofPred_eq]
  have i3 : Integrable (fun _ : ℕ → M.Cond j X ↦ (M.good j).V * ((m : ℝ) + 1)) μ :=
    integrable_const _
  rw [setIntegral_sub_sub i1 i3 i2, setIntegral_const, smul_eq_mul] at key
  have h1 : μ.real G * ((M.good j).V * ((m : ℝ) + 1)) ≤ (M.good j).V * (m + 1) :=
    mul_le_of_le_one_left (by positivity) measureReal_le_one
  have h2 : (z - (M.good j).k) * d *
      ∫ ω in G ∩ {ω | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m},
        (hits z d C t₀ n (pricesOf ω) (curvesOf ω) T : ℝ) ∂μ ≤
      ∫ ω in G, (if count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m then
        (z - (M.good j).k) * d * hits z d C t₀ n (pricesOf ω) (curvesOf ω) T else 0) ∂μ := by
    have mS := mG.inter (measurableSet_few (M := M) (j := j) (X := X) C t₀ m)
    rw [← integral_const_mul, ← integral_indicator mS, ← integral_indicator mG]
    refine integral_mono (((integrable_hits z d C t₀ n T hd).const_mul _).indicator mS)
      (i1.indicator mG) fun ω ↦ ?_
    have h3 : 0 ≤ (z - (M.good j).k) * d * hits z d C t₀ n (pricesOf ω) (curvesOf ω) T :=
      mul_nonneg (mul_nonneg (by linarith [hz.1]) hd0) (Nat.cast_nonneg _)
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      by_cases h4 : ω ∈ {ω : ℕ → M.Cond j X |
          ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m}
      · have h5 : ω ∈ G ∩ {ω : ℕ → M.Cond j X |
            ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} := ⟨hω, h4⟩
        rw [indicator_of_mem h5, ite_eq_left (h4 T)]
      · have h5 : ω ∉ G ∩ {ω : ℕ → M.Cond j X |
            ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} := fun h ↦ h4 h.2
        rw [indicator_of_notMem h5]
        split_ifs
        · exact h3
        · exact le_rfl
    · have h5 : ω ∉ G ∩ {ω : ℕ → M.Cond j X |
          ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} := fun h ↦ hω h.1
      rw [indicator_of_notMem hω, indicator_of_notMem h5]
  linarith

omit [Finite J] [MeasurableSingletonClass X] in
open Classical in
/-- The second bound: high asks lead to sales, so periods in which undercutting is worthwhile cannot
be too few if high asks are common. The event `S` need not be public. -/
lemma above_le_hits (hd : d ≤ (z - C) / (M.good j).B) {t₀ m : ℕ} {S : Set (ℕ → M.Cond j X)}
    (mS : MeasurableSet S)
    (hS : ∀ ω ∈ S, ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m) (n T : ℕ) :
    M.κ / (2 * (M.good j).V) / 2 * ∫ ω in S, (∑ t ∈ Finset.Ico t₀ T,
        if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0) ∂μ ≤
      1 + m + ∫ ω in S, (hits z d C t₀ n (pricesOf ω) (curvesOf ω) T : ℝ) ∂μ := by
  set s := M.κ / (2 * (M.good j).V) / 2 with hs
  set f : (ℕ → M.Cond j X) → (ℕ → ℝ) → ℝ := fun ω y ↦ S.indicator (fun ω ↦ ∑ t ∈ Finset.Ico t₀ T,
    if count (markedOf z d ω) t₀ t < n ∧ z < y t then
      s - share (y t) (pricesOf ω t) (curvesOf ω t) else 0) ω with hf
  have mP : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ pricesOf x.1 t := fun t ↦
    (measurable_pricesOf t).comp measurable_fst
  have mv : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ curvesOf x.1 t := fun t ↦
    (measurable_curvesOf t).comp measurable_fst
  have my : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ x.2 t := fun t ↦
    (measurable_pi_apply t).comp measurable_snd
  have mf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun x : (ℕ → M.Cond j X) × (ℕ → ℝ) ↦ ∑ t ∈ Finset.Ico t₀ T,
        if count (markedOf z d x.1) t₀ t < n ∧ z < x.2 t then
          s - share (x.2 t) (pricesOf x.1 t) (curvesOf x.1 t) else 0 := by
      refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_
        (measurable_const.sub (measurable_share (my t) (mP t) (mv t))) measurable_const
      exact (measurableSet_lt ((measurable_count_marked z d t₀ t).comp measurable_fst)
        measurable_const).inter (measurableSet_lt measurable_const (my t))
    exact h1.indicator (measurable_fst mS)
  have hK : ∀ ω i, |f ω (askOf φ ω i)| ≤ ((Finset.Ico t₀ T).card : ℝ) * (|s| + 1) := fun ω i ↦ by
    simp only [hf]
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ |s| + 1) fun t _ ↦ ?_).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]))
      split_ifs
      · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_of_nonneg (share_nonneg _ _ _)]; exact share_le_one _ _ _
      · rw [abs_zero]; positivity
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  obtain ⟨i1, h1⟩ := h.integral_swap mf hK
  have h2 : ∫ i : Firm, (∫ ω, f ω (askOf φ ω i) ∂μ) ≤ 1 := by
    have h3 : ∀ᵐ i : Firm, ∫ ω, f ω (askOf φ ω i) ∂μ ≤ 1 := by
      filter_upwards [h.optimal] with i hi
      have h4 := sum_sold_lower hβ0 hβ1 hi h.identified (h := fun t ↦
        {ω | t₀ ≤ t ∧ count (markedOf z d ω) t₀ t < n ∧ z < askOf φ ω i t}) (fun t ↦ ?_) T S
      · refine le_trans (le_of_eq ?_) h4
        rw [← integral_indicator mS]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp only [hf]
        by_cases hω : ω ∈ S
        · rw [indicator_of_mem hω, indicator_of_mem hω, Finset.range_eq_Ico]
          have h5 : Finset.Ico t₀ T = (Finset.Ico 0 T).filter fun t ↦ t₀ ≤ t := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
          rw [h5, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [indicator, mem_ofPred_eq]
          by_cases h6 : t₀ ≤ t
          · simp only [h6, true_and, ite_true]; rfl
          · simp only [h6, false_and, ite_false]
        · rw [indicator_of_notMem hω, indicator_of_notMem hω]
      · by_cases h6 : t₀ ≤ t
        swap
        · simp only [h6, false_and, ofPred_false]
          exact @MeasurableSet.empty _ ((M.viewC j X).information (φ i) t)
        simp only [h6, true_and]
        have h7 : MeasurableSet[(M.viewC j X).information (φ i) t]
            {ω | count (markedOf z d ω) t₀ t < n} := by
          refine measurableSet_lt (measurable_count
            (m0 := (M.viewC j X).information (φ i) t) fun r hr ↦ ?_) measurable_const
          exact measurableSet_marked (m0 := (M.viewC j X).information (φ i) t)
            (P := fun ω ↦ pricesOf ω) z d ((measurable_information_prices (φ i) r).mono
              (((M.viewC j X).information (φ i)).mono hr) le_rfl)
        have h8 : MeasurableSet[(M.viewC j X).information (φ i) t] {ω | z < askOf φ ω i t} :=
          measurableSet_lt measurable_const (View.measurable_information_ask (φ i) t)
        exact MeasurableSet.inter h7 h8
    by_cases i2 : Integrable (fun i : Firm ↦ ∫ ω, f ω (askOf φ ω i) ∂μ)
    · have := integral_mono_ae i2 (integrable_const 1) h3
      simpa using this
    · rw [integral_undef i2]; exact zero_le_one
  have h3 : ∀ᵐ ω ∂μ, S.indicator (fun ω ↦ s * (∑ t ∈ Finset.Ico t₀ T,
      if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0) -
        hits z d C t₀ n (pricesOf ω) (curvesOf ω) T - m) ω ≤ ∫ i : Firm, f ω (askOf φ ω i) := by
    filter_upwards [h.consistent] with ω h4
    simp only [hf]
    by_cases hω : ω ∈ S
    · simp only [indicator_of_mem hω]
      exact sum_sold_ge h4 (hS ω hω T)
    · simp only [indicator_of_notMem hω, integral_zero, le_refl]
  have i2 : Integrable (fun ω : ℕ → M.Cond j X ↦ ∑ t ∈ Finset.Ico t₀ T,
      if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0) μ := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    refine ((integrable_above z t).indicator (measurableSet_lt (measurable_count_marked z d t₀ t)
      (measurable_const (a := n)))).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_ofPred_eq]
  have i3 := integrable_hits (μ := μ) (M := M) (j := j) (X := X) z d C t₀ n T hd
  have h4 :=
    (integral_mono_ae ((((i2.const_mul s).sub i3).sub (integrable_const (m : ℝ))).indicator mS)
    i1 h3).trans (h1.le.trans h2)
  rw [integral_indicator mS] at h4
  have h5 : ∫ ω in S, (s * (∑ t ∈ Finset.Ico t₀ T,
      if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0) -
        hits z d C t₀ n (pricesOf ω) (curvesOf ω) T - m) ∂μ ≤ 1 := h4
  rw [setIntegral_sub_sub (i2.const_mul s) i3 (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at h5
  have h6 : μ.real S * (m : ℝ) ≤ m := mul_le_of_le_one_left (Nat.cast_nonneg _) measureReal_le_one
  linarith

end CommonBelief

lemma measureReal_iUnion_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A : ℕ → Set α} (hA : Monotone A) {K c : ℝ} (hK : ∀ T, K * μ.real (A T) ≤ c) :
    K * μ.real (⋃ T, A T) ≤ c := by
  have h1 : Tendsto (fun T ↦ μ.real (A T)) atTop (𝓝 (μ.real (⋃ T, A T))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hA)
  exact le_of_tendsto' (h1.const_mul K) hK

lemma le_of_forall_nat_mul_le {x y c : ℝ} (h : ∀ n : ℕ, n * x ≤ c + n * y) : x ≤ y := by
  by_contra hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (x - y))
  have h1 : 0 < x - y := by linarith [not_le.1 hcon]
  rw [div_lt_iff₀ h1] at hn
  have := h n
  linarith

namespace CommonBelief

variable [MeasurableSingletonClass X] [IsProbabilityMeasure μ] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  (h : CommonBelief β μ φ) {z d C ε : ℝ}

/-- The clearing price is at most `C` from some period on. -/
def lowClearing (C : ℝ) : Set (ℕ → M.Cond j X) :=
  {ω | ∀ᶠ t in atTop, (curvesOf ω t).clearing ≤ C}

/-- There are infinitely many marked periods. -/
def oftenMarked (z d : ℝ) : Set (ℕ → M.Cond j X) := {ω | ∃ᶠ t in atTop, markedOf z d ω t}

include h hβ0 hβ1

omit [Finite J] [MeasurableSingletonClass X] in
lemma bound_public (hz : z ∈ (M.good j).A) (hd0 : 0 ≤ d) (hd : d ≤ (z - C) / (M.good j).B)
    (hε : 0 ≤ ε) {t₀ : ℕ} {G : Set (ℕ → M.Cond j X)} (hG : IsPublic t₀ G) :
    (z - (M.good j).k) * (M.κ / (2 * (M.good j).V) / 2) * d ^ 2 *
        μ.real (G ∩ (lowClearing C ∩ oftenMarked z d)) ≤
      ε * μ.real G + (M.good j).V * μ.real (G \ {ω | ∀ t ≥ t₀, excess z (pricesOf ω t) ≤ ε}) := by
  classical
  have mG : MeasurableSet G := ((M.viewC j X).information (PricingRule.const _ hz)).le t₀ _ (hG _)
  have hV := (M.good j).V_pos
  have hzk : 0 ≤ z - (M.good j).k := by linarith [hz.1]
  have hs0 : 0 ≤ M.κ / (2 * (M.good j).V) / 2 := by have := M.κ_pos; positivity
  set s := M.κ / (2 * (M.good j).V) / 2 with hs
  set F : Set (ℕ → M.Cond j X) := {ω | ∀ t ≥ t₀, excess z (pricesOf ω t) ≤ ε} with hF
  have mF : MeasurableSet F := by
    have : F = ⋂ t, ⋂ (_ : t₀ ≤ t), {ω | excess z (pricesOf ω t) ≤ ε} := by
      ext ω; simp [hF]
    rw [this]
    exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_excess z (measurable_pricesOf t)) measurable_const
  set R := ε * μ.real G + (M.good j).V * μ.real (G \ F) with hR
  set A : ℕ → Set (ℕ → M.Cond j X) := fun m ↦
    G ∩ {ω | ∀ T, count (fun t ↦ C < (curvesOf ω t).clearing) t₀ T ≤ m} with hA
  have mA : ∀ m, MeasurableSet (A m) := fun m ↦ mG.inter (measurableSet_few C t₀ m)
  have hcomm : ∀ (ω : ℕ → M.Cond j X) (n T : ℕ),
      ∑ t ∈ Finset.Ico t₀ T,
        (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then (1 : ℝ) else 0) =
        (min n (count (markedOf z d ω) t₀ T) : ℕ) := fun ω n T ↦ by
    rw [← card_filter_count_lt, count_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [and_comm]
  -- finitely many periods
  have h1 : ∀ m n T : ℕ, n * ((z - (M.good j).k) * s * d ^ 2 *
      μ.real (A m ∩ {ω | n ≤ count (markedOf z d ω) t₀ T})) ≤
        ((M.good j).V + (z - (M.good j).k) * d) * (m + 1) + n * R := by
    intro m n T
    have a1 := h.hits_le_excess hβ0 hβ1 hz hd0 hd hG n m T
    have a2 := h.above_le_hits hβ0 hβ1 hd (mA m) (fun ω hω ↦ hω.2) n T
    have mE : MeasurableSet {ω : ℕ → M.Cond j X | n ≤ count (markedOf z d ω) t₀ T} :=
      measurableSet_le measurable_const (measurable_count_marked z d t₀ T)
    have a3 : d * n * μ.real (A m ∩ {ω | n ≤ count (markedOf z d ω) t₀ T}) ≤
        ∫ ω in A m, (∑ t ∈ Finset.Ico t₀ T,
          if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0) ∂μ := by
      have b1 : d * n * μ.real (A m ∩ {ω | n ≤ count (markedOf z d ω) t₀ T}) =
          ∫ ω in A m, {ω | n ≤ count (markedOf z d ω) t₀ T}.indicator (fun _ ↦ d * n) ω ∂μ := by
        rw [integral_indicator mE, setIntegral_const, measureReal_restrict_apply mE, inter_comm,
          smul_eq_mul, mul_comm]
      rw [b1]
      refine integral_mono ((integrable_const _).indicator mE).integrableOn
        (Integrable.integrableOn (integrable_finsetSum _ fun t _ ↦ ?_)) fun ω ↦ ?_
      · refine ((integrable_above z t).indicator
          (measurableSet_lt (measurable_count_marked z d t₀ t)
          (measurable_const (a := n)))).congr (Eventually.of_forall fun ω ↦ ?_)
        simp only [indicator, mem_ofPred_eq]
      · have b2 : d * (min n (count (markedOf z d ω) t₀ T) : ℕ) ≤ ∑ t ∈ Finset.Ico t₀ T,
            if count (markedOf z d ω) t₀ t < n then above z (pricesOf ω t) else 0 := by
          rw [← hcomm, Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have b3 := above_nonneg z (pricesOf ω t)
          by_cases b4 : count (markedOf z d ω) t₀ t < n
          · by_cases b5 : markedOf z d ω t
            · simp only [b4, b5, and_self, ite_true, mul_one]; exact b5
            · simp only [b4, b5, and_false, ite_false, ite_true, mul_zero]; exact b3
          · simp only [b4, false_and, ite_false, mul_zero, le_refl]
        refine le_trans ?_ b2
        by_cases b6 : n ≤ count (markedOf z d ω) t₀ T
        · rw [indicator_of_mem (by exact b6), min_eq_left b6]
        · rw [indicator_of_notMem (by exact b6)]; positivity
    have a4 : ∫ ω in G, ∑ t ∈ Finset.Ico t₀ T,
        (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then excess z (pricesOf ω t) else 0)
          ∂μ ≤ n * R := by
      have b1 : n * R = ∫ ω in G, (n * ε + Fᶜ.indicator (fun _ ↦ n * (M.good j).V) ω) ∂μ := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator mF.compl),
          integral_indicator mF.compl, setIntegral_const, setIntegral_const,
          measureReal_restrict_apply mF.compl, smul_eq_mul, smul_eq_mul, hR, Set.sdiff_eq,
            inter_comm G]
        ring
      rw [b1]
      refine integral_mono (Integrable.integrableOn (integrable_finsetSum _ fun t _ ↦ ?_))
        ((integrable_const _).add ((integrable_const _).indicator mF.compl)).integrableOn fun ω ↦ ?_
      · have mm : MeasurableSet {ω : ℕ → M.Cond j X |
            count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t} :=
          (measurableSet_lt (measurable_count_marked z d t₀ t) measurable_const).inter
            (measurableSet_marked (P := fun ω ↦ pricesOf ω) z d (measurable_pricesOf t))
        refine ((integrable_excess hz.1 t).indicator mm).congr (Eventually.of_forall fun ω ↦ ?_)
        simp only [indicator, mem_ofPred_eq]
      · have b2 : ∀ K : ℝ, 0 ≤ K → (∀ t ≥ t₀, excess z (pricesOf ω t) ≤ K) → ∑ t ∈ Finset.Ico t₀ T,
            (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then
              excess z (pricesOf ω t) else 0) ≤ n * K := fun K hK0 hK ↦ by
          have b3 : ∑ t ∈ Finset.Ico t₀ T,
              (if count (markedOf z d ω) t₀ t < n ∧ markedOf z d ω t then
              excess z (pricesOf ω t) else 0) ≤ K * (min n (count (markedOf z d ω) t₀ T) : ℕ) := by
            rw [← hcomm, Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht ↦ ?_
            split_ifs
            · rw [mul_one]; exact hK t (Finset.mem_Ico.1 ht).1
            · simp
          refine b3.trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hK0
        by_cases hω : ω ∈ F
        · have hω' : ω ∉ Fᶜ := fun h ↦ h hω
          simp only [indicator_of_notMem hω', add_zero]
          exact b2 ε hε hω
        · have hω' : ω ∈ Fᶜ := hω
          simp only [indicator_of_mem hω']
          have := b2 _ hV.le fun t _ ↦ excess_le_V hz.1 (pricesOf ω t)
          have : (0 : ℝ) ≤ n * ε := by positivity
          linarith
    have a5 := mul_le_mul_of_nonneg_left a3 hs0
    have a6 : 0 ≤ (z - (M.good j).k) * d := mul_nonneg hzk hd0
    have a7 := mul_le_mul_of_nonneg_left (a5.trans a2) a6
    have a8 : (z - (M.good j).k) * d * (1 + (m : ℝ)) + (M.good j).V * (m + 1) =
      ((M.good j).V + (z - (M.good j).k) * d) * (m + 1) := by ring
    have a9 : (z - (M.good j).k) * d * (s * (d * n * μ.real (A m ∩
        {ω | n ≤ count (markedOf z d ω) t₀ T}))) = n * ((z - (M.good j).k) * s * d ^ 2 *
      μ.real (A m ∩ {ω | n ≤ count (markedOf z d ω) t₀ T})) := by ring
    rw [a9, mul_add] at a7
    linarith
  -- all periods
  have hK : 0 ≤ (z - (M.good j).k) * s * d ^ 2 := by positivity
  have h2 : ∀ m n : ℕ, n * ((z - (M.good j).k) * s * d ^ 2 * μ.real (A m ∩ oftenMarked z d)) ≤
      ((M.good j).V + (z - (M.good j).k) * d) * (m + 1) + n * R := by
    intro m n
    have a1 : Monotone fun T ↦ A m ∩ {ω | n ≤ count (markedOf z d ω) t₀ T} := fun T T' hT ω hω ↦
      ⟨hω.1, le_trans hω.2 (count_mono _ _ hT)⟩
    have a2 := measureReal_iUnion_le (μ := μ) (K := n * ((z - (M.good j).k) * s * d ^ 2)) a1
      fun T ↦ by rw [mul_assoc]; exact h1 m n T
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) a2
    intro ω hω
    obtain ⟨T, hT⟩ := (frequently_iff_count t₀).1 hω.2 n
    exact mem_iUnion.2 ⟨T, hω.1, hT⟩
  have h3 : ∀ m, (z - (M.good j).k) * s * d ^ 2 * μ.real (A m ∩ oftenMarked z d) ≤ R := fun m ↦
    le_of_forall_nat_mul_le (h2 m)
  have h4 : Monotone fun m ↦ A m ∩ (oftenMarked z d : Set (ℕ → M.Cond j X)) := fun m m' hm ω hω ↦
    ⟨⟨hω.1.1, fun T ↦ (hω.1.2 T).trans hm⟩, hω.2⟩
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hK) (measureReal_iUnion_le h4 h3)
  rintro ω ⟨hω1, hω2, hω3⟩
  obtain ⟨m, hm⟩ := (eventually_not_iff_count (e := fun t ↦ C < (curvesOf ω t).clearing) t₀).1
    (hω2.mono fun t ht ↦ not_lt.2 ht)
  exact mem_iUnion.2 ⟨m, ⟨hω1, hm⟩, hω3⟩

end CommonBelief

end PostedPrices
