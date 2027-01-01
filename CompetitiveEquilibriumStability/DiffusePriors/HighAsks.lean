/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Undercutting

/-!
# High asks when prices differ within a market

This file contains the accounting along one path in the proof of Lemma OA.1, on dispersed prices.
Fix a threshold `z` and a number `d > 0`. A period is *marked* if at least the share `d` of the
stock is offered above `z`. If the clearing price is at most `C < z` and `d ≤ (z - C) / B`, then no
unit is sold above `z` in unmarked periods.

* `sum_gain_ge`: the total gain of all firms from asking `z` instead of more, in the periods up to
  the `n`th marked one, if each firm stops once it has sold above `z` in more than `m` unmarked
  periods;
* `sum_sold_ge`: the total sales above `z` up to the `n`th marked period.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

/-! ### One period -/

/-- The stock offered at more than `z`. -/
def above (z : ℝ) (P : PostedPrice g) : ℝ := 1 - P.supply z

/-- The total excess of prices over `z`. -/
def excess (z : ℝ) (P : PostedPrice g) : ℝ := ∫ x in Ioc (0 : ℝ) 1, max (P x - z) 0

/-- The gain in current profit from the ask `z` instead of `y`. -/
def gain (z y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : ℝ :=
  (z - g.k) * share z P v - (y - g.k) * share y P v

variable {P : PostedPrice g} {v : DemandCurve g} {z C d y : ℝ}

lemma above_nonneg (z : ℝ) (P : PostedPrice g) : 0 ≤ above z P := by
  unfold above; linarith [P.supply_le_one z]

lemma above_le_one (z : ℝ) (P : PostedPrice g) : above z P ≤ 1 := by
  unfold above; linarith [P.supply_nonneg z]

lemma excess_nonneg (z : ℝ) (P : PostedPrice g) : 0 ≤ excess z P :=
  integral_nonneg fun _ ↦ le_max_right _ _

lemma AskProfile.integral_above (a : AskProfile g) (z : ℝ) (c : ℝ) :
    ∫ i : Firm, (if z < a i then c else 0) = c * above z a.posted := by
  have h1 : (fun i : Firm ↦ if z < a i then c else 0) = fun i ↦ c - if a i ≤ z then c else 0 := by
    funext i
    by_cases h : a i ≤ z
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), sub_self]
    · rw [ite_eq_right h, ite_eq_left (not_le.1 h), sub_zero]
  have hs : NullMeasurableSet {i : Firm | a i ≤ z} :=
    a.aemeasurable.nullMeasurable measurableSet_Iic
  have h2 : (fun i : Firm ↦ if a i ≤ z then c else 0) =
      {i : Firm | a i ≤ z}.indicator fun _ ↦ c := by
    funext i; simp [indicator]
  rw [h1, integral_sub (integrable_const c), h2, integral_indicator₀ hs, setIntegral_const, above,
    a.supply_posted, AskProfile.supply]
  · simp; ring
  · rw [h2]; exact (integrable_const c).indicator₀ hs

lemma AskProfile.integral_excess (a : AskProfile g) (z : ℝ) :
    ∫ i : Firm, max (a i - z) 0 = excess z a.posted :=
  (a.integral_posted (f := fun y ↦ max (y - z) 0) (by fun_prop)).symm

lemma AskProfile.integrable_comp (a : AskProfile g) {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ y ∈ g.A, |f y| ≤ K) : Integrable fun i : Firm ↦ f (a i) :=
  Integrable.of_bound (hf.comp_aemeasurable a.aemeasurable).aestronglyMeasurable K
    (Eventually.of_forall fun i ↦ by rw [Real.norm_eq_abs]; exact hK _ (a.mem i))

lemma AskProfile.excess_le (a : AskProfile g) {z : ℝ} (hz : g.k ≤ z) :
    excess z a.posted ≤ g.V * above z a.posted := by
  rw [← a.integral_excess, ← a.integral_above]
  refine integral_mono (a.integrable_comp (f := fun y ↦ max (y - z) 0) (by fun_prop) (K := g.V)
    fun y hy ↦ ?_) (a.integrable_comp (f := fun y ↦ if z < y then g.V else 0)
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const) (K := g.V)
      fun y hy ↦ ?_) fun i ↦ ?_
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have := hy.2; unfold Good.V; linarith) g.V_pos.le
  · split_ifs
    · rw [abs_of_pos g.V_pos]
    · rw [abs_zero]; exact g.V_pos.le
  · dsimp only
    split_ifs with h
    · exact max_le (by have := (a.mem i).2; unfold Good.V; linarith) g.V_pos.le
    · exact (max_eq_right (by linarith [not_lt.1 h])).le

lemma AskProfile.above_le (a : AskProfile g) {z z' : ℝ} (hz : z < z') :
    (z' - z) * above z' a.posted ≤ excess z a.posted := by
  rw [← a.integral_excess, ← a.integral_above]
  refine integral_mono (a.integrable_comp (f := fun y ↦ if z' < y then z' - z else 0)
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const) (K := z' - z) fun y hy ↦
      ?_)
    (a.integrable_comp (f := fun y ↦ max (y - z) 0) (by fun_prop) (K := |g.k| + |g.abar| + |z|)
      fun y hy ↦ ?_) fun i ↦ ?_
  · split_ifs
    · rw [abs_of_pos (by linarith)]
    · rw [abs_zero]; linarith
  · rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have := hy.2
    linarith [le_abs_self g.abar, neg_abs_le z, abs_nonneg g.k]
  · dsimp only
    split_ifs with h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_right _ _

lemma excess_lipschitz {z z' : ℝ} (hz : z ≤ z') (P : PostedPrice g) :
    excess z P ≤ excess z' P + (z' - z) := by
  have h1 : ∀ z : ℝ, IntegrableOn (fun x ↦ max (P x - z) 0) (Ioc 0 1) := fun z ↦
    (P.integrableOn.sub (integrable_const z)).sup (integrable_const 0)
  have h2 : (z' - z) = ∫ _ in Ioc (0 : ℝ) 1, (z' - z) := by simp
  rw [h2, excess, excess, ← integral_add (h1 z') (integrable_const _)]
  refine integral_mono (h1 z) ((h1 z').add (integrable_const _)) fun x ↦ ?_
  refine max_le ?_ ?_
  · linarith [le_max_left (P x - z') 0]
  · linarith [le_max_right (P x - z') 0]

lemma excess_anti {z z' : ℝ} (hz : z ≤ z') (P : PostedPrice g) : excess z' P ≤ excess z P := by
  have h1 : ∀ z : ℝ, IntegrableOn (fun x ↦ max (P x - z) 0) (Ioc 0 1) := fun z ↦
    (P.integrableOn.sub (integrable_const z)).sup (integrable_const 0)
  exact integral_mono (h1 z') (h1 z) fun x ↦ max_le_max (by linarith) le_rfl

lemma excess_eq_zero {z : ℝ} (hz : g.abar ≤ z) (P : PostedPrice g) : excess z P = 0 := by
  have : ∀ x, max (P x - z) 0 = 0 := fun x ↦ max_eq_right (by linarith [(P.mem x).2])
  simp only [excess, this, integral_zero]

/-- If the clearing price is at most `C` and the last unit is worth more than `z`, then at least the
share `(z - C) / B` of the stock remains unsold, and it is offered above `z`. -/
lemma le_above_of_lt_marginal (hc : v.clearing ≤ C) (hz : z < marginalValue P v)
    (hd : d ≤ (z - C) / g.B) : d ≤ 1 - sales P v ∧ 1 - sales P v ≤ above z P := by
  refine ⟨hd.trans ?_, by unfold above; linarith [supply_le_sales P v hz]⟩
  rw [div_le_iff₀ g.B_pos]
  linarith [marginalValue_sub_clearing_le P v]

lemma lt_marginal_of_share_pos (hy : z < y) (h : 0 < share y P v) : z < marginalValue P v :=
  hy.trans_le (le_marginalValue_of_share_pos h)

lemma gain_ge (hz : g.k ≤ z) (hy : z ≤ y) : -(y - z) ≤ gain z y P v := by
  have h1 := share_antitone P v hy
  have h2 := share_nonneg P v y
  have h3 := share_le_one P v y
  dsimp only at h1
  unfold gain
  nlinarith

lemma gain_ge_share (hz : g.k ≤ z) (hy : y ∈ g.A) : -(g.V * share y P v) ≤ gain z y P v := by
  have h1 := share_nonneg P v z
  have h2 := share_nonneg P v y
  have h3 := hy.2
  unfold gain Good.V
  nlinarith

lemma gain_of_lt_marginal (hy : z ≤ y) (hm : z < marginalValue P v) :
    (z - g.k) * (1 - share y P v) - (y - z) ≤ gain z y P v := by
  have h1 := share_le_one P v y
  unfold gain
  rw [share_of_lt hm]
  nlinarith

lemma abs_gain_le (hz : z ∈ g.A) (hy : y ∈ g.A) : |gain z y P v| ≤ g.V := by
  have h1 := share_mem P v z
  have h2 := share_mem P v y
  have h3 : 0 ≤ (z - g.k) * share z P v := mul_nonneg (by linarith [hz.1]) h1.1
  have h4 : 0 ≤ (y - g.k) * share y P v := mul_nonneg (by linarith [hy.1]) h2.1
  have h5 : (z - g.k) * share z P v ≤ z - g.k :=
    mul_le_of_le_one_right (by linarith [hz.1]) h1.2
  have h6 : (y - g.k) * share y P v ≤ y - g.k :=
    mul_le_of_le_one_right (by linarith [hy.1]) h2.2
  have := hz.2; have := hy.2
  unfold gain Good.V
  rw [abs_le]; constructor <;> linarith

/-- If the last unit is worth more than `z`, everything that is not sold is offered above `z`. -/
lemma AskProfile.integral_unsold (a : AskProfile g) (v : DemandCurve g)
    (hm : z < marginalValue a.posted v) :
    ∫ i : Firm, (if z < a i then 1 - share (a i) a.posted v else 0) = 1 - sales a.posted v := by
  rw [← a.integral_one_sub_share]
  refine integral_congr_ae (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  split_ifs with h
  · rfl
  · rw [share_of_lt ((not_lt.1 h).trans_lt hm), sub_self]

/-! ### One path -/

/-- Period `t` is marked: at least the share `d` of the stock is offered above `z`. -/
def Marked (z d : ℝ) (P : ℕ → PostedPrice g) (t : ℕ) : Prop := d ≤ above z (P t)

/-- A firm with the asks `y` sells above `z` in period `t` although the period is not marked. -/
def OffSale (z d : ℝ) (P : ℕ → PostedPrice g) (v : ℕ → DemandCurve g) (y : ℕ → ℝ) (t : ℕ) : Prop :=
  ¬ Marked z d P t ∧ z < y t ∧ 0 < share (y t) (P t) (v t)

/-- The periods in which a firm with the asks `y` considers to undercut: it asks more than `z`,
there have been fewer than `n` marked periods since `t₀`, and the firm has sold above `z` in at most
`m` other periods since `t₀`. The firm knows this at the start of the period. -/
def Selected (z d : ℝ) (t₀ n m : ℕ) (P : ℕ → PostedPrice g) (v : ℕ → DemandCurve g) (y : ℕ → ℝ)
    (t : ℕ) : Prop :=
  count (Marked z d P) t₀ t < n ∧ count (OffSale z d P v y) t₀ t ≤ m ∧ z < y t

/-- The number of periods between `t₀` and `T`, up to the `n`th marked one, in which the clearing
price is at most `C` and the last unit is worth more than `z`. -/
def hits (z d C : ℝ) (t₀ n : ℕ) (P : ℕ → PostedPrice g) (v : ℕ → DemandCurve g) (T : ℕ) : ℕ :=
  count (fun t ↦ count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧ z < marginalValue (P t) (v t))
    t₀ T

lemma measurable_count {α : Type*} {m0 : MeasurableSpace α} {e : α → ℕ → Prop} {t₀ t : ℕ}
    (h : ∀ s < t, MeasurableSet {x | e x s}) : Measurable fun x ↦ count (e x) t₀ t := by
  classical
  have : (fun x ↦ count (e x) t₀ t) = fun x ↦ ∑ s ∈ Finset.Ico t₀ t, if e x s then 1 else 0 := by
    funext x; unfold count; rw [Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun s hs ↦ Measurable.ite (h s (Finset.mem_Ico.1 hs).2)
    measurable_const measurable_const

section measurable

variable {α : Type*} {m0 : MeasurableSpace α} {P : α → ℕ → PostedPrice g}
    {v : α → ℕ → DemandCurve g}
  {y : α → ℕ → ℝ} {t₀ n m t : ℕ}

lemma measurable_above (z : ℝ) {P : α → PostedPrice g} (hP : Measurable P) :
    Measurable fun x ↦ above z (P x) :=
  measurable_const.sub (measurable_supply hP measurable_const)

lemma measurable_excess (z : ℝ) {P : α → PostedPrice g} (hP : Measurable P) :
    Measurable fun x ↦ excess z (P x) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (x : α) (u : ℝ) ↦ max (P x u - z) 0) := by
    refine Measurable.stronglyMeasurable ?_
    exact ((PostedPrice.measurable_apply₂ (hP.comp measurable_fst) measurable_snd).sub_const z).max
      measurable_const
  exact (h1.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

lemma measurableSet_marked (z d : ℝ) {s : ℕ} (hP : Measurable fun x ↦ P x s) :
    MeasurableSet {x | Marked z d (P x) s} :=
  measurableSet_le measurable_const (measurable_above z hP)

lemma measurableSet_offSale (z d : ℝ) {s : ℕ} (hP : Measurable fun x ↦ P x s)
    (hσ : Measurable fun x ↦ share (y x s) (P x s) (v x s)) (hy : Measurable fun x ↦ y x s) :
    MeasurableSet {x | OffSale z d (P x) (v x) (y x) s} := by
  convert (measurableSet_marked z d hP).compl.inter
    ((measurableSet_lt (measurable_const (a := z)) hy).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hσ)) using 1
  ext x; exact Iff.rfl

lemma measurableSet_selected (z d : ℝ) (hP : ∀ s < t, Measurable fun x ↦ P x s)
    (hσ : ∀ s < t, Measurable fun x ↦ share (y x s) (P x s) (v x s))
    (hy : ∀ s ≤ t, Measurable fun x ↦ y x s) :
    MeasurableSet {x | Selected z d t₀ n m (P x) (v x) (y x) t} := by
  have h1 : MeasurableSet {x | count (Marked z d (P x)) t₀ t < n} :=
    measurableSet_lt (measurable_count fun s hs ↦ measurableSet_marked z d (hP s hs))
      measurable_const
  have h2 : MeasurableSet {x | count (OffSale z d (P x) (v x) (y x)) t₀ t ≤ m} :=
    measurableSet_le (measurable_count fun s hs ↦
      measurableSet_offSale z d (hP s hs) (hσ s hs) (hy s hs.le)) measurable_const
  have h3 : MeasurableSet {x | z < y x t} := measurableSet_lt measurable_const (hy t le_rfl)
  convert h1.inter (h2.inter h3) using 1
  ext x; exact Iff.rfl

lemma measurable_gain (z : ℝ) {P : α → PostedPrice g} {v : α → DemandCurve g} {y : α → ℝ}
    (hP : Measurable P) (hv : Measurable v) (hy : Measurable y) :
    Measurable fun x ↦ gain z (y x) (P x) (v x) :=
  ((measurable_share measurable_const hP hv).const_mul _).sub
    ((hy.sub_const _).mul (measurable_share hy hP hv))

end measurable

lemma count_le_of_imp {e e' : ℕ → Prop} (h : ∀ t, e t → e' t) (t₀ T : ℕ) :
    count e t₀ T ≤ count e' t₀ T := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun t _ ↦ h t)

section path

variable {P : ℕ → PostedPrice g} {v : ℕ → DemandCurve g} {z C d : ℝ} {t₀ n m T : ℕ}
    {y : Firm → ℕ → ℝ}

/-- Sales above `z` require a high clearing price or a marked period. -/
lemma OffSale.lt_clearing (hd : d ≤ (z - C) / g.B) {y : ℕ → ℝ} {t : ℕ} (h : OffSale z d P v y t) :
    C < (v t).clearing := by
  by_contra hc
  obtain ⟨h1, h2⟩ := le_above_of_lt_marginal (not_lt.1 hc) (lt_marginal_of_share_pos h.2.1 h.2.2) hd
  exact h.1 (h1.trans h2)

open Classical in
/-- **The gain from undercutting, summed over firms and periods.** -/
theorem sum_gain_ge (hz : z ∈ g.A) (hd : d ≤ (z - C) / g.B)
    (ha : ∀ t, ∃ a : AskProfile g, a.posted = P t ∧ ∀ᵐ i : Firm, a i = y i t)
    (hy : AEMeasurable y volume) (hyA : ∀ i t, y i t ∈ g.A) :
    (if count (fun t ↦ C < (v t).clearing) t₀ T ≤ m then (z - g.k) * d * hits z d C t₀ n P v T else
      0) -
        g.V * (m + 1) - ∑ t ∈ Finset.Ico t₀ T,
          (if count (Marked z d P) t₀ t < n ∧ Marked z d P t then excess z (P t) else 0) ≤
      ∫ i : Firm, ∑ t ∈ Finset.Ico t₀ T,
        if Selected z d t₀ n m P v (y i) t then gain z (y i t) (P t) (v t) else 0 := by
  set u : Firm → ℕ → ℝ := fun i t ↦
    if Selected z d t₀ n m P v (y i) t then gain z (y i t) (P t) (v t) else 0 with hu
  have hub : ∀ i t, |u i t| ≤ g.V := fun i t ↦ by
    simp only [hu]
    split_ifs
    · exact abs_gain_le hz (hyA i t)
    · rw [abs_zero]; exact g.V_pos.le
  have iu : ∀ t, Integrable (fun i ↦ u i t) := fun t ↦ by
    refine Integrable.of_bound ?_ g.V (Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs]; exact hub i t)
    have h1 : Measurable fun y : ℕ → ℝ ↦
        if Selected z d t₀ n m P v y t then gain z (y t) (P t) (v t) else 0 := by
      refine Measurable.ite (measurableSet_selected z d (P := fun _ ↦ P) (v := fun _ ↦ v)
        (y := fun y ↦ y) (fun s _ ↦ measurable_const) (fun s _ ↦ measurable_share
          (measurable_pi_apply s) measurable_const measurable_const) fun s _ ↦
            measurable_pi_apply s)
        (measurable_gain z measurable_const measurable_const (measurable_pi_apply t))
          measurable_const
    exact (h1.comp_aemeasurable hy).aestronglyMeasurable
  -- unmarked periods
  have h1 : ∀ i, -(g.V * (m + 1)) ≤ ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then 0 else u i t := by
    intro i
    set o := OffSale z d P v (y i) with ho
    have h2 : ∑ t ∈ Finset.Ico t₀ T, -(g.V * if o t ∧ count o t₀ t < m + 1 then (1 : ℝ) else 0) ≤
        ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then 0 else u i t := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hV := g.V_pos
      by_cases h3 : Marked z d P t
      · rw [ite_eq_left h3]
        split_ifs <;> linarith
      · rw [ite_eq_right h3]
        simp only [hu]
        by_cases h4 : Selected z d t₀ n m P v (y i) t
        · rw [ite_eq_left h4]
          refine le_trans ?_ (gain_ge_share hz.1 (hyA i t))
          have h5 := share_le_one (P t) (v t) (y i t)
          rcases (share_nonneg (P t) (v t) (y i t)).eq_or_lt with h6 | h6
          · rw [← h6]; split_ifs <;> linarith
          · rw [ite_eq_left ⟨⟨h3, h4.2.2, h6⟩, Nat.lt_succ_of_le h4.2.1⟩]
            nlinarith
        · rw [ite_eq_right h4]
          split_ifs <;> linarith
    refine le_trans ?_ h2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← count_eq_sum, card_filter_count_lt]
    have h3 : ((min (m + 1) (count o t₀ T) : ℕ) : ℝ) ≤ m + 1 := by
      exact_mod_cast min_le_left _ _
    have := mul_le_mul_of_nonneg_left h3 g.V_pos.le
    linarith
  -- marked periods
  have h2 : ∀ t ∈ Finset.Ico t₀ T,
      (if count (fun t ↦ C < (v t).clearing) t₀ T ≤ m then (z - g.k) * d *
          (if count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧ z < marginalValue (P t) (v t)
            then 1 else 0) else 0) -
        (if count (Marked z d P) t₀ t < n ∧ Marked z d P t then excess z (P t) else 0) ≤
      if Marked z d P t then ∫ i, u i t else 0 := by
    intro t ht
    by_cases h3 : Marked z d P t
    swap
    · have h8 : ¬ (count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧
          z < marginalValue (P t) (v t)) := by
        rintro ⟨-, h4, h5⟩
        obtain ⟨h6, h7⟩ := le_above_of_lt_marginal h4 h5 hd
        exact h3 (h6.trans h7)
      have h9 : ¬ (count (Marked z d P) t₀ t < n ∧ Marked z d P t) := fun h ↦ h3 h.2
      rw [ite_eq_right h3, ite_eq_right h8, ite_eq_right h9]
      simp
    rw [ite_eq_left h3]
    by_cases h4 : count (Marked z d P) t₀ t < n
    swap
    · have h8 : ¬ (count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧
          z < marginalValue (P t) (v t)) := fun h ↦ h4 h.1
      have h9 : ¬ (count (Marked z d P) t₀ t < n ∧ Marked z d P t) := fun h ↦ h4 h.1
      rw [ite_eq_right h8, ite_eq_right h9]
      have : ∀ i, u i t = 0 := fun i ↦ ite_eq_right fun h ↦ h4 h.1
      simp [this]
    have h34 : count (Marked z d P) t₀ t < n ∧ Marked z d P t := ⟨h4, h3⟩
    rw [ite_eq_left h34]
    obtain ⟨a, haP, hay⟩ := ha t
    have iex : Integrable fun i : Firm ↦ max (a i - z) 0 :=
      a.integrable_comp (f := fun y ↦ max (y - z) 0) (by fun_prop) (K := g.V) fun y hy ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by have := hy.2; have := hz.1; unfold Good.V; linarith) g.V_pos.le
    have hB : -excess z (P t) ≤ ∫ i, u i t := by
      rw [← haP, ← a.integral_excess, ← integral_neg]
      refine integral_mono_ae iex.neg (iu t) ?_
      filter_upwards [hay] with i hi
      simp only [hu]
      rw [hi]
      split_ifs with h5
      · exact (neg_le_neg (le_max_left _ _)).trans (gain_ge hz.1 h5.2.2.le)
      · exact neg_nonpos.2 (le_max_right _ _)
    by_cases h5 : count (fun t ↦ C < (v t).clearing) t₀ T ≤ m
    swap
    · rw [ite_eq_right h5]; linarith
    rw [ite_eq_left h5]
    by_cases h6 : (v t).clearing ≤ C ∧ z < marginalValue (P t) (v t)
    swap
    · have h8 : ¬ (count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧
          z < marginalValue (P t) (v t)) := fun h ↦ h6 h.2
      rw [ite_eq_right h8]; linarith
    have h46 : count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧
      z < marginalValue (P t) (v t) := ⟨h4, h6⟩
    rw [ite_eq_left h46, mul_one]
    obtain ⟨h7, -⟩ := le_above_of_lt_marginal h6.1 h6.2 hd
    have h8 : (z - g.k) * (1 - sales (P t) (v t)) - excess z (P t) ≤ ∫ i, u i t := by
      have hm := h6.2
      rw [← haP] at hm ⊢
      rw [← a.integral_excess, ← a.integral_unsold _ hm, ← integral_const_mul]
      have i1 : Integrable fun i : Firm ↦
          (z - g.k) * if z < a i then 1 - share (a i) a.posted (v t) else 0 := by
        refine Integrable.const_mul ?_ _
        refine a.integrable_comp (f := fun y ↦ if z < y then 1 - share y a.posted (v t) else 0)
          (Measurable.ite measurableSet_Ioi (measurable_const.sub
            (measurable_share measurable_id measurable_const measurable_const)) measurable_const)
          (K := 1) fun y _ ↦ ?_
        split_ifs
        · rw [abs_of_nonneg (by linarith [share_le_one a.posted (v t) y])]
          linarith [share_nonneg a.posted (v t) y]
        · rw [abs_zero]; exact zero_le_one
      rw [← integral_sub i1 iex]
      refine integral_mono_ae (i1.sub iex) (iu t) ?_
      filter_upwards [hay] with i hi
      simp only [hu]
      by_cases h9 : z < a i
      · have h10 : Selected z d t₀ n m P v (y i) t := by
          refine ⟨h4, ?_, hi ▸ h9⟩
          refine le_trans ?_ h5
          exact (count_le_of_imp (fun s hs ↦ hs.lt_clearing hd) t₀ t).trans
            (count_mono _ _ (Finset.mem_Ico.1 ht).2.le)
        rw [ite_eq_left h9, ite_eq_left h10, max_eq_left (by linarith), ← hi, haP]
        exact gain_of_lt_marginal h9.le h6.2
      · have h10 : ¬ Selected z d t₀ n m P v (y i) t := fun h ↦ h9 (by rw [hi]; exact h.2.2)
        rw [ite_eq_right h9, ite_eq_right h10, mul_zero, zero_sub]
        exact neg_nonpos.2 (le_max_right _ _)
    have h9 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 hz.1)
    linarith
  -- together
  have h3 : ∫ i, ∑ t ∈ Finset.Ico t₀ T, u i t =
      (∫ i, ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then 0 else u i t) +
        ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then ∫ i, u i t else 0 := by
    have i1 : ∀ t, Integrable fun i ↦ if Marked z d P t then 0 else u i t := fun t ↦ by
      split_ifs; exacts [integrable_zero _ _ _, iu t]
    rw [integral_finsetSum _ fun t _ ↦ iu t, integral_finsetSum _ fun t _ ↦ i1 t,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have h4 : -(g.V * (m + 1)) ≤ ∫ i, ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then 0 else u i t := by
    have i1 : Integrable fun i ↦ ∑ t ∈ Finset.Ico t₀ T, if Marked z d P t then 0 else u i t :=
      integrable_finsetSum _ fun t _ ↦ by
        by_cases h : Marked z d P t
        · simp [h]
        · simpa [h] using iu t
    have := integral_mono (integrable_const (-(g.V * (m + 1)))) i1 h1
    simpa using this
  have h5 := Finset.sum_le_sum h2
  rw [h3]
  refine le_trans (le_of_eq ?_) (add_le_add h4 h5)
  rw [Finset.sum_sub_distrib, hits, count_eq_sum]
  split_ifs
  · rw [Finset.mul_sum]; ring
  · simp; ring

open Classical in
/-- **Sales above `z`, summed over firms and periods.** -/
theorem sum_sold_ge {s : ℝ}
    (ha : ∀ t, ∃ a : AskProfile g, a.posted = P t ∧ ∀ᵐ i : Firm, a i = y i t)
    (hm : count (fun t ↦ C < (v t).clearing) t₀ T ≤ m) :
    s * (∑ t ∈ Finset.Ico t₀ T, if count (Marked z d P) t₀ t < n then above z (P t) else 0) -
        hits z d C t₀ n P v T - m ≤
      ∫ i : Firm, ∑ t ∈ Finset.Ico t₀ T,
        if count (Marked z d P) t₀ t < n ∧ z < y i t then s - share (y i t) (P t) (v t) else 0 := by
  have key : ∀ t, Integrable (fun i : Firm ↦
      if count (Marked z d P) t₀ t < n ∧ z < y i t then s - share (y i t) (P t) (v t) else 0) ∧
      s * (if count (Marked z d P) t₀ t < n then above z (P t) else 0) -
        (if count (Marked z d P) t₀ t < n ∧ (v t).clearing ≤ C ∧ z < marginalValue (P t) (v t)
          then 1 else 0) - (if C < (v t).clearing then 1 else 0) ≤
      ∫ i : Firm,
        if count (Marked z d P) t₀ t < n ∧ z < y i t then s - share (y i t) (P t) (v t) else 0 := by
    intro t
    by_cases h4 : count (Marked z d P) t₀ t < n
    swap
    · simp only [h4, false_and, ite_false]
      refine ⟨integrable_zero _ _ _, ?_⟩
      rw [integral_zero]; split_ifs <;> simp
    simp only [h4, true_and, ite_true]
    obtain ⟨a, haP, hay⟩ := ha t
    have i1 : Integrable fun i : Firm ↦ if z < a i then share (a i) (P t) (v t) else 0 := by
      refine a.integrable_comp (f := fun y ↦ if z < y then share y (P t) (v t) else 0)
        (Measurable.ite measurableSet_Ioi (measurable_share measurable_id measurable_const
          measurable_const) measurable_const) (K := 1) fun y _ ↦ ?_
      split_ifs
      · rw [abs_of_nonneg (share_nonneg _ _ _)]; exact share_le_one _ _ _
      · rw [abs_zero]; exact zero_le_one
    have i2 : Integrable fun i : Firm ↦ if z < a i then s else 0 := by
      refine a.integrable_comp (f := fun y ↦ if z < y then s else 0)
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const) (K := |s|) fun y _ ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg s
    have h5 : (fun i : Firm ↦ (if z < a i then s else 0) -
        if z < a i then share (a i) (P t) (v t) else 0) =ᵐ[volume]
        fun i ↦ if z < y i t then s - share (y i t) (P t) (v t) else 0 := by
      filter_upwards [hay] with i hi
      rw [← hi]
      split_ifs <;> simp
    refine ⟨(i2.sub i1).congr h5, ?_⟩
    rw [← integral_congr_ae h5, integral_sub i2 i1, a.integral_above, haP]
    have h6 : ∫ i : Firm, (if z < a i then share (a i) (P t) (v t) else 0) ≤
        (if (v t).clearing ≤ C ∧ z < marginalValue (P t) (v t) then 1 else 0) +
          if C < (v t).clearing then 1 else 0 := by
      have h7 : ∫ i : Firm, (if z < a i then share (a i) (P t) (v t) else 0) ≤ 1 := by
        have := integral_mono i1 (integrable_const (1 : ℝ)) fun i ↦ by
          dsimp only
          split_ifs
          · exact share_le_one _ _ _
          · exact zero_le_one
        simpa using this
      by_cases h8 : C < (v t).clearing
      · rw [ite_eq_left h8]
        refine h7.trans ?_
        split_ifs <;> linarith
      · rw [ite_eq_right h8]
        by_cases h9 : z < marginalValue (P t) (v t)
        · rw [ite_eq_left ⟨not_lt.1 h8, h9⟩]; linarith
        · rw [ite_eq_right fun h ↦ h9 h.2]
          have : ∀ i : Firm, (if z < a i then share (a i) (P t) (v t) else 0) = 0 := fun i ↦ by
            split_ifs with h10
            · exact share_of_gt ((not_lt.1 h9).trans_lt h10)
            · rfl
          simp [this]
    linarith
  rw [integral_finsetSum _ fun t _ ↦ (key t).1]
  refine le_trans ?_ (Finset.sum_le_sum fun t _ ↦ (key t).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← count_eq_sum,
    ← count_eq_sum, hits]
  have : (count (fun t ↦ C < (v t).clearing) t₀ T : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end path

end PostedPrices
