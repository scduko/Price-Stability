/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Continuation
public import PostedPrices.Equilibrium.Information

/-!
# Recurrence for a seller under arbitrary beliefs

In Section 4.5 a seller observes posted prices, its own sales and its turnaways (C). The belief
`μ` about market conditions may give individual histories probability zero. We assume optimality
in the sense of `View.IsOptimalAE`. When `β > 0`, positive demand readings must also identify the
demand curve (`Identified`).

* `lower_ask_no_gain`, `sold_chance` and `demand_chance` give the conditional bounds of Lemma 6.
  The comparisons hold on every measurable set of histories of positive probability.
* `ae_sold_of_le_marginal` and `ae_sold_zero_or_one` show that, almost surely, the seller sells
  its whole unit whenever its ask is at most the marginal value, and never sells a fraction
  strictly between zero and one.
* `frequently_sold` shows that, for a given measurable set of asks, almost surely if the seller
  asks in the set infinitely often, it also sells its unit infinitely often at asks in that set.
* `frequently_demand_lt` gives the corresponding recurrence of demand below `1 + η` at the
  seller's ask for each `η > 0`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

section Curves

variable {g : Good} (v : DemandCurve g)

/-- If demand at `y` exceeds one by `η`, the clearing price exceeds `y` by at least `b η`. -/
lemma DemandCurve.le_clearing_of_demand {y η : ℝ} (hy : y ∈ g.A) (hη : 0 ≤ η)
    (h : 1 + η ≤ v.demand y) : y + g.b * η ≤ v.clearing := by
  have h1 : y ≤ v (1 + η) := (v.le_apply_iff hy.1 (by linarith)).2 h
  have h2 : v (1 + η) ≤ v 1 := v.le_of_le one_pos (by linarith)
  have h3 := (v.slope one_pos (by linarith : (1 : ℝ) ≤ 1 + η) v.one_mem_A
    ⟨hy.1.trans h1, h2.trans v.one_mem_A.2⟩).1
  unfold clearing
  linarith

/-- If demand at `y` exceeds one by less than `η`, the clearing price exceeds `y` by at most
`B η`. -/
lemma DemandCurve.clearing_le_of_demand {y η : ℝ} (hy : y ∈ g.A) (hη : 0 ≤ η)
    (h : v.demand y < 1 + η) : v.clearing ≤ y + g.B * η := by
  have hB := g.B_pos
  rcases le_or_gt v.clearing y with h1 | h1
  · nlinarith [mul_nonneg hB.le hη]
  · have h2 : 1 ≤ v.demand y := (v.le_apply_iff hy.1 one_pos).1 h1.le
    have h3 := v.apply_demand hy.1 (by linarith)
    have h4 := (v.slope one_pos h2 v.one_mem_A (by rw [h3]; exact hy)).2
    rw [h3] at h4
    unfold clearing at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h.le hB.le]

end Curves

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}

/-- A seller's pricing problem under (C), with posted schedules, own sales, turnaway volume and a
possible extra signal in `X`. -/
abbrev Market.viewC (M : Market J) (j : J) (X : Type*) [MeasurableSpace X] :
    View (M.good j) (ℕ → M.Cond j X) (M.Obs X (ℝ × ℝ)) := M.view ownC measurable_ownC j

/-- At every date and for any measurable feasible test price, the map `K` must recover the
current demand curve almost surely whenever demand is positive. Its inputs are the posted
schedules, signal, test price and demand at that price. -/
def Identifies (μ : Measure (ℕ → M.Cond j X)) (K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)) :
    Prop :=
  Measurable K ∧ ∀ t, ∀ y : (ℕ → M.Cond j X) → ℝ, Measurable y → (∀ ω, y ω ∈ (M.good j).A) →
    ∀ᵐ ω ∂μ, 0 < (ω t).2.1.demand (y ω) →
      K ((ω t).1, (ω t).2.2, y ω, (ω t).2.1.demand (y ω)) = (ω t).2.1

/-- What the proof needs: the firm is myopic, or demand readings identify the demand curve. -/
def Identified (μ : Measure (ℕ → M.Cond j X)) (β : ℝ) : Prop :=
  β = 0 ∨ ∃ K, Identifies μ K

/-- What a firm would have seen after the ask `y`, inferred from what it has seen after the ask
`z`. -/
def infer (K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)) (p : ℝ × ℝ × M.Obs X (ℝ × ℝ)) :
    M.Obs X (ℝ × ℝ) := by
  classical exact
  if 0 < p.2.2.2.2.2 then
    let v := K (p.2.2.1, p.2.2.2.1, p.2.1, (p.2.2.1 j).supply p.2.1 + p.2.2.2.2.2)
    (p.2.2.1, p.2.2.2.1, (share p.1 (p.2.2.1 j) v, turnedAway p.1 (p.2.2.1 j) v))
  else if p.1 = p.2.1 then p.2.2 else (p.2.2.1, p.2.2.2.1, (0, 0))

omit [Finite J] in
lemma measurable_infer {K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)} (hK : Measurable K) :
    Measurable (infer K) := by
  have m1 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.2.2.2.2 := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.2.1 := by fun_prop
  have m3 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.2.2.1 := by fun_prop
  have m4 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.1 := by fun_prop
  have m5 : Measurable fun p : ℝ × ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.2.1 j :=
    (measurable_pi_apply j).comp m2
  have m6 := measurable_supply m5 m4
  have m7 := hK.comp (m2.prodMk (m3.prodMk (m4.prodMk (m6.add m1))))
  unfold infer
  refine Measurable.ite (measurableSet_lt measurable_const m1) ?_ (Measurable.ite
    (measurableSet_eq_fun measurable_fst m4) (measurable_snd.comp measurable_snd) ?_)
  · exact m2.prodMk (m3.prodMk ((measurable_share measurable_fst m5 m7).prodMk
      (measurable_turnedAway measurable_fst m5 m7)))
  · exact m2.prodMk (m3.prodMk measurable_const)

omit [Finite J] in
/-- If customers are turned away at `z`, or if `z ≤ y`, then what the firm sees at `z` shows what it
would have seen at `y`. -/
lemma infer_eq {K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)} {ω : ℕ → M.Cond j X} {t : ℕ}
    {y z : ℝ} (hω : 0 < (ω t).2.1.demand z →
      K ((ω t).1, (ω t).2.2, z, (ω t).2.1.demand z) = (ω t).2.1)
    (hy : y ∈ (M.good j).A) (hz : z ∈ (M.good j).A)
    (h : 0 < turnedAway z ((ω t).1 j) (ω t).2.1 ∨ z ≤ y) :
    (M.viewC j X).see t y ω = infer K (y, z, (M.viewC j X).see t z ω) := by
  change ((ω t).1, (ω t).2.2, (share y ((ω t).1 j) (ω t).2.1, turnedAway y ((ω t).1 j) (ω t).2.1)) =
    infer K (y, z, ((ω t).1, (ω t).2.2,
      (share z ((ω t).1 j) (ω t).2.1, turnedAway z ((ω t).1 j) (ω t).2.1)))
  unfold infer
  dsimp only
  split_ifs with h1 h2
  · have h3 : ((ω t).1 j).supply z + turnedAway z ((ω t).1 j) (ω t).2.1 = (ω t).2.1.demand z := by
      unfold turnedAway at h1 ⊢
      rcases max_cases ((ω t).2.1.demand z - ((ω t).1 j).supply z) 0 with h4 | h4
      · rw [h4.1]; ring
      · rw [h4.1] at h1; exact absurd h1 (lt_irrefl _)
    rw [h3, hω (by
      rw [← h3]; exact add_pos_of_nonneg_of_pos (PostedPrice.supply_nonneg _ _) h1)]
  · rw [h2]
  · have h4 : z < y := lt_of_le_of_ne (h.resolve_left h1) (Ne.symm h2)
    have h5 := (turnedAway_eq_zero_iff ((ω t).1 j) (ω t).2.1 hz).1
      (le_antisymm (not_lt.1 h1) (turnedAway_nonneg _ _ _))
    rw [share_of_gt (h5.trans_lt h4),
      (turnedAway_eq_zero_iff ((ω t).1 j) (ω t).2.1 hy).2 (h5.trans h4.le)]

variable [MeasurableSingletonClass X] {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

omit [Finite J] [MeasurableSingletonClass X] in
/-- The comparison of asks that follows from `View.deviation_ae`: it is enough to look at the
profits of a single period, except on a set `N` outside of which the alternative ask is lower or
turns customers away. -/
lemma compare_asks (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G)
    (ζ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) {N : Set (ℕ → M.Cond j X)} (hN : MeasurableSet N)
    (h : ∀ ω, (M.viewC j X).hist φ ω n ∈ G → ω ∉ N →
      0 < (M.viewC j X).away n (ζ ((M.viewC j X).hist φ ω n)) ω ∨
        ζ ((M.viewC j X).hist φ ω n) ≤ φ ((M.viewC j X).hist φ ω n)) :
    ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (ζ ((M.viewC j X).hist φ ω n)) ω ∂μ ≤
      ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (φ ((M.viewC j X).hist φ ω n)) ω ∂μ +
      β * (M.good j).V / (1 - β) * μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩ N) := by
  rcases hid with rfl | ⟨K, hK, hKω⟩
  · refine (View.deviation_ae le_rfl zero_lt_one hφ hG ζ (R := fun p ↦ p.2.2) (by fun_prop)
      MeasurableSet.univ fun ω _ h ↦ absurd (mem_univ ω) h).trans ?_
    simp
  · set z : (ℕ → M.Cond j X) → ℝ := fun ω ↦ ζ ((M.viewC j X).hist φ ω n)
    set T := toMeasurable μ {ω | ¬ (0 < (ω n).2.1.demand (z ω) →
      K ((ω n).1, (ω n).2.2, z ω, (ω n).2.1.demand (z ω)) = (ω n).2.1)} with hT
    have hT0 : μ T = 0 := by
      rw [hT, measure_toMeasurable]
      exact hKω n z ((View.histMeas_hist φ n).ask ζ) fun ω ↦ ζ.mem _
    have mT : MeasurableSet T := measurableSet_toMeasurable _ _
    refine (View.deviation_ae hβ0 hβ1 hφ hG ζ (measurable_infer hK) (S := T ∪ N)
      (mT.union hN) fun ω hω hS ↦ ?_).trans ?_
    · rw [mem_union, not_or] at hS
      have h1 : 0 < (ω n).2.1.demand (z ω) →
          K ((ω n).1, (ω n).2.2, z ω, (ω n).2.1.demand (z ω)) = (ω n).2.1 := by
        by_contra hcon
        exact hS.1 (subset_toMeasurable _ _ hcon)
      exact infer_eq h1 (φ.mem _) (ζ.mem _) (h ω hω hS.2)
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
        (div_nonneg (mul_nonneg hβ0 (M.good j).V_pos.le) (sub_nonneg.2 hβ1.le)))
      have h2 : μ ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩ (T ∪ N)) ≤
          μ ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩ N) := by
        rw [inter_union_distrib_left]
        refine (measure_union_le _ _).trans ?_
        rw [measure_mono_null inter_subset_right hT0, zero_add]
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2

section Integrals

variable {V : View (M.good j) (ℕ → M.Cond j X) (M.Obs X (ℝ × ℝ))}

omit [Finite J] [MeasurableSingletonClass X] in
lemma integrable_profit_hist (ζ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (n : ℕ) :
    Integrable (fun ω ↦ V.profit n (ζ (V.hist φ ω n)) ω) μ :=
  View.integrable_of_bdd (View.measurable_profit ((View.histMeas_hist φ n).ask ζ) measurable_id _)
    (fun _ ↦ View.profit_nonneg (ζ.mem _) _ _) fun _ ↦ View.profit_le (ζ.mem _) _ _

omit [Finite J] [MeasurableSingletonClass X] in
lemma measurable_sold_hist (ζ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (n : ℕ) :
    Measurable fun ω ↦ V.sold n (ζ (V.hist φ ω n)) ω :=
  measurable_share ((View.histMeas_hist φ n).ask ζ) (measurable_fst.comp (V.measurable_cond n))
    (measurable_snd.comp (V.measurable_cond n))

end Integrals

/-- A pricing rule that changes the asks of another one by a measurable function. -/
def PricingRule.modify {g : Good} {Obs : Type*} [MeasurableSpace Obs] (φ : PricingRule g Obs)
    (f : ℝ → ℝ) (hf : Measurable f) (hfA : ∀ y ∈ g.A, f y ∈ g.A) : PricingRule g Obs where
  toFun h := f (φ h)
  mem' h := hfA _ (φ.mem h)
  measurable' n := hf.comp (φ.measurable' n)

omit [Finite J] [MeasurableSingletonClass X] in
/-- **No ties and no partial sales.** Whatever its belief, a firm almost surely sells its whole unit
if its ask does not exceed the marginal value: otherwise it would rather ask a little less. -/
theorem ae_sold_of_le_marginal (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) (n : ℕ) :
    ∀ᵐ ω ∂μ, φ ((M.viewC j X).hist φ ω n) ≤ (M.viewC j X).marginal n ω →
      (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1 := by
  classical
  set V := M.viewC j X
  set y : (ℕ → M.Cond j X) → ℝ := fun ω ↦ φ (V.hist φ ω n) with hy
  set σ : (ℕ → M.Cond j X) → ℝ := fun ω ↦ V.sold n (y ω) ω with hσ
  have hyA : ∀ ω, y ω ∈ (M.good j).A := fun ω ↦ φ.mem _
  have my : Measurable y := (View.histMeas_hist φ n).ask φ
  have mσ : Measurable σ := measurable_sold_hist φ n
  set m : (ℕ → M.Cond j X) → ℝ := fun ω ↦ V.marginal n ω with hm
  have mm : Measurable m := measurable_marginalValue (measurable_fst.comp (V.measurable_cond n))
    (measurable_snd.comp (V.measurable_cond n))
  set d : (ℕ → M.Cond j X) → ℝ :=
    fun ω ↦ (y ω - (M.good j).k) * ((if y ω ≤ m ω then 1 else 0) - σ ω) with hd
  have hσ0 : ∀ ω, ¬ y ω ≤ m ω → σ ω = 0 := fun ω h ↦ share_of_gt (not_le.1 h)
  have hσ01 : ∀ ω, 0 ≤ σ ω ∧ σ ω ≤ 1 := fun ω ↦ ⟨share_nonneg _ _ _, share_le_one _ _ _⟩
  have hd0 : ∀ ω, 0 ≤ d ω := fun ω ↦ by
    refine mul_nonneg (sub_nonneg.2 (hyA ω).1) ?_
    split_ifs with h
    · linarith [(hσ01 ω).2]
    · linarith [hσ0 ω h]
  have hdV : ∀ ω, d ω ≤ (M.good j).V := fun ω ↦ by
    have h1 := (hyA ω).2
    have h2 : y ω - (M.good j).k ≤ (M.good j).V := by unfold Good.V; linarith
    refine (mul_le_of_le_one_right (sub_nonneg.2 (hyA ω).1) ?_).trans h2
    split_ifs <;> linarith [(hσ01 ω).1]
  have md : Measurable d := (my.sub_const _).mul
    ((Measurable.ite (measurableSet_le my mm) measurable_const measurable_const).sub mσ)
  have id : Integrable d μ := View.integrable_of_bdd md hd0 hdV
  have hint : ∫ ω, d ω ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    -- ask a little less
    let ζ := φ.modify (fun y ↦ max (M.good j).k (y - ε)) (by fun_prop) fun y hy ↦
      ⟨le_max_left _ _, max_le ((M.good j).k_mem.2) (by linarith [hy.2])⟩
    have hζ : ∀ ω, ζ (V.hist φ ω n) = max (M.good j).k (y ω - ε) := fun ω ↦ rfl
    have h1 := compare_asks hβ0 hβ1 hφ hid (measHist_univ n) ζ MeasurableSet.empty fun ω _ _ ↦
      Or.inr (by change max (M.good j).k (y ω - ε) ≤ y ω; exact max_le (hyA ω).1 (by linarith))
    simp only [mem_univ, ofPred_true, Measure.restrict_univ, inter_empty,
      measureReal_empty, mul_zero, add_zero] at h1
    have h2 : ∀ ω, d ω - ε ≤ V.profit n (ζ (V.hist φ ω n)) ω - V.profit n (φ (V.hist φ ω n)) ω := by
      intro ω
      have h3 : V.profit n (φ (V.hist φ ω n)) ω = (y ω - (M.good j).k) * σ ω := rfl
      rw [h3, hζ]
      have h4 : 0 ≤ V.profit n (max (M.good j).k (y ω - ε)) ω :=
        View.profit_nonneg (hζ ω ▸ ζ.mem _) _ _
      by_cases h5 : y ω ≤ m ω
      · simp only [hd, h5, ite_true]
        rcases (hyA ω).1.lt_or_eq with h6 | h6
        · have h7 : max (M.good j).k (y ω - ε) < marginalValue (V.cond n ω).1 (V.cond n ω).2 :=
            (max_lt h6 (by linarith)).trans_le h5
          have h8 : V.profit n (max (M.good j).k (y ω - ε)) ω =
              max (M.good j).k (y ω - ε) - (M.good j).k := by
            unfold View.profit; rw [share_of_lt h7, mul_one]
          rw [h8]
          have := le_max_right (M.good j).k (y ω - ε)
          nlinarith
        · have e1 : y ω - (M.good j).k = 0 := sub_eq_zero.mpr h6.symm
          rw [e1, zero_mul, zero_mul]
          linarith
      · simp only [hd, hσ0 ω h5, h5, ite_false, sub_self, mul_zero, sub_zero]
        linarith
    have h3 := integral_mono (id.sub (integrable_const ε))
      ((integrable_profit_hist ζ n).sub (integrable_profit_hist φ n)) h2
    rw [integral_sub' id (integrable_const ε), integral_const, probReal_univ, one_smul,
      integral_sub' (integrable_profit_hist ζ n) (integrable_profit_hist φ n)] at h3
    linarith
  have h0 : d =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hd0 id).1
    (le_antisymm hint (integral_nonneg hd0))
  filter_upwards [h0] with ω hω h3
  have hω : d ω = 0 := hω
  rcases (hyA ω).1.lt_or_eq with h1 | h1
  · rcases mul_eq_zero.1 hω with h2 | h2
    · linarith
    · have h3 : y ω ≤ m ω := h3
      rw [ite_eq_left h3] at h2; change σ ω = 1; linarith
  · refine share_eq_one_of_lt_margin _ _ ?_
    change y ω < _
    rw [← h1]; linarith [(M.good j).κ_pos]

omit [Finite J] [MeasurableSingletonClass X] in
/-- Whatever its belief, a firm almost surely never sells only a part of its unit. -/
theorem ae_sold_zero_or_one (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) (n : ℕ) :
    ∀ᵐ ω ∂μ, (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 0 ∨
      (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1 := by
  filter_upwards [ae_sold_of_le_marginal hβ0 hβ1 hφ hid n] with ω hω
  rcases le_or_gt (φ ((M.viewC j X).hist φ ω n)) ((M.viewC j X).marginal n ω) with h | h
  · exact Or.inr (hω h)
  · exact Or.inl (share_of_gt h)

omit [Finite J] [MeasurableSingletonClass X] in
/-- The payoff comparison behind `sold_chance`: the firm could always sell at `k + κ - ε`. -/
private lemma sold_chance_aux (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G)
    {ε : ℝ} (hε : 0 < ε) (hεκ : ε < M.κ) :
    (M.κ - ε) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
      (M.good j).V * μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1}) := by
  classical
  set V := M.viewC j X
  have hκ : 0 < (M.good j).κ := (M.good j).κ_pos
  have hεκ : ε < (M.good j).κ := hεκ
  have hκV := (M.good j).κ_le_V
  set y : (ℕ → M.Cond j X) → ℝ := fun ω ↦ φ (V.hist φ ω n) with hy
  set σ : (ℕ → M.Cond j X) → ℝ := fun ω ↦ V.sold n (y ω) ω with hσ
  have hyA : ∀ ω, y ω ∈ (M.good j).A := fun ω ↦ φ.mem _
  have mσ : Measurable σ := measurable_sold_hist φ n
  set E := {ω | V.hist φ ω n ∈ G} with hE
  have mE : MeasurableSet E := hG.preimage (View.histMeas_hist φ n)
  set F := {ω | σ ω = 1} with hF
  have mF : MeasurableSet F := measurableSet_eq_fun mσ measurable_const
  let ζ := φ.modify (fun y ↦ min y ((M.good j).k + (M.good j).κ - ε)) (by fun_prop) fun y hy ↦
    ⟨le_min hy.1 (by linarith), (min_le_left _ _).trans hy.2⟩
  have h1 := compare_asks hβ0 hβ1 hφ hid hG ζ MeasurableSet.empty fun ω _ _ ↦
    Or.inr (by change min (y ω) _ ≤ y ω; exact min_le_left _ _)
  simp only [inter_empty, measureReal_empty, mul_zero, add_zero] at h1
  have hpt : ∀ᵐ ω ∂(μ.restrict E),
      (M.good j).κ - ε - (M.good j).V * F.indicator (fun _ ↦ 1) ω ≤
        V.profit n (ζ (V.hist φ ω n)) ω - V.profit n (φ (V.hist φ ω n)) ω := by
    filter_upwards [ae_restrict_of_ae (ae_sold_zero_or_one hβ0 hβ1 hφ hid n)] with ω hω
    have h3 : V.profit n (φ (V.hist φ ω n)) ω = (y ω - (M.good j).k) * σ ω := rfl
    have h4 : V.profit n (ζ (V.hist φ ω n)) ω =
        min (y ω) ((M.good j).k + (M.good j).κ - ε) - (M.good j).k := by
      change (min (y ω) ((M.good j).k + (M.good j).κ - ε) - (M.good j).k) *
        share (min (y ω) ((M.good j).k + (M.good j).κ - ε)) (V.cond n ω).1 (V.cond n ω).2 = _
      rw [share_eq_one_of_lt_margin _ _ ((min_le_right _ _).trans_lt (by linarith)), mul_one]
    rw [h3, h4]
    have hyV : y ω - (M.good j).k ≤ (M.good j).V := by have := (hyA ω).2; unfold Good.V; linarith
    have hyk := (hyA ω).1
    have hω' : σ ω = 0 ∨ σ ω = 1 := hω
    rcases hω' with h5 | h5
    · have h6 : ω ∉ F := by simp only [hF, mem_ofPred_eq, h5]; norm_num
      have h7 : (M.good j).k + (M.good j).κ ≤ y ω := by
        by_contra hcon
        have := share_eq_one_of_lt_margin (V.cond n ω).1 (V.cond n ω).2 (not_le.1 hcon)
        rw [show share (y ω) (V.cond n ω).1 (V.cond n ω).2 = σ ω from rfl, h5] at this
        norm_num at this
      rw [indicator_of_notMem h6, h5, min_eq_right (by linarith)]
      linarith
    · have h6 : ω ∈ F := h5
      rw [indicator_of_mem h6, h5]
      rcases min_cases (y ω) ((M.good j).k + (M.good j).κ - ε) with h7 | h7 <;> rw [h7.1] <;>
        linarith
  have i1 : Integrable (fun ω ↦ (M.good j).κ - ε - (M.good j).V * F.indicator (fun _ ↦ 1) ω) μ :=
    (integrable_const _).sub (((integrable_const (1 : ℝ)).indicator mF).const_mul _)
  have h2 := integral_mono_ae i1.integrableOn
    ((integrable_profit_hist ζ n).sub (integrable_profit_hist φ n)).integrableOn hpt
  rw [integral_sub' (integrable_profit_hist ζ n).integrableOn
    (integrable_profit_hist φ n).integrableOn,
    integral_sub (integrable_const _) ((((integrable_const (1 : ℝ)).indicator mF).const_mul _)),
    integral_const, integral_const_mul, integral_indicator mF, setIntegral_const,
    measureReal_restrict_apply mF, measureReal_restrict_apply_univ] at h2
  simp only [smul_eq_mul, mul_one] at h2
  change ((M.good j).κ - ε) * μ.real E ≤ (M.good j).V * μ.real (E ∩ F)
  rw [inter_comm E F]; linarith

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Lemma 6(i).** On any measurable event in the seller's history, lowering the ask by a
measurable rule cannot raise expected current profit. -/
theorem lower_ask_no_gain (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G)
    (ζ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ)))
    (h : ∀ ω, ζ ((M.viewC j X).hist φ ω n) ≤ φ ((M.viewC j X).hist φ ω n)) :
    ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (ζ ((M.viewC j X).hist φ ω n)) ω ∂μ ≤
      ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (φ ((M.viewC j X).hist φ ω n)) ω ∂μ := by
  simpa using compare_asks hβ0 hβ1 hφ hid hG ζ MeasurableSet.empty fun ω _ _ ↦ Or.inr (h ω)

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Lemma 6(i).** Conditional on any measurable set of histories of positive probability, the
seller sells its whole unit with probability at least `κ / V_j`. It can guarantee a sale by asking
just below `k_j + κ`. -/
theorem sold_chance (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G) :
    M.κ / (M.good j).V * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
      μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1}) := by
  have hκ := M.κ_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (M.good j).V_pos, mul_comm (μ.real _) (M.good j).V]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := sold_chance_aux hβ0 hβ1 hφ hid hG (lt_min hε (half_pos hκ))
    ((min_le_right _ _).trans_lt (half_lt_self hκ))
  have h2 := min_le_left ε (M.κ / 2)
  have h3 : μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} := measureReal_nonneg
  nlinarith

omit [Finite J] [MeasurableSingletonClass X] in
/-- The payoff comparison behind `demand_chance`: ask `r < b η` more, unless this exceeds the
highest ask. -/
private lemma demand_chance_aux (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hφ : (M.viewC j X).IsOptimalAE μ β φ) (hid : Identified μ β) {n : ℕ}
    {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hrη : r < M.b * η) (hGr : ∀ h ∈ G, φ h + r ≤ (M.good j).abar) :
    r * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤ (M.good j).V / (1 - β) *
      μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η}) := by
  classical
  set V := M.viewC j X
  have hrη : r < (M.good j).b * η := hrη
  have hV := (M.good j).V_pos
  set y : (ℕ → M.Cond j X) → ℝ := fun ω ↦ φ (V.hist φ ω n) with hy
  have hyA : ∀ ω, y ω ∈ (M.good j).A := fun ω ↦ φ.mem _
  have my : Measurable y := (View.histMeas_hist φ n).ask φ
  set E := {ω | V.hist φ ω n ∈ G} with hE
  have mE : MeasurableSet E := hG.preimage (View.histMeas_hist φ n)
  set N := {ω : ℕ → M.Cond j X | (ω n).2.1.demand (y ω) < 1 + η} with hN
  have mv : Measurable fun ω : ℕ → M.Cond j X ↦ (ω n).2.1 :=
    measurable_snd.comp (V.measurable_cond n)
  have mN : MeasurableSet N := measurableSet_lt (measurable_demand my mv) measurable_const
  let ζ := φ.modify (fun y ↦ if y + r ≤ (M.good j).abar then y + r else y)
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
    fun y hy ↦ by split_ifs with h; exacts [⟨by linarith [hy.1], h⟩, hy]
  have hζ : ∀ ω ∈ E, ζ (V.hist φ ω n) = y ω + r := fun ω hω ↦ ite_eq_left (hGr _ hω)
  -- outside of `N`, the higher ask is safe
  have hsafe : ∀ ω, ω ∉ N → y ω + r < marginalValue ((ω n).1 j) (ω n).2.1 := by
    intro ω hω
    have h1 := (ω n).2.1.le_clearing_of_demand (hyA ω) hη.le (not_lt.1 hω)
    exact lt_of_lt_of_le (by linarith) (clearing_le_marginalValue ((ω n).1 j) (ω n).2.1)
  have h1 := compare_asks hβ0 hβ1 hφ hid hG ζ mN fun ω hωE hω ↦ Or.inl (by
    rw [hζ ω hωE]
    refine (turnedAway_pos_iff ((ω n).1 j) (ω n).2.1 ?_).2 (hsafe ω hω)
    rw [← hζ ω hωE]; exact ζ.mem _)
  have hpt : ∀ ω ∈ E, r - (M.good j).V * N.indicator (fun _ ↦ 1) ω ≤
      V.profit n (ζ (V.hist φ ω n)) ω - V.profit n (φ (V.hist φ ω n)) ω := by
    intro ω hωE
    by_cases hω : ω ∈ N
    · rw [indicator_of_mem hω]
      have h3 := View.profit_nonneg (V := V) (ζ.mem (V.hist φ ω n)) n ω
      have h4 := View.profit_le_sub (V := V) (φ.mem (V.hist φ ω n)) n ω
      have h5 : y ω + r ≤ (M.good j).abar := hGr _ hωE
      change _ ≤ y ω - (M.good j).k at h4
      unfold Good.V
      linarith
    · rw [indicator_of_notMem hω, hζ ω hωE]
      have h3 := View.profit_le_sub (V := V) (φ.mem (V.hist φ ω n)) n ω
      have h4 : V.profit n (y ω + r) ω = y ω + r - (M.good j).k := by
        change (y ω + r - (M.good j).k) * share _ ((ω n).1 j) (ω n).2.1 = _
        rw [share_of_lt (hsafe ω hω), mul_one]
      rw [h4]
      change _ ≤ y ω - (M.good j).k at h3
      linarith
  have i1 : Integrable (fun ω ↦ r - (M.good j).V * N.indicator (fun _ ↦ 1) ω) μ :=
    (integrable_const _).sub (((integrable_const (1 : ℝ)).indicator mN).const_mul _)
  have h2 := setIntegral_mono_on i1.integrableOn
    ((integrable_profit_hist ζ n).sub (integrable_profit_hist φ n)).integrableOn mE hpt
  rw [integral_sub' (integrable_profit_hist ζ n).integrableOn
    (integrable_profit_hist φ n).integrableOn,
    integral_sub (integrable_const _) ((((integrable_const (1 : ℝ)).indicator mN).const_mul _)),
    integral_const, integral_const_mul, integral_indicator mN, setIntegral_const,
    measureReal_restrict_apply mN, measureReal_restrict_apply_univ] at h2
  simp only [smul_eq_mul, mul_one] at h2
  rw [inter_comm N E] at h2
  have h3 : (M.good j).V + β * (M.good j).V / (1 - β) = (M.good j).V / (1 - β) := by
    have : (1 - β) ≠ 0 := by linarith
    field_simp; ring
  change r * μ.real E ≤ (M.good j).V / (1 - β) * μ.real (E ∩ N)
  rw [← h3]
  linarith

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Lemma 6(ii).** Conditional on any measurable set of histories of positive probability,
demand at the seller's ask is below `1 + η` with probability at least `min 1 (b η (1 - β) / V_j)`.
-/
theorem demand_chance (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))}
    (hG : MeasHist n G) {η : ℝ} (hη : 0 < η) :
    min 1 (M.b * η / ((M.good j).V / (1 - β))) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
      μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η}) := by
  have hbη : 0 < M.b * η := mul_pos M.b_pos hη
  set K := (M.good j).V / (1 - β) with hK
  have hK0 : 0 < K := div_pos (M.good j).V_pos (by linarith)
  set N := {ω : ℕ → M.Cond j X | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η} with hN
  -- it is enough to consider increases by `r < b η`
  have key : ∀ r, 0 < r → r < M.b * η →
      min 1 (r / K) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
        μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩ N) := by
    intro r hr hrη
    set L : Set (List (ℝ × M.Obs X (ℝ × ℝ))) := {h | φ h ∈ Iic ((M.good j).abar - r)} with hL
    have mL : MeasHist n L := measHist_ask φ n measurableSet_Iic
    have mLE : MeasurableSet {ω | (M.viewC j X).hist φ ω n ∈ L} :=
      mL.preimage (View.histMeas_hist φ n)
    have h1 := demand_chance_aux hβ0 hβ1 hφ hid (hG.inter mL) hη hr hrη fun h hh ↦ by
      have : φ h ≤ (M.good j).abar - r := hh.2
      linarith
    set E := {ω | (M.viewC j X).hist φ ω n ∈ G}
    set F := {ω | (M.viewC j X).hist φ ω n ∈ L}
    have h2 : {ω | (M.viewC j X).hist φ ω n ∈ G ∩ L} = E ∩ F := by ext ω; rfl
    rw [h2] at h1
    have h3 : E \ F ⊆ N := fun ω hω ↦ by
      by_contra hcon
      have h4 := (ω n).2.1.le_clearing_of_demand (φ.mem _) hη.le (not_lt.1 hcon)
      have h5 : (ω n).2.1.clearing ≤ (M.good j).abar := (ω n).2.1.one_mem_A.2
      have h6 : ¬ φ ((M.viewC j X).hist φ ω n) ≤ (M.good j).abar - r := hω.2
      have h7 : r < (M.good j).b * η := hrη
      linarith
    have h4 := measureReal_inter_add_sdiff (μ := μ) (s := E) mLE
    have h5 := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ N) mLE
    have h6 : (E ∩ N) \ F = E \ F := by
      ext ω; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h3 h⟩, h.2⟩⟩
    have h7 : E ∩ N ∩ F = E ∩ F ∩ N := by ext ω; simp only [mem_inter_iff]; tauto
    rw [h6, h7] at h5
    have h8 : min 1 (r / K) * μ.real (E ∩ F) ≤ μ.real (E ∩ F ∩ N) := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hK0, mul_comm (μ.real _) K]
      exact h1
    have h9 : min 1 (r / K) * μ.real (E \ F) ≤ μ.real (E \ F) :=
      mul_le_of_le_one_left measureReal_nonneg (min_le_left _ _)
    rw [← h4, ← h5, mul_add]
    exact add_le_add h8 h9
  have h1 : Tendsto (fun r ↦ min 1 (r / K) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G})
      (𝓝[<] (M.b * η)) (𝓝 (min 1 (M.b * η / K) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G})) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ _) nhdsWithin_le_nhds
    exact (continuous_const.min (continuous_id.div_const K)).mul continuous_const
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hbη] with r hr using key r hr.1 hr.2

omit [Finite J] [MeasurableSingletonClass X] in
/-- Almost surely, if the asks of the firm are in `S` infinitely often, then the firm sells its unit
infinitely often when they are. -/
theorem frequently_sold (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, φ ((M.viewC j X).hist φ ω n) ∈ S) →
      ∃ᶠ n in atTop, φ ((M.viewC j X).hist φ ω n) ∈ S ∧
        (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1 := by
  have hV := (M.good j).V_pos
  refine ae_frequently_inter ((M.viewC j X).information φ)
    (A := fun n ↦ {ω | φ ((M.viewC j X).hist φ ω n) ∈ S})
    (B := fun n ↦ {ω | (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1})
    (fun n ↦ View.measurable_information_ask φ n hS) (fun n ↦ ?_)
    (div_pos M.κ_pos hV) fun n G hG _ ↦ ?_
  · have h1 := View.measurable_information_see (V := M.viewC j X) φ n
    exact (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
      h1)
      (measurableSet_singleton (1 : ℝ)))
  · obtain ⟨G', hG', rfl⟩ := View.measurableSet_information.1 hG
    exact sold_chance hβ0 hβ1 hφ hid hG'

omit [Finite J] [MeasurableSingletonClass X] in
/-- Almost surely, if the asks of the firm are in `S` infinitely often, then demand at its ask is
less than `1 + η` infinitely often when they are. -/
theorem frequently_demand_lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {S : Set ℝ} (hS : MeasurableSet S) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, φ ((M.viewC j X).hist φ ω n) ∈ S) →
      ∃ᶠ n in atTop, φ ((M.viewC j X).hist φ ω n) ∈ S ∧
        (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η := by
  have hV := (M.good j).V_pos
  have hb := M.b_pos
  have h1β : 0 < 1 - β := by linarith
  refine ae_frequently_inter ((M.viewC j X).information φ)
    (A := fun n ↦ {ω | φ ((M.viewC j X).hist φ ω n) ∈ S})
    (B := fun n ↦ {ω | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η})
    (fun n ↦ View.measurable_information_ask φ n hS) (fun n ↦ ?_)
    (ε := min 1 (M.b * η / ((M.good j).V / (1 - β)))) (by positivity) fun n G hG _ ↦ ?_
  · -- the firm sees whether demand is that high, since it is then positive and exceeds supply
    have h1 := View.measurable_information_see (V := M.viewC j X) φ n
    have m2 : Measurable fun p : ℝ × M.Obs X (ℝ × ℝ) ↦ (p.2.1 j).supply p.1 + p.2.2.2.2 := by
      have m3 : Measurable fun p : ℝ × M.Obs X (ℝ × ℝ) ↦ p.2.1 j :=
        (measurable_pi_apply j).comp (by fun_prop)
      exact (measurable_supply m3 measurable_fst).add (by fun_prop)
    have h3 : {ω : ℕ → M.Cond j X | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η} =
        (fun ω ↦ (φ ((M.viewC j X).hist φ ω n), (M.viewC j X).see n
          (φ ((M.viewC j X).hist φ ω n)) ω)) ⁻¹'
            ((fun p : ℝ × M.Obs X (ℝ × ℝ) ↦ (p.2.1 j).supply p.1 + p.2.2.2.2) ⁻¹' Iio (1 + η)) := by
      ext ω
      set y := φ ((M.viewC j X).hist φ ω n)
      change (ω n).2.1.demand y < 1 + η ↔
        ((ω n).1 j).supply y + turnedAway y ((ω n).1 j) (ω n).2.1 < 1 + η
      have h4 := ((ω n).1 j).supply_le_one y
      unfold turnedAway
      rcases max_cases ((ω n).2.1.demand y - ((ω n).1 j).supply y) 0 with h5 | h5 <;> rw [h5.1]
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith [h5.2]
    rw [h3]
    exact h1 (m2 measurableSet_Iio)
  · obtain ⟨G', hG', rfl⟩ := View.measurableSet_information.1 hG
    exact demand_chance hβ0 hβ1 hφ hid hG' hη

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Recurrent asks are justified.** Almost surely, for every cluster value `a` of the asks of the
firm: infinitely often, its ask is close to `a` and the clearing price is not much above `a`; and
infinitely often, its ask is close to `a` and it sells its unit. -/
theorem ae_recurrent (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) :
    ∀ᵐ ω ∂μ, ∀ a, (∀ ε > 0, ∃ᶠ n in atTop, |φ ((M.viewC j X).hist φ ω n) - a| < ε) →
      ∀ ε > 0, (∃ᶠ n in atTop, |φ ((M.viewC j X).hist φ ω n) - a| < ε ∧
          (ω n).2.1.clearing ≤ a + ε) ∧
        (∃ᶠ n in atTop, |φ ((M.viewC j X).hist φ ω n) - a| < ε ∧
          (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1) := by
  have h1 := ae_all_iff.2 fun p : ℚ × ℚ ↦ frequently_sold hβ0 hβ1 hφ hid
    (measurableSet_Ioo (a := (p.1 : ℝ)) (b := p.2))
  have h2 :=
    ae_all_iff.2 fun p : ℚ × ℚ ↦ ae_all_iff.2 fun m : ℕ ↦ frequently_demand_lt hβ0 hβ1 hφ hid
    (measurableSet_Ioo (a := (p.1 : ℝ)) (b := p.2)) (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
  filter_upwards [h1, h2] with ω h1 h2 a ha ε hε
  have hB := M.B_pos
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self a (half_pos hε))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right a (half_pos hε))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hB)
  have hrec : ∃ᶠ n in atTop, φ ((M.viewC j X).hist φ ω n) ∈ Ioo (p : ℝ) q := by
    refine (ha (min (a - p) (q - a)) (lt_min (by linarith) (by linarith))).mono fun n hn ↦ ?_
    rw [abs_lt] at hn
    exact ⟨by linarith [min_le_left (a - p) (q - a), hn.1],
      by linarith [min_le_right (a - p) (q - a), hn.2]⟩
  have hclose : ∀ y ∈ Ioo (p : ℝ) q, |y - a| < ε := fun y hy ↦ by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  refine ⟨(h2 (p, q) m hrec).mono fun n hn ↦ ⟨hclose _ hn.1, ?_⟩,
    (h1 (p, q) hrec).mono fun n hn ↦ ⟨hclose _ hn.1, hn.2⟩⟩
  have h3 :=
    (ω n).2.1.clearing_le_of_demand (φ.mem _) (Nat.one_div_pos_of_nat (α := ℝ) (n := m)).le hn.2
  have h4 : M.B * (1 / ((m : ℝ) + 1)) ≤ ε / 2 := by
    rw [lt_div_iff₀ hB] at hm; linarith
  have h5 := hn.1.2
  have h6 : (ω n).2.1.clearing ≤ φ ((M.viewC j X).hist φ ω n) + M.B * (1 / ((m : ℝ) + 1)) := h3
  linarith

end PostedPrices
