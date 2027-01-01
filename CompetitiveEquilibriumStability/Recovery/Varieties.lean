/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Problem

/-!
# Sales of differentiated varieties (Online Appendix OA.1.2)

A seller of a differentiated variety faces positive, continuous, strictly decreasing demand
at fixed posted prices and state. Sales are the smaller of demand and capacity. The seller
observes its own sales and the posted prices, which it takes as given.

* `Rule.testOnce`: the rule that takes an action once and then does what the
  resulting observation suggests, forever;
* `Variety`: the demand for the variety, `Variety.sales` and `Variety.profit`;
* `Variety.isMaxOn_of_settled` (Proposition OA.2). Under finite uncertainty about permanent
  demand and price paths, an interior ask at which the seller settles must maximise realised
  profit if posted prices also settle, the seller discounts with `0 < β < 1`, the realised path
  has positive mass and an open interval of demand observations identifies the curve.

The capacity of the firm is a parameter. If it is above all possible levels of demand, it never
binds (`Variety.sales_eq`). So the proposition also covers a firm without a limit on its capacity,
as the text after the proposition says, provided that demand is bounded.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Testing once -/

section testOnce

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}

/-- The rule that takes the action `z` until period `T`, and from then on the action `b o`, where
`o` is what was seen in period `T`. -/
def Rule.testOnce (T : ℕ) (z : A) (hz : z ∈ S) (b : Obs → A) (hb : ∀ o, b o ∈ S)
    (hbm : Measurable b) : Rule S Obs where
  toFun h := if h.length ≤ T then z else (h[h.length - 1 - T]?.map fun p ↦ b p.2).getD z
  mem' h := by
    split_ifs
    · exact hz
    · cases h[h.length - 1 - T]? with
      | none => exact hz
      | some p => exact hb _
  measurable' n := by
    simp only [List.length_ofFn]
    split_ifs with h
    · exact measurable_const
    · have h1 : n - 1 - T < n := by omega
      have h2 : (fun f : Fin n → A × Obs ↦
          ((List.ofFn f)[n - 1 - T]?.map fun p ↦ b p.2).getD z) =
          fun f ↦ b (f ⟨n - 1 - T, h1⟩).2 := by
        funext f
        rw [List.getElem?_eq_getElem (by simpa using h1)]
        simp
      rw [h2]
      exact hbm.comp (measurable_snd.comp (measurable_pi_apply _))

namespace RepeatedProblem

variable {D : RepeatedProblem S Ω Obs} {h : List (A × Obs)} {z : A} {hz : z ∈ S} {b : Obs → A}
  {hb : ∀ o, b o ∈ S} {hbm : Measurable b} {β : ℝ}

lemma getElem?_path_testOnce (ω : Ω) (n : ℕ) :
    (D.path (Rule.testOnce h.length z hz b hb hbm) ω h (n + 1))[n]? =
      some (z, D.see h.length z ω) := by
  induction n with
  | zero =>
    rw [path_succ, path_zero]
    simp [Rule.testOnce]
  | succ n ih => rw [path_succ, List.getElem?_cons_succ, ih]

/-- The discounted profit from the test on. -/
lemma payoff_testOnce (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ω : Ω) :
    D.payoff β (Rule.testOnce h.length z hz b hb hbm) h ω = D.profit h.length z ω +
      ∑' n, β ^ (n + 1) * D.profit (h.length + (n + 1)) (b (D.see h.length z ω)) ω := by
  rw [payoff, (summable_payoff hβ0 hβ1 _ h ω).tsum_eq_zero_add]
  congr 1
  · simp [laterProfit, Rule.testOnce]
  · refine tsum_congr fun n ↦ ?_
    have h1 : (Rule.testOnce h.length z hz b hb hbm)
        (D.path (Rule.testOnce h.length z hz b hb hbm) ω h (n + 1)) =
        b (D.see h.length z ω) := by
      change (if _ then _ else _) = _
      rw [length_path, ite_eq_right (by omega),
        show h.length + (n + 1) - 1 - h.length = n by omega, getElem?_path_testOnce]
      rfl
    rw [laterProfit, h1]

end RepeatedProblem

end testOnce

/-! ### A firm with its own variety -/

/-- Demand for the variety of a firm at asks between `k` and `abar`, which can depend on posted
prices in `Prices` and on the economy in `Θ`, and the capacity of the firm. In the paper, the
capacity is one unit. -/
structure Variety (Prices Θ : Type*) where
  /-- The value of an unsold unit. -/
  k : ℝ
  /-- The highest feasible ask. -/
  abar : ℝ
  /-- The number of units that the firm can sell in a period. -/
  cap : ℝ
  /-- Demand at the ask `y`. -/
  demand : ℝ → Prices → Θ → ℝ
  cap_pos : 0 < cap
  k_lt : k < abar
  pos : ∀ y ∈ Icc k abar, ∀ P θ, 0 < demand y P θ
  continuousOn : ∀ P θ, ContinuousOn (fun y ↦ demand y P θ) (Icc k abar)
  strictAntiOn : ∀ P θ, StrictAntiOn (fun y ↦ demand y P θ) (Icc k abar)

namespace Variety

variable {Prices Θ : Type*} (F : Variety Prices Θ)

/-- Sales at the ask `y`. -/
def sales (y : ℝ) (P : Prices) (θ : Θ) : ℝ := min (F.demand y P θ) F.cap

/-- The profit at the ask `y`, `π(y; P, θ)` in the paper. -/
def profit (y : ℝ) (P : Prices) (θ : Θ) : ℝ := (y - F.k) * F.sales y P θ

/-- If demand is below the capacity, sales are equal to demand. -/
lemma sales_eq {y : ℝ} {P : Prices} {θ : Θ} (h : F.demand y P θ ≤ F.cap) :
    F.sales y P θ = F.demand y P θ := min_eq_left h

lemma continuousOn_sales (P : Prices) (θ : Θ) :
    ContinuousOn (fun y ↦ F.sales y P θ) (Icc F.k F.abar) :=
  (F.continuousOn P θ).inf continuousOn_const

lemma continuousOn_profit (P : Prices) (θ : Θ) :
    ContinuousOn (fun y ↦ F.profit y P θ) (Icc F.k F.abar) :=
  (continuousOn_id.sub continuousOn_const).mul (F.continuousOn_sales P θ)

/-- The feasible ask that is closest to `y`. Only feasible asks matter below. -/
def clamp (y : ℝ) : ℝ := max F.k (min y F.abar)

lemma clamp_mem (y : ℝ) : F.clamp y ∈ Icc F.k F.abar :=
  ⟨le_max_left _ _, max_le F.k_lt.le (min_le_right _ _)⟩

lemma clamp_eq {y : ℝ} (hy : y ∈ Icc F.k F.abar) : F.clamp y = y := by
  unfold clamp; rw [min_eq_left hy.2, max_eq_right hy.1]

lemma continuous_clamp : Continuous F.clamp := by unfold clamp; fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  [MeasurableSpace Prices]

/-- The problem of the firm. There are finitely many states of the world. In the state `ω`, posted
prices are `P 0 ω, P 1 ω, …`, and the economy is `θ ω` in every period. The firm sees posted prices
and its sales. -/
def problem (P : ℕ → Ω → Prices) (θ : Ω → Θ) :
    RepeatedProblem (Icc F.k F.abar) Ω (Prices × ℝ) where
  see t y ω := (P t ω, F.sales (F.clamp y) (P t ω) (θ ω))
  profit t y ω := F.profit (F.clamp y) (P t ω) (θ ω)
  low := 0
  spread := (F.abar - F.k) * F.cap
  measurable_see t := by
    refine measurable_from_prod_countable_left fun ω ↦ ?_
    have h : Measurable fun y ↦ F.sales (F.clamp y) (P t ω) (θ ω) :=
      ((F.continuousOn_sales (P t ω) (θ ω)).comp_continuous F.continuous_clamp
        F.clamp_mem).measurable
    exact (measurable_const (a := P t ω)).prodMk h
  measurable_profit' t := by
    refine measurable_from_prod_countable_left fun ω ↦ ?_
    exact ((F.continuousOn_profit (P t ω) (θ ω)).comp_continuous F.continuous_clamp
      F.clamp_mem).measurable
  low_le' t y hy ω := by
    have h := F.clamp_mem y
    exact mul_nonneg (sub_nonneg.2 h.1) (le_min (F.pos _ h _ _).le F.cap_pos.le)
  le_high' t y hy ω := by
    have h := F.clamp_mem y
    rw [zero_add]
    exact mul_le_mul (by linarith [h.2]) (min_le_right _ _)
      (le_min (F.pos _ h _ _).le F.cap_pos.le) (by linarith [F.k_lt])

variable {F} {P : ℕ → Ω → Prices} {θ : Ω → Θ}

lemma see_apply {y : ℝ} (hy : y ∈ Icc F.k F.abar) (t : ℕ) (ω : Ω) :
    (F.problem P θ).see t y ω = (P t ω, F.sales y (P t ω) (θ ω)) := by
  change (P t ω, F.sales (F.clamp y) (P t ω) (θ ω)) = _; rw [F.clamp_eq hy]

lemma profit_apply {y : ℝ} (hy : y ∈ Icc F.k F.abar) (t : ℕ) (ω : Ω) :
    (F.problem P θ).profit t y ω = F.profit y (P t ω) (θ ω) := by
  change F.profit (F.clamp y) (P t ω) (θ ω) = _; rw [F.clamp_eq hy]

variable {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Rule (Icc F.k F.abar) (Prices × ℝ)}

omit [IsProbabilityMeasure μ] in
/-- Once the set of possible states stops shrinking, each surviving state gives the same fixed
posted prices, ask and sales in all subsequent periods. -/
lemma exists_settled {ω₀ : Ω} (hω₀ : μ {ω₀} ≠ 0) {p : Prices} {a : ℝ}
    (hs : ∀ᶠ t in atTop, P t ω₀ = p ∧ φ ((F.problem P θ).hist φ ω₀ t) = a) :
    ∃ h : List (ℝ × (Prices × ℝ)), μ ((F.problem P θ).event φ h) ≠ 0 ∧
      ω₀ ∈ (F.problem P θ).event φ h ∧ ∀ ω ∈ (F.problem P θ).event φ h, ∀ n,
        P (h.length + n) ω = p ∧ φ ((F.problem P θ).path φ ω h n) = a ∧
          F.sales a p (θ ω) = F.sales a p (θ ω₀) := by
  set D := F.problem P θ with hD
  obtain ⟨T, hT⟩ := eventually_atTop.1 hs
  have hmem : ∀ t ω, ω ∈ D.event φ (D.hist φ ω₀ t) ↔ D.hist φ ω t = D.hist φ ω₀ t := fun t ω ↦ by
    change D.hist φ ω (D.hist φ ω₀ t).length = _ ↔ _; rw [RepeatedProblem.length_hist]
  have hanti : ∀ s t, s ≤ t → ∀ ω, D.hist φ ω t = D.hist φ ω₀ t → D.hist φ ω s = D.hist φ ω₀ s := by
    intro s t hst ω h
    have h1 := RepeatedProblem.hist_suffix (D := D) φ ω hst
    have h2 := RepeatedProblem.hist_suffix (D := D) φ ω₀ hst
    rw [h] at h1
    exact List.IsSuffix.eq_of_length_le
      ((List.suffix_or_suffix_of_suffix h1 h2).elim id fun h3 ↦ (h3.eq_of_length (by simp)) ▸
        List.suffix_rfl) (by simp)
  obtain ⟨T', hT'⟩ := WellFoundedGT.monotone_chain_condition (α := (Set Ω)ᵒᵈ)
    ⟨fun t ↦ OrderDual.toDual {ω | D.hist φ ω t = D.hist φ ω₀ t},
      fun s t hst ω hω ↦ hanti s t hst ω hω⟩
  set N := max T T' with hN
  have hstay : ∀ ω, D.hist φ ω N = D.hist φ ω₀ N → ∀ t ≥ N, D.hist φ ω t = D.hist φ ω₀ t := by
    intro ω h t ht
    have h1 := OrderDual.toDual.injective (hT' N (le_max_right _ _))
    have h2 := OrderDual.toDual.injective (hT' t ((le_max_right _ _).trans ht))
    have h3 : ω ∈ {ω | D.hist φ ω N = D.hist φ ω₀ N} := h
    rw [← h1, h2] at h3
    exact h3
  have h0 : ω₀ ∈ D.event φ (D.hist φ ω₀ N) := (hmem N ω₀).2 rfl
  refine ⟨D.hist φ ω₀ N, fun h ↦ hω₀ (measure_mono_null (singleton_subset_iff.2 h0) h), h0,
    fun ω hω n ↦ ?_⟩
  have h1 := (hmem N ω).1 hω
  have h2 : D.path φ ω (D.hist φ ω₀ N) n = D.hist φ ω₀ (N + n) := by
    rw [← hstay ω h1 (N + n) (by omega), ← h1, RepeatedProblem.hist, RepeatedProblem.hist,
      RepeatedProblem.path_add]
  have h3 : ∀ t ≥ N, P t ω = p ∧ F.sales a p (θ ω) = F.sales a p (θ ω₀) := by
    intro t ht
    have h4 := hstay ω h1 (t + 1) (by omega)
    obtain ⟨h5, h6⟩ := hT t ((le_max_left _ _).trans ht)
    rw [RepeatedProblem.hist_succ, RepeatedProblem.hist_succ, hstay ω h1 t ht, h6] at h4
    have h7 := congrArg Prod.snd (List.cons.inj h4).1
    have ha : a ∈ Icc F.k F.abar := h6 ▸ φ.mem _
    dsimp only at h7
    rw [see_apply ha, see_apply ha, h5, Prod.mk.injEq] at h7
    exact ⟨h7.1, by rw [← h7.2, h7.1]⟩
  rw [RepeatedProblem.length_hist, h2]
  exact ⟨(h3 _ (by omega)).1, (hT _ (by omega)).2, (h3 N le_rfl).2⟩

/-- What an optimal rule implies for a test. After the history `h`, in all states that remain,
posted prices are `p` and the rule asks `a` in every period. The gain from using the result of a
test is at most its cost. -/
lemma gain_le_cost (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (F.problem P θ).IsOptimal μ β φ)
    {h : List (ℝ × (Prices × ℝ))} (hh : μ ((F.problem P θ).event φ h) ≠ 0) {p : Prices} {a : ℝ}
    (hs : ∀ ω ∈ (F.problem P θ).event φ h, ∀ n, P (h.length + n) ω = p ∧
      φ ((F.problem P θ).path φ ω h n) = a)
    {z : ℝ} (hz : z ∈ Icc F.k F.abar) {b : Prices × ℝ → ℝ} (hb : ∀ o, b o ∈ Icc F.k F.abar)
    (hbm : Measurable b) :
    β / (1 - β) * ∫ ω, (F.profit (b (p, F.sales z p (θ ω))) p (θ ω) - F.profit a p (θ ω))
        ∂μ[|(F.problem P θ).event φ h] ≤
      ∫ ω, (F.profit a p (θ ω) - F.profit z p (θ ω)) ∂μ[|(F.problem P θ).event φ h] := by
  set D := F.problem P θ with hD
  set E := D.event φ h with hE
  have hE' : MeasurableSet E := E.toFinite.measurableSet
  have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hh
  have hβ : 0 < 1 - β := by linarith
  have h1 := hφ h hh (Rule.testOnce h.length z hz b hb hbm)
  unfold RepeatedProblem.value at h1
  rw [← hE] at h1
  have h2 : ∀ᵐ ω ∂μ[|E], D.payoff β φ h ω = (1 - β)⁻¹ * F.profit a p (θ ω) := by
    filter_upwards [ae_cond_mem hE'] with ω hω
    rw [RepeatedProblem.payoff, ← tsum_geometric_of_lt_one hβ0 hβ1, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨h3, h4⟩ := hs ω hω n
    have ha : a ∈ Icc F.k F.abar := h4 ▸ φ.mem _
    rw [RepeatedProblem.laterProfit, h4, profit_apply ha, h3]
  have h3 : ∀ᵐ ω ∂μ[|E], D.payoff β (Rule.testOnce h.length z hz b hb hbm) h ω =
      F.profit z p (θ ω) + β * (1 - β)⁻¹ * F.profit (b (p, F.sales z p (θ ω))) p (θ ω) := by
    filter_upwards [ae_cond_mem hE'] with ω hω
    have h4 : ∀ n, P (h.length + n) ω = p := fun n ↦ (hs ω hω n).1
    have h5 : P h.length ω = p := h4 0
    rw [RepeatedProblem.payoff_testOnce hβ0 hβ1, profit_apply hz, see_apply hz, h5,
      ← tsum_geometric_of_lt_one hβ0 hβ1, ← tsum_mul_left, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [profit_apply (hb _), h4 (n + 1), pow_succ']
  rw [integral_congr_ae h2, integral_congr_ae h3, integral_add .of_finite .of_finite,
    integral_const_mul, integral_const_mul] at h1
  rw [integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite, mul_sub]
  have h4 : (1 - β)⁻¹ = 1 + β * (1 - β)⁻¹ := by field_simp; ring
  rw [div_eq_mul_inv]
  linear_combination h1 + (∫ ω, F.profit a p (θ ω) ∂μ[|E]) * h4

omit [MeasurableSpace Prices] in
/-- The expected cost of a test tends to zero with its size. -/
lemma tendsto_cost {ν : Measure Ω} [IsFiniteMeasure ν] {p : Prices} {a : ℝ}
    (ha : a ∈ Ico F.k F.abar) : Tendsto (fun z ↦ ∫ ω, (F.profit a p (θ ω) - F.profit z p (θ ω)) ∂ν)
      (𝓝[>] a) (𝓝 0) := by
  cases nonempty_fintype Ω
  have h1 : ∀ ω, Tendsto (fun z ↦ ν.real {ω} • (F.profit a p (θ ω) - F.profit z p (θ ω))) (𝓝[>] a)
      (𝓝 (ν.real {ω} • (F.profit a p (θ ω) - F.profit a p (θ ω)))) := fun ω ↦ by
    have h2 := F.continuousOn_profit p (θ ω) a ⟨ha.1, ha.2.le⟩
    have h3 : Tendsto (fun z ↦ F.profit z p (θ ω)) (𝓝[>] a) (𝓝 (F.profit a p (θ ω))) :=
      h2.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ha))
    exact (tendsto_const_nhds.sub h3).const_smul _
  have h2 := tendsto_finsetSum Finset.univ fun ω _ ↦ h1 ω
  simp only [sub_self, smul_zero, Finset.sum_const_zero] at h2
  exact h2.congr fun z ↦ (integral_fintype .of_finite).symm

/-- Among finitely many continuous functions on an interval, there is a point at which any two of
them differ unless they agree on some smaller interval. -/
lemma exists_distinguishing {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {l u : ℝ} (hlu : l < u)
    (hc : ∀ i, ContinuousOn (f i) (Ioo l u)) :
    ∃ y ∈ Ioo l u, ∀ i j, f i y = f j y →
      ∃ l' u', l' < u' ∧ Ioo l' u' ⊆ Ioo l u ∧ EqOn (f i) (f j) (Ioo l' u') := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset (ι × ι), ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ioo l u ∧
      ∀ q ∈ s, ∀ y ∈ V, f q.1 y = f q.2 y →
        ∃ l' u', l' < u' ∧ Ioo l' u' ⊆ Ioo l u ∧ EqOn (f q.1) (f q.2) (Ioo l' u') := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Ioo l u, isOpen_Ioo, nonempty_Ioo.2 hlu, Subset.rfl, by simp⟩
    | insert q s _ ih =>
      obtain ⟨V, hV, ⟨y₀, hy₀⟩, hVs, h⟩ := ih
      by_cases hq : ∃ l' u', l' < u' ∧ Ioo l' u' ⊆ Ioo l u ∧ EqOn (f q.1) (f q.2) (Ioo l' u')
      · refine ⟨V, hV, ⟨y₀, hy₀⟩, hVs, fun q' hq' y hy hyq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq' with rfl | h1
        exacts [hq, h q' h1 y hy hyq]
      · obtain ⟨l', u', h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds hy₀)
        have h3 : ¬ EqOn (f q.1) (f q.2) (Ioo l' u') := fun h4 ↦
          hq ⟨l', u', h1.1.trans h1.2, h2.trans hVs, h4⟩
        simp only [EqOn, not_forall] at h3
        obtain ⟨y₁, hy₁, h4⟩ := h3
        refine ⟨V ∩ {y | f q.1 y - f q.2 y ≠ 0}, ?_, ⟨y₁, h2 hy₁, sub_ne_zero.2 h4⟩,
          inter_subset_left.trans hVs, fun q' hq' y hy hyq ↦ ?_⟩
        · exact (((hc q.1).sub (hc q.2)).mono hVs).isOpen_inter_preimage hV isOpen_ne
        · rcases Finset.mem_insert.1 hq' with rfl | h1
          · exact absurd (sub_eq_zero.2 hyq) hy.2
          · exact h q' h1 y hy.1 hyq
  obtain ⟨V, -, ⟨y, hy⟩, hVs, h⟩ := key Finset.univ
  exact ⟨y, hVs hy, fun i j hij ↦ h (i, j) (Finset.mem_univ _) y hy hij⟩

/-- **Proposition OA.2.** Fix an optimal rule with `0 < β < 1` and a finite prior giving positive
mass to the realised path. At fixed prices, any open interval of demand observations identifies
the curve among the possible permanent states. If the price profile stabilises and the rule
eventually chooses a fixed interior ask, that ask maximises realised one-period profit. -/
theorem isMaxOn_of_settled (hβ0 : 0 < β) (hβ1 : β < 1) (hφ : (F.problem P θ).IsOptimal μ β φ)
    (hagree : ∀ ω ω', μ {ω} ≠ 0 → μ {ω'} ≠ 0 → ∀ p l u, l < u → Ioo l u ⊆ Icc F.k F.abar →
      EqOn (fun y ↦ F.demand y p (θ ω)) (fun y ↦ F.demand y p (θ ω')) (Ioo l u) →
      EqOn (fun y ↦ F.demand y p (θ ω)) (fun y ↦ F.demand y p (θ ω')) (Icc F.k F.abar))
    {ω₀ : Ω} (hω₀ : μ {ω₀} ≠ 0) {p : Prices} {a : ℝ} (ha : a ∈ Ioo F.k F.abar)
    (hs : ∀ᶠ t in atTop, P t ω₀ = p ∧ φ ((F.problem P θ).hist φ ω₀ t) = a) :
    IsMaxOn (fun y ↦ F.profit y p (θ ω₀)) (Icc F.k F.abar) a := by
  classical
  obtain ⟨h, hh, h0, hset⟩ := exists_settled hω₀ hs
  have hs' := fun ω hω n ↦ (⟨(hset ω hω n).1, (hset ω hω n).2.1⟩ : _ ∧ _)
  have hsame : ∀ ω ∈ (F.problem P θ).event φ h, F.sales a p (θ ω) = F.sales a p (θ ω₀) :=
    fun ω hω ↦ (hset ω hω 0).2.2
  have hgain := fun z hz b hb hbm ↦ gain_le_cost (z := z) (b := b) hβ0.le hβ1 hφ hh hs' hz hb hbm
  set E := (F.problem P θ).event φ h with hE
  have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hh
  have hβ : 0 < β / (1 - β) := div_pos hβ0 (sub_pos.2 hβ1)
  have haI : a ∈ Icc F.k F.abar := ⟨ha.1.le, ha.2.le⟩
  have hcost := tendsto_cost (F := F) (θ := θ) (ν := μ[|E]) (p := p) ⟨ha.1.le, ha.2⟩
  -- the states that remain possible
  set R : Set Ω := {ω | ω ∈ E ∧ μ {ω} ≠ 0} with hR
  have hRν : ∀ ω ∈ R, 0 < (μ[|E]).real {ω} := fun ω hω ↦ by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [cond_apply E.toFinite.measurableSet, inter_eq_self_of_subset_right
      (singleton_subset_iff.2 hω.1)]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hω.2
  have hRae : ∀ᵐ ω ∂μ[|E], ω ∈ R := by
    filter_upwards [ae_cond_mem E.toFinite.measurableSet,
      cond_absolutelyContinuous.ae_le (ae_iff_of_countable.2 fun ω hω ↦ hω)] with ω h1 h2
    exact ⟨h1, h2⟩
  -- a gain that does not vanish with the size of the test is impossible
  have hno : ∀ G : ℝ, 0 < G → ¬ ∃ᶠ z in 𝓝[>] a, z ∈ Icc F.k F.abar ∧ ∃ b : ℝ → ℝ,
      (∀ s, b s ∈ Icc F.k F.abar) ∧ Measurable b ∧
        G ≤ ∫ ω, (F.profit (b (F.sales z p (θ ω))) p (θ ω) - F.profit a p (θ ω)) ∂μ[|E] := by
    intro G hG hf
    have h1 : ∃ᶠ z in 𝓝[>] a, β / (1 - β) * G ≤
        ∫ ω, (F.profit a p (θ ω) - F.profit z p (θ ω)) ∂μ[|E] := by
      refine hf.mono fun z ⟨hz, b, hb, hbm, hGb⟩ ↦ ?_
      exact (mul_le_mul_of_nonneg_left hGb hβ.le).trans
        (hgain z hz (fun o ↦ b o.2) (fun o ↦ hb _) (hbm.comp measurable_snd))
    have h2 := ge_of_tendsto_of_frequently hcost h1
    exact absurd h2 (not_le.2 (mul_pos hβ hG))
  -- the gain is at least what it is in one state, if it is nowhere negative
  have hone : ∀ {f : Ω → ℝ}, (∀ ω ∈ R, 0 ≤ f ω) → ∀ ω ∈ R,
      (μ[|E]).real {ω} * f ω ≤ ∫ ω, f ω ∂μ[|E] := by
    intro f hf ω hω
    have h1 : ∫ ω', ({ω} : Set Ω).indicator f ω' ∂μ[|E] ≤ ∫ ω, f ω ∂μ[|E] := by
      refine integral_mono_ae .of_finite .of_finite ?_
      filter_upwards [hRae] with ω' h2
      exact indicator_le_self' (fun _ _ ↦ hf ω' h2) ω'
    rwa [integral_indicator (measurableSet_singleton ω), integral_singleton, smul_eq_mul] at h1
  by_cases hcase : ∃ ω₁ ∈ R, F.cap < F.demand a p (θ ω₁)
  · -- the capacity binds in some state: test whether the ask can be raised by a fixed amount
    exfalso
    obtain ⟨ω₁, hω₁, hcap⟩ := hcase
    have h1 : ∀ ω ∈ E, F.sales a p (θ ω) = F.cap := fun ω hω ↦ by
      rw [hsame ω hω, ← hsame ω₁ hω₁.1]; exact min_eq_right hcap.le
    have h2 : ∀ᶠ y in 𝓝[>] a, y < F.abar ∧
        ∀ ω, F.cap < F.demand a p (θ ω) → F.cap ≤ F.demand y p (θ ω) := by
      refine (show ∀ᶠ y in 𝓝[>] a, y < F.abar from mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds ha.2)).and (eventually_all.2 fun ω ↦ ?_)
      by_cases h3 : F.cap < F.demand a p (θ ω)
      · have h4 : Tendsto (fun y ↦ F.demand y p (θ ω)) (𝓝[>] a) (𝓝 (F.demand a p (θ ω))) :=
          (F.continuousOn p (θ ω) a haI).mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨ha.1.le, ha.2⟩))
        exact (h4.eventually_const_lt h3).mono fun y hy _ ↦ hy.le
      · exact Eventually.of_forall fun y h4 ↦ absurd h4 h3
    obtain ⟨y₁, ⟨hy₁, hy⟩, hay⟩ := (h2.and self_mem_nhdsWithin).exists
    have hay : a < y₁ := hay
    have hyI : y₁ ∈ Icc F.k F.abar := ⟨ha.1.le.trans hay.le, hy₁.le⟩
    refine hno ((μ[|E]).real {ω₁} * ((y₁ - a) * F.cap))
      (mul_pos (hRν ω₁ hω₁) (mul_pos (sub_pos.2 hay) F.cap_pos)) (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hay] with z hz
    have hzI : z ∈ Icc F.k F.abar := ⟨ha.1.le.trans hz.1.le, hz.2.le.trans hy₁.le⟩
    refine ⟨hzI, fun s ↦ if s = F.cap then y₁ else a, fun s ↦ ?_,
      Measurable.ite (measurableSet_singleton _) measurable_const measurable_const, ?_⟩
    · dsimp only; split_ifs; exacts [hyI, haI]
    have h3 : ∀ ω ∈ E, F.cap < F.demand a p (θ ω) →
        F.profit (if F.sales z p (θ ω) = F.cap then y₁ else a) p (θ ω) - F.profit a p (θ ω) =
          (y₁ - a) * F.cap := by
      intro ω hω h4
      have h5 := hy ω h4
      have h6 : F.sales z p (θ ω) = F.cap :=
        min_eq_right (h5.trans (F.strictAntiOn p (θ ω) hzI hyI hz.2).le)
      rw [ite_eq_left h6, profit, profit, h1 ω hω, sales, min_eq_right h5]
      ring
    have h4 : ∀ ω ∈ R, 0 ≤ F.profit (if F.sales z p (θ ω) = F.cap then y₁ else a) p (θ ω) -
        F.profit a p (θ ω) := by
      intro ω hω
      by_cases h5 : F.cap < F.demand a p (θ ω)
      · rw [h3 ω hω.1 h5]; exact (mul_pos (sub_pos.2 hay) F.cap_pos).le
      · have h6 : F.demand z p (θ ω) < F.cap :=
          (F.strictAntiOn p (θ ω) haI hzI hz.1).trans_le (not_lt.1 h5)
        have h7 : F.sales z p (θ ω) ≠ F.cap := ((min_le_left _ _).trans_lt h6).ne
        rw [ite_eq_right h7, sub_self]
    have h5 := hone h4 ω₁ hω₁
    rwa [h3 ω₁ hω₁.1 hcap] at h5
  · -- the capacity does not bind: a small test shows the demand function
    have hcase' : ∀ ω ∈ R, F.demand a p (θ ω) ≤ F.cap := fun ω hω ↦
      not_lt.1 fun h1 ↦ hcase ⟨ω, hω, h1⟩
    intro y hy
    change F.profit y p (θ ω₀) ≤ F.profit a p (θ ω₀)
    by_contra hlt
    have hlt := not_le.1 hlt
    have hbest : ∀ ω, ∃ y ∈ Icc F.k F.abar,
        IsMaxOn (fun y ↦ F.profit y p (θ ω)) (Icc F.k F.abar) y := fun ω ↦
      isCompact_Icc.exists_isMaxOn ⟨a, haI⟩ (F.continuousOn_profit p (θ ω))
    choose best hbI hbM using hbest
    have hω₀R : ω₀ ∈ R := ⟨h0, hω₀⟩
    refine hno ((μ[|E]).real {ω₀} * (F.profit (best ω₀) p (θ ω₀) - F.profit a p (θ ω₀)))
      (mul_pos (hRν ω₀ hω₀R) (sub_pos.2 (hlt.trans_le (hbM ω₀ hy)))) ?_
    refine (nhdsGT_basis a).frequently_iff.2 fun u hu ↦ ?_
    have hsub : Ioo a (min u F.abar) ⊆ Icc F.k F.abar := fun x hx ↦
      ⟨ha.1.le.trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
    obtain ⟨z, hz, hdist⟩ := exists_distinguishing (ι := R)
      (f := fun ω y ↦ F.demand y p (θ ω)) (lt_min hu ha.2)
      fun ω ↦ (F.continuousOn p (θ ω)).mono hsub
    have hzI := hsub hz
    have hsz : ∀ ω ∈ R, F.sales z p (θ ω) = F.demand z p (θ ω) := fun ω hω ↦
      F.sales_eq ((F.strictAntiOn p (θ ω) haI hzI hz.1).le.trans (hcase' ω hω))
    refine ⟨z, ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩, hzI,
      fun s ↦ if hs : ∃ ω ∈ R, F.sales z p (θ ω) = s then best hs.choose else a, fun s ↦ ?_, ?_, ?_⟩
    · dsimp only; split_ifs; exacts [hbI _, haI]
    · refine (measurable_const (a := a)).measurable_of_countable_ne
        ((finite_range fun ω ↦ F.sales z p (θ ω)).countable.mono fun s hs ↦ ?_)
      by_contra hcon
      refine hs ?_
      rw [dite_eq_right]
      rintro ⟨ω, -, rfl⟩
      exact hcon ⟨ω, rfl⟩
    · -- the action after the test is the best one
      have h1 : ∀ ω ∈ R, F.profit (if hs : ∃ ω' ∈ R, F.sales z p (θ ω') = F.sales z p (θ ω) then
          best hs.choose else a) p (θ ω) = F.profit (best ω) p (θ ω) := by
        intro ω hω
        have h2 : ∃ ω' ∈ R, F.sales z p (θ ω') = F.sales z p (θ ω) := ⟨ω, hω, rfl⟩
        rw [dite_eq_left h2]
        obtain ⟨h3, h4⟩ := h2.choose_spec
        set ω' := h2.choose
        rw [hsz ω' h3, hsz ω hω] at h4
        obtain ⟨l', u', h5, h6, h7⟩ := hdist ⟨ω', h3⟩ ⟨ω, hω⟩ h4
        have h8 := hagree ω' ω h3.2 hω.2 p l' u' h5 (h6.trans hsub) h7
        have h9 : ∀ y ∈ Icc F.k F.abar, F.profit y p (θ ω') = F.profit y p (θ ω) := fun y hy ↦ by
          have h10 : F.demand y p (θ ω') = F.demand y p (θ ω) := h8 hy
          rw [profit, profit, sales, sales, h10]
        refine le_antisymm (hbM ω (hbI ω')) ?_
        rw [← h9 _ (hbI ω), ← h9 _ (hbI ω')]
        exact hbM ω' (hbI ω)
      have h2 := hone (f := fun ω ↦ F.profit (if hs : ∃ ω' ∈ R,
        F.sales z p (θ ω') = F.sales z p (θ ω) then best hs.choose else a) p (θ ω) -
          F.profit a p (θ ω)) (fun ω hω ↦ by
            rw [h1 ω hω]; exact sub_nonneg.2 (hbM ω haI)) ω₀ hω₀R
      rwa [h1 ω₀ hω₀R] at h2

end Variety

end PostedPrices
