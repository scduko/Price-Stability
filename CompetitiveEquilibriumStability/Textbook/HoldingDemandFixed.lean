/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Boxes
public import CompetitiveEquilibriumStability.DiffusePriors.Digits
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
public import CompetitiveEquilibriumStability.Textbook.Adjustment

/-!
# Holding demand fixed (a footnote in Section 6)

An example with one good shows the difference between clearing the market against lagged demand
and computing the conditional clearing prices of Section 4.5. A number `θ` is drawn once from the
uniform distribution on `(2, 3)`. If `p` is the mean ask, the clearing price is
`max {1, min {2, θ - p}}`.

* `cu_iterate`: if firms clear the market at last period's demand and start from the price `1`,
  prices alternate between `1` and `θ - 1`;
* `boxes_one`: the price `θ / 2` is the only one that clears the market if all firms ask it, and the
  boxes of Theorem 5 contain only this price after one round;
* `tendsto_of_isNash` gives almost sure convergence to `θ / 2` under (C) for `0 < β < 1`
  in every Nash equilibrium with identical asks within each period.
* `exists_equilibrium`: there is such an equilibrium. All firms ask `1` in period `0` and `θ / 2`
  afterwards.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace HoldingDemandFixed

/-- The market: one good with `k = 0`, asks in `[0,2]`, and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 (by norm_num)

/-- The number `θ`, written as `2 + u` with `u ∈ (0,1)`. -/
def value (u : OpenUnit) : ℝ := 2 + (u : ℝ)

lemma value_mem (u : OpenUnit) : 2 < value u ∧ value u < 3 := by
  have := u.2
  unfold value; constructor <;> linarith [this.1, this.2]

/-- Clearing prices as a function of the mean ask. -/
def clear (p : Unit → ℝ) (u : OpenUnit) (_ : Unit) : ℝ := max 1 (min 2 (value u - p ()))

lemma mem_A {p : Unit → ℝ} : p ∈ market.A ↔ 0 ≤ p () ∧ p () ≤ 2 :=
  ⟨fun h ↦ h (), fun h _ ↦ h⟩

lemma clear_mem (p : Unit → ℝ) (u : OpenUnit) (j : Unit) : 1 ≤ clear p u j ∧ clear p u j ≤ 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clear_of_mem {p : Unit → ℝ} {u : OpenUnit} (h1 : 1 ≤ value u - p ()) (h2 : value u - p () ≤ 2)
    (j : Unit) : clear p u j = value u - p () := by
  rw [clear, min_eq_right h2, max_eq_right h1]

lemma feasible : market.Feasible clear := fun p _ u j ↦ by
  change 0 + 1 ≤ _ ∧ _ ≤ (2 : ℝ)
  rw [zero_add]; exact clear_mem p u j

/-- The economies of the example. -/
def economy : Economy market OpenUnit := meanEconomy market clear feasible

lemma cu_eq {p : Unit → ℝ} (hp : p ∈ market.A) (u : OpenUnit) : economy.cu p u = clear p u :=
  cu_meanEconomy hp u

/-! ### Clearing the market at last period's demand -/

lemma price_mem {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2) : (fun _ : Unit ↦ y) ∈ market.A :=
  mem_A.2 ⟨h0, h2⟩

lemma cu_one (u : OpenUnit) : economy.cu (fun _ ↦ 1) u = fun _ ↦ value u - 1 := by
  have := value_mem u
  rw [cu_eq (price_mem zero_le_one (by norm_num))]
  exact funext fun j ↦ clear_of_mem (by linarith [this.1]) (by linarith [this.2]) j

lemma cu_sub_one (u : OpenUnit) : economy.cu (fun _ ↦ value u - 1) u = fun _ ↦ 1 := by
  have := value_mem u
  rw [cu_eq (price_mem (by linarith [this.1]) (by linarith [this.2]))]
  exact funext fun j ↦ (clear_of_mem (by ring_nf; rfl) (by ring_nf; norm_num) j).trans (by ring)

/-- **Holding demand fixed.** If firms clear the market at last period's demand and start from the
price `1`, prices alternate between `1` and `θ - 1`. -/
theorem cu_iterate (u : OpenUnit) (n : ℕ) :
    (fun p ↦ economy.cu p u)^[n] (fun _ ↦ 1) = fun _ ↦ if Even n then 1 else value u - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : Even n
    · simp only [h, ite_true, Nat.even_add_one, not_true_eq_false, ite_false]; exact cu_one u
    · simp only [h, ite_false, Nat.even_add_one, not_false_eq_true, ite_true]; exact cu_sub_one u

/-- The same for the process of Proposition 4: if all firms ask `1` in period `0`, prices are
uniform in every period and alternate between `1` and `θ - 1`. -/
theorem posted_eq {u : OpenUnit} {a : ℕ → market.Asks} (h : economy.IsAdjustmentPath (fun _ ↦ u) a)
    (h0 : (a 0).posted = market.uni fun _ ↦ 1) (t : ℕ) :
    (a t).posted = market.uni fun _ ↦ if Even t then 1 else value u - 1 := by
  cases t with
  | zero => simpa using h0
  | succ t =>
    have h1 : (fun j ↦ economy.c j (a 0).posted u) = economy.cu (fun _ ↦ 1) u := by
      funext j; rw [h0]; rfl
    rw [h.posted_eq t, h1, ← cu_iterate u (t + 1), Function.iterate_succ_apply]

/-- So prices do not converge. -/
theorem not_tendsto {u : OpenUnit} {a : ℕ → market.Asks}
    (h : economy.IsAdjustmentPath (fun _ ↦ u) a)
    (h0 : (a 0).posted = market.uni fun _ ↦ 1) (P : market.Posted) :
    ¬ Tendsto (fun t ↦ (a t).posted) atTop (𝓝 P) := by
  intro hP
  have h1 := hP.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  have h2 :=
    (tendsto_add_atTop_iff_nat 1).2 hP |>.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  have e1 : (fun t ↦ (a t).posted) ∘ (fun n : ℕ ↦ 2 * id n) = fun _ ↦ market.uni fun _ ↦ 1 := by
    funext n; simp [posted_eq h h0]
  have e2 : (fun t ↦ (a (t + 1)).posted) ∘ (fun n : ℕ ↦ 2 * id n) =
      fun _ ↦ market.uni fun _ ↦ value u - 1 := by
    funext n
    have : ¬ Even (2 * id n + 1) := by simp
    simp only [Function.comp_apply, posted_eq h h0, this, ite_false]
  rw [e1] at h1; rw [e2] at h2
  have h3 := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)
  have hv := value_mem u
  have h4 := congrArg market.means h3
  rw [Market.means_uni (price_mem zero_le_one (by norm_num)),
    Market.means_uni (price_mem (by linarith [hv.1]) (by linarith [hv.2]))] at h4
  linarith [congrFun h4 (), hv.1]

/-! ### Conditional clearing prices -/

/-- The only price that clears the market if all firms ask it. -/
def target (u : OpenUnit) (_ : Unit) : ℝ := value u / 2

lemma target_mem (u : OpenUnit) : target u ∈ market.A := by
  have := value_mem u
  exact price_mem (y := value u / 2) (by linarith [this.1]) (by linarith [this.2])

lemma clear_eq_iff (u : OpenUnit) {y : ℝ} : clear (fun _ ↦ y) u () = y ↔ y = value u / 2 := by
  have hv := value_mem u
  constructor
  · intro h
    unfold clear at h
    dsimp only at h
    rcases le_total (value u - y) 2 with h2 | h2
    · rw [min_eq_right h2] at h
      rcases le_total 1 (value u - y) with h1 | h1
      · rw [max_eq_right h1] at h; linarith
      · rw [max_eq_left h1] at h; linarith [hv.1]
    · rw [min_eq_left h2, max_eq_right (by norm_num)] at h; linarith [hv.2]
  · rintro rfl
    rw [clear_of_mem (by linarith [hv.1]) (by linarith [hv.2])]
    ring

lemma isRoot (u : OpenUnit) : economy.IsRoot u fun _ ↦ target u := fun p hp j ↦ by
  refine ⟨target_mem u j, fun y hy ↦ ?_⟩
  have e : Function.update p j y = fun _ ↦ y := funext fun l ↦ by
    cases l; cases j; exact Function.update_self ..
  rw [cu_eq (Economy.update_mem_A hp hy), e]
  exact clear_eq_iff u

/-- One round leaves only the price `θ / 2`. -/
theorem boxes_one (u : OpenUnit) : Economy.boxes market (fun _ ↦ target u) 1 = {target u} := by
  refine Subset.antisymm (fun p hp ↦ ?_) (singleton_subset_iff.2 fun j ↦ ?_)
  · rw [mem_singleton_iff]
    funext j
    obtain ⟨_, _, _, _, h1, h2⟩ := hp j
    exact le_antisymm h2 h1
  · exact ⟨target u, target_mem u, target u, target_mem u, le_rfl, le_rfl⟩

lemma continuous_clear' : Continuous fun z : (Unit → ℝ) × OpenUnit ↦ clear z.1 z.2 () := by
  unfold clear value
  fun_prop

lemma continuous_clear (u : OpenUnit) : Continuous fun p ↦ clear p u :=
  continuous_pi fun _ ↦ continuous_clear'.comp (continuous_id.prodMk continuous_const)

lemma continuousClearing (u : OpenUnit) : economy.ContinuousClearing u :=
  continuousClearing_meanEconomy (continuous_clear u)

lemma boxes_eq (u : OpenUnit) : ⋂ n, Economy.boxes market (fun _ ↦ target u) n = {target u} := by
  refine Subset.antisymm ((iInter_subset _ 1).trans (boxes_one u).subset)
    (singleton_subset_iff.2 (mem_iInter.2 fun n ↦ ?_))
  refine Economy.W_subset_boxes (isRoot u) n ?_
  exact ((isRoot u).mem_W_iff (target_mem u)).2 rfl

/-- The price `θ / 2` is the only competitive equilibrium. -/
theorem W_eq (u : OpenUnit) : economy.W u = {target u} :=
  (isRoot u).W_eq_of_boxes (continuousClearing u) (boxes_eq u)

lemma demandIdentified (j : Unit) : economy.DemandIdentified j :=
  Economy.demandIdentified_linear (s := 1) ⟨le_rfl, le_rfl⟩ fun P s _ hx ↦ by
    unfold economy
    rw [v_meanEconomy_apply j P s hx, c_meanEconomy]; rfl

/-- **Convergence under (C).** Let `0 < β < 1` and consider a Nash equilibrium in which almost
surely all sellers choose the same ask in each period. For any prior on paths and any extra
signal, almost surely if the parameter is eventually constant at `θ`, prices tend to `θ / 2`. -/
theorem tendsto_of_isNash {X : Unit → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)] {sig : ∀ j, market.Asks → OpenUnit → X j}
    {Λ : Measure (ℕ → OpenUnit)} [IsProbabilityMeasure Λ] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (market.good j) (market.Obs (X j) (ℝ × ℝ))}
    {a : (ℕ → OpenUnit) → ℕ → market.Asks} {p : (ℕ → OpenUnit) → ℕ → Unit → ℝ}
    (h : economy.IsNash ownC measurable_ownC sig Λ β φ a)
    (hp : ∀ᵐ θ ∂Λ, ∀ t j i, a θ t j i = p θ t j) :
    ∀ᵐ θ ∂Λ, ∀ u, (∀ᶠ t in atTop, θ t = u) → Tendsto (p θ) atTop (𝓝 (target u)) := by
  filter_upwards [(h.uniformPricing hβ1 (fun j ↦ Or.inr (demandIdentified j)) (Or.inl hβ0)
    hp).tendsto_of_boxes hβ0.le hβ1] with θ hθ u hu
  refine (hθ u hu ?_ _ (isRoot u) _ (boxes_eq u)).1
  exact (continuous_clear u).continuousOn.congr fun p hp ↦ cu_eq hp u

/-! ### The equilibrium -/

/-- Firms ask `1` in period `0` and infer `θ / 2` from the unmet demand `θ - 2`. -/
def plan : Plan market where
  p0 _ := 1
  p0_mem := price_mem zero_le_one (by norm_num)
  F _ _ q := min 2 (max 0 ((q + 2) / 2))
  F_mem _ _ q := ⟨le_min (show (0 : ℝ) ≤ 2 by norm_num) (le_max_left _ _), min_le_left _ _⟩
  measurable_F _ _ := by fun_prop

/-- In period `0`, a firm turns away `θ - 2` customers. -/
lemma report (j : Unit) (u : OpenUnit) : plan.report economy j u = value u - 2 := by
  have hv := value_mem u
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) ∈ market.A := price_mem zero_le_one (by norm_num)
  have h2 : clear (fun _ ↦ 1) u j = value u - 1 :=
    clear_of_mem (by linarith [hv.1]) (by linarith [hv.2]) j
  refine (q_meanEconomy (hC := feasible) h1 (θ := u) ?_).trans ?_
  · exact (clear_mem _ u j).1
  · rw [h2, show market.b = 1 from rfl]; ring

lemma price_of_pos (u : OpenUnit) {t : ℕ} (ht : 1 ≤ t) : plan.price economy u t = target u := by
  have hv := value_mem u
  funext j
  rw [Plan.price_of_pos _ _ _ ht, report]
  change min 2 (max 0 ((value u - 2 + 2) / 2)) = value u / 2
  rw [sub_add_cancel, max_eq_right (by linarith [hv.1]), min_eq_right (by linarith [hv.2])]

lemma measurableDemand : economy.MeasurableDemand := fun _ ↦
  measurable_v_meanEconomy continuous_clear'.measurable (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2) measurable_snd

/-- If all other firms ask `1`, a firm sells its unit if it asks at most `θ - 1`, and nothing
otherwise. -/
lemma share_one (u : OpenUnit) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 1) u = if y - 1 ≤ (u : ℝ) then 1 else 0 := by
  have hp : (fun _ : Unit ↦ (1 : ℝ)) ∈ market.A := price_mem zero_le_one (by norm_num)
  have hc : economy.cu (fun _ ↦ 1) u j = 1 + (u : ℝ) := by rw [cu_one, value]; ring
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  · simp only [sub_le_iff_le_add']
  · rw [Economy.Z_nonneg_iff _ hp, hc]; linarith [u.2.1]

/-- If all other firms ask `θ / 2`, a firm sells its unit if it asks at most this price. -/
lemma share_target (u : OpenUnit) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni (target u)) u = if y ≤ target u j then 1 else 0 := by
  have hp := target_mem u
  have hc : economy.cu (target u) u = target u := funext (((isRoot u).mem_W_iff hp).2 rfl).2
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]

/-- **Expected profits in period `0`**: an ask `y ≥ 1` brings `y (2 - y)`. -/
theorem expected_profit (j : Unit) {y : ℝ} (h2 : y ≤ 2) :
    ∫ u : OpenUnit, (y - market.k j) * economy.σ j y (market.uni fun _ ↦ 1) u =
      if y ≤ 1 then y else y * (2 - y) := by
  have hset : MeasurableSet {u : OpenUnit | y - 1 ≤ (u : ℝ)} :=
    measurableSet_le measurable_const measurable_subtype_coe
  have h1 : ∀ u : OpenUnit, (y - market.k j) * economy.σ j y (market.uni fun _ ↦ 1) u =
      {u : OpenUnit | y - 1 ≤ (u : ℝ)}.indicator (fun _ ↦ y) u := fun u ↦ by
    rw [share_one, show market.k j = 0 from rfl, sub_zero]
    simp only [indicator, mem_ofPred_eq]
    split_ifs <;> simp
  simp only [h1]
  rw [integral_indicator hset, setIntegral_const, smul_eq_mul]
  split_ifs with h
  · have : {u : OpenUnit | y - 1 ≤ (u : ℝ)} = univ := by
      ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [u.2.1]
    rw [this, probReal_univ, one_mul]
  · rw [volume_openUnit_ge (by linarith) (by linarith)]; ring

/-- The rule of the plan is optimal for every firm. -/
lemma isOptimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : Unit) :
    (plan.problem measurableDemand j).IsOptimal volume β (plan.rule j) := by
  refine View.isOptimal_of_first_period hβ0 hβ1 (fun y hy ↦ ?_)
    (Eventually.of_forall fun u t ht y hy ↦ ?_)
  · simp only [Plan.problem_profit, Plan.price_zero, Plan.rule_nil]
    refine (expected_profit j hy.2).trans_le ?_
    refine le_trans ?_ (expected_profit j (y := 1) (by norm_num)).ge
    rw [ite_eq_left le_rfl]
    split_ifs with h
    · exact h
    · nlinarith [sq_nonneg (y - 1)]
  · have hv := value_mem u
    have h0 : 0 ≤ target u j := (target_mem u j).1
    have hy0 : 0 ≤ y := hy.1
    rw [Plan.rule_hist, Plan.problem_profit, Plan.problem_profit, price_of_pos u ht, share_target,
      share_target, ite_eq_left le_rfl, show market.k j = 0 from rfl]
    split_ifs <;> linarith

/-- **An equilibrium in the example.** If `θ` is uniform on `(2,3)`, there is a Nash equilibrium
under (C) for every discount factor in which all firms ask `1` in period `0` and `θ / 2` from period
`1` on. -/
theorem exists_equilibrium {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (φ : ∀ j, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (a : (ℕ → OpenUnit) → ℕ → market.Asks),
      economy.IsNash ownC measurable_ownC noSignal
        ((volume : Measure OpenUnit).map fun u _ ↦ u) β φ a ∧
      (∀ η j i, a η 0 j i = 1) ∧ ∀ η, ∀ t, 1 ≤ t → ∀ j i, a η t j i = value (η 0) / 2 := by
  refine ⟨fun j _ ↦ plan.rule j, plan.asks economy,
    plan.isNash (hE := measurableDemand) hβ0 hβ1 (isOptimal hβ0 hβ1), fun η j i ↦ ?_,
    fun η t ht j i ↦ ?_⟩
  · simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, Plan.price_zero]; rfl
  · simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, price_of_pos _ ht]; rfl

end HoldingDemandFixed

end PostedPrices
