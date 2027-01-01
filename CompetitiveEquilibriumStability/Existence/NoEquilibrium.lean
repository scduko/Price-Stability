/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PricePath
public import CompetitiveEquilibriumStability.Existence.Uninformed
public import PostedPrices.Models.MeanMarket
public import PostedPrices.Models.Linear

/-!
# Proposition OA.6: two goods and no equilibrium

There are two goods and two economies, `L` (`false`) and `H` (`true`). Demand for good 2 is higher
in `H`; demand for good 1 depends on the prices of good 2. In the paper, goods are numbered from
`1`; here, good 1 is `0 : Fin 2`, and good 2 is `1 : Fin 2`. The economy changes with probability
`α` in each period.

Part (ii) concerns (S⁺), where sellers observe posted prices, their own sales and total sales
of both goods. For each `1/2 < β < 1` there is no Nash equilibrium for sufficiently small
`α ≥ 0`. Part (i) is in
`CompetitiveEquilibriumStability.Existence.NoEquilibriumCustomers`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace LinkedGoods

/-- The market of Proposition OA.6. -/
def market : Market (Fin 2) where
  k _ := 0
  abar _ := 7 / 4
  κ := 3 / 4
  b := 1 / 10
  B := 1 / 5
  k_nonneg _ := le_rfl
  κ_pos := by norm_num
  b_pos := by norm_num
  b_le_B := by norm_num
  le_abar _ := by norm_num

/-- Clearing prices: `max {3/4, ∫ P₂}` for good 1, and `1` in `L` and `3/2` in `H` for good 2. -/
def clear (P : market.Posted) (θ : Bool) (j : Fin 2) : ℝ :=
  if j = 0 then max (3 / 4) (P 1).mean else if θ then 3 / 2 else 1

/-- Magnitude of the slope of inverse demand, `1/5` for good 1 in `H` and `1/10` otherwise. -/
def slope (θ : Bool) (j : Fin 2) : ℝ := if j = 0 ∧ θ = true then 1 / 5 else 1 / 10

@[simp] lemma clear_zero (P : market.Posted) (θ : Bool) : clear P θ 0 = max (3 / 4) (P 1).mean :=
  rfl
@[simp] lemma clear_one_true (P : market.Posted) : clear P true 1 = 3 / 2 := by simp [clear]
@[simp] lemma clear_one_false (P : market.Posted) : clear P false 1 = 1 := by simp [clear]
@[simp] lemma slope_zero_true : slope true 0 = 1 / 5 := by simp [slope]
@[simp] lemma slope_false (j : Fin 2) : slope false j = 1 / 10 := by simp [slope]
@[simp] lemma slope_one (θ : Bool) : slope θ 1 = 1 / 10 := by simp [slope]

lemma clear_mem (P : market.Posted) (θ : Bool) (j : Fin 2) :
    clear P θ j ∈ Icc (market.k j + market.κ) (market.abar j) := by
  have h : (P 1).mean ≤ 7 / 4 := (P 1).mean_mem.2
  change _ ∈ Icc (0 + 3 / 4 : ℝ) (7 / 4)
  fin_cases j
  · exact ⟨by simp, max_le (by norm_num) h⟩
  · cases θ
    · change clear P false 1 ∈ _; rw [clear_one_false]; norm_num
    · change clear P true 1 ∈ _; rw [clear_one_true]; norm_num

lemma slope_mem (θ : Bool) (j : Fin 2) : slope θ j ∈ Icc market.b market.B := by
  change _ ∈ Icc (1 / 10 : ℝ) (1 / 5)
  unfold slope; split_ifs <;> norm_num

/-- The economies of Proposition OA.6. -/
def economy : Economy market Bool :=
  ⟨fun j P θ ↦ DemandCurve.linear (clear P θ j) (slope θ j) (clear_mem P θ j) (slope_mem θ j)⟩

@[simp] lemma c_eq (j : Fin 2) (P : market.Posted) (θ : Bool) : economy.c j P θ = clear P θ j :=
  DemandCurve.clearing_linear (hc := clear_mem P θ j) (hs := slope_mem θ j)

lemma v_apply (j : Fin 2) (P : market.Posted) (θ : Bool) {x : ℝ} (hx : 0 < x) :
    economy.v j P θ x = clear P θ j + slope θ j * (1 - x) :=
  DemandCurve.linear_apply (hc := clear_mem P θ j) (hs := slope_mem θ j) hx

/-- Demand in `H` is nowhere below demand in `L`. -/
lemma v_mono (j : Fin 2) (P : market.Posted) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    economy.v j P false x ≤ economy.v j P true x := by
  rw [v_apply _ _ _ hx.1, v_apply _ _ _ hx.1]
  have h : 0 ≤ 1 - x := by linarith [hx.2]
  fin_cases j
  · change max (3 / 4) (P 1).mean + slope false 0 * _ ≤ max (3 / 4) (P 1).mean + slope true 0 * _
    rw [slope_false, slope_zero_true]; linarith
  · change clear P false 1 + slope false 1 * _ ≤ clear P true 1 + slope true 1 * _
    rw [clear_one_false, clear_one_true, slope_one, slope_one]; linarith

/-- The economy changes with probability `α`. -/
def rates : ShockRates Bool where
  ℓ θ θ' := if θ = θ' then 0 else 1
  nonneg θ θ' := by split_ifs <;> norm_num
  sum_le_one θ := by cases θ <;> simp

instance : rates.IsIrreducible where
  reach θ θ' := by
    cases θ <;> cases θ'
    · exact .refl
    · exact .single ⟨by simp, by simp [rates]⟩
    · exact .single ⟨by simp, by simp [rates]⟩
    · exact .refl

variable {α β : ℝ}

lemma trans_eq (θ θ' : Bool) : rates.trans α θ θ' = if θ' = θ then 1 - α else α := by
  have h1 : rates.out true = 1 := by
    simp [ShockRates.out, rates]
  have h2 : rates.out false = 1 := by
    simp [ShockRates.out, rates]
  have h3 : ∀ a b, rates.ℓ a b = if a = b then 0 else 1 := fun _ _ ↦ rfl
  cases θ <;> cases θ' <;> simp [ShockRates.trans, h1, h2, h3]

/-- The law of the process: the economy changes with probability `α` in each period, and each of the
two economies has probability `1/2` in period `0`. -/
structure IsLaw (α : ℝ) (Λ : Measure (ℕ → Bool)) : Prop where
  chain : rates.IsChain α Λ
  start : Λ.real {θ | θ 0 = true} = 1 / 2

lemma exists_isLaw (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ Λ : Measure (ℕ → Bool), IsProbabilityMeasure Λ ∧ IsLaw α Λ := by
  obtain ⟨Λ, h1, h2, h3⟩ := rates.exists_isChain hα0 hα1 (p := fun _ ↦ 1 / 2)
    ⟨fun _ ↦ by norm_num, by simp⟩
  exact ⟨Λ, h1, h2, h3 true⟩

variable {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

lemma prob_add (Λ : Measure (ℕ → Bool)) [IsProbabilityMeasure Λ] (t : ℕ) :
    Λ.real {θ | θ t = true} + Λ.real {θ | θ t = false} = 1 := by
  have := ShockRates.sum_prob Λ t
  rwa [Fintype.sum_bool] at this

/-- Each economy has probability `1/2` in every period. -/
lemma IsLaw.half (h : IsLaw α Λ) (t : ℕ) (c : Bool) : Λ.real {θ | θ t = c} = 1 / 2 := by
  have key : Λ.real {θ | θ t = true} = 1 / 2 := by
    induction t with
    | zero => exact h.start
    | succ t ih =>
      have h1 := prob_add Λ t
      rw [ih] at h1
      rw [h.chain.next, Fintype.sum_bool, ih, show Λ.real {θ | θ t = false} = 1 / 2 by linarith,
        trans_eq, trans_eq]
      simp; ring
  cases c
  · have h1 := prob_add Λ t
    rw [key] at h1; linarith
  · exact key

lemma mem_A {p : Fin 2 → ℝ} (h : ∀ j, 0 ≤ p j ∧ p j ≤ 7 / 4) : p ∈ market.A := h

lemma one_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ market.A := fun _ ↦ by
  change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 7 / 4; norm_num

/-- If all firms of good 2 ask `p`, the clearing price of good 1 is `p`. -/
lemma clear_zero_of_uniform {P : market.Posted} {p : ℝ} (hp : p ∈ (market.good 1).A)
    (hp' : 3 / 4 ≤ p) (h : P 1 = PostedPrice.uniform p hp) (θ : Bool) : clear P θ 0 = p := by
  rw [clear_zero, h, PostedPrice.mean_uniform, max_eq_right hp']

lemma cu_one (θ : Bool) (j : Fin 2) : 1 ≤ economy.cu (fun _ ↦ 1) θ j := by
  rw [Economy.cu, c_eq]
  fin_cases j
  · exact (clear_zero_of_uniform (one_mem 1) (by norm_num) (Market.uni_apply (one_mem 1)) θ).ge
  · cases θ
    · exact (clear_one_false _).ge
    · change 1 ≤ clear _ true 1
      rw [clear_one_true]; norm_num

/-- At the uniform price `1`, everything is sold. -/
lemma x_one (θ : Bool) (j : Fin 2) : economy.x j (market.uni fun _ ↦ 1) θ = 1 :=
  (economy.uniform_sold one_mem ((economy.Z_nonneg_iff one_mem).2 (cu_one θ j))).1

/-! ### Part (ii) -/

/-- In every Nash equilibrium under (S⁺), almost all firms always ask `1`. -/
theorem always_ask_one
    {φ : ∀ j : Fin 2, Firm → PricingRule (market.good j) (market.Obs (Fin 2 → ℝ) ℝ)}
    {a : (ℕ → Bool) → ℕ → market.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hΛ : IsLaw α Λ)
    (h : economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a) (t : ℕ) :
    ∀ θ ∈ economy.paths φ a, (∀ j, ∀ᵐ i : Firm, a θ t j i = 1) ∧
      (a θ t).posted = market.uni (fun _ ↦ 1) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro θ hθ
    have hpast : ∀ θ' ∈ economy.paths φ a, economy.SamePast a t θ θ' := by
      intro θ' hθ' s hs
      rw [(ih s hs θ hθ).2, (ih s hs θ' hθ').2]
      exact ⟨rfl, fun l ↦ by rw [x_one, x_one]⟩
    have hlow : ∀ j, 1 ≤ clear (a θ t).posted false j →
        ∀ᵐ i : Firm, a θ t j i = clear (a θ t).posted false j := by
      intro j hj
      have h2 := Economy.ask_low_of_nothing_learned hβ0 hβ1 h hθ hpast (j := j) rfl
        (by rw [hΛ.half]; norm_num)
        (by rw [hΛ.half, c_eq]; change 1 / 2 * (7 / 4) < _; linarith) (v_mono j _)
      simpa only [c_eq] using h2.1
    have h1 : ∀ᵐ i : Firm, a θ t 1 i = 1 := by
      have := hlow 1 (clear_one_false _).ge
      rwa [clear_one_false] at this
    have hP : (a θ t).posted 1 = PostedPrice.uniform 1 (one_mem 1) :=
      AskProfile.posted_eq_uniform _ _ h1
    have hc := clear_zero_of_uniform (one_mem 1) (by norm_num) hP false
    have h0 : ∀ᵐ i : Firm, a θ t 0 i = 1 := by
      have := hlow 0 hc.ge
      rwa [hc] at this
    have hall : ∀ j, ∀ᵐ i : Firm, a θ t j i = 1 := fun j ↦ by
      fin_cases j
      · exact h0
      · exact h1
    refine ⟨hall, ?_⟩
    funext l
    rw [Market.uni_apply (one_mem l)]
    exact AskProfile.posted_eq_uniform _ _ (hall l)

/-- At the uniform price `1`, a firm of good 2 sells its unit at `3/2` in `H` only. -/
lemma σ_one (y : ℝ) (θ : Bool) :
    economy.σ 1 y (market.uni fun _ ↦ 1) θ = if y ≤ (if θ then 3 / 2 else 1) then 1 else 0 := by
  have h1 : (if θ then 3 / 2 else 1 : ℝ) = (economy.v 1 (market.uni fun _ ↦ 1) θ).clearing := by
    change _ = economy.c 1 (market.uni fun _ ↦ 1) θ
    rw [c_eq]; cases θ <;> simp
  rw [h1, Economy.σ, Market.uni_apply (one_mem 1)]
  refine share_uniform_of_le _ _ ?_ y
  rw [← h1]; cases θ <;> norm_num

omit [IsProbabilityMeasure Λ] in
/-- The economy is `H` in the first `t + 1` periods with probability `(1 - α)^t / 2`. -/
lemma IsLaw.prob_stay (h : IsLaw α Λ) (t : ℕ) :
    Λ.real {θ | ∀ s < t + 1, θ s = true} = 1 / 2 * (1 - α) ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, mul_one, ← h.start]
    congr 1
    ext θ; simp
  | succ t ih =>
    have := h.chain t fun _ ↦ true
    rw [ih, trans_eq, ite_eq_left rfl] at this
    rw [this]; ring

/-- **Proposition OA.6(ii)**. Under (S⁺), there is no Nash equilibrium if `β > 1/2` and shocks are
rare. -/
theorem not_isAENash_sales (hβ : 1 / 2 < β) (hβ1 : β < 1) :
    ∃ α₀ > 0, ∀ α, 0 ≤ α → α ≤ α₀ → ∀ (Λ : Measure (ℕ → Bool)) [IsProbabilityMeasure Λ], IsLaw α Λ →
      ∀ (φ : ∀ j : Fin 2, Firm → PricingRule (market.good j) (market.Obs (Fin 2 → ℝ) ℝ))
        (a : (ℕ → Bool) → ℕ → market.Asks),
        ¬ economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a := by
  have hβ0 : 0 ≤ β := by linarith
  have hβ' : 0 < 1 - β := by linarith
  -- a number of periods that is large enough
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 < ∑ t ∈ Finset.range n, β ^ (t + 1) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, β ^ (t + 1)) atTop (𝓝 ((1 - β)⁻¹ * β)) := by
      simp only [pow_succ, ← Finset.sum_mul]
      exact (hasSum_geometric_of_lt_one hβ0 hβ1).tendsto_sum_nat.mul_const β
    refine (h1.eventually (lt_mem_nhds ?_)).exists
    rw [inv_mul_eq_div, lt_div_iff₀ hβ']; linarith
  -- shocks that are rare enough
  obtain ⟨α₀, hα₀, hG⟩ : ∃ α₀ > 0, ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      1 / 4 < ∑ t ∈ Finset.range n, β ^ (t + 1) * (3 / 4 * (1 - α) ^ (t + 1) - 1 / 2) := by
    have hc : Continuous fun α : ℝ ↦
        ∑ t ∈ Finset.range n, β ^ (t + 1) * (3 / 4 * (1 - α) ^ (t + 1) - 1 / 2) := by fun_prop
    have h0 : 1 / 4 < ∑ t ∈ Finset.range n,
        β ^ (t + 1) * (3 / 4 * (1 - (0 : ℝ)) ^ (t + 1) - 1 / 2) := by
      simp only [sub_zero, one_pow, ← Finset.sum_mul]; linarith
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (lt_mem_nhds h0))
    refine ⟨ε / 2, by positivity, fun α h2 h3 ↦ h1 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  refine ⟨α₀, hα₀, fun α h0 h1 Λ _ hΛ φ a h ↦ ?_⟩
  obtain ⟨Q, hQ, hopt⟩ := Economy.IsAENash.exists_pricePath (E := economy)
    (sig := fun _ P θ l ↦ economy.x l P θ) hβ0 hβ1 h
  -- posted prices are `1`, and rules ask `1`
  have hpath : ∀ᵐ θ ∂Λ, ∀ t, Q.P t θ = market.uni (fun _ ↦ 1) ∧ ∀ᵐ i : Firm,
      Q.ask economy (fun _ P θ l ↦ economy.x l P θ) 1 ownS measurable_ownS (φ 1 i) t θ = 1 := by
    filter_upwards [hQ, h.follows] with θ h1 h2 t
    obtain ⟨h3, h4⟩ := always_ask_one hβ0 hβ1 hΛ h t θ h2
    refine ⟨(h1 t).1.symm.trans h4, ?_⟩
    filter_upwards [(h1 t).2 1, h3 1] with i e1 e2
    rw [← e1, e2]
  have hP : ∀ᵐ θ ∂Λ, ∀ t, Q.P t θ = market.uni (fun _ ↦ 1) := hpath.mono fun θ hθ t ↦ (hθ t).1
  have hask := ae_ae_comm (Λ := Λ) (p := fun t θ i ↦
    Q.ask economy (fun _ P θ l ↦ economy.x l P θ) 1 ownS measurable_ownS (φ 1 i) t θ = 1)
    (fun t i θ θ' h1 h2 ↦ (Market.PricePath.ask_past t θ' θ fun s hs ↦ (h1 s hs).symm).trans h2)
    (hpath.mono fun θ hθ t ↦ (hθ t).2)
  obtain ⟨i, hi, hiopt⟩ := (hask.and (hopt 1)).exists
  -- the deviation
  let y : ℕ → (ℕ → Bool) → ℝ := fun t θ ↦ if t = 0 ∨ (t < n + 1 ∧ θ 0 = true) then 3 / 2 else 1
  have hP0 : ∀ θ, Q.P 0 θ = market.uni (fun _ ↦ 1) := by
    obtain ⟨θ₀, h2⟩ := hP.exists
    exact fun θ ↦ (Q.past 0 θ θ₀ fun s hs ↦ absurd hs (Nat.not_lt_zero s)).trans (h2 0)
  have hval : ∀ (z : (ℕ → Bool) → ℝ) t, Market.PricePath.val economy 1 Q Λ z t =
      ∫ θ, z θ * (if z θ ≤ (if θ t then 3 / 2 else 1) then 1 else 0) ∂Λ := fun z t ↦ by
    refine integral_congr_ae (hP.mono fun θ hθ ↦ ?_)
    change (z θ - 0) * economy.σ 1 (z θ) (Q.P t θ) (θ t) = _
    rw [hθ t, σ_one, sub_zero]
  have hrule : ∀ t, Market.PricePath.val economy 1 Q Λ
      (Q.ask economy (fun _ P θ l ↦ economy.x l P θ) 1 ownS measurable_ownS (φ 1 i) t) t = 1 := by
    intro t
    rw [hval]
    have :
        ∀ᵐ θ ∂Λ, Q.ask economy (fun _ P θ l ↦ economy.x l P θ) 1 ownS measurable_ownS (φ 1 i) t θ *
        (if Q.ask economy (fun _ P θ l ↦ economy.x l P θ) 1 ownS measurable_ownS (φ 1 i) t θ ≤
          (if θ t then 3 / 2 else 1) then 1 else 0) = 1 := by
      filter_upwards [hi] with θ hθ
      rw [hθ t, ite_eq_left, mul_one]
      split_ifs <;> norm_num
    rw [integral_congr_ae this]; simp
  have key := Market.PricePath.sum_le (Λ := Λ) hβ0 hβ1 hiopt (y := y) (N := n + 1)
    (fun t θ ↦ by
      change (0 : ℝ) ≤ y t θ ∧ y t θ ≤ 7 / 4
      simp only [y]; split_ifs <;> norm_num)
    (fun t θ θ' h2 ↦ by
      simp only [y]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · rw [h2 0 ht])
    (fun t θ θ' h2 ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [y]
      have h3 := (h2 0 ht).2
      rw [Market.PricePath.see, Market.PricePath.see] at h3
      have h4 : economy.σ 1 (3 / 2) (Q.P 0 θ) (θ 0) = economy.σ 1 (3 / 2) (Q.P 0 θ') (θ' 0) :=
        congrArg (fun o ↦ o.2.2) h3
      rw [hP0, hP0, σ_one, σ_one] at h4
      have h5 : θ 0 = θ' 0 := by
        by_contra h6
        cases e1 : θ 0 <;> cases e2 : θ' 0 <;> rw [e1, e2] at h4 h6 <;>
          first | exact h6 rfl | norm_num at h4
      simp only [y, h5])
    (fun t ht ↦ by
      rw [hrule, hval]
      have : ∀ θ : ℕ → Bool, y t θ * (if y t θ ≤ (if θ t then 3 / 2 else 1) then 1 else 0) = 1 := by
        intro θ
        have : y t θ = 1 := ite_eq_right (by omega)
        rw [this, ite_eq_left, mul_one]
        split_ifs <;> norm_num
      simp [this])
  have hy0 : Market.PricePath.val economy 1 Q Λ (y 0) 0 = 3 / 4 := by
    rw [hval]
    refine (integral_comp_eq_sum (μ := Λ) (g := fun θ ↦ θ 0) (measurable_pi_apply 0)
      (fun c ↦ (3 / 2 : ℝ) * (if (3 / 2 : ℝ) ≤ (if c then 3 / 2 else 1) then 1 else 0))).trans ?_
    rw [Fintype.sum_bool, hΛ.half, hΛ.half]
    norm_num
  have hyt : ∀ t < n, 3 / 4 * (1 - α) ^ (t + 1) + 1 / 2 ≤
      Market.PricePath.val economy 1 Q Λ (y (t + 1)) (t + 1) := by
    intro t ht
    rw [hval]
    have m1 : MeasurableSet {θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true} := by
      have : {θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true} =
          ⋂ s ∈ Finset.range (t + 1 + 1), {θ : ℕ → Bool | θ s = true} := by ext θ; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun s _ ↦
        measurableSet_eq_fun (measurable_pi_apply s) measurable_const
    have m2 : MeasurableSet {θ : ℕ → Bool | θ 0 = false} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have h2 : ∫ θ, ({θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true}.indicator (fun _ ↦ (3 / 2 : ℝ)) θ +
        {θ : ℕ → Bool | θ 0 = false}.indicator (fun _ ↦ (1 : ℝ)) θ) ∂Λ =
        3 / 4 * (1 - α) ^ (t + 1) + 1 / 2 := by
      rw [integral_add ((integrable_const _).indicator m1) ((integrable_const _).indicator m2),
        integral_indicator_const _ m1, integral_indicator_const _ m2, hΛ.prob_stay, hΛ.half]
      simp only [smul_eq_mul]; ring
    rw [← h2]
    refine integral_mono
      (((integrable_const _).indicator m1).add ((integrable_const _).indicator m2))
      (KnownAt.integrable (Ω₀ := univ) (by simp) (n := t + 2) fun θ _ θ' _ h3 ↦ ?_) fun θ ↦ ?_
    · simp only [y, h3 0 (by omega), h3 (t + 1) (by omega)]
    · rcases Bool.eq_false_or_eq_true (θ 0) with e0 | e0
      · have hy1 : y (t + 1) θ = 3 / 2 := ite_eq_left (Or.inr ⟨by omega, e0⟩)
        have hi2 : {θ : ℕ → Bool | θ 0 = false}.indicator (fun _ ↦ (1 : ℝ)) θ = 0 :=
          indicator_of_notMem (by simp [e0]) _
        rw [hy1, hi2, add_zero]
        by_cases h4 : ∀ s < t + 1 + 1, θ s = true
        · rw [indicator_of_mem (show θ ∈ {θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true} from h4),
            h4 (t + 1) (by omega)]
          norm_num
        · rw [indicator_of_notMem (show θ ∉ {θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true} from h4)]
          split_ifs <;> norm_num
      · have hy1 : y (t + 1) θ = 1 := ite_eq_right (by simp [e0])
        have hi1 : {θ : ℕ → Bool | ∀ s < t + 1 + 1, θ s = true}.indicator (fun _ ↦ (3 / 2 : ℝ)) θ =
            0 :=
          indicator_of_notMem (fun h4 ↦ by simp [h4 0 (by omega)] at e0) _
        have hi2 : {θ : ℕ → Bool | θ 0 = false}.indicator (fun _ ↦ (1 : ℝ)) θ = 1 :=
          indicator_of_mem (show θ ∈ {θ : ℕ → Bool | θ 0 = false} from e0) _
        rw [hy1, hi1, hi2, ite_eq_left (by split_ifs <;> norm_num)]
        norm_num
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hy0, hrule 0] at key
  simp only [hrule, pow_zero, one_mul, mul_one] at key
  have h2 : ∑ t ∈ Finset.range n, β ^ (t + 1) * (3 / 4 * (1 - α) ^ (t + 1) + 1 / 2) ≤
      ∑ t ∈ Finset.range n, β ^ (t + 1) * Market.PricePath.val economy 1 Q Λ (y (t + 1)) (t + 1) :=
    Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_left (hyt t (Finset.mem_range.1 ht)) (pow_nonneg hβ0 _)
  have h3 : ∑ t ∈ Finset.range n, β ^ (t + 1) * (3 / 4 * (1 - α) ^ (t + 1) + 1 / 2) =
      ∑ t ∈ Finset.range n, β ^ (t + 1) * (3 / 4 * (1 - α) ^ (t + 1) - 1 / 2) +
        ∑ t ∈ Finset.range n, β ^ (t + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have h4 := hG α h0 h1
  linarith

end LinkedGoods

end PostedPrices
