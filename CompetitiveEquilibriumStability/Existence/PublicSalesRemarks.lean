/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import CompetitiveEquilibriumStability.Existence.OwnSales
public import CompetitiveEquilibriumStability.Existence.SalesHide
public import CompetitiveEquilibriumStability.ChangingEconomies.ChainAverages

/-!
# Remarks on Proposition OA.7: public sales

* `PublicSales.ae_average_distance` shows that under (S⁺), for `0 < α ≤ 1`, the time average
  of pricing error tends almost surely to `π / 2` in every Nash equilibrium, where
  `π = u / (1 + u)`.
* `PublicSales.isNash_one_ownSales` in `CompetitiveEquilibriumStability.Existence.SalesHide`
  shows that always asking `1` is also an equilibrium under (S) if `u ≤ 2 (1 - β)`.
* `PublicSales.totalSales_ne` shows that when other sellers use the rule of part (ii) with
  `δ > 0`, total sales reveal the state regardless of the individual seller's ask.
* `PublicSales.profit_le_of_past` bounds the expected gain from another ask by `11 δ` in a period.
* `PublicSales.exists_near_equilibrium` bounds the gain under (S⁺) from switching rules after
  any positive-probability history by `11 δ / (1 - β)`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Ω' Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Obs]
  [MeasurableSingletonClass Obs] {V : View g Ω Obs} {f : Ω' → Ω} {hf : Measurable f} {β : ℝ}

/-- The value of a rule for the distribution of `f` is its value in the problem with states `ω'`. -/
lemma value_map (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω') (φ ψ : PricingRule g Obs)
    (l : List (ℝ × Obs)) : V.value (μ.map f) β φ ψ l = (V.comap f hf).value μ β φ ψ l := by
  have hE := measurableSet_event (V := V) φ l
  have hm : μ.map f (V.event φ l) = μ ((V.comap f hf).event φ l) := by
    rw [Measure.map_apply hf hE, ← comap_event (hf := hf)]
  simp only [value_eq, ProbabilityTheory.cond]
  rw [integral_smul_measure, integral_smul_measure, setIntegral_map hE
    (measurable_payoff hβ0 hβ1 ψ l).aestronglyMeasurable hf.aemeasurable, hm, comap_event]
  simp only [comap_payoff]

/-- Near optimality for the distribution of `f` follows from near optimality in the problem with
states `ω'`. -/
lemma IsNearOptimal.map (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω'} {φ : PricingRule g Obs}
    {δ : ℕ → ℝ}
    (h : (V.comap f hf).IsNearOptimal μ β δ φ) : V.IsNearOptimal (μ.map f) β δ φ := by
  intro l hl ψ
  change μ.map f (V.event φ l) ≠ 0 at hl
  change V.value (μ.map f) β φ ψ l ≤ V.value (μ.map f) β φ φ l + δ l.length
  rw [value_map (hf := hf) hβ0 hβ1, value_map (hf := hf) hβ0 hβ1]
  refine h l ?_ ψ
  change μ ((V.comap f hf).event φ l) ≠ 0
  rwa [Measure.map_apply hf (measurableSet_event φ l), ← comap_event (hf := hf)] at hl

end View

namespace PublicSales

variable {u α δ β : ℝ} {hu0 : 0 < u} {hu1 : u ≤ 1} {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

/-! ### The average pricing error under (S⁺) -/

/-- The stationary distribution of the chain. -/
lemma isStationary : (rates u hu0 hu1).IsStationary α fun b ↦ if b then u / (1 + u) else
    1 / (1 + u) := by
  have h0 : 0 < 1 + u := by linarith
  refine ⟨fun b ↦ by split_ifs <;> positivity, ?_, fun b ↦ ?_⟩
  · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    field_simp; ring
  · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    cases b
    · rw [trans_tf, trans_ff]; simp only [Bool.false_eq_true, ite_false]; field_simp; ring
    · rw [trans_tt, trans_ft]; simp only [ite_true]; field_simp; ring

/-- **Remark after Proposition OA.7.** Under (S⁺) and `0 < α ≤ 1`, the time average of pricing
error tends to `π / 2` almost surely in every Nash equilibrium. Here `π = u / (1 + u)` is the
long-run frequency of high demand, independent of the positive shock rate `α`. -/
theorem ae_average_distance
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs (Unit → ℝ) ℝ)}
    {a : (ℕ → Bool) → ℕ → market.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hΛ : IsLaw u hu0 hu1 α Λ)
    (h : economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a) :
    ∀ᵐ θ ∂Λ, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, economy.Γ (a θ t).posted (θ t)) / T) atTop
      (𝓝 (u / (1 + u) / 2)) := by
  have h1 := hΛ.chain.ae_tendsto_average hα0 hα1 (isStationary (hu0 := hu0) (hu1 := hu1)) fun c _ ↦
      |1 - clear c|
  filter_upwards [h1, always_ask_one hβ0 hβ1 hΛ h] with θ h2 h3
  have h4 : ∀ t, economy.Γ (a θ t).posted (θ t) = |1 - clear (θ t)| := by
    intro t
    have h5 : (a θ t).posted = market.uni (fun _ ↦ 1) := by
      funext l
      rw [Market.uni_apply (one_mem l)]
      exact AskProfile.posted_eq_uniform _ _ (h3 t l).1
    rw [h5]
    exact linearEconomy.Γ_eq one_mem (θ t)
  simp only [h4]
  convert h2 using 2
  simp only [Fintype.sum_bool, trans_tt, trans_tf, trans_ft, trans_ff, clear_true,
    clear_false, ite_true, Bool.false_eq_true, ite_false]
  rw [show |(1 : ℝ) - 3 / 2| = 1 / 2 by rw [abs_of_neg] <;> norm_num, sub_self, abs_zero]
  ring

/-! ### If total sales are public -/

/-- What a firm sells if all others ask `after δ b`. This extends `sold_eq` to `δ = 1/10`. -/
lemma sold_eq' (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) {p : Unit → ℝ} {b : Bool} (hp : p () = after δ b)
    (b' : Bool) (j : Unit) (y : ℝ) : economy.σ j y (market.uni p) b' = sold δ b b' y := by
  rcases hδ1.lt_or_eq with h | rfl
  · exact sold_eq hδ0 h hp b' j y
  cases b
  · cases b'
    · -- nothing is sold in `L` at the highest value `11/10`
      simp only [after, Bool.false_eq_true, ite_false] at hp
      have hA : p ∈ market.A := mem_A (by rw [hp]; norm_num) (by rw [hp]; norm_num)
      unfold Economy.σ
      rw [Market.uni_apply (hA j)]
      have hv : ∀ x, 0 < x → economy.v j (market.uni p) false x = 1 + 1 / 10 * (1 - x) :=
        fun x hx ↦ by
        refine (linearEconomy.v_apply _ _ _ hx).trans ?_
        rw [clear_false]
      have hd : (economy.v j (market.uni p) false).demand (p j) = 0 := by
        by_contra hne
        have h0 :=
          lt_of_le_of_ne ((economy.v j (market.uni p) false).demand_nonneg (p j)) (Ne.symm hne)
        have h1 := (economy.v j (market.uni p) false).apply_demand (hA j).1 h0
        rw [hv _ h0] at h1
        have h2 : p j = 1 + 1 / 10 := hp
        linarith
      have hs : sales (PostedPrice.uniform (p j) (hA j)) (economy.v j (market.uni p) false) =
          0 := by
        rw [sales_uniform, hd]; simp
      have hm :
          marginalValue (PostedPrice.uniform (p j) (hA j)) (economy.v j (market.uni p) false) =
          11 / 10 := by
        refine le_antisymm (marginalValue_le_of_forall (z := 1) (by rw [hs]; norm_num) ?_) ?_
        · intro x hx _
          rw [hs] at hx
          rw [hv x hx]; linarith
        · refine le_of_forall_pos_sub_le fun ε hε ↦ ?_
          refine le_marginalValue_of_forall (z := 10 * ε) (by rw [hs]; positivity) ?_
          intro x hx hx'
          rw [hs] at hx
          rw [hv x hx]; linarith
      simp only [sold, Bool.false_eq_true, ite_false]
      have e : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
      rw [e]
      rcases lt_trichotomy y (11 / 10) with h1 | h1 | h1
      · rw [ite_eq_left h1, share_of_lt (by rwa [hm])]
      · rw [ite_eq_right h1.not_lt, ite_eq_left h1]
        have hy : y = p j := by rw [h1]; change _ = p (); rw [hp]; norm_num
        rw [hy, share_uniform _ (hA j), hd]; norm_num
      · rw [ite_eq_right h1.le.not_gt, ite_eq_right h1.ne', share_of_gt (by rwa [hm])]
    · simp only [after, Bool.false_eq_true, ite_false] at hp
      have hA : p ∈ market.A := mem_A (by rw [hp]; norm_num) (by rw [hp]; norm_num)
      refine (linearEconomy.σ_low hA (θ := true) (by rw [clear_true, hp]; norm_num) j y).trans ?_
      rw [clear_true]; simp [sold]
  · simp only [after, ite_true] at hp
    cases b'
    · rw [σ_half_false hp]; simp [sold]
    · rw [σ_half_true hp]; simp [sold]

/-- An ask gains at most `11 δ` in a period, given the economy of the period before. -/
lemma exProfit_le (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {b : Bool}
    (hlow : b = false → p ≤ 1 / 2) (hhigh : b = true → 3 / 4 ≤ p) (y : ℝ) :
    exProfit δ p b y ≤ exProfit δ p b (after δ b) + 11 * δ := by
  cases b
  · have hp := hlow rfl
    have h1 : exProfit δ p false (after δ false) =
        p * (1 + δ) + (1 - p) * ((1 + δ) * (1 - 10 * δ)) := by
      simp only [exProfit, sold, after, ite_true, Bool.false_eq_true, ite_false, lt_irrefl]
      rw [ite_eq_left (by linarith), mul_one]
    have h2 : 0 ≤ (1 - p) * ((1 + δ) * (1 - 10 * δ)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    rw [h1]
    rcases lt_trichotomy y (1 + δ) with h | h | h
    · have : exProfit δ p false y = y := by
        simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, ite_eq_left h]
        rw [ite_eq_left (by linarith)]; ring
      rw [this]
      nlinarith [mul_nonneg hp0 hδ0.le, mul_pos hδ0 hδ0]
    · have : exProfit δ p false y = exProfit δ p false (after δ false) := by rw [h]; simp [after]
      rw [this, h1]; linarith
    · have : exProfit δ p false y ≤ p * (3 / 2) := by
        simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, ite_eq_right h.not_gt,
          ite_eq_right h.ne', mul_zero, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hp0
        split_ifs with h3 <;> linarith
      nlinarith [mul_nonneg hp0 hδ0.le, mul_pos hδ0 hδ0]
  · have hp := hhigh rfl
    have h1 := best_high (w := p) (w' := 1 - p) (y := y) (by linarith) (by linarith)
    have h2 : exProfit δ p true (after δ true) = p * (3 / 2) := by
      simp only [exProfit, sold, after, ite_true, Bool.false_eq_true, ite_false, le_refl]
      rw [ite_eq_right (by norm_num : ¬ (3 / 2 : ℝ) ≤ 11 / 10)]; ring
    have h3 : exProfit δ p true y ≤ p * (3 / 2) := by
      simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false]; exact h1
    linarith

variable {hδ : δ ∈ Icc (0 : ℝ) (1 / 10)}

lemma exists_after (θ : ℕ → Bool) (t : ℕ) : ∃ b, price δ θ t = after δ b := by
  cases t with
  | zero => exact ⟨false, price_zero θ⟩
  | succ t => exact ⟨θ t, price_succ θ t⟩

/-- **Footnote to Proposition OA.7.** If other sellers follow the rule of part (ii) with `δ > 0`,
total sales distinguish the two states regardless of the individual seller's ask. -/
theorem totalSales_ne (hδ0 : 0 < δ) (j : Unit) (θ : ℕ → Bool) (t : ℕ) :
    economy.totalSales j (asks δ hδ θ t) false ≠ economy.totalSales j (asks δ hδ θ t) true := by
  obtain ⟨b, hb⟩ := exists_after (δ := δ) θ t
  have h1 : ∀ c, economy.totalSales j (asks δ hδ θ t) c () = sold δ b c (after δ b) := by
    intro c
    change sales ((asks δ hδ θ t).posted ()) (economy.v () (asks δ hδ θ t).posted c) = _
    refine (AskProfile.integral_share (asks δ hδ θ t ()) _).symm.trans ?_
    have h2 : ∀ i : Firm, share (asks δ hδ θ t () i) ((asks δ hδ θ t).posted ())
        (economy.v () (asks δ hδ θ t).posted c) = sold δ b c (after δ b) := by
      intro i
      rw [asks_apply, posted_asks, hb]
      exact sold_eq' hδ0 hδ.2 (p := fun _ ↦ after δ b) rfl c () (after δ b)
    refine (integral_congr_ae (Eventually.of_forall h2)).trans ?_
    simp
  intro h
  have h3 := congrFun h ()
  rw [h1, h1] at h3
  cases b
  · simp only [sold, after, ite_true, Bool.false_eq_true, ite_false, lt_irrefl] at h3
    rw [ite_eq_left (by linarith [hδ.2])] at h3
    linarith
  · simp only [sold, after, ite_true, Bool.false_eq_true, ite_false, le_refl] at h3
    norm_num at h3

/-- **Footnote to Proposition OA.7.** Suppose that all others follow the rule of part (ii), with
some `δ ≤ 1/10`. Given all past economies, another ask gains at most `11 δ` in a period. -/
theorem profit_le_of_past (hδ0 : 0 < δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (h : IsLaw u hu0 hu1 α Λ)
    (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (j : Unit) (t : ℕ) (θ₀ : ℕ → Bool) (y : ℝ) :
    ∫ θ in {θ | ∀ s < t, θ s = θ₀ s}, y * economy.σ j y (asks δ hδ θ t).posted (θ t) ∂Λ ≤
      ∫ θ in {θ | ∀ s < t, θ s = θ₀ s},
        price δ θ t * economy.σ j (price δ θ t) (asks δ hδ θ t).posted (θ t) ∂Λ +
          11 * δ * Λ.real {θ | ∀ s < t, θ s = θ₀ s} := by
  set S : Set (ℕ → Bool) := {θ | ∀ s < t, θ s = θ₀ s} with hS
  have hSm : MeasurableSet S := KnownAt.measurableSet (n := t) fun θ _ θ' _ hθ ↦ by
    simp only [hS, mem_ofPred_eq, eq_iff_iff]
    exact forall₂_congr fun s hs ↦ by rw [hθ s hs]
  obtain ⟨b, hb⟩ := exists_after (δ := δ) θ₀ t
  have hpr : ∀ θ ∈ S, price δ θ t = after δ b := fun θ hθ ↦ (price_congr hθ).trans hb
  -- the probability of high demand given the past
  obtain ⟨p, hp0, hp1, hlow, hhigh, hpt, hpf⟩ : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ (b = false → p ≤ 1 / 2) ∧
      (b = true → 3 / 4 ≤ p) ∧ Λ.real (S ∩ {θ | θ t = true}) = Λ.real S * p ∧
      Λ.real (S ∩ {θ | θ t = false}) = Λ.real S * (1 - p) := by
    have hαu : α * u ≤ 1 / 4 := by nlinarith
    have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0.le
    cases t with
    | zero =>
      have hbf : b = false := by
        cases b
        · rfl
        · rw [price_zero] at hb; simp only [after, ite_true, Bool.false_eq_true, ite_false] at hb
          linarith [hδ.2]
      have h1 : S = univ := by ext; simp [hS]
      have h2 := prob_add Λ 0
      have h3 := h.prob_le 0
      have h4 : 0 ≤ Λ.real {θ : ℕ → Bool | θ 0 = true} := measureReal_nonneg
      refine ⟨Λ.real {θ | θ 0 = true}, h4, measureReal_le_one, fun _ ↦ by linarith,
        fun h5 ↦ absurd (hbf.symm.trans h5) (by decide), ?_, ?_⟩
      · rw [h1, univ_inter, probReal_univ, one_mul]
      · rw [h1, univ_inter, probReal_univ, one_mul]; linarith
    | succ n =>
      have h1 : ∀ c, Λ.real (S ∩ {θ | θ (n + 1) = c}) =
          Λ.real S * (rates u hu0 hu1).trans α (θ₀ n) c :=
        fun c ↦ h.chain.given_past n θ₀ c
      have hbn : b = θ₀ n := by
        rw [price_succ] at hb
        by_contra h6
        cases b <;> cases hθ : θ₀ n <;> rw [hθ] at hb h6 <;>
          simp only [after, ite_true, Bool.false_eq_true, ite_false] at hb <;>
            first | exact h6 rfl | linarith [hδ.2]
      rw [h1, h1, ← hbn]
      cases b
      · refine ⟨α * u, hαu0, by linarith, fun _ ↦ by linarith,
          fun h5 ↦ absurd h5 (by decide), ?_, ?_⟩
        · rw [trans_ft]
        · rw [trans_ff]
      · refine ⟨1 - α, by linarith, by linarith, fun h5 ↦ absurd h5 (by decide),
          fun _ ↦ by linarith, ?_, ?_⟩
        · rw [trans_tt]
        · rw [trans_tf]; ring
  have key : ∀ z, ∫ θ in S, z * economy.σ j z (asks δ hδ θ t).posted (θ t) ∂Λ =
      Λ.real S * exProfit δ p b z := by
    intro z
    have h1 : ∀ θ ∈ S, z * economy.σ j z (asks δ hδ θ t).posted (θ t) = z * sold δ b (θ t) z := by
      intro θ hθ
      rw [posted_asks]
      rw [sold_eq' hδ0 hδ.2 (p := fun _ ↦ price δ θ t) (hpr θ hθ)]
    rw [setIntegral_congr_fun hSm h1]
    have h2 := integral_comp_eq_sum (μ := Λ.restrict S) (g := fun θ : ℕ → Bool ↦ θ t)
      (measurable_pi_apply t) fun c ↦ z * sold δ b c z
    refine h2.trans ?_
    have h3 : ∀ c, (Λ.restrict S).real {θ | θ t = c} = Λ.real (S ∩ {θ | θ t = c}) := fun c ↦ by
      have h4 : MeasurableSet {θ : ℕ → Bool | θ t = c} :=
        measurableSet_eq_fun (measurable_pi_apply t) measurable_const
      rw [measureReal_restrict_apply h4, inter_comm]
    rw [Fintype.sum_bool, h3, h3, hpt, hpf]
    unfold exProfit; ring
  have h1 : ∫ θ in S, price δ θ t * economy.σ j (price δ θ t) (asks δ hδ θ t).posted (θ t) ∂Λ =
      Λ.real S * exProfit δ p b (after δ b) := by
    rw [← key]
    exact setIntegral_congr_fun hSm fun θ hθ ↦ by simp only [hpr θ hθ]
  rw [key, h1, ← sub_nonneg]
  have h2 := mul_le_mul_of_nonneg_left (exProfit_le hδ0 hδ.2 hp0 hp1 hlow hhigh y)
    (measureReal_nonneg (μ := Λ) (s := S))
  linarith

/-- **Footnote to Proposition OA.7.** Under (S⁺), take the asks of part (ii) with `0 < δ ≤ 1/10`.
There are pricing rules generating these asks such that, after any history of positive
probability, switching rules can increase expected discounted profit by at most `11 δ / (1 - β)`.
-/
theorem exists_near_equilibrium (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 4)
    (h : IsLaw u hu0 hu1 α Λ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs (Unit → ℝ) ℝ),
      (∀ θ, economy.Follows ownS measurable_ownS economy.totalSales φ ⊤ (asks δ hδ θ) θ) ∧
      ∀ j i, (market.view ownS measurable_ownS j).IsNearOptimal
        (economy.belief economy.totalSales Λ (asks δ hδ) j) β (fun _ ↦ 11 * δ / (1 - β))
        (φ j i) := by
  -- firms can follow the rule
  obtain ⟨φ, hφ⟩ := Economy.exists_rules (E := economy) (own := ownS) (hown := measurable_ownS)
    (sig := economy.totalSales) (a := asks δ hδ) (Ω₀ := univ) dependsOnPast_asks (by
      intro j i θ _ θ' _ t hpl
      refine price_congr (economy.planned_invariant (Ω₀ := univ) (fun t θ θ' ↦ ∀ s < t, θ s = θ' s)
        (fun _ _ s hs ↦ absurd hs (by omega)) ?_ (mem_univ θ) (mem_univ θ') hpl)
      intro t θ _ θ' _ hrel ha hP hsig _ s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · exact hrel s hs
      have h1 : asks δ hδ θ s = asks δ hδ θ' s := dependsOnPast_asks θ θ' s hrel
      rw [← h1] at hsig
      have h2 := totalSales_ne (hδ := hδ) hδ0 j θ s
      cases hθ : θ s <;> cases hθ' : θ' s <;> rw [hθ, hθ'] at hsig
      · exact absurd hsig h2
      · exact absurd hsig.symm h2)
  refine ⟨φ, fun θ ↦ (hφ θ (mem_univ _)).1, fun j i ↦ ?_⟩
  have hmeas := (dependsOnPast_asks (hδ := hδ)).measurable_truth (E := economy)
    (sig := economy.totalSales) j
  refine View.IsNearOptimal.map (hf := hmeas) hβ0 hβ1 ?_
  refine View.isNearOptimal_of_fibers (K := fun t ↦ Fin t → Bool) hβ0 hβ1 (fun t ↦ pre t)
    (fun t κ ↦ measurable_pre t (measurableSet_singleton κ)) (fun ψ t θ θ' hθ ↦ ?_) fun t θ₀ y hy ↦
      ?_
  · rw [View.comap_hist, View.comap_hist]
    exact Market.view_hist_congr ψ fun s hs ↦
      dependsOnPast_asks.truth_congr j fun r hr ↦ pre_eq_iff.1 hθ r (by omega)
  · have hS : pre t ⁻¹' {pre t θ₀} = {θ : ℕ → Bool | ∀ s < t, θ s = θ₀ s} := by
      ext θ; exact pre_eq_iff
    have h1 : φ j i ((((market.view ownS measurable_ownS j).comap _ hmeas).hist (φ j i)) θ₀ t) =
        price δ θ₀ t := by
      rw [View.comap_hist, ((hφ θ₀ (mem_univ _)).2 j i t).1]
      exact ((hφ θ₀ (mem_univ _)).2 j i t).2
    have hpr : ∀ (z : ℝ) θ, ((market.view ownS measurable_ownS j).comap _ hmeas).profit t z θ =
        z * economy.σ j z (asks δ hδ θ t).posted (θ t) := by
      intro z θ
      simp only [View.profit, View.comap, Market.view, Economy.truth]
      change (z - 0) * _ = _
      rw [sub_zero]; rfl
    rw [h1, hS]
    simp only [hpr]
    have h2 := profit_le_of_past hδ0 hα0 hα1 h hδ j t θ₀ y
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine setIntegral_congr_fun (hS ▸ measurable_pre t (measurableSet_singleton _)) fun θ hθ ↦ ?_
    simp only [price_congr (δ := δ) hθ]

end PublicSales

end PostedPrices
