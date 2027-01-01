/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PublicSales
public import CompetitiveEquilibriumStability.Existence.Uninformed

/-!
# Proposition OA.7(i): public sales hide the shocks

In the example of `CompetitiveEquilibriumStability.Existence.PublicSales`, sellers observe
posted prices, total sales and their own sales (S⁺). In every Nash equilibrium, almost surely
in each period almost every seller asks `1`. The pricing error is positive whenever demand is high.
Always asking `1` is a Nash equilibrium if `u ≤ 2 (1 - β)`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PublicSales

variable {u α β : ℝ} {hu0 : 0 < u} {hu1 : u ≤ 1} {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

lemma v_mono (j : Unit) (P : market.Posted) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    economy.v j P false x ≤ economy.v j P true x := by
  unfold economy
  rw [linearEconomy.v_apply _ _ _ hx.1, linearEconomy.v_apply _ _ _ hx.1, clear_true, clear_false]
  linarith

lemma c_eq (j : Unit) (P : market.Posted) (θ : Bool) : economy.c j P θ = clear θ :=
  linearEconomy.c_eq j P θ

/-- At the uniform price `1`, everything is always sold. -/
lemma x_one {p : Unit → ℝ} (hp : p () = 1) (θ : Bool) (j : Unit) :
    economy.x j (market.uni p) θ = 1 := by
  have hA : p ∈ market.A := mem_A (by linarith) (by linarith)
  refine (economy.uniform_sold hA ((economy.Z_nonneg_iff hA).2 ?_)).1
  rw [Economy.cu, c_eq, show p j = 1 from hp]
  cases θ <;> simp; norm_num

lemma one_mem : (fun _ : Unit ↦ (1 : ℝ)) ∈ market.A := mem_A (by norm_num) (by norm_num)

/-- **Proposition OA.7(i), first part.** In every Nash equilibrium under (S⁺), almost surely in
every period almost every seller asks `1` and all stock sells in either state. -/
theorem always_ask_one
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs (Unit → ℝ) ℝ)}
    {a : (ℕ → Bool) → ℕ → market.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hΛ : IsLaw u hu0 hu1 α Λ)
    (h : economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a) :
    ∀ᵐ θ ∂Λ, ∀ t j, (∀ᵐ i : Firm, a θ t j i = 1) ∧ ∀ c, economy.x j (a θ t).posted c = 1 := by
  have key : ∀ t, ∀ θ ∈ economy.paths φ a, ∀ j, (∀ᵐ i : Firm, a θ t j i = 1) ∧
      (a θ t).posted = market.uni (fun _ ↦ 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro θ hθ
      have hprob := hΛ.prob_le t
      have hadd := prob_add Λ t
      have hT0 : 0 ≤ Λ.real {θ | θ t = true} := measureReal_nonneg
      have h1 : ∀ j, ∀ᵐ i : Firm, a θ t j i = 1 := by
        intro j
        have h2 := Economy.ask_low_of_nothing_learned hβ0 hβ1 h hθ (t := t) (j := j) ?_ rfl
          (by linarith) ?_ (v_mono j _)
        · simpa only [c_eq, clear_false] using h2.1
        · intro θ' hθ' s hs
          rw [(ih s hs θ hθ ()).2, (ih s hs θ' hθ' ()).2]
          exact ⟨rfl, fun l ↦ by rw [x_one rfl, x_one rfl]⟩
        · rw [c_eq, clear_false]; change _ * (7 / 4) < _; linarith
      refine fun j ↦ ⟨h1 j, ?_⟩
      funext l
      rw [Market.uni_apply (one_mem l)]
      exact AskProfile.posted_eq_uniform _ _ (h1 l)
  filter_upwards [h.follows] with θ hθ t j
  refine ⟨(key t θ hθ j).1, fun c ↦ ?_⟩
  rw [(key t θ hθ j).2, x_one rfl]

/-- So the expected pricing error is `π/2` in every period, where `π = u/(1 + u)` is the
probability of high demand, however rare shocks are. -/
theorem expected_distance
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs (Unit → ℝ) ℝ)}
    {a : (ℕ → Bool) → ℕ → market.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hΛ : IsLaw u hu0 hu1 α Λ)
    (h : economy.IsAENash ownS measurable_ownS economy.totalSales Λ β φ a) (t : ℕ) :
    ∫ θ, economy.Γ (a θ t).posted (θ t) ∂Λ = u / (1 + u) / 2 := by
  have h1 : ∫ θ, economy.Γ (a θ t).posted (θ t) ∂Λ = ∫ θ, |1 - clear (θ t)| ∂Λ := by
    refine integral_congr_ae ?_
    filter_upwards [always_ask_one hβ0 hβ1 hΛ h] with θ hθ
    have h2 : (a θ t).posted = market.uni (fun _ ↦ 1) := by
      funext l
      rw [Market.uni_apply (one_mem l)]
      exact AskProfile.posted_eq_uniform _ _ (hθ t l).1
    rw [h2]
    exact linearEconomy.Γ_eq one_mem (θ t)
  rw [h1]
  refine (integral_comp_eq_sum (g := fun θ : ℕ → Bool ↦ θ t) (measurable_pi_apply t)
    fun c ↦ |1 - clear c|).trans ?_
  rw [Fintype.sum_bool, hΛ.stationary t, clear_true, clear_false]
  rw [show |(1 : ℝ) - 3 / 2| = 1 / 2 by rw [abs_of_neg] <;> norm_num]
  norm_num
  ring

/-! ### Existence -/

variable {X : Unit → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  (sig : ∀ j, market.Asks → Bool → X j)

/-- The decision problem of a firm if all others always ask `1`. Firms may also see a signal
`sig`. -/
abbrev problem (j : Unit) : View (market.good j) (ℕ → Bool) (market.Obs (X j) ℝ) :=
  (market.view ownS measurable_ownS j).comap
    (fun θ ↦ economy.truth j (sig j) (fun _ ↦ market.constAsks _ one_mem) θ)
    ((show Economy.DependsOnPast fun _ _ ↦ market.constAsks _ one_mem from
      fun _ _ _ _ ↦ rfl).measurable_truth j)

omit [∀ (j : Unit), MeasurableSingletonClass (X j)] in
lemma problem_profit (j : Unit) (t : ℕ) (y : ℝ) (θ : ℕ → Bool) :
    (problem sig j).profit t y θ = y * if y ≤ clear (θ t) then 1 else 0 := by
  rw [← σ_one (p := fun _ ↦ 1) rfl (θ t) j y]
  simp only [View.profit, View.comap, Market.view, Economy.truth, Market.posted_constAsks]
  change (y - 0) * _ = _
  rw [sub_zero]; rfl

variable (hsig : ∀ j c c', sig j (market.constAsks _ one_mem) c =
    sig j (market.constAsks _ one_mem) c')

omit [∀ (j : Unit), MeasurableSingletonClass (X j)] in
include hsig in
lemma problem_see (j : Unit) (t : ℕ) {y : ℝ} (hy : y ≤ 1) (θ θ' : ℕ → Bool) :
    (problem sig j).see t y θ = (problem sig j).see t y θ' := by
  have h1 : ∀ c, economy.σ j y (market.uni fun _ ↦ 1) c = 1 := fun c ↦ by
    rw [σ_one rfl, ite_eq_left]; cases c <;> simp <;> linarith
  have h3 : ∀ θ : ℕ → Bool, (problem sig j).see t y θ =
      (market.uni fun _ ↦ 1, sig j (market.constAsks _ one_mem) false, 1) := by
    intro θ
    refine Prod.ext (Market.posted_constAsks one_mem) (Prod.ext (hsig j _ _) ?_)
    change share y ((market.constAsks _ one_mem).posted j) _ = 1
    rw [Market.posted_constAsks]
    exact h1 (θ t)
  rw [h3, h3]

include hsig in
omit [∀ (j : Unit), MeasurableSingletonClass (X j)] in
/-- As long as a firm asks no more than `1`, it learns nothing. -/
lemma path_congr (j : Unit) (ψ : PricingRule (market.good j) (market.Obs (X j) ℝ))
    (h : List (ℝ × market.Obs (X j) ℝ)) (θ θ' : ℕ → Bool) {n : ℕ}
    (hn : ∀ m < n, ψ ((problem sig j).path ψ θ' h m) ≤ 1) :
    (problem sig j).path ψ θ h n = (problem sig j).path ψ θ' h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih fun m hm ↦ hn m (by omega)
    rw [View.path_succ, View.path_succ, h1,
      problem_see sig hsig j _ (hn n (Nat.lt_succ_self n)) θ θ']

lemma integral_clear (hΛ : IsLaw u hu0 hu1 α Λ) (F : Bool → ℝ) (t : ℕ) :
    ∫ θ, F (θ t) ∂Λ = u / (1 + u) * F true + (1 - u / (1 + u)) * F false := by
  refine (integral_comp_eq_sum (g := fun θ : ℕ → Bool ↦ θ t) (measurable_pi_apply t) F).trans ?_
  have h1 := prob_add Λ t
  rw [Fintype.sum_bool, hΛ.stationary t]
  rw [hΛ.stationary t] at h1
  rw [show Λ.real {θ | θ t = false} = 1 - u / (1 + u) by linarith]

include hsig in
/-- If `u ≤ 2 (1 - β)` and the signal does not distinguish the economies when all firms ask `1`,
the constant rule profile is a Nash equilibrium when sellers ask `1` after every history. -/
theorem isNash_one_of_signal (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : u ≤ 2 * (1 - β))
    (hΛ : IsLaw u hu0 hu1 α Λ) :
    economy.IsNash ownS measurable_ownS sig Λ β
      (Economy.constRules (fun _ ↦ 1) one_mem) fun _ _ ↦ market.constAsks _ one_mem := by
  have hdep : Economy.DependsOnPast fun (_ : ℕ → Bool) (_ : ℕ) ↦ market.constAsks _ one_mem :=
    fun _ _ _ _ ↦ rfl
  have hid : Λ.map id = Λ := Measure.map_id
  have hmeas := fun j ↦ hdep.measurable_truth (E := economy) (sig := sig) j
  have key := Economy.isNash_of_state (E := economy) (own := ownS) (hown := measurable_ownS)
    (sig := sig) (ν := Λ) (θ := id) (a := fun _ _ ↦ market.constAsks _ one_mem)
    (φ := Economy.constRules (fun _ ↦ 1) one_mem) hβ0 hβ1 measurable_id
    (fun j ↦ (hmeas j).aemeasurable) hmeas
    (Eventually.of_forall fun θ t j ↦ Eventually.of_forall fun i ↦ rfl) ?_
  · rwa [hid] at key
  intro j i
  change (problem sig j).IsOptimal Λ β (PricingRule.const 1 (one_mem j))
  set φ : PricingRule (market.good j) (market.Obs (X j) ℝ) :=
    PricingRule.const 1 (one_mem j) with hφ
  have h1β : 0 < 1 - β := by linarith
  rw [View.isOptimal_iff_setIntegral]
  intro h hpos ψ
  -- on the path of play, nothing is learned
  have hevent : (problem sig j).event φ h = univ := by
    obtain ⟨θ₀, hθ₀⟩ := nonempty_of_measure_ne_zero hpos
    refine eq_univ_of_forall fun θ ↦ ?_
    exact (path_congr sig hsig j φ [] θ θ₀ fun m _ ↦ le_rfl).trans hθ₀
  rw [hevent, Measure.restrict_univ, View.integral_payoff hβ0 hβ1, View.integral_payoff hβ0 hβ1]
  have hone : ∀ n, ∫ θ, (problem sig j).laterProfit φ h n θ ∂Λ = 1 := by
    intro n
    have : ∀ θ, (problem sig j).laterProfit φ h n θ = 1 := fun θ ↦ by
      simp only [View.laterProfit_eq]
      rw [problem_profit, hφ, PricingRule.const_apply, ite_eq_left, mul_one]
      cases θ (h.length + n) <;> simp; norm_num
    simp [this]
  simp only [hone, mul_one]
  rw [tsum_geometric_of_lt_one hβ0 hβ1]
  set π := u / (1 + u) with hπ
  have hu' : 0 < 1 + u := by linarith
  have hπ0 : 0 ≤ π := by positivity
  have hπ1 : π * (3 / 2 - β) ≤ 1 - β := by
    rw [hπ, div_mul_eq_mul_div, div_le_iff₀ hu']; nlinarith
  -- what other rules bring in each period
  have hu_nonneg : ∀ n, 0 ≤ ∫ θ, (problem sig j).laterProfit ψ h n θ ∂Λ := fun n ↦
    integral_nonneg fun θ ↦ View.laterProfit_nonneg _ _ _ _
  have hint := fun n ↦ View.integrable_laterProfit (V := problem sig j) Λ ψ h n
  have hintF : ∀ (F : Bool → ℝ) t, Integrable (fun θ : ℕ → Bool ↦ F (θ t)) Λ := fun F t ↦
    KnownAt.integrable (Ω₀ := univ) (by simp) (n := t + 1) fun ω _ ω' _ hω ↦ by
      rw [hω t (Nat.lt_succ_self t)]
  have hgen : ∀ n, ∫ θ, (problem sig j).laterProfit ψ h n θ ∂Λ ≤ 1 + π / 2 := by
    intro n
    refine (integral_mono (hint n) (hintF clear (h.length + n)) fun θ ↦ ?_).trans ?_
    · simp only [View.laterProfit_eq]
      rw [problem_profit]
      split_ifs with h1
      · simpa using h1
      · rw [mul_zero]; cases θ (h.length + n) <;> simp; norm_num
    · rw [integral_clear hΛ, clear_true, clear_false]; linarith
  let θ₀ : ℕ → Bool := fun _ ↦ false
  by_cases hex : ∃ n, 1 < ψ ((problem sig j).path ψ θ₀ h n)
  · classical
    set τ := Nat.find hex with hτ
    have hτ1 : 1 < ψ ((problem sig j).path ψ θ₀ h τ) := Nat.find_spec hex
    have hτ2 : ∀ m < τ, ψ ((problem sig j).path ψ θ₀ h m) ≤ 1 := fun m hm ↦
      not_lt.1 (Nat.find_min hex hm)
    have hbefore : ∀ n < τ, ∫ θ, (problem sig j).laterProfit ψ h n θ ∂Λ ≤ 1 := by
      intro n hn
      refine (integral_mono (hint n) (integrable_const 1) fun θ ↦ ?_).trans (by simp)
      simp only [View.laterProfit_eq]
      rw [path_congr sig hsig j ψ h θ θ₀ fun m hm ↦ hτ2 m (hm.trans hn)]
      refine (View.profit_le_sub (ψ.mem _) _ _).trans ?_
      change _ - (0 : ℝ) ≤ 1
      rw [sub_zero]; exact hτ2 n hn
    have hat : ∫ θ, (problem sig j).laterProfit ψ h τ θ ∂Λ ≤ 3 / 2 * π := by
      refine (integral_mono (hint τ) (hintF (fun c ↦ if c then 3 / 2 else 0) (h.length + τ))
        fun θ ↦ ?_).trans ?_
      · simp only [View.laterProfit_eq]
        rw [path_congr sig hsig j ψ h θ θ₀ fun m hm ↦ hτ2 m hm, problem_profit]
        generalize ψ ((problem sig j).path ψ θ₀ h τ) = y at hτ1 ⊢
        cases θ (h.length + τ)
        · rw [clear_false, ite_eq_right (not_le.2 hτ1)]; simp
        · rw [clear_true, ite_eq_left rfl]
          split_ifs with h1
          · simpa using h1
          · norm_num
      · rw [integral_clear hΛ (fun c ↦ if c then 3 / 2 else 0)]; simp; linarith
    have key := tsum_le_of_potential hβ0 (W := fun n ↦ if n ≤ τ then (1 - β)⁻¹
      else (1 + π / 2) * (1 - β)⁻¹) hu_nonneg (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    · simpa using key
    have hinv : (1 - β) * (1 - β)⁻¹ = 1 := mul_inv_cancel₀ h1β.ne'
    have hinv0 : 0 < (1 - β)⁻¹ := inv_pos.2 h1β
    rcases lt_trichotomy n τ with hn | hn | hn
    · rw [ite_eq_left (Nat.succ_le_of_lt hn), ite_eq_left hn.le]
      have := hbefore n hn
      linarith
    · rw [ite_eq_right (by omega), ite_eq_left hn.le, hn]
      have h2 : π * (3 / 2 - β) * (1 - β)⁻¹ ≤ (1 - β) * (1 - β)⁻¹ :=
        mul_le_mul_of_nonneg_right hπ1 hinv0.le
      have h3 : 3 / 2 * π = 3 / 2 * π * ((1 - β) * (1 - β)⁻¹) := by rw [hinv, mul_one]
      have h4 : (1 - β)⁻¹ = 1 + β * (1 - β)⁻¹ := by linarith
      nlinarith
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h2 := hgen n
      have h3 : (1 + π / 2) * (1 - β)⁻¹ = (1 + π / 2) + β * ((1 + π / 2) * (1 - β)⁻¹) := by
        linear_combination (1 + π / 2) * hinv
      linarith
  · push Not at hex
    have key := tsum_le_of_potential hβ0 (W := fun _ ↦ (1 - β)⁻¹) hu_nonneg
      (fun n ↦ by positivity) fun n ↦ ?_
    · exact key
    have h1 : ∫ θ, (problem sig j).laterProfit ψ h n θ ∂Λ ≤ 1 := by
      refine (integral_mono (hint n) (integrable_const 1) fun θ ↦ ?_).trans (by simp)
      simp only [View.laterProfit_eq]
      rw [path_congr sig hsig j ψ h θ θ₀ fun m _ ↦ hex m]
      refine (View.profit_le_sub (ψ.mem _) _ _).trans ?_
      change _ - (0 : ℝ) ≤ 1
      rw [sub_zero]; exact hex n
    have hinv : (1 - β) * (1 - β)⁻¹ = 1 := mul_inv_cancel₀ h1β.ne'
    linarith

/-- **Proposition OA.7(i)**, second part. If `u ≤ 2 (1 - β)`, it is a Nash equilibrium under (S⁺)
that all firms ask `1` after every history. -/
theorem isNash_one (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : u ≤ 2 * (1 - β)) (hΛ : IsLaw u hu0 hu1 α Λ) :
    economy.IsNash ownS measurable_ownS economy.totalSales Λ β
      (Economy.constRules (fun _ ↦ 1) one_mem) fun _ _ ↦ market.constAsks _ one_mem := by
  refine isNash_one_of_signal _ (fun j c c' ↦ ?_) hβ0 hβ1 hu hΛ
  funext l
  unfold Economy.totalSales
  rw [Market.posted_constAsks]
  exact (x_one rfl c l).trans (x_one rfl c' l).symm

/-- **Footnote to Proposition OA.7.** If `u ≤ 2 (1 - β)`, it is also a Nash equilibrium under (S),
where firms see only posted prices and their own sales, that all firms ask `1` after every history.
So the equilibrium of part (ii), in which prices follow demand, is not the only one. -/
theorem isNash_one_ownSales (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : u ≤ 2 * (1 - β))
    (hΛ : IsLaw u hu0 hu1 α Λ) :
    economy.IsNash ownS measurable_ownS noSignal Λ β
      (Economy.constRules (fun _ ↦ 1) one_mem) fun _ _ ↦ market.constAsks _ one_mem :=
  isNash_one_of_signal _ (fun _ _ _ ↦ rfl) hβ0 hβ1 hu hΛ

end PublicSales

end PostedPrices
