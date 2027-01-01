/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.PSeries
public import CompetitiveEquilibriumStability.Recovery.Rules
public import PostedPrices.Models.Linear

/-!
# Two examples of pricing rules that use only prices and sales

These examples are in the footnotes to Corollary 1 of the paper and to the text after it. They show
that the corollary needs a condition on the prices at which firms can settle. There is one good with
the demand curves `θ + 1 - x`, where `θ ∈ Θ = [1, 3/2]`, with asks in `[0,2]` and no resale value.
All firms ask `3/2` in the first period.

* **The minimum rule**: each firm adds what it sold to its ask and subtracts one. At uniform prices
  `p`, this is `min {p, θ}`. `RuleExamples.canSettle_minRule`: prices can settle at every
  equilibrium. `RuleExamples.guaranteesRecovery_minRule`: the rule guarantees recovery of the lowest
  one, `1`. This does not contradict Corollary 1, because there is no equilibrium below `1`
  (`RuleExamples.isRegularOrUnique`).
* **The testing rule**: each firm also adds `1/(t+2)` in period `t`.
  `RuleExamples.tendsto_testRule`: prices approach every permanent target.
  `RuleExamples.not_settled_testRule`: they never settle, so that the rule guarantees recovery of
  every equilibrium for a trivial reason (`RuleExamples.guaranteesRecovery_testRule`).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace RuleExamples

/-- One good with asks in `[0,2]`, `k = 0` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

/-- The parameters `θ ∈ [1, 3/2]`. -/
abbrev Param : Type := Icc (1 : ℝ) (3 / 2)

/-- The economies with the demand curves `θ + 1 - x`. -/
def economy : Economy market Param :=
  linearEconomy market (fun θ ↦ θ.1) (fun _ ↦ 1)
    (fun _ θ ↦ ⟨by change 0 + 1 ≤ θ.1; linarith [θ.2.1], by change θ.1 ≤ 2; linarith [θ.2.2]⟩)
    fun _ ↦ ⟨le_rfl, le_rfl⟩

lemma mem_A {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 2) : (fun _ ↦ p) ∈ market.A := fun _ ↦ hp

lemma cu_eq (p : Unit → ℝ) (θ : Param) : economy.cu p θ = fun _ ↦ θ.1 :=
  funext fun _ ↦ linearEconomy.c_eq _ _ _

/-- The only equilibrium of the economy `θ` is `θ`. -/
theorem W_eq (θ : Param) : economy.W θ = {fun _ ↦ θ.1} := by
  ext p
  rw [economy.mem_W_iff, cu_eq, mem_singleton_iff]
  refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
  rw [h]; exact mem_A ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

/-- All equilibria satisfy the second condition of Theorem 1(ii). -/
theorem isRegularOrUnique (θ : Param) : economy.IsRegularOrUnique θ fun _ ↦ θ.1 :=
  Or.inr ⟨by simp only [cu_eq]; exact continuousOn_const, W_eq θ⟩

/-- What firms sell if all ask `p`. -/
lemma σ_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 2) (θ : Param) (j : Unit) :
    economy.σ j p (market.uni fun _ ↦ p) θ = 1 + min (θ.1 - p) 0 := by
  have hA := mem_A hp
  have h1 : economy.σ j p (market.uni fun _ ↦ p) θ = 1 + min (economy.Z j (fun _ ↦ p) θ) 0 :=
    (economy.uniform_outcome hA θ j).1
  have h2 : economy.Z j (fun _ ↦ p) θ = θ.1 - p := by
    have h3 : economy.v j (market.uni fun _ ↦ p) θ =
        DemandCurve.linear (g := market.good j) θ.1 1
          ⟨by change 0 + 1 ≤ θ.1; linarith [θ.2.1], by change θ.1 ≤ 2; linarith [θ.2.2]⟩
          ⟨le_rfl, le_rfl⟩ := rfl
    unfold Economy.Z Economy.D
    rw [h3]
    rcases lt_or_ge p (θ.1 + 1) with h | h
    · rw [DemandCurve.demand_linear (show (market.good j).k ≤ p from hp.1) h]; ring
    · rw [DemandCurve.demand_linear_eq_zero h]
      linarith [hp.2, θ.2.1]
  rw [h1, h2]

open Classical in
/-- The rule by which each firm asks `3/2` in the first period and, after period `t`, its last ask
plus what it sold in this period minus `1`, plus `δ t`. Asks are kept in `[0,2]`. The history is a
list whose length is the current period. -/
def rule (δ : ℕ → ℝ) : RuleProfile market
  | [], _ => AskProfile.const (3 / 2) ⟨by change (0 : ℝ) ≤ 3 / 2; norm_num, by
      change (3 / 2 : ℝ) ≤ 2; norm_num⟩
  | r :: h, j =>
    { toFun := fun i ↦ if AEMeasurable (r j).2 volume then
        market.clamp j ((r j).1 i + (r j).2 i - 1 + δ h.length) else 0
      aemeasurable' := by
        split_ifs with hr
        · exact (market.continuous_clamp j).measurable.comp_aemeasurable
            ((((r j).1.aemeasurable.add hr).sub_const 1).add_const _)
        · exact aemeasurable_const
      mem' := fun i ↦ by
        split_ifs
        · exact market.clamp_mem j _
        · exact ⟨le_rfl, zero_le_two⟩ }

/-- The common price under these rules. -/
def price (δ : ℕ → ℝ) (θ : ℕ → Param) : ℕ → ℝ
  | 0 => 3 / 2
  | t + 1 => min (price δ θ t) (θ t).1 + δ t

variable {δ : ℕ → ℝ}

lemma one_le_price (h0 : ∀ t, 0 ≤ δ t) (θ : ℕ → Param) (t : ℕ) : 1 ≤ price δ θ t := by
  induction t with
  | zero => change (1 : ℝ) ≤ 3 / 2; norm_num
  | succ t ih => exact (le_min ih (θ t).2.1).trans (le_add_of_nonneg_right (h0 t))

lemma price_le_two (h1 : ∀ t, δ t ≤ 1 / 2) (θ : ℕ → Param) (t : ℕ) : price δ θ t ≤ 2 := by
  cases t with
  | zero => change (3 / 2 : ℝ) ≤ 2; norm_num
  | succ t =>
    change min _ _ + δ t ≤ 2
    linarith [min_le_right (price δ θ t) (θ t).1, (θ t).2.2, h1 t]

lemma length_run (Φ : RuleProfile market) (θ : ℕ → Param) (t : ℕ) :
    (economy.run Φ θ t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Economy.run_succ, List.length_cons, ih]

open Classical in
/-- **Firms can follow the rule by looking at their own sales**, and all of them ask the common
price `min {p, θ} + δ`. -/
theorem asks_eq (h0 : ∀ t, 0 ≤ δ t) (h1 : ∀ t, δ t ≤ 1 / 2) (θ : ℕ → Param) (t : ℕ) (j : Unit)
    (i : Firm) : economy.asks (rule δ) θ t j i = price δ θ t := by
  induction t generalizing j i with
  | zero => rfl
  | succ t ih =>
    have hm : ∀ s, price δ θ s ∈ Icc (0 : ℝ) 2 := fun s ↦
      ⟨zero_le_one.trans (one_le_price h0 θ s), price_le_two h1 θ s⟩
    obtain ⟨-, hP⟩ := Economy.posted_eq_uni (p := fun _ ↦ price δ θ t) ih
    -- what firms saw in period `t`
    have hσ : ∀ i, (economy.record (economy.asks (rule δ) θ t) (θ t) j).2 i =
        1 + min ((θ t).1 - price δ θ t) 0 := fun i ↦ by
      change economy.σ j (economy.asks (rule δ) θ t j i) (economy.asks (rule δ) θ t).posted (θ t) =
        _
      rw [ih, hP, σ_eq (hm t)]
    have hmeas : AEMeasurable (economy.record (economy.asks (rule δ) θ t) (θ t) j).2 volume := by
      rw [funext hσ]; exact aemeasurable_const
    change (if AEMeasurable (economy.record (economy.asks (rule δ) θ t) (θ t) j).2 volume then
      market.clamp j (economy.asks (rule δ) θ t j i +
        (economy.record (economy.asks (rule δ) θ t) (θ t) j).2 i - 1 +
          δ (economy.run (rule δ) θ t).length) else 0) = _
    rw [ite_eq_left hmeas, hσ, ih, length_run]
    have h2 : price δ θ t + (1 + min ((θ t).1 - price δ θ t) 0) - 1 + δ t = price δ θ (t + 1) := by
      change _ = min (price δ θ t) (θ t).1 + δ t
      rcases le_total (price δ θ t) (θ t).1 with h | h
      · rw [min_eq_right (by linarith), min_eq_left h]; ring
      · rw [min_eq_left (by linarith), min_eq_right h]; ring
    rw [h2]
    exact market.clamp_of_mem (hm (t + 1))

lemma posted_eq (h0 : ∀ t, 0 ≤ δ t) (h1 : ∀ t, δ t ≤ 1 / 2) (θ : ℕ → Param) (t : ℕ) :
    (economy.asks (rule δ) θ t).posted = market.uni fun _ ↦ price δ θ t :=
  (Economy.posted_eq_uni (p := fun _ ↦ price δ θ t) (asks_eq h0 h1 θ t)).2

/-! ### The minimum rule -/

/-- **The rule in the footnote to Corollary 1**: ask `min {p, θ}` next. -/
def minRule : RuleProfile market := rule fun _ ↦ 0

lemma minRule_asks (θ : ℕ → Param) (t : ℕ) (j : Unit) (i : Firm) :
    economy.asks minRule θ t j i = price (fun _ ↦ 0) θ t :=
  asks_eq (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) θ t j i

/-- If the economy is `θ` from period `T` on and the price in period `t ≥ T` is at least `θ`, all
later prices are `θ`. -/
lemma minRule_price_eq {η : ℕ → Param} {T : ℕ} {θ : Param} {t : ℕ} (ht : T ≤ t)
    (h : θ.1 ≤ price (fun _ ↦ 0) (Economy.switch η T θ) t) {s : ℕ} (hs : t < s) :
    price (fun _ ↦ 0) (Economy.switch η T θ) s = θ.1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    change min _ (Economy.switch η T θ t).1 + 0 = _
    rw [Economy.switch_apply, ite_eq_right (not_lt.2 ht), add_zero, min_eq_right h]
  | succ s hs ih =>
    have hs' : ¬ s < T := by omega
    change min (price (fun _ ↦ 0) (Economy.switch η T θ) s) (Economy.switch η T θ s).1 + 0 = _
    rw [ih, Economy.switch_apply, ite_eq_right hs', add_zero, min_self]

/-- **Prices can settle at every equilibrium** under the minimum rule. -/
theorem canSettle_minRule (θ : Param) : economy.CanSettle minRule θ fun _ ↦ θ.1 := by
  refine ⟨by rw [W_eq]; exact mem_singleton _, fun _ ↦ θ, 1, fun t ht j i ↦ ?_⟩
  rw [minRule_asks]
  have h : (Economy.switch (fun _ ↦ θ) 1 θ) = Economy.switch (fun _ ↦ θ) 0 θ := by
    funext t; simp [Economy.switch_apply]
  rw [h]
  exact minRule_price_eq (Nat.zero_le 0) (by change θ.1 ≤ 3 / 2; exact θ.2.2) (by omega)

/-- The lowest parameter. -/
def lowest : Param := ⟨1, le_rfl, by norm_num⟩

/-- **The minimum rule guarantees recovery of the lowest equilibrium**. After any history, the price
is `1` from the period after the switch on. -/
theorem guaranteesRecovery_minRule : economy.GuaranteesRecovery minRule lowest fun _ ↦ 1 := by
  refine ⟨by rw [W_eq]; exact mem_singleton _, market.A, self_mem_nhdsWithin, subset_rfl, ?_⟩
  intro θ₀ p _ η T _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop T] with t ht
  have h1 := minRule_price_eq (η := η) (θ := lowest) (le_refl T)
    (one_le_price (fun _ ↦ le_rfl) _ T) ht
  have h2 := posted_eq (δ := fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    (Economy.switch η T lowest) t
  change _ = (economy.asks (rule fun _ ↦ 0) (Economy.switch η T lowest) t).posted
  rw [h2, h1]
  rfl

/-! ### The testing rule -/

/-- The increments `1/(t+2)`. -/
def step (t : ℕ) : ℝ := 1 / ((t : ℝ) + 2)

lemma step_pos (t : ℕ) : 0 < step t := by unfold step; positivity

lemma step_le (t : ℕ) : step t ≤ 1 / 2 := by
  unfold step
  exact one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])

/-- **The rule in the footnote after Corollary 1**: ask `min {p, θ} + 1/(t+2)` next. -/
def testRule : RuleProfile market := rule step

lemma testRule_asks (θ : ℕ → Param) (t : ℕ) (j : Unit) (i : Firm) :
    economy.asks testRule θ t j i = price step θ t :=
  asks_eq (fun t ↦ (step_pos t).le) step_le θ t j i

lemma tendsto_sum_step (n : ℕ) :
    Tendsto (fun m ↦ ∑ t ∈ Finset.range m, step (n + t)) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t ↦ (step_pos _).le).1 fun h ↦ ?_
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (n + 2)).1 (h.congr fun t ↦ ?_))
  unfold step; push_cast; ring_nf

/-- After the last change, the price exceeds the target at some date and is `θ + 1/(t+1)` from then
on. -/
theorem testRule_price (η : ℕ → Param) (T : ℕ) (θ : Param) :
    ∃ T', ∀ t ≥ T', price step (Economy.switch η T θ) (t + 1) = θ.1 + step t := by
  set ζ := Economy.switch η T θ with hζ
  have hζt : ∀ t, T ≤ t → (ζ t).1 = θ.1 := fun t ht ↦ by
    rw [hζ, Economy.switch_apply, ite_eq_right (not_lt.2 ht)]
  have hnext : ∀ t, T ≤ t → price step ζ (t + 1) = min (price step ζ t) θ.1 + step t :=
    fun t ht ↦ by
      change min _ (ζ t).1 + step t = _
      rw [hζt t ht]
  -- once the price is at least `θ`, it stays above
  have hup : ∀ t, T ≤ t → θ.1 ≤ price step ζ t →
      ∀ s ≥ t, θ.1 ≤ price step ζ s := by
    intro t ht h s hs
    induction s, hs using Nat.le_induction with
    | base => exact h
    | succ s hs ih =>
      rw [hnext s (ht.trans hs), min_eq_right ih]
      linarith [step_pos s]
  obtain ⟨t₀, ht₀, h₀⟩ : ∃ t ≥ T, θ.1 ≤ price step ζ t := by
    by_contra hcon
    push Not at hcon
    -- otherwise, the harmonic increments add up
    have hsum : ∀ m, price step ζ (T + m) = price step ζ T + ∑ t ∈ Finset.range m,
        step (T + t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, hnext (T + m) (Nat.le_add_right _ _),
          min_eq_left (hcon _ (Nat.le_add_right _ _)).le, ih, Finset.sum_range_succ, add_assoc]
    obtain ⟨m, hm⟩ := ((tendsto_sum_step T).eventually_ge_atTop θ.1).exists
    have h1 := hcon (T + m) (Nat.le_add_right _ _)
    rw [hsum] at h1
    linarith [one_le_price (fun t ↦ (step_pos t).le) ζ T]
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [hnext t (ht₀.trans ht), min_eq_right (hup t₀ ht₀ h₀ t ht)]

/-- **Prices approach every permanent target** under the testing rule, whatever the history. -/
theorem tendsto_testRule (η : ℕ → Param) (T : ℕ) (θ : Param) :
    Tendsto (fun t ↦ (economy.asks testRule (Economy.switch η T θ) t).posted) atTop
      (𝓝 (market.uni fun _ ↦ θ.1)) := by
  obtain ⟨T', hT'⟩ := testRule_price η T θ
  have hstep : Tendsto step atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun t ↦ ?_
    simp [step]
  have h1 : Tendsto (fun t ↦ price step (Economy.switch η T θ) t) atTop (𝓝 θ.1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h2 := hstep.const_add θ.1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop T'] with t ht using (hT' t ht).symm
  have h3 : Tendsto (fun t (_ : Unit) ↦ price step (Economy.switch η T θ) t) atTop
      (𝓝 fun _ ↦ θ.1) := tendsto_pi_nhds.2 fun _ ↦ h1
  refine ((market.continuous_uni.tendsto _).comp h3).congr fun t ↦ ?_
  exact (posted_eq (fun t ↦ (step_pos t).le) step_le _ t).symm

/-- **Prices never settle** under the testing rule. -/
theorem not_settled_testRule (η : ℕ → Param) (T : ℕ) (θ : Param) (p : Unit → ℝ) :
    ¬ economy.Settled testRule η T θ p := by
  intro h
  obtain ⟨T', hT'⟩ := testRule_price η T θ
  set t := max T T' with ht
  have h1 := h (t + 1) (by omega) () 0
  have h2 := h (t + 2) (by omega) () 0
  rw [testRule_asks, hT' _ (le_max_right _ _)] at h1
  rw [testRule_asks, hT' (t + 1) (by omega)] at h2
  have h3 : step (t + 1) < step t := by
    unfold step
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  linarith

/-- The testing rule guarantees recovery of every equilibrium, but only because prices never settle,
so that the condition is empty. -/
theorem guaranteesRecovery_testRule (θ : Param) :
    economy.GuaranteesRecovery testRule θ fun _ ↦ θ.1 :=
  ⟨by rw [W_eq]; exact mem_singleton _, market.A, self_mem_nhdsWithin, subset_rfl,
    fun _ p _ η T hs ↦ absurd hs (not_settled_testRule η T _ p)⟩

end RuleExamples

end PostedPrices
