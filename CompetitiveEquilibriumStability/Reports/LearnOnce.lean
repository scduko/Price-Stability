/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Reports.Bit
public import PostedPrices.Equilibrium.Convergence
public import PostedPrices.Models.Linear

/-!
# The baker, and what one more bit of information does

This file formalizes the example of the baker in the introduction of the paper and the direct
comparison of the reports (C) and (C⁻) in Section 4.3. There is one good with the demand curves
`c(θ) + s(θ) (1 - x)`, and the economy `θ` is drawn once.

* `linearEconomy.exists_nash_learn_once`: if what firms see when they turn customers away at the
  price `p₀` tells them the clearing price, and `p₀` is the best ask in the first period alone, then
  it is a Nash equilibrium for every discount factor to ask `p₀` in the first period and the
  clearing price afterwards;
* `Baker.isNash_stay_iff` gives the exact condition `ε d / (1 - β) ≤ 1 - ε` for always
  asking `1` under (S). The strict case is `Baker.isNash_stay`.
* `Baker.exists_nash_learn` uses the strict inequality. With either turnaway report the
  initial ask of `1` identifies the state and sellers can charge the clearing price thereafter.
* `ManySteps.isNash_stay_cminus` uses a geometric draw `N` and clearing price `1 + d r ^ N`.
  If `β < r < 1` and `0 < d < r (r - β)`, sellers can keep asking `1` under (C⁻).
* `ManySteps.exists_nash_learn_c` shows that under (C) one period suffices for learning
  when `0 < d ≤ r²`.
* `ManySteps.tendsto_of_isNash`: under (C), every Nash equilibrium converges to the clearing price
  in every state.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Learning in the first period -/

namespace linearEconomy

variable {Θ : Type*} {M : Market Unit} {c s : Θ → ℝ}
  {hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j)} {hs : ∀ θ, s θ ∈ Icc M.b M.B}

/-- The price `p₀` in the first period and the clearing price of the first economy afterwards. -/
def learnPrice (c : Θ → ℝ) (p₀ : ℝ) (θ : ℕ → Θ) : ℕ → ℝ
  | 0 => p₀
  | _ + 1 => c (θ 0)

variable {p₀ : ℝ}

lemma learnPrice_mem (hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j))
    (hp : ∀ j, p₀ ∈ (M.good j).A) (θ : ℕ → Θ) (t : ℕ) : (fun _ ↦ learnPrice c p₀ θ t) ∈ M.A := by
  intro j
  cases t with
  | zero => exact hp j
  | succ t =>
    refine ⟨?_, (hc j (θ 0)).2⟩
    change M.k j ≤ c (θ 0)
    linarith [(hc j (θ 0)).1, M.κ_pos]

/-- The asks if firms ask `p₀` in the first period and the clearing price afterwards. -/
def learnAsks (hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j))
    (hp : ∀ j, p₀ ∈ (M.good j).A) (θ : ℕ → Θ) (t : ℕ) : M.Asks :=
  M.constAsks (fun _ ↦ learnPrice c p₀ θ t) (learnPrice_mem hc hp θ t)

variable {hp : ∀ j, p₀ ∈ (M.good j).A}

@[simp] lemma learnAsks_apply (θ : ℕ → Θ) (t : ℕ) (j : Unit) (i : Firm) :
    learnAsks hc hp θ t j i = learnPrice c p₀ θ t := rfl

@[simp] lemma posted_learnAsks (θ : ℕ → Θ) (t : ℕ) :
    (learnAsks hc hp θ t).posted = M.uni fun _ ↦ learnPrice c p₀ θ t := Market.posted_constAsks _

lemma dependsOnPast_learnAsks : Economy.DependsOnPast (learnAsks hc hp) := fun θ θ' t h ↦ by
  have h1 : learnPrice c p₀ θ t = learnPrice c p₀ θ' t := by
    cases t with
    | zero => rfl
    | succ t => simp only [learnPrice, h 0 (Nat.succ_pos t)]
  have h2 : (fun _ : Unit ↦ learnPrice c p₀ θ t) = fun _ ↦ learnPrice c p₀ θ' t := by rw [h1]
  unfold learnAsks
  congr 1

/-- **Learning in one period**. The economy is drawn once from `μ`, and `p₀` is at most the clearing
price in every economy. Suppose that what firms see if they ask `p₀` tells them the clearing price,
and that no other ask brings a higher expected profit in the first period. Then there is a Nash
equilibrium, for every discount factor, in which all firms ask `p₀` in the first period and the
clearing price from then on. -/
theorem exists_nash_learn_once [Countable Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y} (hown : Measurable own) (hle : ∀ θ, p₀ ≤ c θ)
    (hinfo : ∀ θ θ', own (1, (c θ - p₀) / s θ) = own (1, (c θ' - p₀) / s θ') → c θ = c θ')
    (hbest : ∀ j, ∀ y ∈ (M.good j).A, (y - M.k j) * μ.real {θ | y ≤ c θ} ≤ p₀ - M.k j) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (M.good j) (M.Obs Unit Y), ∀ β, 0 ≤ β → β < 1 →
      (linearEconomy M c s hc hs).IsNash own hown noSignal (μ.map fun θ _ ↦ θ) β φ
        (learnAsks hc hp) := by
  set E := linearEconomy M c s hc hs with hE
  set Ω₀ : Set (ℕ → Θ) := range fun (θ : Θ) (_ : ℕ) ↦ θ with hΩ₀
  -- firms can follow the plan
  obtain ⟨φ, hφ⟩ := Economy.exists_rules (E := E) (own := own) (hown := hown) (sig := noSignal)
    (Ω₀ := Ω₀) (dependsOnPast_learnAsks (hc := hc) (hp := hp)) (by
      intro j i θ hθ θ' hθ' t hpl
      have key : 0 < t → c (θ 0) = c (θ' 0) := by
        refine E.planned_invariant (Rel := fun t θ θ' ↦ 0 < t → c (θ 0) = c (θ' 0))
          (Ω₀ := Ω₀) (fun _ _ h ↦ absurd h (lt_irrefl 0)) ?_ hθ hθ' hpl
        intro t θ _ θ' _ hrel _ _ _ hobs _
        cases t with
        | succ t => exact hrel (Nat.succ_pos t)
        | zero =>
          have hA : (fun _ ↦ p₀ : Unit → ℝ) ∈ M.A := hp
          have h1 : ∀ θ₀, E.σ j p₀ (M.uni fun _ ↦ p₀) θ₀ = 1 := fun θ₀ ↦ by
            rw [hE, σ_low hA (hle θ₀), ite_eq_left (hle θ₀)]
          have h2 : ∀ θ₀, E.q j p₀ (M.uni fun _ ↦ p₀) θ₀ = (c θ₀ - p₀) / s θ₀ := fun θ₀ ↦
            q_low (p := fun _ ↦ p₀) hA (hle θ₀) j
          simp only [learnAsks_apply, posted_learnAsks, learnPrice, h1, h2] at hobs
          exact hinfo _ _ hobs
      cases t with
      | zero => rfl
      | succ t => exact key (Nat.succ_pos t))
  refine ⟨φ, fun β hβ0 hβ1 ↦ Economy.isNash_of_countable hβ0 hβ1 ?_ fun j i ↦ ?_⟩
  · have h1 : ∀ᵐ η ∂(μ.map fun (θ : Θ) (_ : ℕ) ↦ θ), η ∈ Ω₀ := by
      have h2 : (Ω₀ : Set (ℕ → Θ)).Countable := countable_range _
      exact (ae_map_iff (p := fun η ↦ η ∈ Ω₀)
        (measurable_of_countable fun (θ : Θ) (_ : ℕ) ↦ θ).aemeasurable h2.measurableSet).2
        (Eventually.of_forall fun θ ↦ mem_range_self θ)
    exact h1.mono fun θ hθ ↦ (hφ θ hθ).1
  -- after the first period, firms know the clearing price
  have hprofit : ∀ t y θ, ((M.view own hown j).comap
      (fun θ ↦ E.truth j (noSignal j) (learnAsks hc hp fun _ ↦ θ) fun _ ↦ θ)
        (measurable_of_countable _)).profit t y θ =
      (y - M.k j) * if y ≤ c θ then 1 else 0 := by
    intro t y θ
    have h1 : learnPrice c p₀ (fun _ ↦ θ) t ≤ c θ := by
      cases t with
      | zero => exact hle θ
      | succ t => exact le_rfl
    have h2 := σ_low (hc := hc) (hs := hs) (learnPrice_mem hc hp (fun _ ↦ θ) t) (θ := θ) h1 j y
    rw [← h2, ← posted_learnAsks (hc := hc) (hp := hp)]
    rfl
  refine View.isOptimal_of_fibers hβ0 hβ1 (K := fun _ ↦ Option Θ)
    (fun t θ ↦ if t = 0 then none else some θ) (fun t κ ↦ MeasurableSet.of_discrete) ?_ ?_
  · intro ψ t θ θ' h
    cases t with
    | zero => rfl
    | succ t =>
      have : θ = θ' := by simpa using h
      rw [this]
  · intro t θ₀ y hy
    have hask : φ j i (((M.view own hown j).comap
        (fun θ ↦ E.truth j (noSignal j) (learnAsks hc hp fun _ ↦ θ) fun _ ↦ θ)
          (measurable_of_countable _)).hist (φ j i) θ₀ t) = learnPrice c p₀ (fun _ ↦ θ₀) t := by
      have h1 := (hφ (fun _ ↦ θ₀) (mem_range_self θ₀)).2 j i t
      rw [View.comap_hist, h1.1, h1.2]; rfl
    rw [hask]
    simp only [hprofit]
    cases t with
    | zero =>
      have h1 : (fun θ : Θ ↦ if (0 : ℕ) = 0 then none else some θ) ⁻¹' {none} = univ := by
        ext; simp
      simp only [ite_true] at h1 ⊢
      rw [h1, Measure.restrict_univ, learnPrice]
      have h2 : ∀ θ, (if p₀ ≤ c θ then (1 : ℝ) else 0) = 1 := fun θ ↦ ite_eq_left (hle θ)
      simp only [h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
        mul_one, one_mul]
      have h3 : (fun θ ↦ if y ≤ c θ then (1 : ℝ) else 0) = {θ | y ≤ c θ}.indicator fun _ ↦ 1 := by
        funext θ; simp [indicator]
      rw [h3, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
      exact hbest j y hy
    | succ t =>
      have h1 : (fun θ : Θ ↦ if t + 1 = 0 then none else some θ) ⁻¹'
          {if t + 1 = 0 then none else some θ₀} = {θ₀} := by
        ext θ; simp
      rw [h1, integral_singleton, integral_singleton]
      refine smul_le_smul_of_nonneg_left ?_ measureReal_nonneg
      change _ ≤ (c θ₀ - M.k j) * if c θ₀ ≤ c θ₀ then 1 else 0
      rw [ite_eq_left le_rfl]
      split_ifs with h2
      · linarith
      · rw [mul_zero]; linarith [(hc j θ₀).1, M.κ_pos]

end linearEconomy

/-! ### The baker -/

namespace Baker

/-- One good with zero cost, asks in `[0,2]` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

variable {d ε β : ℝ}

/-- The clearing price is `1`, or `1 + d` if demand has risen. -/
def clear (d : ℝ) (θ : Bool) : ℝ := if θ then 1 + d else 1

lemma clear_mem (hd : d ∈ Ioc (0 : ℝ) 1) (j : Unit) (θ : Bool) :
    clear d θ ∈ Icc (market.k j + market.κ) (market.abar j) := by
  change 0 + 1 ≤ clear d θ ∧ clear d θ ≤ 2
  cases θ <;> simp only [clear, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> linarith [hd.1, hd.2]

/-- The economies with the inverse demand `c + 1 - x`, where `c` is the clearing price. -/
def economy (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) : Economy market Bool :=
  linearEconomy market (clear d) (fun _ ↦ 1) (clear_mem hd) fun _ ↦ ⟨le_rfl, le_rfl⟩

variable {hd : d ∈ Ioc (0 : ℝ) 1}

lemma one_mem : (fun _ ↦ 1 : Unit → ℝ) ∈ market.A := fun _ ↦ ⟨zero_le_one, one_le_two⟩

lemma cu_eq (p : Unit → ℝ) (θ : Bool) (j : Unit) : (economy d hd).cu p θ j = clear d θ :=
  linearEconomy.c_eq _ _ _

/-- The price `1` is the equilibrium if demand has not risen. -/
lemma one_mem_W : (fun _ ↦ 1 : Unit → ℝ) ∈ (economy d hd).W false :=
  (economy d hd).mem_W_iff.2 ⟨one_mem, funext fun j ↦ by rw [cu_eq]; simp [clear]⟩

/-- **The trade-off of the baker who sees only sales** (after Theorem 2). Demand has risen for good
with probability `ε`. If firms see posted prices and their own sales, it is a Nash equilibrium that
all of them ask `1` for ever if and only if `ε d / (1 - β) ≤ 1 - ε`. -/
theorem isNash_stay_iff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (economy d hd).IsNash ownS measurable_ownS noSignal
      (twoPoint ε (fun _ ↦ true) (fun _ ↦ false)) β (Economy.constRules (fun _ ↦ 1) one_mem)
      (fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem) ↔ ε * d / (1 - β) ≤ 1 - ε := by
  refine (Economy.isNash_const_iff (E := economy d hd) hβ0 hβ1 hε one_mem_W (fun j ↦ ?_)).trans ?_
  · rw [(economy d hd).Z_nonneg_iff one_mem, cu_eq]
    simp only [clear, ite_true]; linarith [hd.1]
  · have key : ∀ j : Unit, ((economy d hd).cu (fun _ ↦ 1) true j - 1 ≤
        (1 - β) * ((1 - ε) / ε) * (1 - market.k j) ↔ ε * d / (1 - β) ≤ 1 - ε) := fun j ↦ by
      rw [cu_eq]
      change (if true then 1 + d else 1) - 1 ≤ (1 - β) * ((1 - ε) / ε) * (1 - 0) ↔ _
      rw [ite_eq_left rfl, add_sub_cancel_left, sub_zero, mul_one, mul_div_assoc',
        le_div_iff₀ hε.1, div_le_iff₀ (sub_pos.2 hβ1)]
      constructor <;> intro h <;> linarith
    exact ⟨fun h ↦ (key ()).1 (h ()), fun h j ↦ (key j).2 h⟩

/-- **The baker who sees only sales**. Demand has risen for good with probability `ε`. If
`ε d < (1 - ε)(1 - β)` and firms see posted prices and their own sales, it is a Nash equilibrium
that all of them ask `1` for ever. -/
theorem isNash_stay (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : ε * d < (1 - ε) * (1 - β)) :
    (economy d hd).IsNash ownS measurable_ownS noSignal
      (twoPoint ε (fun _ ↦ true) (fun _ ↦ false)) β (Economy.constRules (fun _ ↦ 1) one_mem)
      (fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem) :=
  (isNash_stay_iff hβ0 hβ1 hε).2 (by rw [div_le_iff₀ (sub_pos.2 hβ1)]; exact h.le)

/-- **The baker who sees unmet demand**. At the price `1`, unmet demand is `d` if demand has risen
and zero otherwise. Suppose that firms see at least whether they turn customers away. If
`ε d < (1 - ε)(1 - β)`, there is a Nash equilibrium in which all firms ask `1` on the first day and
the clearing price from then on. -/
theorem exists_nash_learn {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {own : ℝ × ℝ → Y} (hown : Measurable own)
    (hinfo : ∀ z z', own z = own z' → (0 < z.2 ↔ 0 < z'.2))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : ε ∈ Ioo (0 : ℝ) 1) (h : ε * d < (1 - ε) * (1 - β)) :
    (∀ θ j, (economy d hd).q j 1 (market.uni fun _ ↦ 1) θ = if θ then d else 0) ∧
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      (economy d hd).IsNash own hown noSignal ((twoPoint ε true false).map fun θ _ ↦ θ) β φ
        (linearEconomy.learnAsks (c := clear d) (clear_mem hd) one_mem) := by
  have hle : ∀ θ, 1 ≤ clear d θ := fun θ ↦ by
    cases θ <;> simp only [clear, ite_true, Bool.false_eq_true, ite_false] <;> linarith [hd.1]
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
  have := isProbabilityMeasure_twoPoint hε' true false
  refine ⟨fun θ j ↦ ?_, ?_⟩
  · refine (linearEconomy.q_low (p := fun _ ↦ 1) one_mem (hle θ) j).trans ?_
    cases θ <;> simp [clear]
  · refine (linearEconomy.exists_nash_learn_once (μ := twoPoint ε true false) hown hle ?_ ?_).imp
      fun φ hφ ↦ hφ β hβ0 hβ1
    · intro θ θ' hobs
      have h1 := hinfo _ _ hobs
      have hd0 := hd.1
      cases θ <;> cases θ' <;> simp_all [clear]
    · intro j y hy
      have hy0 : 0 ≤ y := hy.1
      -- the probability that an ask is sold
      have h1 : (twoPoint ε true false).real {θ | y ≤ clear d θ} =
          ε * (if y ≤ 1 + d then 1 else 0) + (1 - ε) * (if y ≤ 1 then 1 else 0) := by
        have h2 := integral_twoPoint hε' true false
          (f := fun θ ↦ if y ≤ clear d θ then (1 : ℝ) else 0) (measurable_of_countable _)
        have h3 : (fun θ ↦ if y ≤ clear d θ then (1 : ℝ) else 0) =
            {θ | y ≤ clear d θ}.indicator fun _ ↦ 1 := by funext θ; simp [indicator]
        rw [h3, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one] at h2
        simpa [clear] using h2
      change (y - 0) * _ ≤ 1 - 0
      rw [h1, sub_zero, sub_zero]
      have hd0 := hd.1
      have hε0 := hε.1
      have hε1 := hε.2
      have h4 : (1 - ε) * (1 - β) ≤ 1 - ε := mul_le_of_le_one_right (by linarith) (by linarith)
      split_ifs with h5 h6 h6
      · linarith
      · nlinarith
      · exact absurd (h6.trans (by linarith)) h5
      · simp

end Baker

/-! ### Volumes of unmet demand and a single bit -/

namespace ManySteps

/-- One good with zero cost, asks in `[0,2]` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

variable {r : unitInterval} {d β : ℝ}

/-- The clearing price `Y = 1 + d r ^ N`. -/
def clear (r : unitInterval) (d : ℝ) (n : ℕ) : ℝ := 1 + d * (r : ℝ) ^ n

lemma clear_mem (hd : d ∈ Ioc (0 : ℝ) 1) (j : Unit) (n : ℕ) :
    clear r d n ∈ Icc (market.k j + market.κ) (market.abar j) := by
  change 0 + 1 ≤ 1 + d * (r : ℝ) ^ n ∧ 1 + d * (r : ℝ) ^ n ≤ 2
  have h1 := mul_nonneg hd.1.le (pow_nonneg r.2.1 n)
  have h2 := mul_le_of_le_one_right hd.1.le (pow_le_one₀ r.2.1 r.2.2 (n := n))
  constructor <;> linarith [hd.2]

/-- The economies with the inverse demand `Y + 1 - x`. -/
def economy (r : unitInterval) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) : Economy market ℕ :=
  linearEconomy market (clear r d) (fun _ ↦ 1) (clear_mem hd) fun _ ↦ ⟨le_rfl, le_rfl⟩

variable {hd : d ∈ Ioc (0 : ℝ) 1}

lemma one_mem : (fun _ ↦ 1 : Unit → ℝ) ∈ market.A := fun _ ↦ ⟨zero_le_one, one_le_two⟩

lemma one_lt_clear (hr0 : 0 < r) (hd0 : 0 < d) (n : ℕ) : 1 < clear r d n := by
  have : 0 < d * (r : ℝ) ^ n := mul_pos hd0 (pow_pos (by exact_mod_cast hr0) n)
  unfold clear; linarith

/-- The state `none` stands for the economy with the highest clearing price. It has probability zero
here. -/
def ofOption : Option ℕ → ℕ
  | none => 0
  | some n => n

/-- If the first component of the mixture has probability zero, the other one is left. -/
lemma map_mixture : (mixture 0 r).map (fun o (_ : ℕ) ↦ ofOption o) =
    (geom r).map fun n (_ : ℕ) ↦ n := by
  have h1 : mixture 0 r = (geom r).map some := by simp [mixture]
  rw [h1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- **Persistent shortage under (C⁻).** For a geometric prior with ratio `β < r < 1` and `0 < d <
r (r - β)`, constant pricing at `1` is a Nash equilibrium. Each possible state has positive
probability and generates a positive queue at every date. -/
theorem isNash_stay_cminus (hβ0 : 0 ≤ β) (hβr : β < r) (hr1 : r < 1) (hd' : d < r * (r - β)) :
    (∀ n, 0 < (geom r).real {n}) ∧
    (∀ n j, 0 < (economy r d hd).q j 1 (market.uni fun _ ↦ 1) n) ∧
    (economy r d hd).IsNash ownCminus measurable_ownCminus noSignal ((geom r).map fun n _ ↦ n) β
      (Economy.constRules (fun _ ↦ 1) one_mem) fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem := by
  have hr0' : (0 : ℝ) < r := hβ0.trans_lt hβr
  have hr0 : 0 < r := by exact_mod_cast hr0'
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hd0 := hd.1
  set E := economy r d hd with hE
  have hlow : ∀ n, 1 ≤ clear r d n := fun n ↦ (one_lt_clear hr0 hd0 n).le
  have hprice : ∀ o, clear r d (ofOption o) = View.geomPrice r 1 d d o := by
    rintro (_ | n) <;> simp [clear, ofOption, View.geomPrice]
  have hsold : ∀ (j : Unit) z n, E.σ j z (market.uni fun _ ↦ 1) n =
      if z ≤ clear r d n then 1 else 0 := fun j z n ↦ linearEconomy.σ_low one_mem (hlow n) j z
  have haway : ∀ (j : Unit), ∀ z ∈ (market.good j).A, ∀ n, z < clear r d n →
      0 < E.q j z (market.uni fun _ ↦ 1) n := fun j z hz n hn ↦ by
    have hZ : 0 ≤ E.Z j (fun _ ↦ 1) n := (E.Z_nonneg_iff one_mem).2 (by
      rw [show E.cu (fun _ ↦ 1) n j = clear r d n from linearEconomy.c_eq _ _ _]; exact hlow n)
    refine (turnedAway_pos_iff _ _ hz).2 (lt_of_lt_of_eq hn ?_)
    refine Eq.trans ?_ (E.uniform_sold one_mem hZ).2.1.symm
    exact (linearEconomy.c_eq _ _ _).symm
  refine ⟨fun n ↦ ?_, fun n j ↦ haway j 1 (one_mem j) n (one_lt_clear hr0 hd0 n), ?_⟩
  · rw [geom_singleton hr1]; exact mul_pos (by linarith) (pow_pos hr0' n)
  rw [← map_mixture]
  refine Economy.isNash_of_countable hβ0 (hβr.trans hr1') (Eventually.of_forall fun η t j ↦
    Eventually.of_forall fun i ↦ rfl) fun j i ↦ ?_
  refine View.isOptimal_const_geom (Δ := d) hβ0 (hβr.trans hr1') (one_mem j) hr0 hr1 hd0
    le_rfl ?_ ?_ ?_
  · have h1 : d / r < r - β := by rw [div_lt_iff₀ hr0']; linarith
    change (1 - ((0 : unitInterval) : ℝ)) * (d / r - (r - β) * (1 - 0)) +
      ((0 : unitInterval) : ℝ) * (d / r) ≤ 0
    rw [Set.Icc.coe_zero]; linarith
  · intro t z _ o
    rw [← hprice]
    simp only [View.sold, View.comap, Market.view, Economy.truth, Market.posted_constAsks]
    exact hsold j z _
  · intro t z hz o o' ho ho'
    rw [← hprice] at ho ho'
    simp only [View.comap, Market.view, Economy.truth, Market.posted_constAsks, ownCminus]
    refine congrArg (fun y ↦ ((market.uni fun _ ↦ 1, ((), y)) : market.Obs Unit (ℝ × Prop)))
      (Prod.ext ?_ ?_)
    · have h1 := hsold j z (ofOption o)
      have h2 := hsold j z (ofOption o')
      rw [ite_eq_left ho.le] at h1
      rw [ite_eq_left ho'.le] at h2
      exact h1.trans h2.symm
    · exact propext ⟨fun _ ↦ haway j z hz _ ho', fun _ ↦ haway j z hz _ ho⟩

/-- **One-period learning under (C).** If `0 < r < 1` and `0 < d ≤ r²`, a common strategy profile
works for every discount factor. The volume of turnaways at the initial ask of `1` reveals `Y`,
which sellers charge thereafter. -/
theorem exists_nash_learn_c (hr0 : 0 < r) (hr1 : r < 1) (hd' : d ≤ (r : ℝ) ^ 2) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)),
      ∀ β, 0 ≤ β → β < 1 → (economy r d hd).IsNash ownC measurable_ownC noSignal
        ((geom r).map fun n _ ↦ n) β φ
          (linearEconomy.learnAsks (c := clear r d) (clear_mem hd) one_mem) := by
  have hd0 := hd.1
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine linearEconomy.exists_nash_learn_once (μ := geom r) measurable_ownC
    (fun n ↦ (one_lt_clear hr0 hd0 n).le) (fun n n' h ↦ ?_) fun j y hy ↦ ?_
  · have h1 : (clear r d n - 1) / 1 = (clear r d n' - 1) / 1 := congrArg Prod.snd h
    simpa using h1
  · change (y - 0) * _ ≤ 1 - 0
    rw [sub_zero, sub_zero]
    have hy0 : 0 ≤ y := hy.1
    rcases le_or_gt y 1 with h1 | h1
    · exact (mul_le_of_le_one_left measureReal_nonneg h1).trans measureReal_le_one
    -- a higher ask loses the sale too often
    set x := y - 1 with hx
    have hx0 : 0 < x := by linarith
    set F := geomCdf r d x with hF
    have hF0 : 0 ≤ F := geomCdf_nonneg
    have h2 : (geom r).real {n | y ≤ clear r d n} ≤ 1 - r * F := by
      have h3 : (geom r).real {n | d * (r : ℝ) ^ n ≤ x} =
          (geom r).real {n | d * (r : ℝ) ^ n < x} + (geom r).real {n | d * (r : ℝ) ^ n = x} := by
        rw [← measureReal_union (disjoint_left.2 fun n hn hn' ↦ (ne_of_lt hn) hn')
          MeasurableSet.of_discrete]
        congr 1
        ext n
        exact (le_iff_lt_or_eq (a := d * (r : ℝ) ^ n) (b := x))
      have h4 := geom_hit (x := x) hr0 hr1 hd0
      have h5 : {n | y ≤ clear r d n} = {n | d * (r : ℝ) ^ n < x}ᶜ := by
        ext n; simp only [mem_ofPred_eq, mem_compl_iff, not_lt, clear, hx]
        constructor <;> intro h <;> linarith
      rw [h5, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have h6 : F = (geom r).real {n | d * (r : ℝ) ^ n ≤ x} := rfl
      rw [← h6] at h3
      rw [← hF] at h4
      linarith
    rcases le_or_gt x d with h7 | h7
    · have h8 := geom_gain hr0 hr1 hd0 hx0.le
      rw [min_eq_left h7] at h8
      have h9 : d / r ≤ r := by rw [div_le_iff₀ hr0']; linarith [sq (r : ℝ)]
      have h10 : x ≤ r * F := h8.trans (mul_le_mul_of_nonneg_right h9 hF0)
      calc y * _ ≤ y * (1 - r * F) := mul_le_mul_of_nonneg_left h2 hy0
        _ ≤ 1 := by nlinarith
    · -- above the highest clearing price, nothing is sold
      have h8 : {n | y ≤ clear r d n} = ∅ := by
        refine eq_empty_of_forall_notMem fun n hn ↦ ?_
        have h9 := mul_le_of_le_one_right hd0.le (pow_le_one₀ r.2.1 r.2.2 (n := n))
        have h10 : y ≤ 1 + d * (r : ℝ) ^ n := hn
        linarith
      rw [h8, measureReal_empty, mul_zero]; exact zero_le_one

/-- **Under (C), every Nash equilibrium converges to the clearing price in every state**. The
pricing errors add up to at most `K ln (1 / ((1 - r) r ^ n))` in the state `n`. -/
theorem tendsto_of_isNash (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))}
    {a : (ℕ → ℕ) → ℕ → market.Asks}
    (h : (economy r d hd).IsAENash ownC measurable_ownC noSignal ((geom r).map fun n _ ↦ n) β φ a)
    (n : ℕ) : Tendsto (fun t ↦ (a (fun _ ↦ n) t).posted) atTop
      (𝓝 (market.uni fun _ ↦ clear r d n)) := by
  have hpos : 0 < (geom r).real {n} := by
    rw [geom_singleton hr1]
    exact mul_pos (by have : (r : ℝ) < 1 := by exact_mod_cast hr1
                      linarith) (pow_pos (by exact_mod_cast hr0) n)
  have h1 := (Economy.tsum_Γ_le_of_prior hβ0 hβ1 h hpos).1.tendsto_atTop_zero
  refine Economy.tendsto_of_unique (E := economy r d hd) (θ := n) (fun j ↦ ?_) ?_ h1
  · have : (fun P ↦ (economy r d hd).c j P n) = fun _ ↦ clear r d n :=
      funext fun P ↦ linearEconomy.c_eq _ _ _
    rw [this]; exact continuous_const
  · ext p
    rw [Economy.mem_W_iff, mem_singleton_iff]
    have h2 : (economy r d hd).cu p n = fun _ ↦ clear r d n :=
      funext fun _ ↦ linearEconomy.c_eq _ _ _
    rw [h2]
    refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
    rw [h]
    intro j
    have := clear_mem (r := r) hd j n
    refine ⟨?_, this.2⟩
    change market.k j ≤ clear r d n
    linarith [this.1, market.κ_pos]

end ManySteps

end PostedPrices
