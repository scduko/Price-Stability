/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Reports.Equilibrium
public import CompetitiveEquilibriumStability.Reports.LearnOnce
public import CompetitiveEquilibriumStability.Extensions.CommonPriorShortage

/-!
# What fixed reports cannot teach

This file formalizes an example of Section 4.3 and the two examples of Online Appendix OA.2.2.

* **Independent draws** (`IndependentDraws.isNash`, `IndependentDraws.frequently_error`). If the
  clearing price is `1` or `3/2` with equal probabilities, independently in every period, it is a
  Nash equilibrium to ask `1` for ever, whatever firms see. Prices are wrong in infinitely many
  periods almost surely. So Corollary 3 needs finitely many paths and not just finitely many states.
  The general principle is `Economy.isNash_switches`.
* **Fixed finite reports** (`FixedCode.exists_isNash_stuck`). Suppose firms see a message out of
  a finite list, which depends in a fixed way on posted prices, their ask, their sales and the
  volume of unmet demand. Then there are infinitely many economies and a common prior such that it
  is a Nash equilibrium of myopic firms to ask `1` for ever, though all firms turn customers away in
  every period, in every state.
* **Fixed intervals** (`exists_isNash_stuck_of_intervals`). If the message is the interval that
  contains the volume of unmet demand, for a fixed partition into finitely many intervals, the same
  can happen for any discount factor below one.

For the second example, we define Nash equilibria for arbitrary observations (`Economy.IsNashFor`).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Section 4.3, Appendix B.2 and Online Appendix OA.2.2.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Demand left at a price -/

namespace linearEconomy

variable {Θ : Type*} {M : Market Unit} {c s : Θ → ℝ}
  {hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j)} {hs : ∀ θ, s θ ∈ Icc M.b M.B}
  {p : Unit → ℝ}

/-- The unmet demand at an ask from the price of the others up to the clearing price. -/
lemma q_above (hp : p ∈ M.A) {θ : Θ} (j : Unit) {y : ℝ} (hy : p j ≤ y) (h : y ≤ c θ) :
    (linearEconomy M c s hc hs).q j y (M.uni p) θ = (c θ - y) / s θ := by
  have hs0 : 0 < s θ := M.b_pos.trans_le (hs θ).1
  have hd := DemandCurve.demand_linear (g := M.good j) (hc := hc j θ) (hs := hs θ)
    ((hp j).1.trans hy) (by linarith)
  unfold Economy.q turnedAway
  rw [Market.uni_apply (hp j), v_eq, hd, supply_uniform_of_le (hp j) hy, add_sub_cancel_left,
    max_eq_left (div_nonneg (by linarith) hs0.le)]

/-- The unmet demand at an ask below the price of the others: nobody else offers at that price. -/
lemma q_below (hp : p ∈ M.A) {θ : Θ} (j : Unit) {y : ℝ} (hk : M.k j ≤ y) (hy : y < p j)
    (h : y ≤ c θ) :
    (linearEconomy M c s hc hs).q j y (M.uni p) θ = 1 + (c θ - y) / s θ := by
  have hs0 : 0 < s θ := M.b_pos.trans_le (hs θ).1
  have hd := DemandCurve.demand_linear (g := M.good j) (hc := hc j θ) (hs := hs θ) hk (by linarith)
  have h1 : 0 ≤ (c θ - y) / s θ := div_nonneg (by linarith) hs0.le
  unfold Economy.q turnedAway
  rw [Market.uni_apply (hp j), v_eq, hd, supply_uniform_of_lt (hp j) hy, sub_zero,
    max_eq_left (by linarith)]

end linearEconomy

/-! ### Independent draws -/

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ]
  [MeasurableSingletonClass Θ] (E : Economy M Θ) {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, MeasurableSingletonClass (X j)] (sig : ∀ j, M.Asks → Θ → X j) {Y : Type*}
  [MeasurableSpace Y] [MeasurableSingletonClass Y] {p : J → ℝ}

/-- **Nothing to learn from independent draws.** In every period `t`, the economy is `θ t` with
probability `r t` and `θ' t` otherwise, independently across periods. If, in every period, no ask
has a higher expected profit than `p` when all others ask `p`, then always asking `p` is a Nash
equilibrium for every discount factor and whatever firms see. -/
theorem isNash_switches {own : ℝ × ℝ → Y} (hown : Measurable own) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    {r : ℕ → unitInterval} (hp : p ∈ M.A) {θ θ' : ℕ → Θ}
    (hbest : ∀ t j, ∀ y ∈ (M.good j).A,
      r t * ((y - M.k j) * E.σ j y (M.uni p) (θ t)) +
        (1 - r t) * ((y - M.k j) * E.σ j y (M.uni p) (θ' t)) ≤
      r t * ((p j - M.k j) * E.σ j (p j) (M.uni p) (θ t)) +
        (1 - r t) * ((p j - M.k j) * E.σ j (p j) (M.uni p) (θ' t))) :
    E.IsNash own hown sig ((switches r).map (mix θ θ')) β (constRules p hp)
      fun _ _ ↦ M.constAsks p hp := by
  have hmeas : ∀ j t, AEMeasurable
      (fun ω ↦ E.truth j (sig j) (fun _ ↦ M.constAsks p hp) ω t) ((switches r).map (mix θ θ')) :=
    fun j t ↦
      aemeasurable_map_mix (fun s ↦ ((M.constAsks p hp).posted, E.v j (M.constAsks p hp).posted s,
      sig j (M.constAsks p hp) s)) t
  refine ⟨hmeas, Eventually.of_forall fun ω t j ↦ Eventually.of_forall fun i ↦ rfl, fun j ↦
    Eventually.of_forall fun i ↦ ?_⟩
  have h1 : E.belief sig ((switches r).map (mix θ θ')) (fun _ _ ↦ M.constAsks p hp) j =
      (switches r).map (mix (E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ)
        (E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ')) := by
    unfold belief
    rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.2 (hmeas j))
      measurable_mix.aemeasurable]
    congr 1
    funext b t
    cases h : b t
    · rw [mix_of_false h]; simp only [Function.comp_apply, truth, mix_of_false h]
    · rw [mix_of_true h]; simp only [Function.comp_apply, truth, mix_of_true h]
  rw [h1]
  refine isOptimal_switches hβ0 hβ1 (a := fun _ ↦ p j) (fun _ ↦ hp j) fun t y hy ↦ ?_
  simp only [truth, Market.posted_constAsks]
  exact hbest t j y hy

end Economy

namespace IndependentDraws

/-- One good with zero cost, asks in `[0,2]` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

/-- The clearing price is `3/2` or `1`. -/
def clear (θ : Bool) : ℝ := if θ then 3 / 2 else 1

lemma clear_mem (j : Unit) (θ : Bool) : clear θ ∈ Icc (market.k j + market.κ) (market.abar j) := by
  change 0 + 1 ≤ clear θ ∧ clear θ ≤ 2
  cases θ <;> norm_num [clear]

/-- The two economies, with the inverse demand `Y + 1 - x`. -/
def economy : Economy market Bool :=
  linearEconomy market clear (fun _ ↦ 1) clear_mem fun _ ↦ ⟨le_rfl, le_rfl⟩

lemma one_mem : (fun _ ↦ 1 : Unit → ℝ) ∈ market.A := fun _ ↦ ⟨zero_le_one, one_le_two⟩

/-- A fair coin. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

lemma one_le_clear (θ : Bool) : 1 ≤ clear θ := by cases θ <;> norm_num [clear]

/-- **Always asking `1` is a Nash equilibrium**, for every discount factor and whatever firms see. A
higher ask earns at most `3/4`. -/
theorem isNash {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y}
    (hown : Measurable own) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    economy.IsNash own hown noSignal (coins half) β (Economy.constRules (fun _ ↦ 1) one_mem)
      fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem := by
  have h1 : coins half = (switches fun _ ↦ half).map (mix (fun _ ↦ true) fun _ ↦ false) := by
    have : (mix (fun _ ↦ true) fun _ ↦ false : (ℕ → Bool) → ℕ → Bool) = id := by
      funext b t; cases h : b t <;> simp [mix, h]
    rw [this, Measure.map_id]; rfl
  rw [h1]
  refine economy.isNash_switches noSignal hown hβ0 hβ1 one_mem fun t j y hy ↦ ?_
  have hσ : ∀ z θ, economy.σ j z (market.uni fun _ ↦ 1) θ = if z ≤ clear θ then 1 else 0 :=
    fun z θ ↦ linearEconomy.σ_low one_mem (one_le_clear θ) j z
  simp only [hσ]
  change (1 / 2 : ℝ) * ((y - 0) * _) + (1 - 1 / 2) * ((y - 0) * _) ≤
    (1 / 2 : ℝ) * ((1 - 0) * _) + (1 - 1 / 2) * ((1 - 0) * _)
  have hy0 : 0 ≤ y := hy.1
  norm_num [clear]
  split_ifs <;> linarith

/-- The clearing price is `3/2` in infinitely many periods almost surely, and then posted prices are
wrong by `1/2`. -/
theorem frequently_error : ∀ᵐ θ ∂(coins half),
    ∃ᶠ t in atTop, economy.Γ (market.uni fun _ ↦ 1) (θ t) = 1 / 2 := by
  filter_upwards [coins_frequently (r := half) (by
    change (0 : ℝ) < 1 / 2; norm_num)] with θ hθ
  refine hθ.mono fun t ht ↦ ?_
  rw [economy, linearEconomy.Γ_eq one_mem, ht]
  norm_num [clear]

end IndependentDraws

/-! ### Fixed intervals of queue lengths -/

/-- A partition of the line into finitely many intervals has one that contains `(0, η]` for some
`η > 0`. The same holds at every point. -/
lemma exists_interval_right {R : Type*} [Finite R] (index : ℝ → R)
    (hint : ∀ r, (index ⁻¹' {r}).OrdConnected) (x : ℝ) :
    ∃ η > 0, ∀ y ∈ Ioo x (x + η), ∀ y' ∈ Ioo x (x + η), index y = index y' := by
  have h1 : ∃ r, ∃ᶠ y in 𝓝[>] x, index y = r := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ᶠ y in 𝓝[>] x, ∀ r, index y ≠ r := eventually_all.2 hcon
    obtain ⟨y, hy⟩ := h2.exists
    exact hy _ rfl
  obtain ⟨r, hr⟩ := h1
  obtain ⟨z, hz, hzx⟩ := (hr.and_eventually self_mem_nhdsWithin).exists
  have hzx' : x < z := hzx
  have key : ∀ y ∈ Ioo x (x + (z - x)), index y = r := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := (hr.and_eventually (Ioo_mem_nhdsGT hy.1)).exists
    exact (hint r).out (show w ∈ index ⁻¹' {r} from hw) (show z ∈ index ⁻¹' {r} from hz)
      ⟨hwy.2.le, by linarith [hy.2]⟩
  exact ⟨z - x, by linarith, fun y hy y' hy' ↦ (key y hy).trans (key y' hy').symm⟩

/-- What firms see: their sales and the interval that contains the volume of unmet demand. -/
def ownInterval {R : Type*} (index : ℝ → R) : ℝ × ℝ → ℝ × R := fun z ↦ (z.1, index z.2)

lemma measurable_ownInterval {R : Type*} [Finite R] [MeasurableSpace R] {index : ℝ → R}
    (hint : ∀ r, (index ⁻¹' {r}).OrdConnected) : Measurable (ownInterval index) :=
  measurable_fst.prodMk ((measurable_to_countable' fun r ↦ (hint r).measurableSet).comp
    measurable_snd)

open ManySteps in
/-- **Fixed finite interval reports.** For each discount factor choose `r ∈ (β,1)` and `d > 0` so
that every possible positive queue at `1` falls in the same reporting interval. Always asking `1`
is then a Nash equilibrium despite a permanent shortage in every state. -/
theorem exists_isNash_stuck_of_intervals {R : Type*} [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {index : ℝ → R} (hint : ∀ r, (index ⁻¹' {r}).OrdConnected)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (r : unitInterval) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1), (∀ n, 0 < (geom r).real {n}) ∧
      (∀ n j, 0 < (economy r d hd).q j 1 (market.uni fun _ ↦ 1) n) ∧
      (economy r d hd).IsNash (ownInterval index) (measurable_ownInterval hint) noSignal
        ((geom r).map fun n _ ↦ n) β (Economy.constRules (fun _ ↦ 1) one_mem)
        fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem := by
  obtain ⟨η₀, hη₀, h0⟩ := exists_interval_right index hint 0
  obtain ⟨η₁, hη₁, h1⟩ := exists_interval_right index hint 1
  set η : ℝ := min (min η₀ η₁) 1 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : 2 * η ≤ min η₀ η₁ := by rw [hη]; linarith [min_le_left (min η₀ η₁) 1]
  have hη3 := hη2.trans (min_le_left _ _)
  have hη4 := hη2.trans (min_le_right _ _)
  have hη5 : η < 1 := by rw [hη]; linarith [min_le_right (min η₀ η₁) 1]
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  set r : unitInterval := ⟨(1 + β) / 2, by linarith, by linarith⟩ with hr
  have hrr : (r : ℝ) = (1 + β) / 2 := rfl
  have hr0' : (0 : ℝ) < r := by rw [hrr]; linarith
  have hr1' : (r : ℝ) < 1 := by rw [hrr]; linarith
  have hrβ : 0 < (r : ℝ) - β := by rw [hrr]; linarith
  have hr0 : 0 < r := by exact_mod_cast hr0'
  have hr1 : r < 1 := by exact_mod_cast hr1'
  set d : ℝ := min (r * (r - β)) ((1 - β) * η) / 2 with hd'
  have hd0 : 0 < d := by have := mul_pos hr0' hrβ; have := mul_pos hβ hη0; positivity
  have hd1 : d < r * (r - β) := by
    have := min_le_left ((r : ℝ) * (r - β)) ((1 - β) * η); linarith
  have hd2 : d < (1 - β) * η := by
    have := min_le_right ((r : ℝ) * (r - β)) ((1 - β) * η); linarith
  have hd3 : d < η := hd2.trans_le (mul_le_of_le_one_left hη0.le (by linarith))
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hd0, by linarith⟩
  refine ⟨r, d, hd, fun n ↦ ?_, fun n j ↦ ?_, ?_⟩
  · rw [geom_singleton hr1]; exact mul_pos (by linarith) (pow_pos hr0' n)
  · rw [economy, linearEconomy.q_above one_mem j le_rfl (one_lt_clear hr0 hd0 n).le, div_one]
    linarith [one_lt_clear hr0 hd0 n]
  have hlow : ∀ n, 1 ≤ clear r d n := fun n ↦ (one_lt_clear hr0 hd0 n).le
  have hprice : ∀ o, clear r d (ofOption o) = View.geomPrice r 1 d d o := by
    rintro (_ | n) <;> simp [clear, ofOption, View.geomPrice]
  have hsold : ∀ (j : Unit) z n, (economy r d hd).σ j z (market.uni fun _ ↦ 1) n =
      if z ≤ clear r d n then 1 else 0 := fun j z n ↦ linearEconomy.σ_low one_mem (hlow n) j z
  rw [← map_mixture]
  refine Economy.isNash_of_countable hβ0 hβ1 (Eventually.of_forall fun η t j ↦
    Eventually.of_forall fun i ↦ rfl) fun j i ↦ ?_
  refine View.isOptimal_const_geom_of_low (Δ := d) (ℓ := 1 - η) hβ0 hβ1 (one_mem j) hr0 hr1 hd0
    le_rfl (by linarith) ?_ ?_ ?_ ?_
  · intro z _ hz
    have h2 : β * d / (1 - β) ≤ η := by
      rw [div_le_iff₀ hβ]
      calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0.le
        _ ≤ η * (1 - β) := by linarith
    change z - 0 + _ ≤ 1 - 0
    linarith
  · have h1 : d / r < r - β := by rw [div_lt_iff₀ hr0']; linarith
    change (1 - ((0 : unitInterval) : ℝ)) * (d / r - (r - β) * (1 - 0)) +
      ((0 : unitInterval) : ℝ) * (d / r) ≤ 0
    rw [Set.Icc.coe_zero]; linarith
  · intro t z _ o
    rw [← hprice]
    simp only [View.sold, View.comap, Market.view, Economy.truth, Market.posted_constAsks]
    exact hsold j z _
  · intro t z hz hzη o o' ho ho'
    rw [← hprice] at ho ho'
    have hY : ∀ n, clear r d n ≤ 1 + d := fun n ↦ by
      have := mul_le_of_le_one_right hd0.le (pow_le_one₀ r.2.1 r.2.2 (n := n)); unfold clear
      linarith
    simp only [View.comap, Market.view, Economy.truth, Market.posted_constAsks, ownInterval]
    refine congrArg (fun y ↦ ((market.uni fun _ ↦ 1, ((), y)) : market.Obs Unit (ℝ × R)))
      (Prod.ext ?_ ?_)
    · have h1 := hsold j z (ofOption o)
      have h2 := hsold j z (ofOption o')
      rw [ite_eq_left ho.le] at h1
      rw [ite_eq_left ho'.le] at h2
      exact h1.trans h2.symm
    · change index ((economy r d hd).q j z (market.uni fun _ ↦ 1) (ofOption o)) =
        index ((economy r d hd).q j z (market.uni fun _ ↦ 1) (ofOption o'))
      rcases le_or_gt 1 z with h2 | h2
      · rw [economy, linearEconomy.q_above one_mem j h2 ho.le,
          linearEconomy.q_above one_mem j h2 ho'.le, div_one, div_one]
        refine h0 _ ⟨by linarith, ?_⟩ _ ⟨by linarith, ?_⟩
        · linarith [hY (ofOption o)]
        · linarith [hY (ofOption o')]
      · rw [economy, linearEconomy.q_below one_mem j hz.1 h2 ho.le,
          linearEconomy.q_below one_mem j hz.1 h2 ho'.le, div_one, div_one]
        refine h1 _ ⟨by linarith, ?_⟩ _ ⟨by linarith, ?_⟩
        · linarith [hY (ofOption o)]
        · linarith [hY (ofOption o')]

/-! ### Any fixed code -/

/-- What a firm of good `j` can face and see if all it sees is a message that depends on posted
prices, its own ask, its sales and the volume of unmet demand. -/
def Market.codedView {J : Type*} (M : Market J) {R : Type*} [MeasurableSpace R]
    {code : M.Posted × ℝ × ℝ × ℝ → R} (hcode : Measurable code) (j : J) :
    View (M.good j) (ℕ → M.Cond j Unit) R where
  cond := (M.view ownC measurable_ownC j).cond
  see t a ω := code ((ω t).1, a, share a ((ω t).1 j) (ω t).2.1, turnedAway a ((ω t).1 j) (ω t).2.1)
  measurable_cond := (M.view ownC measurable_ownC j).measurable_cond
  measurable_see t := by
    have h := (M.view (X := Unit) ownC measurable_ownC j).measurable_see t
    exact hcode.comp ((measurable_fst.comp h).prodMk (measurable_fst.prodMk
      (measurable_snd.comp (measurable_snd.comp h))))

lemma Market.codedView_isReport {J : Type*} {M : Market J} {R : Type*} [MeasurableSpace R]
    {code : M.Posted × ℝ × ℝ × ℝ → R} {hcode : Measurable code} {j : J} :
    M.IsReport j (M.codedView hcode j) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ h ↦ by simp only [Market.codedView, h]⟩

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {V : View g Ω Obs}

/-- A myopic firm that sees the same in all states when it asks `p` always asks `p` if this
maximises the expected profit of every period under its initial belief. -/
theorem isOptimal_const_of_blind {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ g.A)
    (hsee : ∀ t ω ω', V.see t p ω = V.see t p ω')
    (hbest : ∀ t, ∀ y ∈ g.A, ∫ ω, V.profit t y ω ∂μ ≤ ∫ ω, V.profit t p ω ∂μ) :
    V.IsOptimal μ 0 (PricingRule.const p hp) := by
  have hpay : ∀ (ψ : PricingRule g Obs) h ω, V.payoff 0 ψ h ω = V.profit h.length (ψ h) ω :=
    fun ψ h ω ↦ by rw [payoff_eq_add le_rfl one_pos, zero_mul, add_zero]
  have hhist : ∀ t ω ω', V.hist (PricingRule.const p hp) ω t =
      V.hist (PricingRule.const p hp) ω' t := by
    intro t ω ω'
    induction t with
    | zero => rfl
    | succ t ih => rw [hist_succ, hist_succ, ih, PricingRule.const_apply, hsee t ω ω']
  rw [isOptimal_iff_setIntegral]
  intro h hh ψ
  have hE : V.event (PricingRule.const p hp) h = univ := by
    obtain ⟨ω₀, hω₀⟩ : (V.event (PricingRule.const p hp) h).Nonempty := by
      by_contra hcon
      exact hh (by rw [not_nonempty_iff_eq_empty.1 hcon, measure_empty])
    refine eq_univ_of_forall fun ω ↦ ?_
    change V.hist _ ω _ = h
    rw [hhist _ ω ω₀]; exact hω₀
  rw [hE, Measure.restrict_univ]
  simp only [hpay]
  exact hbest _ _ (ψ.mem h)

end View

namespace FixedCode

/-- One good with zero cost, asks in `[0,2]` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

lemma one_mem : (fun _ ↦ 1 : Unit → ℝ) ∈ market.A := fun _ ↦ ⟨zero_le_one, one_le_two⟩

/-- A fair coin. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

variable {d : ℕ → ℝ}

lemma clear_mem (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))) (j : Unit) (n : ℕ) :
    1 + d n ∈ Icc (market.k j + market.κ) (market.abar j) := by
  change 0 + 1 ≤ 1 + d n ∧ 1 + d n ≤ 2
  have := (hd n).1
  have := (hd n).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  constructor <;> linarith

/-- The economies with the inverse demand `2 + d_n - x`. -/
def economy (d : ℕ → ℝ) (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))) : Economy market ℕ :=
  linearEconomy market (fun n ↦ 1 + d n) (fun _ ↦ 1) (clear_mem hd) fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- If the volumes of unmet demand are a decreasing sequence with `d_n ≤ 2 ^ (-n - 1)`, and state
`n` has the probability `2 ^ (-n - 1)`, no ask has a higher expected profit than `1`. -/
lemma mul_measureReal_le (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1)))
    (hanti : StrictAnti d) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 2) : y * (geom half).real {n | y ≤ 1 + d n} ≤ 1 := by
  rcases le_or_gt y 1 with h1 | h1
  · exact (mul_le_of_le_one_left measureReal_nonneg h1).trans measureReal_le_one
  have hh1 : half < 1 := by
    have : ((1 / 2 : ℝ)) < 1 := by norm_num
    exact_mod_cast this
  have hlim : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hd n).1.le) (fun n ↦ (hd n).2) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hex : ∃ n, d n < y - 1 := (hlim.eventually (gt_mem_nhds (by linarith))).exists
  classical
  set n := Nat.find hex with hn
  have hn1 : d n < y - 1 := Nat.find_spec hex
  have hw : y - 1 ≤ (1 / 2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h2 | h2
    · rw [h2, pow_zero]; linarith [hy.2]
    · have h3 : ¬ d (n - 1) < y - 1 := Nat.find_min hex (Nat.sub_lt h2 one_pos)
      have h4 := (hd (n - 1)).2
      rw [Nat.sub_add_cancel h2] at h4
      linarith
  have h2 : (geom half).real {m | y ≤ 1 + d m} ≤ 1 - (1 / 2 : ℝ) ^ n := by
    have h3 : (geom half).real (Ici n) = (1 / 2 : ℝ) ^ n := geom_Ici hh1 n
    rw [← h3, ← probReal_compl_eq_one_sub measurableSet_Ici]
    refine measureReal_mono fun m hm hm' ↦ ?_
    have h4 : d m ≤ d n := hanti.antitone hm'
    have h5 : y ≤ 1 + d m := hm
    linarith
  calc y * _ ≤ y * (1 - (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h2 hy.1
    _ ≤ y * (1 - (y - 1)) := mul_le_mul_of_nonneg_left (by linarith) hy.1
    _ ≤ 1 := by nlinarith [sq_nonneg (y - 1)]

/-- Some message accompanies arbitrarily small volumes of unmet demand, of which one can pick a
decreasing sequence. -/
lemma exists_volumes {R : Type*} [Finite R] (f : ℝ → R) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))) ∧ StrictAnti d ∧ ∀ m n, f (d m) = f
      (d n) := by
  have h1 : ∃ r, ∃ᶠ y in 𝓝[>] (0 : ℝ), f y = r := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ r, f y ≠ r := eventually_all.2 hcon
    obtain ⟨y, hy⟩ := h2.exists
    exact hy _ rfl
  obtain ⟨r, hr⟩ := h1
  have h2 : ∀ ε : ℝ, ∃ q, 0 < ε → 0 < q ∧ q < ε ∧ f q = r := fun ε ↦ by
    by_cases hε : 0 < ε
    · obtain ⟨q, hq, hq'⟩ := (hr.and_eventually (Ioo_mem_nhdsGT hε)).exists
      exact ⟨q, fun _ ↦ ⟨hq'.1, hq'.2, hq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hε⟩
  choose q hq using h2
  let d : ℕ → ℝ := fun n ↦ Nat.rec (q (1 / 2)) (fun n x ↦ q (min x ((1 / 2) ^ (n + 2)))) n
  have hd0 : ∀ n, 0 < d n := by
    intro n
    induction n with
    | zero => exact (hq _ (by norm_num)).1
    | succ n ih => exact (hq _ (lt_min ih (by positivity))).1
  have hds : ∀ n, d (n + 1) < min (d n) ((1 / 2) ^ (n + 2)) ∧ f (d (n + 1)) = r := fun n ↦
    (hq _ (lt_min (hd0 n) (by positivity))).2
  have hf : ∀ n, f (d n) = r := by
    rintro (_ | n)
    · exact (hq _ (by norm_num)).2.2
    · exact (hds n).2
  refine ⟨d, fun n ↦ ⟨hd0 n, ?_⟩,
    strictAnti_nat_of_succ_lt fun n ↦ (hds n).1.trans_le (min_le_left _ _),
      fun m n ↦ (hf m).trans (hf n).symm⟩
  rcases n with _ | n
  · rw [zero_add, pow_one]; exact (hq _ (by norm_num)).2.1.le
  · exact ((hds n).1.trans_le (min_le_right _ _)).le

variable {R : Type*} [MeasurableSpace R] [MeasurableSingletonClass R]
  {code : market.Posted × ℝ × ℝ × ℝ → R} {hcode : Measurable code}

/-- The true market conditions in state `n` if all firms always ask `1`. -/
def truth (d : ℕ → ℝ) (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))) (j : Unit) (n : ℕ) :
    ℕ → market.Cond j Unit :=
  (economy d hd).truth j (noSignal j) (fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem) fun _ ↦ n

/-- The problem of a firm that sees messages if all others always ask `1`. The states are the
economies. -/
def problem (hcode : Measurable code) (d : ℕ → ℝ) (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1)))
    (j : Unit) : View (market.good j) ℕ R :=
  (market.codedView hcode j).comap (truth d hd j) (measurable_of_countable _)

variable {hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))}

lemma σ_eq (j : Unit) (y : ℝ) (n : ℕ) :
    (economy d hd).σ j y (market.uni fun _ ↦ 1) n = if y ≤ 1 + d n then 1 else 0 :=
  linearEconomy.σ_low one_mem (by linarith [(hd n).1]) j y

lemma q_eq (j : Unit) (n : ℕ) : (economy d hd).q j 1 (market.uni fun _ ↦ 1) n = d n := by
  rw [economy, linearEconomy.q_above one_mem j le_rfl (by linarith [(hd n).1]), div_one]; ring

omit [MeasurableSingletonClass R] in
lemma see_eq (j : Unit) (t : ℕ) (y : ℝ) (n : ℕ) : (problem hcode d hd j).see t y n =
    code (market.uni fun _ ↦ 1, y, (economy d hd).σ j y (market.uni fun _ ↦ 1) n,
      (economy d hd).q j y (market.uni fun _ ↦ 1) n) := by
  simp only [problem, truth, View.comap, Market.codedView, Economy.truth, Market.posted_constAsks]
  rfl

omit [MeasurableSingletonClass R] in
lemma profit_eq (j : Unit) (t : ℕ) (y : ℝ) (n : ℕ) : (problem hcode d hd j).profit t y n =
    {n | y ≤ 1 + d n}.indicator (fun _ ↦ y) n := by
  have h1 : (problem hcode d hd j).profit t y n =
      (y - 0) * (economy d hd).σ j y (market.uni fun _ ↦ 1) n := by
    simp only [problem, truth, View.profit, View.comap, Market.codedView, Market.view,
      Economy.truth, Market.posted_constAsks]
    rfl
  rw [h1, σ_eq, sub_zero, indicator_apply]
  by_cases h2 : y ≤ 1 + d n
  · rw [ite_eq_left h2, ite_eq_left (show n ∈ {n | y ≤ 1 + d n} from h2), mul_one]
  · rw [ite_eq_right h2, ite_eq_right (show n ∉ {n | y ≤ 1 + d n} from h2), mul_zero]

omit [MeasurableSingletonClass R] in
/-- Asking `1` for ever is optimal for a myopic firm if the message at `1` is the same in all
states. -/
lemma isOptimal (hanti : StrictAnti d)
    (hf : ∀ m n, code (market.uni fun _ ↦ 1, 1, 1, d m) = code (market.uni fun _ ↦ 1, 1, 1, d n))
    (j : Unit) : (problem hcode d hd j).IsOptimal (geom half) 0
      (PricingRule.const 1 (one_mem j)) := by
  have hlow : ∀ n, 1 ≤ 1 + d n := fun n ↦ by linarith [(hd n).1]
  refine View.isOptimal_const_of_blind (one_mem j) (fun t n n' ↦ ?_) fun t y hy ↦ ?_
  · rw [see_eq, see_eq, σ_eq, σ_eq, q_eq, q_eq, ite_eq_left (hlow n), ite_eq_left (hlow n')]
    exact hf n n'
  · simp only [profit_eq]
    rw [integral_indicator_const _ MeasurableSet.of_discrete, integral_indicator_const _
      MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
    have h1 : {n | (1 : ℝ) ≤ 1 + d n} = univ := eq_univ_of_forall hlow
    rw [h1, probReal_univ, one_mul, mul_comm]
    exact mul_measureReal_le hd hanti hy

/-- **A fixed finite report can fail.** Fix any code that turns posted prices, the own ask, the
sales and the volume of unmet demand of a firm into one of finitely many messages. There are unmet
demands `d_n > 0` such that, if state `n` has the probability `2 ^ (-n - 1)`, it is a Nash
equilibrium of myopic firms to ask `1` for ever. All firms sell their units and turn away `d_n`
customers per firm in every period, in every state. -/
theorem exists_isNash_stuck [Finite R] (hcode : Measurable code) :
    ∃ (d : ℕ → ℝ) (hd : ∀ n, d n ∈ Ioc 0 ((1 / 2 : ℝ) ^ (n + 1))),
      (∀ n, (geom half).real {n} = (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ n j, (economy d hd).σ j 1 (market.uni fun _ ↦ 1) n = 1 ∧
        (economy d hd).q j 1 (market.uni fun _ ↦ 1) n = d n) ∧
      (economy d hd).IsNashFor (fun j ↦ market.codedView hcode j) noSignal
        ((geom half).map fun n _ ↦ n) 0 (fun j _ ↦ PricingRule.const 1 (one_mem j))
        fun _ _ ↦ market.constAsks (fun _ ↦ 1) one_mem := by
  obtain ⟨d, hd, hanti, hf⟩ := exists_volumes fun q ↦ code (market.uni fun _ ↦ 1, 1, 1, q)
  have hh1 : half < 1 := by
    have : ((1 / 2 : ℝ)) < 1 := by norm_num
    exact_mod_cast this
  have hmeas : ∀ (j : Unit), AEMeasurable (fun θ ↦ (economy d hd).truth j (noSignal j)
      (fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem) θ) ((geom half).map fun n (_ : ℕ) ↦ n) :=
    fun j ↦ aemeasurable_map_of_countable _ _ _
  refine ⟨d, hd, fun n ↦ ?_, fun n j ↦ ⟨?_, q_eq j n⟩,
    fun _ ↦ Market.codedView_isReport, fun j t ↦ ?_, ?_, fun j i ↦ ?_⟩
  · rw [geom_singleton hh1, pow_succ']; norm_num [half]
  · rw [σ_eq, ite_eq_left (by linarith [(hd n).1])]
  · exact (measurable_pi_apply t).comp_aemeasurable (hmeas j)
  · exact Eventually.of_forall fun _ _ _ _ ↦ rfl
  · rw [Economy.belief_map (measurable_of_countable _) (hmeas j)]
    exact (View.isOptimal_map_iff (hf := measurable_of_countable _) le_rfl one_pos).2
      (isOptimal hanti hf j)

end FixedCode

end PostedPrices
