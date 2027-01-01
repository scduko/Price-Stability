/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PublicSales

/-!
# Proposition OA.7(ii): own sales reveal the shocks

In the example of `CompetitiveEquilibriumStability.Existence.PublicSales`, suppose that firms see
posted prices and their own sales. Let them ask slightly more than the low clearing price, `1 + δ`,
in the first period and after low demand, and `3/2` after high demand. Their sales then show them
which economy it is. A firm could gain a little by asking slightly less than `1 + δ`, but it would
then not learn the economy, and this costs it more in the next period.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PublicSales

variable {u α δ β : ℝ} {hu0 : 0 < u} {hu1 : u ≤ 1}

/-! ### Profits in a period -/

/-- The price after the economy `b`. The first price is the one after low demand. -/
def after (δ : ℝ) (b : Bool) : ℝ := if b then 3 / 2 else 1 + δ

/-- The share that a firm sells if it asks `y`, all others ask `after δ b`, and the economy is
`b'`. -/
def sold (δ : ℝ) (b b' : Bool) (y : ℝ) : ℝ :=
  if b' then (if y ≤ 3 / 2 then 1 else 0)
  else if b then (if y ≤ 11 / 10 then 1 else 0)
  else if y < 1 + δ then 1 else if y = 1 + δ then 1 - 10 * δ else 0

lemma sold_eq (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {p : Unit → ℝ} {b : Bool} (hp : p () = after δ b)
    (b' : Bool) (j : Unit) (y : ℝ) : economy.σ j y (market.uni p) b' = sold δ b b' y := by
  have hA : p ∈ market.A := by
    cases b <;> simp only [after, ite_true, Bool.false_eq_true, ite_false] at hp <;>
      exact mem_A (by linarith) (by linarith)
  cases b <;> simp only [after, ite_true, Bool.false_eq_true, ite_false] at hp
  · cases b'
    · refine (linearEconomy.σ_mid hA (θ := false) (by rw [clear_false]; linarith)
        (by rw [clear_false]; linarith) j y).trans ?_
      rw [hp, clear_false]
      simp only [sold, Bool.false_eq_true, ite_false]
      rw [show (1 : ℝ) + (1 - (1 + δ)) / (1 / 10) = 1 - 10 * δ by ring]
    · refine (linearEconomy.σ_low hA (θ := true) (by rw [clear_true]; linarith) j y).trans ?_
      rw [clear_true]; simp [sold]
  · cases b'
    · rw [σ_half_false hp]; simp [sold]
    · rw [σ_half_true hp]; simp [sold]

/-- The expected profit of the ask `y` after the economy `b`, if high demand has the probability
`p`. -/
def exProfit (δ p : ℝ) (b : Bool) (y : ℝ) : ℝ :=
  p * (y * sold δ b true y) + (1 - p) * (y * sold δ b false y)

/-- The ask that the rule prescribes after low demand brings almost `1`. -/
lemma exProfit_low (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800) {p : ℝ} (hp0 : 0 ≤ p) :
    1 + δ - 11 * δ ≤ exProfit δ p false (1 + δ) := by
  simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, lt_irrefl]
  rw [ite_eq_left (by linarith)]
  nlinarith [mul_nonneg hp0 hδ0.le]

/-- After low demand, only lower asks can bring more, and at most `11 δ`. -/
lemma gain_low (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (y : ℝ) :
    exProfit δ p false y - exProfit δ p false (1 + δ) ≤
      11 * δ * if y < 1 + δ then 1 else 0 := by
  have h := exProfit_low hδ0 hδ1 hp0
  rcases lt_trichotomy y (1 + δ) with h1 | h1 | h1
  · rw [ite_eq_left h1]
    have : exProfit δ p false y = y := by
      simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, ite_eq_left h1]
      rw [ite_eq_left (by linarith)]; ring
    linarith
  · rw [h1]; simp
  · rw [ite_eq_right h1.le.not_gt]
    have : exProfit δ p false y ≤ 3 / 4 := by
      simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, ite_eq_right h1.le.not_gt,
        ite_eq_right h1.ne', mul_zero, add_zero]
      split_ifs with h2
      · nlinarith
      · norm_num
    linarith

/-- After high demand, no ask brings more than `3/2`. -/
lemma gain_high (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (y : ℝ) :
    exProfit δ (1 - α) true y ≤ exProfit δ (1 - α) true (3 / 2) := by
  simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, le_refl]
  rw [ite_eq_right (by norm_num : ¬ (3 / 2 : ℝ) ≤ 11 / 10)]
  have := best_high (w := 1 - α) (w' := α) (y := y) hα0 (by linarith)
  linarith

/-- A firm that asks the same whatever the last economy was loses at least about `α u / 9`. -/
lemma loss_uninformed (hu0 : 0 < u) (hu1 : u ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 800) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : α * u * (p + q) ≤ p)
    (hq : α * (p + q) ≤ q) {y : ℝ} (hy : 0 ≤ y) :
    p * (exProfit δ (1 - α) true y - exProfit δ (1 - α) true (3 / 2)) +
      q * (exProfit δ (α * u) false y - exProfit δ (α * u) false (1 + δ)) +
      (α * u / 9 - 11 * δ) * (p + q) ≤ 0 := by
  have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0.le
  have hαu1 : α * u ≤ 1 / 4 := by nlinarith
  have hstar : exProfit δ (1 - α) true (3 / 2) = 3 / 2 * (1 - α) := by
    simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false, le_refl]
    rw [ite_eq_right (by norm_num : ¬ (3 / 2 : ℝ) ≤ 11 / 10)]; ring
  rcases le_or_gt y (1 + δ) with h1 | h1
  · have hA : exProfit δ (1 - α) true y - exProfit δ (1 - α) true (3 / 2) ≤ -(1 / 9) := by
      rw [hstar]
      simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false]
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
      nlinarith
    have hB : exProfit δ (α * u) false y - exProfit δ (α * u) false (1 + δ) ≤ 11 * δ := by
      refine (gain_low hδ0 hδ1 hαu0 (by linarith) y).trans ?_
      split_ifs
      · linarith
      · linarith
    have h2 := mul_le_mul_of_nonneg_left hA hp0
    have h3 := mul_le_mul_of_nonneg_left hB hq0
    have h4 : 0 ≤ p * δ := mul_nonneg hp0 hδ0.le
    linarith
  · have hA := gain_high (δ := δ) hα0 hα1 y
    have hB : exProfit δ (α * u) false y - exProfit δ (α * u) false (1 + δ) ≤ -(1 / 2) := by
      have h2 := exProfit_low hδ0 hδ1 hαu0
      have h3 : exProfit δ (α * u) false y ≤ 3 / 8 := by
        simp only [exProfit, sold, ite_true, Bool.false_eq_true, ite_false,
          ite_eq_right h1.le.not_gt, ite_eq_right h1.ne', mul_zero, add_zero]
        split_ifs with h2
        · nlinarith
        · norm_num
      linarith
    have h2 : p * (exProfit δ (1 - α) true y - exProfit δ (1 - α) true (3 / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hB hq0
    have h4 : α * u * (p + q) ≤ α * (p + q) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0 hu1) (by linarith)
    have h5 : 0 ≤ δ * (p + q) := mul_nonneg hδ0.le (by linarith)
    have h6 : 0 ≤ α * u * (p + q) := mul_nonneg hαu0 (by linarith)
    linarith

/-! ### The decision problem -/

variable {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

lemma price_zero (θ : ℕ → Bool) : price δ θ 0 = after δ false := by simp [price, after]
lemma price_succ (θ : ℕ → Bool) (t : ℕ) : price δ θ (t + 1) = after δ (θ t) := rfl

variable {hδ : δ ∈ Icc (0 : ℝ) (1 / 10)}

/-- The decision problem of a firm if all others follow the rule. -/
abbrev follow (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (j : Unit) :
    View (market.good j) (ℕ → Bool) (market.Obs Unit ℝ) :=
  (market.view ownS measurable_ownS j).comap
    (fun θ ↦ economy.truth j (noSignal j) (asks δ hδ θ) θ)
    ((dependsOnPast_asks (hδ := hδ)).measurable_truth j)

lemma follow_profit (j : Unit) (t : ℕ) (y : ℝ) (θ : ℕ → Bool) :
    (follow δ hδ j).profit t y θ = y * economy.σ j y (market.uni fun _ ↦ price δ θ t) (θ t) := by
  simp only [View.profit, View.comap, Market.view, Economy.truth, posted_asks]
  change (y - 0) * _ = _
  rw [sub_zero]; rfl

lemma follow_see (j : Unit) (t : ℕ) (y : ℝ) (θ : ℕ → Bool) :
    (follow δ hδ j).see t y θ = (market.uni fun _ ↦ price δ θ t, (),
      economy.σ j y (market.uni fun _ ↦ price δ θ t) (θ t)) := by
  simp only [View.comap, Market.view, Economy.truth, posted_asks]
  rfl

lemma follow_hist_congr (j : Unit) (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) {t : ℕ}
    {θ θ' : ℕ → Bool} (h : ∀ s < t, θ s = θ' s) :
    (follow δ hδ j).hist ψ θ t = (follow δ hδ j).hist ψ θ' t := by
  rw [View.comap_hist, View.comap_hist]
  exact Market.view_hist_congr ψ fun s hs ↦
    dependsOnPast_asks.truth_congr j fun r hr ↦ h r (by omega)

/-- The event that what the firm sees in period `t` is the same in both economies. -/
def Blind (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) : Set (ℕ → Bool) :=
  {θ | economy.σ j (ψ ((follow δ hδ j).hist ψ θ t)) (market.uni fun _ ↦ price δ θ t) false =
    economy.σ j (ψ ((follow δ hδ j).hist ψ θ t)) (market.uni fun _ ↦ price δ θ t) true}

lemma knownAt_blind (j : Unit) (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) :
    KnownAt univ t (· ∈ Blind δ hδ j ψ t) := fun θ _ θ' _ h ↦ by
  simp only [Blind, mem_ofPred_eq, follow_hist_congr j ψ h, price_congr h]

omit [IsProbabilityMeasure Λ] in
lemma KnownAt.measurableSet {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {S : Set (ℕ → Θ)} {n : ℕ} (h : KnownAt univ n (· ∈ S)) : MeasurableSet S := by
  cases nonempty_fintype Θ
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := pre (Θ := Θ) n) (· ∈ S)).1
    fun θ θ' h' ↦ h θ (mem_univ _) θ' (mem_univ _) (pre_eq_iff.1 h')
  have : S = pre n ⁻¹' {z | G z} := by
    ext θ; exact iff_of_eq (congrFun hG θ)
  rw [this]
  exact measurable_pre n (Set.toFinite _).measurableSet

/-- The integral over a set of paths of a function of the economies of two periods. -/
lemma setIntegral_pair {R : ShockRates Bool} (h : R.IsChain α Λ) {S : Set (ℕ → Bool)} {n : ℕ}
    (hS : KnownAt univ (n + 1) (· ∈ S)) {F : (ℕ → Bool) → ℝ} {G : Bool → Bool → ℝ}
    (hF : ∀ θ ∈ S, F θ = G (θ n) (θ (n + 1))) :
    ∫ θ in S, F θ ∂Λ = ∑ a, Λ.real (S ∩ {θ | θ n = a}) * ∑ b, R.trans α a b * G a b := by
  rw [setIntegral_congr_fun (KnownAt.measurableSet hS) hF]
  have h1 := integral_comp_eq_sum (μ := Λ.restrict S) (g := fun θ : ℕ → Bool ↦ (θ n, θ (n + 1)))
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) fun z ↦ G z.1 z.2
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← h.step (Ω₀ := univ) (by simp) hS x y]
  congr 1
  have h2 : {θ : ℕ → Bool | (θ n, θ (n + 1)) = (x, y)} = {θ | θ n = x ∧ θ (n + 1) = y} := by
    ext θ; exact Prod.mk_inj
  have h3 : MeasurableSet {θ : ℕ → Bool | θ n = x ∧ θ (n + 1) = y} :=
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (n + 1)) measurable_const)
  rw [h2, measureReal_restrict_apply h3, inter_comm]

omit [IsProbabilityMeasure Λ] in
/-- An integral is at most zero if it is so on all sets of paths with the same first `n`
economies. -/
lemma integral_nonpos_of_past {F : (ℕ → Bool) → ℝ} (hF : Integrable F Λ) (n : ℕ)
    (h : ∀ θ₀ : ℕ → Bool, ∫ θ in {θ | ∀ s < n, θ s = θ₀ s}, F θ ∂Λ ≤ 0) : ∫ θ, F θ ∂Λ ≤ 0 := by
  have h1 : (⋃ z : Fin n → Bool, pre (Θ := Bool) n ⁻¹' {z}) = univ := by
    ext θ; simp
  rw [← setIntegral_univ, ← h1, integral_iUnion_fintype
    (fun z ↦ measurable_pre n (measurableSet_singleton z))
    (fun z z' hz ↦ Disjoint.preimage _ (disjoint_singleton.2 hz)) fun z ↦ hF.integrableOn]
  refine Finset.sum_nonpos fun z _ ↦ ?_
  have h2 : pre n ⁻¹' {z} = {θ : ℕ → Bool | ∀ s < n, θ s =
      (fun s ↦ if hs : s < n then z ⟨s, hs⟩ else false) s} := by
    ext θ
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl s hs; simp [pre, hs]
    · intro h; funext s; have := h s s.2; simpa [pre, s.2] using this
  rw [h2]
  exact h _

/-- Given the past, the last economy is neither almost surely low nor almost surely high. -/
lemma prob_given_past (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (h : IsLaw u hu0 hu1 α Λ) (n : ℕ)
    (θ₀ : ℕ → Bool) :
    let S : Set (ℕ → Bool) := {θ | ∀ s < n, θ s = θ₀ s}
    α * u * (Λ.real (S ∩ {θ | θ n = true}) + Λ.real (S ∩ {θ | θ n = false})) ≤
        Λ.real (S ∩ {θ | θ n = true}) ∧
      α * (Λ.real (S ∩ {θ | θ n = true}) + Λ.real (S ∩ {θ | θ n = false})) ≤
        Λ.real (S ∩ {θ | θ n = false}) := by
  intro S
  have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0.le
  have hαu : α * u ≤ α := mul_le_of_le_one_right hα0 hu1
  cases n with
  | zero =>
    have h1 : S = univ := by ext; simp [S]
    have h2 := prob_add Λ 0
    have h3 := h.start
    have h4 := h.prob_le 0
    have h0 : 0 < 1 + u := by linarith
    have h5 : u / 2 ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ (by norm_num) h0]; nlinarith
    rw [h1, univ_inter, univ_inter, h2, mul_one, mul_one]
    constructor
    · rw [h3]; nlinarith
    · linarith
  | succ n =>
    have h1 : 0 ≤ Λ.real S := measureReal_nonneg
    have h2 : ∀ b, Λ.real (S ∩ {θ | θ (n + 1) = b}) =
        Λ.real S * (rates u hu0 hu1).trans α (θ₀ n) b :=
      fun b ↦ h.chain.given_past n θ₀ b
    rw [h2, h2]
    cases θ₀ n
    · rw [trans_ff, trans_ft]; constructor <;> nlinarith
    · rw [trans_tt, trans_tf]; constructor <;> nlinarith

lemma after_nonneg (hδ0 : 0 < δ) (b : Bool) : 0 ≤ after δ b := by
  cases b <;> simp only [after, ite_true, Bool.false_eq_true, ite_false] <;> linarith

/-- What the ask `y` brings in a period, compared with the prescribed one. -/
def gain (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) (θ : ℕ → Bool) : ℝ :=
  (follow δ hδ j).profit t (ψ ((follow δ hδ j).hist ψ θ t)) θ -
    (follow δ hδ j).profit t (price δ θ t) θ

lemma knownAt_gain (j : Unit) (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) :
    KnownAt univ (t + 1) (gain δ hδ j ψ t) := fun θ _ θ' _ h ↦ by
  have h1 : ∀ s < t, θ s = θ' s := fun s hs ↦ h s (by omega)
  simp only [gain, follow_profit, follow_hist_congr j ψ h1, price_congr h1,
    h t (Nat.lt_succ_self t)]

lemma gain_eq (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) (θ : ℕ → Bool) {b : Bool}
    (hb : price δ θ t = after δ b) : gain δ hδ j ψ t θ =
      ψ ((follow δ hδ j).hist ψ θ t) * sold δ b (θ t) (ψ ((follow δ hδ j).hist ψ θ t)) -
        after δ b * sold δ b (θ t) (after δ b) := by
  simp only [gain, follow_profit]
  rw [sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ t) hb,
    sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ t) hb, hb]

lemma mem_blind (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (t : ℕ) (θ : ℕ → Bool) {b : Bool}
    (hb : price δ θ t = after δ b) : θ ∈ Blind δ hδ j ψ t ↔
      sold δ b false (ψ ((follow δ hδ j).hist ψ θ t)) =
        sold δ b true (ψ ((follow δ hδ j).hist ψ θ t)) := by
  simp only [Blind, mem_ofPred_eq]
  rw [sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ t) hb,
    sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ t) hb]

lemma sold_blind (hδ1 : δ ≤ 1 / 800) {y : ℝ} (hy : y < 1 + δ) :
    sold δ false false y = sold δ false true y := by
  simp only [sold, ite_true, Bool.false_eq_true, ite_false, ite_eq_left hy]
  rw [ite_eq_left (by linarith)]

/-- In the first period, another ask brings at most `11 δ` more, and only if the firm does not learn
the economy. -/
lemma integral_gain_zero (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800) (h : IsLaw u hu0 hu1 α Λ) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) :
    ∫ θ, gain δ hδ j ψ 0 θ ∂Λ ≤ 11 * δ * Λ.real (Blind δ hδ j ψ 0) := by
  set y := ψ [] with hy
  have hy0 : 0 ≤ y := (ψ.mem _).1
  have h1 : ∀ θ, gain δ hδ j ψ 0 θ =
      (fun b ↦ y * sold δ false b y - after δ false * sold δ false b (after δ false)) (θ 0) :=
    fun θ ↦ gain_eq hδ0 hδ1 j ψ 0 θ (price_zero θ)
  simp only [h1]
  have h2 := prob_add Λ 0
  have h3 := h.prob_le 0
  have h0 : 0 ≤ Λ.real {θ | θ 0 = true} := measureReal_nonneg
  have h4 : ∫ θ, (fun b ↦ y * sold δ false b y -
      after δ false * sold δ false b (after δ false)) (θ 0) ∂Λ =
      exProfit δ (Λ.real {θ | θ 0 = true}) false y -
        exProfit δ (Λ.real {θ | θ 0 = true}) false (1 + δ) := by
    refine (integral_comp_eq_sum (μ := Λ) (g := fun θ : ℕ → Bool ↦ θ 0) (measurable_pi_apply 0)
      fun b ↦ y * sold δ false b y - after δ false * sold δ false b (after δ false)).trans ?_
    rw [Fintype.sum_bool, show Λ.real {θ | θ 0 = false} = 1 - Λ.real {θ | θ 0 = true} by linarith]
    simp only [exProfit, show after δ false = 1 + δ from by simp [after]]
    ring
  rw [h4]
  refine (gain_low hδ0 hδ1 h0 (by linarith) _).trans ?_
  split_ifs with h5
  · have : Blind δ hδ j ψ 0 = univ := eq_univ_of_forall fun θ ↦
      (mem_blind hδ0 hδ1 j ψ 0 θ (price_zero θ)).2 (sold_blind hδ1 h5)
    rw [this, probReal_univ]
  · rw [mul_zero]; exact mul_nonneg (by linarith) measureReal_nonneg

/-- In later periods, another ask brings at most `11 δ` more if the firm does not learn the economy,
and a firm that has not learned the last economy loses. -/
lemma integral_gain_succ (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 800)
    (h : IsLaw u hu0 hu1 α Λ) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit ℝ)) (m : ℕ) :
    ∫ θ, gain δ hδ j ψ (m + 1) θ ∂Λ ≤ 11 * δ * Λ.real (Blind δ hδ j ψ (m + 1)) -
      (α * u / 9 - 11 * δ) * Λ.real (Blind δ hδ j ψ m) := by
  classical
  have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0.le
  have hαu1 : α * u ≤ 1 / 4 := by nlinarith
  set c := α * u / 9 - 11 * δ with hc
  have hB := fun t ↦ KnownAt.measurableSet (knownAt_blind (hδ := hδ) j ψ t)
  have hint1 : Integrable (gain δ hδ j ψ (m + 1)) Λ :=
    (knownAt_gain j ψ (m + 1)).integrable (by simp)
  have hint2 : ∀ t, Integrable ((Blind δ hδ j ψ t).indicator (1 : (ℕ → Bool) → ℝ)) Λ := fun t ↦
    (integrable_const (1 : ℝ)).indicator (hB t)
  suffices hle : ∫ θ, (gain δ hδ j ψ (m + 1) θ -
      11 * δ * (Blind δ hδ j ψ (m + 1)).indicator 1 θ + c * (Blind δ hδ j ψ m).indicator 1 θ) ∂Λ ≤
        0 by
    rw [integral_add (f := fun θ ↦ gain δ hδ j ψ (m + 1) θ -
        11 * δ * (Blind δ hδ j ψ (m + 1)).indicator 1 θ)
        (g := fun θ ↦ c * (Blind δ hδ j ψ m).indicator 1 θ)
        (hint1.sub ((hint2 _).const_mul _)) ((hint2 _).const_mul _),
      integral_sub (g := fun θ ↦ 11 * δ * (Blind δ hδ j ψ (m + 1)).indicator 1 θ) hint1
        ((hint2 _).const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator_one (hB _), integral_indicator_one (hB _)] at hle
    linarith
  refine integral_nonpos_of_past ((hint1.sub ((hint2 _).const_mul _)).add
    ((hint2 _).const_mul _)) m fun θ₀ ↦ ?_
  set S : Set (ℕ → Bool) := {θ | ∀ s < m, θ s = θ₀ s} with hS
  have hSk : KnownAt univ m (· ∈ S) := fun ω _ ω' _ hω ↦ propext
    ⟨fun h1 s hs ↦ (hω s hs).symm.trans (h1 s hs), fun h1 s hs ↦ (hω s hs).trans (h1 s hs)⟩
  -- the ask in period `m + 1` depends on the economy in period `m`
  let Y : Bool → ℝ := fun b ↦
    ψ ((follow δ hδ j).hist ψ (fun s ↦ if s = m then b else θ₀ s) (m + 1))
  have hY0 : ∀ b, 0 ≤ Y b := fun b ↦ (ψ.mem _).1
  have hY : ∀ θ ∈ S, ψ ((follow δ hδ j).hist ψ θ (m + 1)) = Y (θ m) := by
    intro θ hθ
    refine congrArg ψ (follow_hist_congr j ψ fun s hs ↦ ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h1 | rfl
    · rw [ite_eq_right h1.ne]; exact hθ s h1
    · rw [ite_eq_left rfl]
  have hblind : ∀ θ ∈ S, (θ ∈ Blind δ hδ j ψ m ↔ θ₀ ∈ Blind δ hδ j ψ m) := fun θ hθ ↦
    iff_of_eq (knownAt_blind j ψ m θ (mem_univ _) θ₀ (mem_univ _) hθ)
  let N : ℝ := (Blind δ hδ j ψ m).indicator 1 θ₀
  let G : Bool → Bool → ℝ := fun a b ↦
    Y a * sold δ a b (Y a) - after δ a * sold δ a b (after δ a) -
      11 * δ * (if sold δ a false (Y a) = sold δ a true (Y a) then 1 else 0) + c * N
  have hF : ∀ θ ∈ S, gain δ hδ j ψ (m + 1) θ - 11 * δ * (Blind δ hδ j ψ (m + 1)).indicator 1 θ +
      c * (Blind δ hδ j ψ m).indicator 1 θ = G (θ m) (θ (m + 1)) := by
    intro θ hθ
    have h1 := mem_blind hδ0 hδ1 (hδ := hδ) j ψ (m + 1) θ (price_succ θ m)
    rw [hY θ hθ] at h1
    rw [gain_eq hδ0 hδ1 j ψ (m + 1) θ (price_succ θ m), hY θ hθ]
    simp only [G, indicator_apply, h1, hblind θ hθ, Pi.one_apply, N]
  rw [setIntegral_pair (G := G) h.chain (hSk.mono (Nat.le_succ m)) hF]
  simp only [G, Fintype.sum_bool, trans_tt, trans_tf, trans_ft, trans_ff]
  set p := Λ.real (S ∩ {θ | θ m = true}) with hp
  set q := Λ.real (S ∩ {θ | θ m = false}) with hq
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  obtain ⟨hpq1, hpq2⟩ := prob_given_past hα0 hα1 h m θ₀
  rw [← hS, ← hp, ← hq] at hpq1 hpq2
  have hgoal : ∀ I₁ I₀ : ℝ, p * ((1 - α) * (Y true * sold δ true true (Y true) -
        after δ true * sold δ true true (after δ true) - 11 * δ * I₁ + c * N) +
      α * (Y true * sold δ true false (Y true) -
        after δ true * sold δ true false (after δ true) - 11 * δ * I₁ + c * N)) +
      q * (α * u * (Y false * sold δ false true (Y false) -
        after δ false * sold δ false true (after δ false) - 11 * δ * I₀ + c * N) +
      (1 - α * u) * (Y false * sold δ false false (Y false) -
        after δ false * sold δ false false (after δ false) - 11 * δ * I₀ + c * N)) =
      p * (exProfit δ (1 - α) true (Y true) - exProfit δ (1 - α) true (3 / 2)) +
        q * (exProfit δ (α * u) false (Y false) - exProfit δ (α * u) false (1 + δ)) +
        c * N * (p + q) - 11 * δ * (p * I₁ + q * I₀) := by
    intro I₁ I₀
    simp only [exProfit, show after δ false = 1 + δ from by simp [after],
      show after δ true = 3 / 2 from by simp [after]]
    ring
  rw [hgoal]
  by_cases hN : θ₀ ∈ Blind δ hδ j ψ m
  · -- the firm has not learned the economy of period `m`
    have hN1 : N = 1 := indicator_of_mem hN _
    have hYY : Y true = Y false := by
      have hpast : ∀ b, ∀ s < m, (fun s ↦ if s = m then b else θ₀ s) s = θ₀ s := fun b s hs ↦
        ite_eq_right hs.ne
      have hsee : ∀ b, (follow δ hδ j).hist ψ (fun s ↦ if s = m then b else θ₀ s) (m + 1) =
          (ψ ((follow δ hδ j).hist ψ θ₀ m), (market.uni fun _ ↦ price δ θ₀ m, (),
            economy.σ j (ψ ((follow δ hδ j).hist ψ θ₀ m)) (market.uni fun _ ↦ price δ θ₀ m) b)) ::
          (follow δ hδ j).hist ψ θ₀ m := by
        intro b
        rw [View.hist_succ, follow_hist_congr j ψ (hpast b), follow_see, price_congr (hpast b),
          ite_eq_left rfl]
      have h1 : economy.σ j (ψ ((follow δ hδ j).hist ψ θ₀ m)) (market.uni fun _ ↦ price δ θ₀ m)
        false = economy.σ j (ψ ((follow δ hδ j).hist ψ θ₀ m)) (market.uni fun _ ↦ price δ θ₀ m)
        true := hN
      simp only [Y, hsee, h1]
    rw [hN1, hYY, mul_one]
    have h1 := loss_uninformed hu0 hu1 hα0 hα1 hδ0 hδ1 hp0 hq0 hpq1 hpq2 (hY0 false)
    rw [← hc] at h1
    have h2 : 0 ≤ 11 * δ * (p * (if sold δ true false (Y false) = sold δ true true (Y false) then 1
        else 0) + q * (if sold δ false false (Y false) = sold δ false true (Y false) then
          1 else 0)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hp0 (by split_ifs <;> norm_num))
        (mul_nonneg hq0 (by split_ifs <;> norm_num)))
    linarith
  · have hN0 : N = 0 := indicator_of_notMem hN _
    rw [hN0, mul_zero, zero_mul, add_zero]
    have h1 := gain_high (δ := δ) hα0 hα1 (Y true)
    have h2 := gain_low hδ0 hδ1 hαu0 (by linarith : α * u ≤ 1 / 2) (Y false)
    have h3 : (if Y false < 1 + δ then (1 : ℝ) else 0) ≤
        if sold δ false false (Y false) = sold δ false true (Y false) then 1 else 0 := by
      split_ifs with h4 h5
      · exact le_rfl
      · exact absurd (sold_blind hδ1 h4) h5
      · norm_num
      · exact le_rfl
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
      (by linarith : 0 ≤ 11 * δ))) hq0
    have h5 : p * (exProfit δ (1 - α) true (Y true) - exProfit δ (1 - α) true (3 / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    have h6 : 0 ≤ 11 * δ * (p * if sold δ true false (Y true) = sold δ true true (Y true) then 1
        else 0) := mul_nonneg (by linarith) (mul_nonneg hp0 (by split_ifs <;> norm_num))
    linarith

/-- **Proposition OA.7(ii).** Sellers observe posted prices and their own sales (S). For every
`0 < β < 1` and `0 < α ≤ 1/4`, there exists a Nash equilibrium with expected pricing error at most
`α` in every period after the first. -/
theorem exists_nash_own_sales (hβ0 : 0 < β) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (h : IsLaw u hu0 hu1 α Λ) : ∃ (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10))
      (φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit ℝ)),
      economy.IsNash ownS measurable_ownS noSignal Λ β φ (asks δ hδ) ∧
      ∀ t, 1 ≤ t → ∫ θ, economy.Γ (asks δ hδ θ t).posted (θ t) ∂Λ ≤ α := by
  have hαu0 : 0 < α * u := mul_pos hα0 hu0
  have hαu1 : α * u ≤ 1 / 4 := by nlinarith
  set δ := α * u * β / 200 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδβ : 200 * δ = α * u * β := by rw [hδdef]; ring
  have hδ2 : 200 * δ ≤ α * u := by rw [hδβ]; exact mul_le_of_le_one_right hαu0.le hβ1.le
  have hδ1 : δ ≤ 1 / 800 := by linarith
  have hδ : δ ∈ Icc (0 : ℝ) (1 / 10) := ⟨hδ0.le, by linarith⟩
  -- firms can follow the rule
  obtain ⟨φ, hφ⟩ := Economy.exists_rules (E := economy) (own := ownS) (hown := measurable_ownS)
    (sig := noSignal) (a := asks δ hδ) (Ω₀ := univ) dependsOnPast_asks (by
      intro j i θ _ θ' _ t hpl
      refine price_congr (economy.planned_invariant (Ω₀ := univ) (fun t θ θ' ↦ ∀ s < t, θ s = θ' s)
        (fun _ _ s hs ↦ absurd hs (by omega)) ?_ (mem_univ θ) (mem_univ θ') hpl)
      intro t θ _ θ' _ hrel ha hP _ hobs s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · exact hrel s hs
      rw [asks_apply, asks_apply] at ha
      simp only [asks_apply, posted_asks, ← ha, ownS] at hobs
      obtain ⟨b, hb⟩ : ∃ b, price δ θ s = after δ b := by
        cases s with
        | zero => exact ⟨false, price_zero θ⟩
        | succ s => exact ⟨θ s, price_succ θ s⟩
      rw [sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ s) hb,
        sold_eq hδ0 (by linarith) (p := fun _ ↦ price δ θ s) hb, hb] at hobs
      have h1 : sold δ b false (after δ b) ≠ sold δ b true (after δ b) := by
        cases b
        · simp only [sold, after, ite_true, Bool.false_eq_true, ite_false, lt_irrefl]
          rw [ite_eq_left (by linarith)]; intro h2; linarith
        · simp only [sold, after, ite_true, Bool.false_eq_true, ite_false]
          norm_num
      cases hθ : θ s <;> cases hθ' : θ' s <;> rw [hθ, hθ'] at hobs
      · exact absurd hobs h1
      · exact absurd hobs.symm h1)
  refine ⟨δ, hδ, φ, ?_, fun t ht ↦ ?_⟩
  · -- the rule is optimal
    have hid : Λ.map id = Λ := Measure.map_id
    have hmeas := fun j ↦ (dependsOnPast_asks (hδ := hδ)).measurable_truth (E := economy)
      (sig := noSignal) j
    have key := Economy.isNash_of_state (E := economy) (own := ownS) (hown := measurable_ownS)
      (sig := noSignal) (ν := Λ) (θ := id) (a := asks δ hδ) (φ := φ) hβ0.le hβ1 measurable_id
      (fun j ↦ (hmeas j).aemeasurable) hmeas
      (Eventually.of_forall fun θ ↦ (hφ θ (mem_univ _)).1) ?_
    · rwa [hid] at key
    intro j i
    change (follow δ hδ j).IsOptimal Λ β (φ j i)
    rw [View.isOptimal_iff hβ0 hβ1]
    intro ψ
    rw [View.integral_payoff hβ0.le hβ1, View.integral_payoff hβ0.le hβ1]
    set c := α * u / 9 - 11 * δ with hc
    set n : ℕ → ℝ := fun t ↦ Λ.real (Blind δ hδ j ψ t) with hn
    have hn0 : ∀ t, 0 ≤ n t := fun t ↦ measureReal_nonneg
    have hn1 : ∀ t, n t ≤ 1 := fun t ↦ measureReal_le_one
    -- compare the two rules period by period
    have hdiff : ∀ t, ∫ θ, (follow δ hδ j).laterProfit ψ [] t θ ∂Λ =
        ∫ θ, (follow δ hδ j).laterProfit (φ j i) [] t θ ∂Λ + ∫ θ, gain δ hδ j ψ t θ ∂Λ := by
      intro t
      have h1 := View.integrable_laterProfit (V := follow δ hδ j) Λ ψ [] t
      have h2 := View.integrable_laterProfit (V := follow δ hδ j) Λ (φ j i) [] t
      rw [← sub_eq_iff_eq_add', ← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have h3 : (follow δ hδ j).hist (φ j i) θ t =
          economy.planned ownS measurable_ownS noSignal (asks δ hδ) j i θ t := by
        rw [View.comap_hist]; exact ((hφ θ (mem_univ _)).2 j i t).1
      have h4 : φ j i ((follow δ hδ j).hist (φ j i) θ t) = price δ θ t := by
        rw [h3]; exact ((hφ θ (mem_univ _)).2 j i t).2
      change (follow δ hδ j).profit (0 + t) (ψ ((follow δ hδ j).hist ψ θ t)) θ -
        (follow δ hδ j).profit (0 + t) (φ j i ((follow δ hδ j).hist (φ j i) θ t)) θ = _
      rw [zero_add, h4]; rfl
    let m : ℕ → ℝ := fun t ↦ if t = 0 then 0 else n (t - 1)
    have hm0 : ∀ t, 0 ≤ m t := fun t ↦ by simp only [m]; split_ifs; exacts [le_rfl, hn0 _]
    have hm1 : ∀ t, m t ≤ 1 := fun t ↦ by simp only [m]; split_ifs; exacts [zero_le_one, hn1 _]
    have hgain : ∀ t, ∫ θ, gain δ hδ j ψ t θ ∂Λ ≤ 11 * δ * n t - c * m t := by
      intro t
      cases t with
      | zero =>
        have := integral_gain_zero (hδ := hδ) hδ0 hδ1 h j ψ
        simpa [m] using this
      | succ t =>
        have := integral_gain_succ (hδ := hδ) hα0.le hα1 hδ0 hδ1 h j ψ t
        simpa [m] using this
    have hs1 := View.summable_integral_laterProfit (V := follow δ hδ j) hβ0.le hβ1 Λ ψ []
    have hs2 := View.summable_integral_laterProfit (V := follow δ hδ j) hβ0.le hβ1 Λ (φ j i) []
    have hsb : ∀ f : ℕ → ℝ, (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) → Summable fun t ↦ β ^ t * f t :=
      fun f h0 h1 ↦ Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hβ0.le t) (h0 t))
        (fun t ↦ mul_le_of_le_one_right (pow_nonneg hβ0.le t) (h1 t))
        (summable_geometric_of_lt_one hβ0.le hβ1)
    have hsn := hsb n hn0 hn1
    have hsm := hsb m hm0 hm1
    have hsum : ∑' t, β ^ t * m t = β * ∑' t, β ^ t * n t := by
      rw [hsm.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [m, ite_true, mul_zero, zero_add]
      refine tsum_congr fun t ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, pow_succ]; ring
    have hN0 : 0 ≤ ∑' t, β ^ t * n t :=
      tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ0.le t) (hn0 t)
    have hle : ∑' t, β ^ t * ∫ θ, (follow δ hδ j).laterProfit ψ [] t θ ∂Λ ≤
        ∑' t, (β ^ t * ∫ θ, (follow δ hδ j).laterProfit (φ j i) [] t θ ∂Λ +
          (11 * δ * (β ^ t * n t) - c * (β ^ t * m t))) := by
      refine hs1.tsum_le_tsum (fun t ↦ ?_) (hs2.add ((hsn.mul_left _).sub (hsm.mul_left _)))
      rw [hdiff t, mul_add]
      have := mul_le_mul_of_nonneg_left (hgain t) (pow_nonneg hβ0.le t)
      linarith
    refine hle.trans ?_
    rw [hs2.tsum_add ((hsn.mul_left _).sub (hsm.mul_left _)),
      (hsn.mul_left _).tsum_sub (hsm.mul_left _), tsum_mul_left, tsum_mul_left, hsum]
    have hcβ : 11 * δ ≤ c * β := by
      have h1 : c * β = 200 * δ / 9 - 11 * δ * β := by rw [hδβ, hc]; ring
      have h2 : 11 * δ * β ≤ 11 * δ := mul_le_of_le_one_right (by linarith) hβ1.le
      linarith
    have := mul_le_mul_of_nonneg_right hcβ hN0
    linarith
  · -- prices are wrong if the economy has just changed
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    simp only [Γ_price, price]
    rw [h.chain.integral_pair n fun x y ↦ |(if x then 3 / 2 else 1 + δ) - clear y|]
    simp only [Fintype.sum_bool, trans_tt, trans_tf, trans_ft, trans_ff, clear_true, clear_false,
      ite_true, Bool.false_eq_true, ite_false]
    have h1 := prob_add Λ n
    have h2 : 0 ≤ Λ.real {θ | θ n = false} := measureReal_nonneg
    have h3 : 0 ≤ Λ.real {θ | θ n = true} := measureReal_nonneg
    rw [show |(3 / 2 : ℝ) - 3 / 2| = 0 by norm_num, show |(3 / 2 : ℝ) - 1| = 1 / 2 by norm_num,
      show |(1 + δ : ℝ) - 3 / 2| = 1 / 2 - δ by rw [abs_of_neg] <;> linarith,
      show |(1 + δ : ℝ) - 1| = δ by rw [abs_of_pos] <;> linarith]
    have h4 : α * u ≤ α := mul_le_of_le_one_right hα0.le hu1
    have h5 : α * u * (1 / 2 - δ) + (1 - α * u) * δ ≤ α := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 h2
    have h7 := mul_nonneg h3 hα0.le
    have h8 : α * (Λ.real {θ | θ n = true} + Λ.real {θ | θ n = false}) = α := by rw [h1, mul_one]
    linarith

end PublicSales

end PostedPrices
