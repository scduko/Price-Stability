/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Models.Linear
public import Mathlib.Probability.ProductMeasure

/-!
# Proposition OA.8: learning from others

One good has zero resale value and a maximum ask of `4/3`. The clearing price is `1` in state `N`,
`21/20` in `L` and `4/3` in `H`. Inverse demand has slope `-1/1000`. First draw `D ∈ {L,H}`,
with probability `4/5` of `H`. Conditional on `D`, the states in periods `0`, `1` and `2` are
independent, each equal to `D` with probability `5/6` and to `N` with probability `1/6`.
From period `3` on the state is `H`.

Part (ii) gives a single Nash equilibrium for every `β ∈ [0,1)` under (C), where sellers see
posted prices, their own sales and their turnaways.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PrivateSales

/-- The three economies. -/
inductive Eco
  | N
  | L
  | H
  deriving DecidableEq

open Eco

instance : Fintype Eco := ⟨{N, L, H}, fun c ↦ by cases c <;> simp⟩

instance : MeasurableSpace Eco := ⊤
instance : DiscreteMeasurableSpace Eco := ⟨fun _ ↦ trivial⟩

lemma sum_eco {β : Type*} [AddCommMonoid β] (f : Eco → β) : ∑ c, f c = f N + f L + f H := by
  rw [show (Finset.univ : Finset Eco) = {N, L, H} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- One good with `k = 0` and `ā = 4/3`. -/
def market : Market Unit where
  k _ := 0
  abar _ := 4 / 3
  κ := 1
  b := 1 / 1000
  B := 1 / 1000
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := by norm_num
  b_le_B := le_rfl
  le_abar _ := by norm_num

/-- The clearing price. -/
def clear : Eco → ℝ
  | N => 1
  | L => 21 / 20
  | H => 4 / 3

/-- The three economies. -/
def economy : Economy market Eco :=
  linearEconomy market clear (fun _ ↦ 1 / 1000)
    (fun j θ ↦ by cases θ <;> simp only [market, clear, mem_Icc] <;> norm_num)
    fun _ ↦ ⟨le_rfl, le_rfl⟩

/-! ### The law of the economies -/

/-- The probability of the economy `c` in period `t` if `D` was drawn. -/
def prob (D : Eco) (t : ℕ) (c : Eco) : ℝ :=
  if t < 3 then (if c = N then 1 / 6 else if c = D then 5 / 6 else 0) else if c = H then 1 else 0

lemma prob_nonneg (D : Eco) (t : ℕ) (c : Eco) : 0 ≤ prob D t c := by
  unfold prob; split_ifs <;> norm_num

lemma sum_prob {D : Eco} (hD : D ≠ N) (t : ℕ) : ∑ c, prob D t c = 1 := by
  rw [sum_eco]
  unfold prob
  by_cases h : t < 3
  · cases D
    · exact absurd rfl hD
    · simp [h]; norm_num
    · simp [h]; norm_num
  · simp [h]

/-- The distribution of the economy in period `t` if `D` was drawn. -/
def period (D : Eco) (t : ℕ) : Measure Eco := ∑ c, ENNReal.ofReal (prob D t c) • Measure.dirac c

lemma period_singleton (D : Eco) (t : ℕ) (c : Eco) :
    period D t {c} = ENNReal.ofReal (prob D t c) := by
  simp only [period, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [Measure.dirac_apply' _ (measurableSet_singleton c),
      indicator_of_notMem (by simpa using hc'), mul_zero]
  · simp

lemma isProbabilityMeasure_period {D : Eco} (hD : D ≠ N) (t : ℕ) :
    IsProbabilityMeasure (period D t) := by
  refine ⟨?_⟩
  simp only [period, sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ prob_nonneg D t c, sum_prob hD, ENNReal.ofReal_one]

instance (t : ℕ) : IsProbabilityMeasure (period L t) := isProbabilityMeasure_period (by decide) t
instance (t : ℕ) : IsProbabilityMeasure (period H t) := isProbabilityMeasure_period (by decide) t

/-- The law of the economies if `D` was drawn: they are independent across periods. -/
def lawGiven (D : Eco) : Measure (ℕ → Eco) :=
  Measure.infinitePi (period D)

instance (D : Eco) [∀ t, IsProbabilityMeasure (period D t)] : IsProbabilityMeasure
    (lawGiven D) := by
  unfold lawGiven; infer_instance

/-- The law of the economies. -/
def law : Measure (ℕ → Eco) :=
  ENNReal.ofReal (4 / 5) • lawGiven H + ENNReal.ofReal (1 / 5) • lawGiven L

instance : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  simp only [law, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma law_real (S : Set (ℕ → Eco)) :
    law.real S = 4 / 5 * (lawGiven H).real S + 1 / 5 * (lawGiven L).real S := by
  simp only [law, measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

lemma lawGiven_past (D : Eco) [∀ t, IsProbabilityMeasure (period D t)] (t : ℕ) (θ : ℕ → Eco) :
    (lawGiven D).real {θ' | ∀ s < t, θ' s = θ s} = ∏ s ∈ Finset.range t, prob D s (θ s) := by
  have h1 : {θ' : ℕ → Eco | ∀ s < t, θ' s = θ s} =
      Set.pi (Finset.range t : Set ℕ) fun s ↦ {θ s} := by
    ext θ'; simp [Set.mem_pi]
  rw [h1, lawGiven, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [period_singleton, ENNReal.toReal_ofReal (prob_nonneg _ _ _)]

/-- If it is known what was drawn, past economies say nothing about the next one. -/
lemma lawGiven_next (D : Eco) [∀ t, IsProbabilityMeasure (period D t)] (t : ℕ) (θ : ℕ → Eco)
    (c : Eco) : (lawGiven D).real ({θ' | ∀ s < t, θ' s = θ s} ∩ {θ' | θ' t = c}) =
      (lawGiven D).real {θ' | ∀ s < t, θ' s = θ s} * prob D t c := by
  let θ₁ : ℕ → Eco := fun s ↦ if s = t then c else θ s
  have h0 : ∀ s < t, θ₁ s = θ s := fun s hs ↦ ite_eq_right hs.ne
  have h1 : {θ' : ℕ → Eco | ∀ s < t, θ' s = θ s} ∩ {θ' | θ' t = c} =
      {θ' | ∀ s < t + 1, θ' s = θ₁ s} := by
    ext θ'
    constructor
    · rintro ⟨h2, h3⟩ s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h4 | rfl
      · exact (h2 s h4).trans (h0 s h4).symm
      · simp only [θ₁, ite_true]; exact h3
    · intro h2
      refine ⟨fun s hs ↦ (h2 s (by omega)).trans (h0 s hs), ?_⟩
      change θ' t = c
      have := h2 t (Nat.lt_succ_self t)
      simpa only [θ₁, ite_true] using this
  rw [h1, lawGiven_past, lawGiven_past, Finset.prod_range_succ]
  congr 1
  · exact Finset.prod_congr rfl fun s hs ↦ by rw [h0 s (Finset.mem_range.1 hs)]
  · simp only [θ₁, ite_true]

/-! ### What firms sell -/

lemma mem_A {p : Unit → ℝ} (h : 0 ≤ p ()) (h' : p () ≤ 4 / 3) : p ∈ market.A := fun _ ↦ ⟨h, h'⟩

lemma one_mem : (fun _ : Unit ↦ (1 : ℝ)) ∈ market.A := mem_A (by norm_num) (by norm_num)
lemma high_mem : (fun _ : Unit ↦ (4 / 3 : ℝ)) ∈ market.A := mem_A (by norm_num) le_rfl

lemma one_le_clear (c : Eco) : 1 ≤ clear c := by cases c <;> norm_num [clear]
lemma clear_le (c : Eco) : clear c ≤ 4 / 3 := by cases c <;> norm_num [clear]

lemma σ_one (c : Eco) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 1) c = if y ≤ clear c then 1 else 0 :=
  linearEconomy.σ_low (p := fun _ ↦ 1) one_mem (one_le_clear c) j y

lemma σ_one_N (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 1) N = if y ≤ 1 then 1 else 0 := σ_one N j y
lemma σ_one_L (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 1) L = if y ≤ 21 / 20 then 1 else 0 := σ_one L j y
lemma σ_one_H (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 1) H = if y ≤ 4 / 3 then 1 else 0 := σ_one H j y

lemma σ_high_H (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 4 / 3) H = if y ≤ 4 / 3 then 1 else 0 :=
  linearEconomy.σ_low (p := fun _ ↦ 4 / 3) high_mem (by norm_num [clear]) j y

lemma σ_high_N (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 4 / 3) N = if y ≤ 1 + 1 / 1000 then 1 else 0 :=
  linearEconomy.σ_high (p := fun _ ↦ 4 / 3) high_mem (by norm_num [clear]) j y

lemma σ_high_L (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni fun _ ↦ 4 / 3) L = if y ≤ 21 / 20 + 1 / 1000 then 1 else 0 :=
  linearEconomy.σ_high (p := fun _ ↦ 4 / 3) high_mem (by norm_num [clear]) j y

/-- The turnaways at the uniform price `1`. -/
lemma q_one (c : Eco) (j : Unit) :
    economy.q j 1 (market.uni fun _ ↦ 1) c = 1000 * (clear c - 1) := by
  refine (linearEconomy.q_low (p := fun _ ↦ 1) one_mem (one_le_clear c) j).trans ?_
  ring

/-! ### Part (ii) -/

/-- The economy has been `H` before period `t`. -/
def Known (θ : ℕ → Eco) (t : ℕ) : Prop := ∃ s < t, θ s = H

open Classical in
/-- Start at `1` and switch permanently to `4/3` at date `3`, or earlier if a previous state was
`H`. -/
def price (θ : ℕ → Eco) (t : ℕ) : ℝ := if 3 ≤ t ∨ Known θ t then 4 / 3 else 1

lemma price_eq (θ : ℕ → Eco) (t : ℕ) : price θ t = 1 ∨ price θ t = 4 / 3 := by
  unfold price; split_ifs <;> simp

lemma price_mem (θ : ℕ → Eco) (t : ℕ) : (fun _ ↦ price θ t) ∈ market.A := by
  rcases price_eq θ t with h | h <;> rw [h]; exacts [one_mem, high_mem]

lemma price_congr {θ θ' : ℕ → Eco} {t : ℕ} (h : Known θ t ↔ Known θ' t) :
    price θ t = price θ' t := by
  classical
  exact if_congr (or_congr_right h) rfl rfl

/-- The asks. -/
def asks (θ : ℕ → Eco) (t : ℕ) : market.Asks :=
  market.constAsks (fun _ ↦ price θ t) (price_mem θ t)

lemma known_congr {θ θ' : ℕ → Eco} {t : ℕ} (h : ∀ s < t, θ s = θ' s) :
    Known θ t ↔ Known θ' t := by
  unfold Known
  exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [h s hs]

lemma dependsOnPast_asks : Economy.DependsOnPast asks := fun θ θ' t h ↦ by
  have h1 : (fun _ : Unit ↦ price θ t) = fun _ ↦ price θ' t := by rw [price_congr (known_congr h)]
  unfold asks
  congr 1

@[simp] lemma asks_apply (θ : ℕ → Eco) (t : ℕ) (j : Unit) (i : Firm) :
    asks θ t j i = price θ t := rfl

@[simp] lemma posted_asks (θ : ℕ → Eco) (t : ℕ) :
    (asks θ t).posted = market.uni fun _ ↦ price θ t := Market.posted_constAsks _

/-- What a firm sees at the prescribed ask shows it whether the economy is `H`. -/
lemma see_H (θ : ℕ → Eco) (t : ℕ) (j : Unit) {c c' : Eco}
    (h : (economy.σ j (price θ t) (market.uni fun _ ↦ price θ t) c,
        economy.q j (price θ t) (market.uni fun _ ↦ price θ t) c) =
      (economy.σ j (price θ t) (market.uni fun _ ↦ price θ t) c',
        economy.q j (price θ t) (market.uni fun _ ↦ price θ t) c')) : c = H ↔ c' = H := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rcases price_eq θ t with hp | hp
  · rw [hp, q_one, q_one] at h2
    cases c <;> cases c' <;> simp only [clear, reduceCtorEq] at h2 ⊢ <;> norm_num at h2
  · rw [hp] at h1
    have h3 : ∀ c, c ≠ H → economy.σ j (4 / 3) (market.uni fun _ ↦ 4 / 3) c = 0 := by
      intro c hc
      cases c
      · rw [σ_high_N, ite_eq_right (by norm_num)]
      · rw [σ_high_L, ite_eq_right (by norm_num)]
      · exact absurd rfl hc
    have h4 : economy.σ j (4 / 3) (market.uni fun _ ↦ 4 / 3) H = 1 := by
      rw [σ_high_H, ite_eq_left le_rfl]
    by_cases hc : c = H <;> by_cases hc' : c' = H
    · simp [hc, hc']
    · rw [hc, h4, h3 c' hc'] at h1; norm_num at h1
    · rw [hc', h4, h3 c hc] at h1; norm_num at h1
    · simp [hc, hc']

/-- **Proposition OA.8(ii).** The same profile works under (C) for all discount factors. Sellers
raise the ask from `1` to `4/3` at the earlier of date `3` and the date following the first
occurrence of `H`. -/
theorem exists_nash_customers :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)),
      ∀ β, 0 ≤ β → β < 1 → economy.IsNash ownC measurable_ownC noSignal law β φ asks := by
  refine economy.isNash_of_best_given_past dependsOnPast_asks (Ω₀ := univ) (by simp) ?_ ?_
  · -- firms can follow the rule
    intro j i θ _ θ' _ t hpl
    refine price_congr (economy.planned_invariant (Ω₀ := univ) (fun t θ θ' ↦ Known θ t ↔ Known θ' t)
      (fun θ θ' ↦ by simp [Known]) ?_ (mem_univ θ) (mem_univ θ') hpl)
    intro t θ _ θ' _ hrel ha _ _ hobs
    rw [asks_apply, asks_apply] at ha
    simp only [asks_apply, posted_asks, ← ha] at hobs
    have h1 := see_H θ t j hobs
    have h2 : ∀ θ : ℕ → Eco, Known θ (t + 1) ↔ Known θ t ∨ θ t = H := by
      intro θ
      constructor
      · rintro ⟨s, hs, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h4 | rfl
        · exact Or.inl ⟨s, h4, h3⟩
        · exact Or.inr h3
      · rintro (⟨s, hs, h3⟩ | h3)
        · exact ⟨s, by omega, h3⟩
        · exact ⟨t, Nat.lt_succ_self t, h3⟩
    rw [h2, h2, hrel, h1]
  · -- each ask is best given all past economies
    intro j i t θ _ _ y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y ≤ 4 / 3 := hy.2
    simp only [asks_apply, posted_asks, sum_eco]
    change _ * ((y - 0) * _) + _ * ((y - 0) * _) + _ * ((y - 0) * _) ≤
      _ * ((_ - 0) * _) + _ * ((_ - 0) * _) + _ * ((_ - 0) * _)
    simp only [sub_zero, law_real, lawGiven_next]
    set S := {θ' : ℕ → Eco | ∀ s < t, θ' s = θ s} with hS
    set A := (lawGiven H).real S with hA
    set B := (lawGiven L).real S with hB
    have hA0 : 0 ≤ A := measureReal_nonneg
    have hB0 : 0 ≤ B := measureReal_nonneg
    by_cases ht : 3 ≤ t
    · -- demand is known to be high
      have hp : price θ t = 4 / 3 := ite_eq_left (Or.inl ht)
      have h1 : ∀ D c, prob D t c = if c = H then 1 else 0 := fun D c ↦ ite_eq_right (by omega)
      rw [hp, σ_high_H, σ_high_H, ite_eq_left hy1, ite_eq_left le_rfl]
      simp only [h1, ite_true, reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero,
        zero_add, mul_one]
      exact mul_le_mul_of_nonneg_left hy1 (by linarith)
    have h1 : ∀ D c, prob D t c = if c = N then 1 / 6 else if c = D then 5 / 6 else 0 :=
      fun D c ↦ ite_eq_left (by omega)
    by_cases hK : Known θ t
    · -- `H` was drawn
      have hp : price θ t = 4 / 3 := ite_eq_left (Or.inr hK)
      have hB1 : B = 0 := by
        obtain ⟨s, hs, h2⟩ := hK
        rw [hB, hS, lawGiven_past]
        refine Finset.prod_eq_zero (Finset.mem_range.2 hs) ?_
        rw [prob, ite_eq_left (by omega), h2]; simp
      rw [hp, σ_high_H, σ_high_H, ite_eq_left hy1, ite_eq_left le_rfl, σ_high_N, σ_high_N, hB1]
      simp only [h1, ite_true, reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, mul_one]
      rw [ite_eq_right (by norm_num : ¬ (4 / 3 : ℝ) ≤ 1 + 1 / 1000)]
      split_ifs with h2
      · nlinarith
      · nlinarith
    · -- otherwise, `H` is not more likely than at the start
      have hp : price θ t = 1 := ite_eq_right (by tauto)
      have hAB : A ≤ B := by
        rw [hA, hB, hS, lawGiven_past, lawGiven_past]
        refine Finset.prod_le_prod₀ (fun s _ ↦ prob_nonneg _ _ _) fun s hs ↦ ?_
        have hs' := Finset.mem_range.1 hs
        have h2 : θ s ≠ H := fun h3 ↦ hK ⟨s, hs', h3⟩
        simp only [prob, ite_eq_left (show s < 3 by omega)]
        cases hθ : θ s
        · simp
        · simp; norm_num
        · exact absurd hθ h2
      rw [hp]
      simp only [σ_one_N, σ_one_L, σ_one_H, h1, ite_true, reduceCtorEq, ite_false, mul_zero,
        add_zero, zero_add]
      rw [ite_eq_left (by norm_num : (1 : ℝ) ≤ 21 / 20),
        ite_eq_left (by norm_num : (1 : ℝ) ≤ 4 / 3), ite_eq_left hy1, ite_eq_left le_rfl]
      split_ifs with h2 h3 h3
      · nlinarith
      · linarith
      · nlinarith
      · nlinarith

end PrivateSales

end PostedPrices
