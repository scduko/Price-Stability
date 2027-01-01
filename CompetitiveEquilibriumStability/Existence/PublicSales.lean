/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Models.Linear
public import PostedPrices.Shocks.Bound

/-!
# Proposition OA.7: rare shocks and public sales

There is one good without a resale value and asks are at most `7/4`. In the economy `L` (`false`),
the demand curve is `1 + (1 - x)/10`, in `H` (`true`) it is `3/2 + (1 - x)/10`. The economy moves
from `H` to `L` with probability `α` and from `L` to `H` with probability `α u`, and it starts from
the stationary distribution.

Part (iii) gives a Nash equilibrium when sellers observe posted prices, their own sales and
at least whether they turned customers away. For `0 ≤ α ≤ 1/4`, the expected pricing error in
this equilibrium is at most `α/2` in every period after the first.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PublicSales

/-- One good with `k = 0` and `ā = 7/4`. -/
def market : Market Unit where
  k _ := 0
  abar _ := 7 / 4
  κ := 1
  b := 1 / 10
  B := 1 / 10
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := by norm_num
  b_le_B := le_rfl
  le_abar _ := by norm_num

/-- The clearing price. -/
def clear (θ : Bool) : ℝ := if θ then 3 / 2 else 1

@[simp] lemma clear_true : clear true = 3 / 2 := rfl
@[simp] lemma clear_false : clear false = 1 := by simp [clear]

/-- The two economies: `L` is `false` and `H` is `true`. -/
def economy : Economy market Bool :=
  linearEconomy market clear (fun _ ↦ 1 / 10)
    (fun j θ ↦ by cases θ <;> simp only [market, clear_true, clear_false, mem_Icc] <;> norm_num)
    fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- `ℓ(H,L) = 1` and `ℓ(L,H) = u`. -/
def rates (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) : ShockRates Bool where
  ℓ θ θ' := if θ = θ' then 0 else if θ then 1 else u
  nonneg θ θ' := by split_ifs <;> positivity
  sum_le_one θ := by cases θ <;> simp [hu1]

instance (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) : (rates u hu0 hu1).IsIrreducible where
  reach θ θ' := by
    cases θ <;> cases θ'
    · exact .refl
    · exact .single ⟨by simp, by simp [rates, hu0]⟩
    · exact .single ⟨by simp, by simp [rates]⟩
    · exact .refl

variable {u α δ β : ℝ} {hu0 : 0 < u} {hu1 : u ≤ 1}

lemma out_true : (rates u hu0 hu1).out true = 1 := by
  simp [ShockRates.out, rates]
lemma out_false : (rates u hu0 hu1).out false = u := by
  simp [ShockRates.out, rates]
lemma trans_tt : (rates u hu0 hu1).trans α true true = 1 - α := by
  rw [ShockRates.trans_self, out_true, mul_one]
lemma trans_ff : (rates u hu0 hu1).trans α false false = 1 - α * u := by
  rw [ShockRates.trans_self, out_false]
lemma trans_tf : (rates u hu0 hu1).trans α true false = α := by
  rw [ShockRates.trans_of_ne _ (by simp)]; simp [rates]
lemma trans_ft : (rates u hu0 hu1).trans α false true = α * u := by
  rw [ShockRates.trans_of_ne _ (by simp)]; simp [rates]

/-- The law of the economies: a chain with the shocks `rates` that starts from the stationary
distribution. -/
structure IsLaw (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (α : ℝ) (Λ : Measure (ℕ → Bool)) : Prop where
  chain : (rates u hu0 hu1).IsChain α Λ
  start : Λ.real {θ | θ 0 = true} = u / (1 + u)

/-- There is such a law. -/
lemma exists_isLaw (hu0 : 0 < u) (hu1 : u ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ Λ : Measure (ℕ → Bool), IsProbabilityMeasure Λ ∧ IsLaw u hu0 hu1 α Λ := by
  have h0 : 0 < 1 + u := by linarith
  obtain ⟨Λ, h1, h2, h3⟩ := (rates u hu0 hu1).exists_isChain hα0 hα1
    (p := fun θ ↦ if θ then u / (1 + u) else 1 / (1 + u))
    ⟨fun θ ↦ by dsimp only; split_ifs <;> positivity, by
      rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; field_simp; ring⟩
  exact ⟨Λ, h1, h2, h3 true⟩

section law

variable {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

lemma prob_add (Λ : Measure (ℕ → Bool)) [IsProbabilityMeasure Λ] (t : ℕ) :
    Λ.real {θ | θ t = true} + Λ.real {θ | θ t = false} = 1 := by
  rw [← ShockRates.sum_prob Λ t, Fintype.sum_bool]

/-- `H` always has the probability `u/(1 + u)`. -/
lemma IsLaw.stationary (h : IsLaw u hu0 hu1 α Λ) (t : ℕ) :
    Λ.real {θ | θ t = true} = u / (1 + u) := by
  induction t with
  | zero => exact h.start
  | succ t ih =>
    have h1 := prob_add Λ t
    rw [h.chain.next t true, Fintype.sum_bool, trans_tt, trans_ft,
      show Λ.real {θ | θ t = false} = 1 - Λ.real {θ | θ t = true} by linarith, ih]
    have : 1 + u ≠ 0 := by linarith
    field_simp
    ring

/-- `H` has at most the probability `1/2`. -/
lemma IsLaw.prob_le (h : IsLaw u hu0 hu1 α Λ) (t : ℕ) :
    Λ.real {θ | θ t = true} ≤ Λ.real {θ | θ t = false} := by
  have h1 := prob_add Λ t
  have h2 : Λ.real {θ | θ t = true} ≤ 1 / 2 := by
    rw [h.stationary t, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

end law

/-! ### Following the last economy -/

/-- Firms ask `1 + δ` in the first period and after `L`, and `3/2` after `H`. -/
def price (δ : ℝ) (θ : ℕ → Bool) : ℕ → ℝ
  | 0 => 1 + δ
  | t + 1 => if θ t then 3 / 2 else 1 + δ

lemma price_eq (δ : ℝ) (θ : ℕ → Bool) (t : ℕ) : price δ θ t = 1 + δ ∨ price δ θ t = 3 / 2 := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t => simp only [price]; split_ifs <;> simp

lemma mem_A {p : Unit → ℝ} (h : 0 ≤ p ()) (h' : p () ≤ 7 / 4) : p ∈ market.A := fun _ ↦ ⟨h, h'⟩

lemma price_mem (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (θ : ℕ → Bool) (t : ℕ) :
    (fun _ ↦ price δ θ t) ∈ market.A := by
  have h0 := hδ.1
  have h1 := hδ.2
  rcases price_eq δ θ t with h | h <;> rw [h] <;> refine mem_A ?_ ?_ <;> linarith

/-- The asks if firms follow the last economy. -/
def asks (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) (1 / 10)) (θ : ℕ → Bool) (t : ℕ) : market.Asks :=
  market.constAsks (fun _ ↦ price δ θ t) (price_mem hδ θ t)

variable {hδ : δ ∈ Icc (0 : ℝ) (1 / 10)}

lemma price_congr {θ θ' : ℕ → Bool} {t : ℕ} (h : ∀ s < t, θ s = θ' s) :
    price δ θ t = price δ θ' t := by
  cases t with
  | zero => rfl
  | succ t => simp only [price, h t (Nat.lt_succ_self t)]

lemma dependsOnPast_asks : Economy.DependsOnPast (asks δ hδ) := fun θ θ' t h ↦ by
  have h1 : (fun _ : Unit ↦ price δ θ t) = fun _ ↦ price δ θ' t := by rw [price_congr h]
  unfold asks
  congr 1

@[simp] lemma asks_apply (θ : ℕ → Bool) (t : ℕ) (j : Unit) (i : Firm) :
    asks δ hδ θ t j i = price δ θ t := rfl

@[simp] lemma posted_asks (θ : ℕ → Bool) (t : ℕ) :
    (asks δ hδ θ t).posted = market.uni fun _ ↦ price δ θ t := Market.posted_constAsks _

lemma zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 10) := ⟨le_rfl, by norm_num⟩

/-- After `L` or in the first period, everything is sold and `σ` is as follows. -/
lemma σ_one {p : Unit → ℝ} (hp : p () = 1) (θ : Bool) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni p) θ = if y ≤ clear θ then 1 else 0 :=
  linearEconomy.σ_low (mem_A (by linarith) (by linarith)) (by rw [hp]; cases θ <;> simp; norm_num) j
    y

lemma σ_half_true {p : Unit → ℝ} (hp : p () = 3 / 2) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni p) true = if y ≤ 3 / 2 then 1 else 0 :=
  linearEconomy.σ_low (mem_A (by linarith) (by linarith)) (by rw [hp]; simp) j y

lemma σ_half_false {p : Unit → ℝ} (hp : p () = 3 / 2) (j : Unit) (y : ℝ) :
    economy.σ j y (market.uni p) false = if y ≤ 11 / 10 then 1 else 0 := by
  have h := linearEconomy.σ_high (M := market) (c := clear) (s := fun _ ↦ 1 / 10)
    (hc :=
      fun j θ ↦ by cases θ <;> simp only [market, clear_true, clear_false, mem_Icc] <;> norm_num)
    (hs := fun _ ↦ ⟨le_rfl, le_rfl⟩) (mem_A (p := p) (by linarith) (by linarith))
    (θ := false) (by rw [hp]; norm_num) j y
  refine h.trans ?_
  rw [show clear false + 1 / 10 = 11 / 10 by rw [clear_false]; norm_num]

lemma q_one {p : Unit → ℝ} (hp : p () = 1) (θ : Bool) (j : Unit) :
    0 < economy.q j (p j) (market.uni p) θ ↔ θ = true := by
  have hA : p ∈ market.A := mem_A (by linarith) (by linarith)
  have h : 0 < economy.Z j p θ ↔ p j < economy.cu p θ j := economy.Z_pos_iff hA
  rw [(economy.uniform_outcome hA θ j).2, lt_max_iff, or_iff_left (lt_irrefl _), h,
    Economy.cu, economy, linearEconomy.c_eq, show p j = 1 from hp]
  cases θ
  · simp
  · simp; norm_num

lemma Γ_price (θ : ℕ → Bool) (t : ℕ) :
    economy.Γ (asks δ hδ θ t).posted (θ t) = |price δ θ t - clear (θ t)| := by
  rw [posted_asks]
  exact linearEconomy.Γ_eq (price_mem hδ θ t) (θ t)

/-- After `L`, no ask brings more than `1`. -/
lemma best_low {w w' y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ w') :
    w * (y * if y ≤ 3 / 2 then 1 else 0) + w' * (y * if y ≤ 1 then 1 else 0) ≤ w * 1 + w' * 1 := by
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · linarith
  · nlinarith

/-- After `H`, no ask brings more than `3/2`. -/
lemma best_high {w w' y : ℝ} (hw' : 0 ≤ w') (hw : 3 * w' ≤ w) :
    w * (y * if y ≤ 3 / 2 then 1 else 0) + w' * (y * if y ≤ 11 / 10 then 1 else 0) ≤
      w * (3 / 2) := by
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · linarith
  · nlinarith

/-- **Proposition OA.7(iii).** Sellers observe posted prices, their own sales and at least whether
they turned customers away. For each `0 ≤ α ≤ 1/4`, a single profile is a Nash equilibrium for
every `β ∈ [0,1)`. The expected pricing error is at most `α/2` in every period after the first. -/
theorem exists_nash_customers {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {own : ℝ × ℝ → Y} (hown : Measurable own)
    (hinfo : ∀ z z', own z = own z' → z.1 = z'.1 ∧ (0 < z.2 ↔ 0 < z'.2))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]
    (h : IsLaw u hu0 hu1 α Λ) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      (∀ β, 0 ≤ β → β < 1 → economy.IsNash own hown noSignal Λ β φ (asks 0 zero_mem)) ∧
      ∀ t, 1 ≤ t → ∫ θ, economy.Γ (asks 0 zero_mem θ t).posted (θ t) ∂Λ ≤ α / 2 := by
  have hαu : α * u ≤ 1 / 4 := by nlinarith
  have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0.le
  suffices hN : ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      ∀ β, 0 ≤ β → β < 1 → economy.IsNash own hown noSignal Λ β φ (asks 0 zero_mem) by
    obtain ⟨φ, hφ⟩ := hN
    refine ⟨φ, hφ, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    simp only [Γ_price, price]
    rw [h.chain.integral_pair n fun x y ↦ |(if x then 3 / 2 else 1 + 0) - clear y|]
    simp only [Fintype.sum_bool, trans_tt, trans_tf, trans_ft, trans_ff, clear_true, clear_false,
      ite_true, Bool.false_eq_true, ite_false]
    have h1 := prob_add Λ n
    have h2 : 0 ≤ Λ.real {θ | θ n = false} := measureReal_nonneg
    have h3 : 0 ≤ Λ.real {θ | θ n = true} := measureReal_nonneg
    rw [show |(3 / 2 : ℝ) - 3 / 2| = 0 by norm_num, show |(3 / 2 : ℝ) - 1| = 1 / 2 by norm_num,
      show |(1 + 0 : ℝ) - 3 / 2| = 1 / 2 by rw [abs_of_neg] <;> norm_num,
      show |(1 + 0 : ℝ) - 1| = 0 by norm_num]
    have h4 : Λ.real {θ | θ n = false} * (α * u) ≤ Λ.real {θ | θ n = false} * α :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα0 hu1) h2
    nlinarith
  refine economy.isNash_of_best_given_past (Λ := Λ) (a := asks 0 zero_mem) dependsOnPast_asks
    (Ω₀ := univ) (by simp) ?_ ?_
  · -- firms can follow the rule
    intro j i θ _ θ' _ t hpl
    refine price_congr (economy.planned_invariant (Ω₀ := univ) (fun t θ θ' ↦ ∀ s < t, θ s = θ' s)
      (fun _ _ s hs ↦ absurd hs (by omega)) ?_ (mem_univ θ) (mem_univ θ') hpl)
    intro t θ _ θ' _ hrel ha hP _ hobs s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact hrel s hs
    rw [asks_apply, asks_apply] at ha
    simp only [asks_apply, posted_asks, ← ha] at hobs
    obtain ⟨h1, h2⟩ := hinfo _ _ hobs
    dsimp only at h1 h2
    rcases price_eq 0 θ s with h0 | h0
    · have h3 := fun θ₀ ↦ q_one (p := fun _ ↦ price 0 θ s) (by rw [h0]; norm_num) θ₀ j
      rw [h3, h3] at h2
      cases hθ : θ s <;> cases hθ' : θ' s <;> simp_all
    · have h3 := σ_half_true (p := fun _ ↦ price 0 θ s) h0 j (price 0 θ s)
      have h4 := σ_half_false (p := fun _ ↦ price 0 θ s) h0 j (price 0 θ s)
      rw [h0] at h3 h4
      cases hθ : θ s <;> cases hθ' : θ' s <;> simp only [hθ, hθ', h0] at h1 ⊢
      · rw [h3, h4] at h1; norm_num at h1
      · rw [h3, h4] at h1; norm_num at h1
  · -- each ask is best given all past economies
    intro j i t θ _ _ y hy
    have hy0 : 0 ≤ y := hy.1
    simp only [asks_apply, posted_asks, Fintype.sum_bool]
    change _ * ((y - 0) * _) + _ * ((y - 0) * _) ≤ _ * ((_ - 0) * _) + _ * ((_ - 0) * _)
    simp only [sub_zero]
    have low : price 0 θ t = 1 → ∀ w w' : ℝ, 0 ≤ w → w ≤ w' →
        w * (y * economy.σ j y (market.uni fun _ ↦ price 0 θ t) true) +
          w' * (y * economy.σ j y (market.uni fun _ ↦ price 0 θ t) false) ≤
        w * (price 0 θ t * economy.σ j (price 0 θ t) (market.uni fun _ ↦ price 0 θ t) true) +
          w' *
            (price 0 θ t * economy.σ j (price 0 θ t) (market.uni fun _ ↦ price 0 θ t) false) := by
      intro hp w w' hw hw'
      rw [σ_one hp, σ_one hp, σ_one hp, σ_one hp, hp, clear_true, clear_false]
      have := best_low (y := y) hw hw'
      norm_num at this ⊢
      exact this
    cases t with
    | zero =>
      refine low (by simp [price]) _ _ measureReal_nonneg ?_
      have h1 : {θ' : ℕ → Bool | ∀ s < 0, θ' s = θ s} = univ := by ext; simp
      rw [h1, univ_inter, univ_inter]
      exact h.prob_le 0
    | succ n =>
      rw [h.chain.given_past, h.chain.given_past]
      set w := Λ.real {θ' | ∀ s < n + 1, θ' s = θ s} with hw
      have hw0 : 0 ≤ w := measureReal_nonneg
      cases hθ : θ n
      · refine low (by simp [price, hθ]) _ _ ?_ ?_
        · rw [trans_ft]; positivity
        · rw [trans_ft, trans_ff]; exact mul_le_mul_of_nonneg_left (by linarith) hw0
      · have hp : price 0 θ (n + 1) = 3 / 2 := by simp [price, hθ]
        rw [σ_half_true hp, σ_half_true hp, σ_half_false hp, σ_half_false hp, hp,
          trans_tt, trans_tf]
        have := best_high (w := w * (1 - α)) (w' := w * α) (y := y)
          (mul_nonneg hw0 hα0) (by nlinarith)
        norm_num at this ⊢
        exact this

end PublicSales

end PostedPrices
