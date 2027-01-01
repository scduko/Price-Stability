/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Recovery.RegularMeanMarket
public import CompetitiveEquilibriumStability.DiffusePriors.DiffusePrior
public import CompetitiveEquilibriumStability.DiffusePriors.FiniteDigits

/-!
# Proposition 2(iii): persistent errors although each market has one clearing price

This variant of the economies in Proposition 2(i) and (ii) has three goods. The demand for each good
does not depend on the posted prices of the same good. In particular, there is exactly one price
that clears a market given the prices of the other goods. Still, the second and the third market can
clear together in two ways, and the sellers of these goods can choose between them as in parts (i)
and (ii).

As in `BinaryDigits`, the economies are indexed by a type `S` with a parameter `val s ∈ [0,1)`, and
the prior satisfies `TwoGoods.DigitPrior`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace ThreeGoods

open TwoGoods (excess excess_of_le excess_of_ge continuous_excess contDiff_excess_sq
  hasDerivAt_excess_sq Unit01 unit01_openUnit price₂ price₂_mem DigitPrior)

variable {S : Type*} {val : S → ℝ}

/-- Three goods with asks in `[0,2]`, `k_j = 0` and `b = B = κ = 1`. -/
abbrev market : Market (Fin 3) := unitMarket (Fin 3) 2 one_le_two

/-- `G(x, z) = w + θ (3/2 - w) (2 - w) - (x - 1)² (w - 3/2)₊²` for `w = max {1, z}`. -/
def G (θ x z : ℝ) : ℝ :=
  max 1 z + θ * (3 / 2 - max 1 z) * (2 - max 1 z) - (x - 1) ^ 2 * excess (max 1 z) ^ 2

/-- Clearing prices: `c₁ = 1 + 2 (p₂ - 3/2)₊²`, `c₂ = G(p₁, p₃)` and `c₃ = G(p₁, p₂)`. If the
parameter is zero, `c₂ = c₃ = 1`. -/
def clear (p : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  ![1 + 2 * excess (p 1) ^ 2, if θ = 0 then 1 else G θ (p 0) (p 2),
    if θ = 0 then 1 else G θ (p 0) (p 1)]

lemma clear_of_ne {θ : ℝ} (hθ : θ ≠ 0) (p : Fin 3 → ℝ) :
    clear p θ = ![1 + 2 * excess (p 1) ^ 2, G θ (p 0) (p 2), G θ (p 0) (p 1)] := by
  unfold clear; rw [ite_eq_right hθ, ite_eq_right hθ]

lemma clear_zero (p : Fin 3 → ℝ) : clear p 0 = ![1 + 2 * excess (p 1) ^ 2, 1, 1] := by
  unfold clear; rw [ite_eq_left rfl, ite_eq_left rfl]

lemma mem_A {p : Fin 3 → ℝ} :
    p ∈ market.A ↔ (0 ≤ p 0 ∧ p 0 ≤ 2) ∧ (0 ≤ p 1 ∧ p 1 ≤ 2) ∧ (0 ≤ p 2 ∧ p 2 ≤ 2) := by
  rw [Market.mem_A, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl

lemma G_low {θ x z : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hz : max 1 z ≤ 3 / 2) :
    max 1 z ≤ G θ x z ∧ G θ x z ≤ 3 / 2 := by
  unfold G
  rw [excess_of_le hz]
  have hw1 : 1 ≤ max 1 z := le_max_left _ _
  set w := max 1 z
  have e1 : 0 ≤ (3 / 2 - w) * (2 - w) := mul_nonneg (by linarith) (by linarith)
  have e2 : θ * ((3 / 2 - w) * (2 - w)) ≤ (3 / 2 - w) * (2 - w) := mul_le_of_le_one_left e1 hθ.2.le
  have e3 : 0 ≤ θ * ((3 / 2 - w) * (2 - w)) := mul_nonneg hθ.1.le e1
  constructor <;> nlinarith

lemma G_low_lt {θ x z : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hz : max 1 z < 3 / 2) : max 1 z < G θ x z := by
  unfold G
  rw [excess_of_le hz.le]
  have hw1 : 1 ≤ max 1 z := le_max_left _ _
  set w := max 1 z
  have e1 : 0 < θ * ((3 / 2 - w) * (2 - w)) :=
    mul_pos hθ.1 (mul_pos (by linarith) (by linarith))
  nlinarith

lemma G_high {θ x z : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 2) (hz : 3 / 2 ≤ max 1 z)
    (hz2 : max 1 z ≤ 2) : 3 / 2 ≤ G θ x z ∧ G θ x z ≤ max 1 z := by
  unfold G
  rw [excess_of_ge hz]
  set w := max 1 z
  have hsq : (x - 1) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have e1 : 0 ≤ (w - 3 / 2) * (2 - w) := mul_nonneg (by linarith) (by linarith)
  have e2 : θ * ((w - 3 / 2) * (2 - w)) ≤ (w - 3 / 2) * (2 - w) := mul_le_of_le_one_left e1 hθ.2.le
  have e3 : 0 ≤ θ * ((w - 3 / 2) * (2 - w)) := mul_nonneg hθ.1.le e1
  have e4 : (x - 1) ^ 2 * (w - 3 / 2) ^ 2 ≤ (w - 3 / 2) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hsq
  have e5 : 0 ≤ (x - 1) ^ 2 * (w - 3 / 2) ^ 2 := by positivity
  constructor <;> nlinarith

lemma G_mem {θ x z : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 2) (hz2 : z ≤ 2) :
    1 ≤ G θ x z ∧ G θ x z ≤ 2 := by
  have hw1 : 1 ≤ max 1 z := le_max_left _ _
  have hw2 : max 1 z ≤ 2 := max_le one_le_two hz2
  rcases le_total (max 1 z) (3 / 2) with h | h
  · have := G_low (x := x) hθ h; constructor <;> linarith [this.1, this.2]
  · have := G_high hθ hx h hw2; constructor <;> linarith [this.1, this.2]

lemma excess_mem {z : ℝ} (hz : z ≤ 2) : 0 ≤ excess z ∧ excess z ≤ 1 / 2 :=
  ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩

lemma ite_G_mem {θ x z : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 2) (hz2 : z ≤ 2) :
    1 ≤ (if θ = 0 then 1 else G θ x z) ∧ (if θ = 0 then 1 else G θ x z) ≤ 2 := by
  split_ifs with h
  · norm_num
  · exact G_mem ⟨lt_of_le_of_ne hθ.1 (Ne.symm h), hθ.2⟩ hx hz2

lemma feasible (hval : Unit01 val) : market.Feasible fun p s ↦ clear p (val s) := by
  intro p hp s j
  obtain ⟨h0, h1, h2⟩ := mem_A.1 hp
  change 0 + 1 ≤ _ ∧ _ ≤ (2 : ℝ)
  rw [zero_add]
  revert j
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2
    ⟨ite_G_mem (hval s) h0 h2.2, ite_G_mem (hval s) h0 h1.2⟩⟩
  have := excess_mem h1.2
  change 1 ≤ 1 + 2 * excess (p 1) ^ 2 ∧ 1 + 2 * excess (p 1) ^ 2 ≤ 2
  constructor <;> nlinarith [this.1, this.2]

/-- The economies of the example. -/
def economy (hval : Unit01 val) : Economy market S := meanEconomy market _ (feasible hval)

variable {hval : Unit01 val}

lemma cu_eq {p : Fin 3 → ℝ} (hp : p ∈ market.A) (s : S) :
    (economy hval).cu p s = clear p (val s) := cu_meanEconomy hp s

/-- The clearing price of a good depends only on the prices of the other goods. -/
lemma clear_congr (j : Fin 3) {p q : Fin 3 → ℝ} (h : ∀ l, l ≠ j → p l = q l) (u : ℝ) :
    clear p u j = clear q u j := by
  revert j
  refine Fin.forall_fin_succ.2 ⟨fun h ↦ ?_, Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · change 1 + 2 * excess _ ^ 2 = 1 + 2 * excess _ ^ 2
    rw [h 1 (by decide)]
  · change (if u = 0 then 1 else G _ _ _) = if u = 0 then 1 else G _ _ _
    rw [h 0 (by decide), h 2 (by decide)]
  · change (if u = 0 then 1 else G _ _ _) = if u = 0 then 1 else G _ _ _
    rw [h 0 (by decide), h 1 (by decide)]

/-- The demand for a good does not depend on the asks for the same good. -/
theorem v_indep (j : Fin 3) (s : S) (P : market.Posted) (Q : PostedPrice (market.good j)) :
    (economy hval).v j (Function.update P j Q) s = (economy hval).v j P s := by
  refine v_meanEconomy_congr (clear_congr j (fun l hl ↦ ?_) (val s))
  unfold Market.means; rw [Function.update_of_ne hl]

lemma G_one_half (θ x : ℝ) : G θ x (3 / 2) = 3 / 2 := by
  unfold G
  rw [max_eq_right (by norm_num), excess_of_le le_rfl]; norm_num

lemma G_one_two (θ : ℝ) : G θ 1 2 = 2 := by
  unfold G
  rw [max_eq_right (by norm_num)]; norm_num

lemma G_one_one (θ : ℝ) : G θ 1 1 = 1 + θ / 2 := by
  unfold G
  rw [max_self]; norm_num; ring

/-- The only competitive equilibrium is `(1, 3/2, 3/2)` if the parameter is positive, and
`(1, 1, 1)` if it is zero. -/
theorem W_eq (s : S) :
    (economy hval).W s = {if val s = 0 then ![1, 1, 1] else ![1, 3 / 2, 3 / 2]} := by
  ext p
  unfold economy
  rw [mem_W_meanEconomy, mem_singleton_iff]
  by_cases h0 : val s = 0
  · rw [ite_eq_left h0, h0, clear_zero]
    constructor
    · rintro ⟨-, h⟩
      have e1 : 1 = p 1 := congrFun h 1
      rw [← e1, excess_of_le (by norm_num)] at h
      rw [← h]; norm_num
    · rintro rfl
      refine ⟨by rw [mem_A]; norm_num [Matrix.cons_val_two], ?_⟩
      change ![1 + 2 * excess 1 ^ 2, (1 : ℝ), 1] = _
      rw [excess_of_le (by norm_num)]; norm_num
  rw [ite_eq_right h0, clear_of_ne h0]
  have hθ : val s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (hval s).1 (Ne.symm h0), (hval s).2⟩
  generalize val s = θ at hθ
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨h0, h1, h2⟩ := mem_A.1 hp
    have e0 : 1 + 2 * excess (p 1) ^ 2 = p 0 := congrFun h 0
    have e1 : G θ (p 0) (p 2) = p 1 := congrFun h 1
    have e2 : G θ (p 0) (p 1) = p 2 := congrFun h 2
    have g1 := (G_mem hθ h0 h2.2).1
    have g2 := (G_mem hθ h0 h1.2).1
    rw [e1] at g1; rw [e2] at g2
    have m1 : max 1 (p 1) = p 1 := max_eq_right g1
    have m2 : max 1 (p 2) = p 2 := max_eq_right g2
    -- neither price is below `3/2`
    have l2 : 3 / 2 ≤ p 2 := by
      by_contra hcon
      have a1 := G_low_lt (x := p 0) hθ (by rw [m2]; exact not_le.1 hcon)
      have a2 := (G_low (x := p 0) hθ (by rw [m2]; exact (not_le.1 hcon).le)).2
      rw [e1, m2] at a1; rw [e1] at a2
      have a3 := (G_low (x := p 0) hθ (by rw [m1]; exact a2)).1
      rw [e2, m1] at a3; linarith
    have l1 : 3 / 2 ≤ p 1 := by
      have := (G_high hθ h0 (by rw [m2]; exact l2) (by rw [m2]; exact h2.2)).1
      rwa [e1] at this
    have u1 := (G_high hθ h0 (by rw [m2]; exact l2) (by rw [m2]; exact h2.2)).2
    have u2 := (G_high hθ h0 (by rw [m1]; exact l1) (by rw [m1]; exact h1.2)).2
    rw [e1, m2] at u1; rw [e2, m1] at u2
    have heq : p 1 = p 2 := le_antisymm u1 u2
    have key : p 1 = 3 / 2 := by
      by_contra hne
      have hgt : 3 / 2 < p 1 := lt_of_le_of_ne l1 (Ne.symm hne)
      unfold G at e2
      rw [m1, ← heq, excess_of_ge l1] at e2
      rw [excess_of_ge l1] at e0
      have a1 : 0 ≤ θ * ((p 1 - 3 / 2) * (2 - p 1)) :=
        mul_nonneg hθ.1.le (mul_nonneg (by linarith) (by linarith [h1.2]))
      have a2 : 0 < (p 0 - 1) ^ 2 * (p 1 - 3 / 2) ^ 2 := by
        have : p 0 - 1 = 2 * (p 1 - 3 / 2) ^ 2 := by linarith
        rw [this]
        have : 0 < p 1 - 3 / 2 := by linarith
        positivity
      nlinarith
    funext j
    revert j
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨key, heq.symm.trans key⟩⟩
    rw [← e0, key, excess_of_le le_rfl]; simp
  · rintro rfl
    refine ⟨by rw [mem_A]; norm_num [Matrix.cons_val_two], ?_⟩
    funext j
    revert j
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨G_one_half _ _, G_one_half _ _⟩⟩
    change 1 + 2 * excess (3 / 2) ^ 2 = 1
    rw [excess_of_le le_rfl]; norm_num

/-- Near the equilibrium, clearing prices are a continuously differentiable function. -/
def smooth (θ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1 + 2 * excess (q 1) ^ 2,
    q 2 + θ * (3 / 2 - q 2) * (2 - q 2) - (q 0 - 1) ^ 2 * excess (q 2) ^ 2,
    q 1 + θ * (3 / 2 - q 1) * (2 - q 1) - (q 0 - 1) ^ 2 * excess (q 1) ^ 2]

lemma contDiff_smooth (θ : ℝ) : ContDiff ℝ 1 (smooth θ) := by
  have e0 : ContDiff ℝ 1 fun q : Fin 3 → ℝ ↦ q 0 := by fun_prop
  have e1 : ContDiff ℝ 1 fun q : Fin 3 → ℝ ↦ q 1 := by fun_prop
  have e2 : ContDiff ℝ 1 fun q : Fin 3 → ℝ ↦ q 2 := by fun_prop
  have h1 : ContDiff ℝ 1 fun q : Fin 3 → ℝ ↦ excess (q 1) ^ 2 := contDiff_excess_sq.comp e1
  have h2 : ContDiff ℝ 1 fun q : Fin 3 → ℝ ↦ excess (q 2) ^ 2 := contDiff_excess_sq.comp e2
  rw [contDiff_pi]
  refine Fin.forall_fin_succ.2 ⟨contDiff_const.add (contDiff_const.mul h1),
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact (e2.add ((contDiff_const.mul (contDiff_const.sub e2)).mul
      (contDiff_const.sub e2))).sub (((e0.sub contDiff_const).pow 2).mul h2)
  · exact (e1.add ((contDiff_const.mul (contDiff_const.sub e1)).mul
      (contDiff_const.sub e1))).sub (((e0.sub contDiff_const).pow 2).mul h1)

/-- The derivative of clearing prices at the equilibrium:
`(v₁, v₂, v₃) ↦ (0, (1 - θ/2) v₃, (1 - θ/2) v₂)`. Its eigenvalues are `0` and `±(1 - θ/2)`. -/
def deriv (θ : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![0,
    (1 - θ / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2,
    (1 - θ / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1]

lemma hasFDerivAt_smooth (θ : ℝ) : HasFDerivAt (smooth θ) (deriv θ) ![1, 3 / 2, 3 / 2] := by
  set p : Fin 3 → ℝ := ![1, 3 / 2, 3 / 2] with hp
  have d0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0) (ContinuousLinearMap.proj (R := ℝ) 0) p :=
    hasFDerivAt_apply 0 p
  have dsq : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q 0 - 1) ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (p 0 - 1)) (p 0) := by
      convert ((hasDerivAt_id' (p 0)).sub_const (1 : ℝ)).fun_pow 2 using 1
      simp
    have := h1.comp_hasFDerivAt p d0
    rw [show p 0 = 1 from rfl, sub_self, mul_zero, zero_smul] at this
    exact this
  -- the terms that depend on the price of good `l`
  have key : ∀ l : Fin 3, p l = 3 / 2 →
      HasFDerivAt (fun q : Fin 3 → ℝ ↦ excess (q l) ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p ∧
      HasFDerivAt (fun q : Fin 3 → ℝ ↦ q l + θ * (3 / 2 - q l) * (2 - q l) -
          (q 0 - 1) ^ 2 * excess (q l) ^ 2)
        ((1 - θ / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l) p := by
    intro l hl
    have d1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q l) (ContinuousLinearMap.proj (R := ℝ) l) p :=
      hasFDerivAt_apply l p
    have dh : HasFDerivAt (fun q : Fin 3 → ℝ ↦ excess (q l) ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := by
      have := (hasDerivAt_excess_sq (p l)).comp_hasFDerivAt p d1
      rw [hl, excess_of_le le_rfl, mul_zero, zero_smul] at this
      exact this
    refine ⟨dh, ?_⟩
    have h1 : HasDerivAt (fun z : ℝ ↦ z + θ * (3 / 2 - z) * (2 - z)) (1 - θ / 2) (p l) := by
      have h2 :=
        (hasDerivAt_id' (p l)).fun_add ((((hasDerivAt_id' (p l)).const_sub (3 / 2)).const_mul
        θ).fun_mul ((hasDerivAt_id' (p l)).const_sub 2))
      convert h2 using 1
      rw [hl]; ring
    have := (h1.comp_hasFDerivAt p d1).fun_sub (dsq.fun_mul dh)
    simpa using this
  unfold smooth deriv
  rw [hasFDerivAt_pi]
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨(key 2 rfl).2, (key 1 rfl).2⟩⟩
  have := ((key 1 rfl).1.const_mul 2).const_add 1
  simpa using this

lemma clear_eq_smooth {θ : ℝ} (hθ : θ ≠ 0) :
    ∀ᶠ q in 𝓝 (![1, 3 / 2, 3 / 2] : Fin 3 → ℝ), clear q θ = smooth θ q := by
  have h1 : ∀ᶠ q in 𝓝 (![1, 3 / 2, 3 / 2] : Fin 3 → ℝ), 1 < q 1 :=
    (continuous_apply 1).continuousAt.eventually_const_lt (by norm_num)
  have h2 : ∀ᶠ q in 𝓝 (![1, 3 / 2, 3 / 2] : Fin 3 → ℝ), 1 < q 2 :=
    (continuous_apply 2).continuousAt.eventually_const_lt (by norm_num [Matrix.cons_val_two])
  filter_upwards [h1, h2] with q hq1 hq2
  rw [clear_of_ne hθ]
  simp only [smooth, G, max_eq_right hq1.le, max_eq_right hq2.le]

/-- The only competitive equilibrium is regular. -/
theorem isRegular (s : S) :
    (economy hval).IsRegular s (if val s = 0 then ![1, 1, 1] else ![1, 3 / 2, 3 / 2]) := by
  have hpW : (if val s = 0 then ![1, 1, 1] else ![1, 3 / 2, 3 / 2]) ∈ (economy hval).W s := by
    rw [W_eq]; exact mem_singleton _
  have hint : ∀ x : ℝ, 0 < x → x < 2 → (![1, x, x] : Fin 3 → ℝ) ∈ interior market.A := by
    intro x h0 h2
    rw [market.A_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
    intro j _
    change _ ∈ interior (Icc (0 : ℝ) 2)
    rw [interior_Icc]
    revert j
    exact Fin.forall_fin_succ.2 ⟨fun _ ↦ ⟨one_pos, one_lt_two⟩,
      Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨h0, h2⟩, fun _ ↦ ⟨h0, h2⟩⟩⟩
  by_cases h0 : val s = 0
  · -- clearing prices are constant near the equilibrium
    rw [ite_eq_left h0] at hpW ⊢
    refine meanEconomy_isRegular (hint 1 one_pos one_lt_two) (mem_W_meanEconomy.1 hpW).2
      (G := fun _ ↦ ![1, 1, 1]) contDiff_const ?_ ?_
    · have h1 : ∀ᶠ q in 𝓝 (![1, 1, 1] : Fin 3 → ℝ), q 1 < 3 / 2 :=
        (continuous_apply 1).continuousAt.eventually_lt_const (by norm_num)
      filter_upwards [h1] with q hq
      rw [h0, clear_zero, excess_of_le hq.le]; norm_num
    · intro v hv
      rw [fderiv_const_apply] at hv; exact hv.symm
  rw [ite_eq_right h0] at hpW ⊢
  refine meanEconomy_isRegular (hint (3 / 2) (by norm_num) (by norm_num))
    (mem_W_meanEconomy.1 hpW).2
    (contDiff_smooth (val s)) (clear_eq_smooth h0) ?_
  have hθ : val s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (hval s).1 (Ne.symm h0), (hval s).2⟩
  generalize val s = θ at hθ
  intro v hv
  rw [(hasFDerivAt_smooth θ).fderiv] at hv
  have h0 : 0 = v 0 := congrFun hv 0
  have h1 : (1 - θ / 2) * v 2 = v 1 := congrFun hv 1
  have h2 : (1 - θ / 2) * v 1 = v 2 := congrFun hv 2
  have h3 : v 1 = 0 := by
    have h4 : (1 - (1 - θ / 2) * (1 - θ / 2)) * v 1 = 0 := by
      rw [sub_mul, mul_assoc, h2, h1]; ring
    rcases mul_eq_zero.1 h4 with h | h
    · nlinarith [hθ.1, hθ.2]
    · exact h
  funext j
  revert j
  refine Fin.forall_fin_succ.2 ⟨h0.symm, Fin.forall_fin_two.2 ⟨h3, ?_⟩⟩
  change v 2 = 0
  rw [← h2, h3, mul_zero]

/-! ### The plan -/

/-- All prices are one in period `0`. The first price stays at one. The sellers of the other goods
infer the parameter `θ = 2 q` from the unmet demand `q` in period `0` and ask `price₂ bit t θ` in
period `t`. -/
def plan (bit : ℕ → ℝ → ℕ) (hbit : ∀ t, Measurable (bit t)) : Plan market where
  p0 := ![1, 1, 1]
  p0_mem := by rw [mem_A]; norm_num [Matrix.cons_val_two]
  F := ![fun _ _ ↦ 1, fun t q ↦ price₂ bit t (2 * q), fun t q ↦ price₂ bit t (2 * q)]
  F_mem j t q := by
    change 0 ≤ _ ∧ _ ≤ (2 : ℝ)
    have h := price₂_mem bit t (2 * q)
    have h' : 0 ≤ price₂ bit t (2 * q) := by linarith [h.1]
    revert j
    exact Fin.forall_fin_succ.2 ⟨⟨zero_le_one, one_le_two⟩,
      Fin.forall_fin_two.2 ⟨⟨h', h.2⟩, ⟨h', h.2⟩⟩⟩
  measurable_F j t := by
    have h2 : Measurable fun q : ℝ ↦ price₂ bit t (2 * q) :=
      (TwoGoods.measurable_price₂ hbit t).comp (measurable_const.mul measurable_id)
    revert j
    exact Fin.forall_fin_succ.2 ⟨measurable_const, Fin.forall_fin_two.2 ⟨h2, h2⟩⟩

variable {bit : ℕ → ℝ → ℕ} {hbit : ∀ t, Measurable (bit t)}

lemma clear_one (θ : ℝ) : clear ![1, 1, 1] θ = ![1, 1 + θ / 2, 1 + θ / 2] := by
  by_cases h0 : θ = 0
  · rw [h0, clear_zero]
    change ![1 + 2 * excess 1 ^ 2, (1 : ℝ), 1] = _
    rw [excess_of_le (by norm_num)]; norm_num
  rw [clear_of_ne h0]
  change ![1 + 2 * excess 1 ^ 2, G θ 1 1, G θ 1 1] = _
  rw [G_one_one, excess_of_le (by norm_num)]; norm_num

lemma clear_price₂ (t : ℕ) (θ : ℝ) : clear ![1, price₂ bit t θ, price₂ bit t θ] θ =
    ![if θ ≠ 0 ∧ bit t θ = 1 then 3 / 2 else 1, price₂ bit t θ, price₂ bit t θ] := by
  by_cases h0 : θ = 0
  · have h1 : price₂ bit t θ = 1 := ite_eq_left h0
    rw [h1, clear_one, h0]; norm_num
  rw [clear_of_ne h0]
  change ![1 + 2 * excess (price₂ bit t θ) ^ 2, G θ 1 (price₂ bit t θ), G θ 1 (price₂ bit t θ)] = _
  by_cases h1 : bit t θ = 1
  · have h2 : price₂ bit t θ = 2 := by unfold price₂; rw [ite_eq_right h0, ite_eq_left h1]
    rw [h2, G_one_two, excess_of_ge (by norm_num), ite_eq_left ⟨h0, h1⟩]; norm_num
  · have h2 : price₂ bit t θ = 3 / 2 := by unfold price₂; rw [ite_eq_right h0, ite_eq_right h1]
    rw [h2, G_one_half, excess_of_le le_rfl, ite_eq_right (fun h ↦ h1 h.2)]; norm_num

lemma report_eq (s : S) :
    (plan bit hbit).report (economy hval) 1 s = val s / 2 ∧
      (plan bit hbit).report (economy hval) 2 s = val s / 2 := by
  have hp : (![1, 1, 1] : Fin 3 → ℝ) ∈ market.A := (plan bit hbit).p0_mem
  have hθ := (hval s).1
  have hb : market.b = 1 := rfl
  constructor
  · have h1 := q_meanEconomy (hC := feasible hval) (j := 1) hp (θ := s) (by
      rw [clear_one]; change (1 : ℝ) ≤ 1 + val s / 2; linarith)
    rw [clear_one, hb, div_one] at h1
    refine Eq.trans h1 ?_
    change 1 + val s / 2 - 1 = val s / 2; ring
  · have h1 := q_meanEconomy (hC := feasible hval) (j := 2) hp (θ := s) (by
      rw [clear_one]; change (1 : ℝ) ≤ 1 + val s / 2; linarith)
    rw [clear_one, hb, div_one] at h1
    refine Eq.trans h1 ?_
    change 1 + val s / 2 - 1 = val s / 2; ring

lemma price_eq (s : S) {t : ℕ} (ht : 1 ≤ t) :
    (plan bit hbit).price (economy hval) s t =
      ![1, price₂ bit t (val s), price₂ bit t (val s)] := by
  funext j
  rw [Plan.price_of_pos _ _ _ ht]
  have h : ∀ q : ℝ, q = val s / 2 → price₂ bit t (2 * q) = price₂ bit t (val s) := fun q hq ↦ by
    rw [hq]; congr 1; ring
  revert j
  exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨h _ (report_eq s).1, h _ (report_eq s).2⟩⟩

lemma price_zero (s : S) : (plan bit hbit).price (economy hval) s 0 = ![1, 1, 1] :=
  Plan.price_zero _ _ s

/-- What a firm sells in period `t ≥ 1` if all others follow the plan. -/
lemma sales_eq (s : S) {t : ℕ} (ht : 1 ≤ t) (j : Fin 3) (y : ℝ) :
    (economy hval).σ j y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
      if y ≤ (![if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1, price₂ bit t (val s),
        price₂ bit t (val s)] : Fin 3 → ℝ) j then 1 else 0 := by
  have hp := (plan bit hbit).price_mem (economy hval) s t
  rw [price_eq s ht] at hp ⊢
  have hc := (cu_eq (hval := hval) hp s).trans (clear_price₂ t (val s))
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  revert j
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩⟩
  change (1 : ℝ) ≤ if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1
  split_ifs <;> norm_num

/-- What a firm sells in period `0`. -/
lemma sales_zero (s : S) (j : Fin 3) (y : ℝ) :
    (economy hval).σ j y (market.uni (plan bit hbit).p0) s =
      if y ≤ (![1, 1 + val s / 2, 1 + val s / 2] : Fin 3 → ℝ) j then 1 else 0 := by
  have hp : (![1, 1, 1] : Fin 3 → ℝ) ∈ market.A := (plan bit hbit).p0_mem
  change (economy hval).σ j y (market.uni ![1, 1, 1]) s = _
  have hc := (cu_eq (hval := hval) hp s).trans (clear_one (val s))
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  have hθ := (hval s).1
  have h1 : (1 : ℝ) ≤ 1 + val s / 2 := by linarith
  revert j
  exact Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2 ⟨h1, h1⟩⟩

/-- All sellers of a good ask the same price and sell everything. -/
lemma sells_out (s : S) (t : ℕ) (j : Fin 3) :
    ∃ p, ∀ i, (plan bit hbit).asks (economy hval) (fun _ ↦ s) t j i = p ∧
      (economy hval).σ j p ((plan bit hbit).asks (economy hval) (fun _ ↦ s) t).posted s = 1 := by
  refine ⟨(plan bit hbit).price (economy hval) s t j, fun i ↦ ⟨rfl, ?_⟩⟩
  unfold Plan.asks
  rw [Market.posted_constAsks]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Plan.price_zero, sales_zero, ite_eq_left]
    have h1 : (1 : ℝ) ≤ 1 + val s / 2 := by linarith [(hval s).1]
    revert j
    exact Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2 ⟨h1, h1⟩⟩
  · rw [sales_eq s ht, ite_eq_left]
    rw [price_eq s ht]
    revert j
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩⟩
    change (1 : ℝ) ≤ if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1
    split_ifs <;> norm_num

/-- The pricing error in period `t ≥ 1`. Only the first market contributes. -/
theorem Γ_eq (s : S) {t : ℕ} (ht : 1 ≤ t) :
    (economy hval).Γ ((plan bit hbit).asks (economy hval) (fun _ ↦ s) t).posted s =
      if val s ≠ 0 ∧ bit t (val s) = 1 then 1 / 2 else 0 := by
  have hp := (plan bit hbit).price_mem (economy hval) s t
  unfold Plan.asks
  rw [Market.posted_constAsks, Economy.Γ_uni _ hp, cu_eq hp, price_eq s ht, clear_price₂,
    Fin.sum_univ_three]
  change |(1 : ℝ) - if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1| +
    |price₂ bit t (val s) - price₂ bit t (val s)| + |price₂ bit t (val s) - price₂ bit t (val s)| =
      _
  rw [sub_self, abs_zero, add_zero, add_zero]
  split_ifs <;> norm_num [abs_of_neg]

/-- The pricing error in period `0` is the parameter. -/
lemma Γ_zero (s : S) :
    (economy hval).Γ ((plan bit hbit).asks (economy hval) (fun _ ↦ s) 0).posted s = val s := by
  have hp := (plan bit hbit).price_mem (economy hval) s 0
  unfold Plan.asks
  rw [Market.posted_constAsks, Economy.Γ_uni _ hp, cu_eq hp, price_zero, clear_one,
    Fin.sum_univ_three]
  have := (hval s).1
  change |(1 : ℝ) - 1| + |1 - (1 + val s / 2)| + |1 - (1 + val s / 2)| = _
  rw [sub_self, abs_zero, zero_add, abs_of_nonpos (by linarith)]; ring

/-! ### The equilibrium -/

section Nash

variable [MeasurableSpace S]

lemma measurable_clear (hval : Measurable val) (j : Fin 3) :
    Measurable fun z : (Fin 3 → ℝ) × S ↦ clear z.1 (val z.2) j := by
  have hp : ∀ l, Measurable fun z : (Fin 3 → ℝ) × S ↦ z.1 l := fun l ↦
    (measurable_pi_apply l).comp measurable_fst
  have hm : ∀ l, Measurable fun z : (Fin 3 → ℝ) × S ↦ max 1 (z.1 l) := fun l ↦
    measurable_const.max (hp l)
  have hv : Measurable fun z : (Fin 3 → ℝ) × S ↦ val z.2 := hval.comp measurable_snd
  have hG : ∀ l, Measurable fun z : (Fin 3 → ℝ) × S ↦
      if val z.2 = 0 then 1 else G (val z.2) (z.1 0) (z.1 l) := fun l ↦
    Measurable.ite (hv (measurableSet_singleton 0)) measurable_const
      (((hm l).add ((hv.mul (measurable_const.sub (hm l))).mul (measurable_const.sub (hm l)))).sub
        ((((hp 0).sub measurable_const).pow_const 2).mul
          ((continuous_excess.measurable.comp (hm l)).pow_const 2)))
  revert j
  exact Fin.forall_fin_succ.2 ⟨measurable_const.add
    (((continuous_excess.measurable.comp (hp 1)).pow_const 2).const_mul 2),
    Fin.forall_fin_two.2 ⟨hG 2, hG 1⟩⟩

lemma measurableDemand (hm : Measurable val) : (economy hval).MeasurableDemand := fun j ↦
  measurable_v_meanEconomy (measurable_clear hm j) (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2) measurable_snd

omit [MeasurableSpace S] in
/-- The demand for the first good depends on prices alone. -/
lemma v_zero_congr (P : market.Posted) (s s' : S) :
    (economy hval).v 0 P s = (economy hval).v 0 P s' := v_meanEconomy_congr rfl

variable {K : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {ν : Measure S} [IsProbabilityMeasure ν] {R : ℕ → S → K} {β : ℝ}

omit [Countable K] [MeasurableSingletonClass K] in
/-- In period `0`, asking one is best for the sellers of the second and third good. -/
lemma first_best (hm : Measurable val) (hprior : DigitPrior val bit ν R) {j : Fin 3}
    (hj : j = 1 ∨ j = 2) : ∀ y ∈ (market.good j).A,
    ∫ s, (y - market.k j) * (economy hval).σ j y (market.uni (plan bit hbit).p0) s ∂ν ≤
      ∫ s, ((plan bit hbit).p0 j - market.k j) *
        (economy hval).σ j ((plan bit hbit).p0 j) (market.uni (plan bit hbit).p0) s ∂ν := by
  have hs0 : ∀ y s, (y - market.k j) * (economy hval).σ j y (market.uni (plan bit hbit).p0) s =
      y * if y ≤ 1 + val s / 2 then 1 else 0 := by
    intro y s
    rw [sales_zero, show market.k j = 0 from rfl, sub_zero]
    rcases hj with rfl | rfl <;> rfl
  intro y hy
  have hp0 : (plan bit hbit).p0 j = 1 := by rcases hj with rfl | rfl <;> rfl
  have hset : MeasurableSet {s | y ≤ 1 + val s / 2} :=
    measurableSet_le measurable_const (measurable_const.add (hm.div_const 2))
  simp only [hs0]
  have e1 : ∀ s, ((plan bit hbit).p0 j *
      if (plan bit hbit).p0 j ≤ 1 + val s / 2 then (1 : ℝ) else 0) = 1 := fun s ↦ by
    rw [hp0, ite_eq_left (by linarith [(hval s).1]), one_mul]
  have e2 : ∀ s, (y * if y ≤ 1 + val s / 2 then (1 : ℝ) else 0) =
      y * {s | y ≤ 1 + val s / 2}.indicator (fun _ ↦ (1 : ℝ)) s := fun s ↦ by simp [indicator]
  simp only [e1, e2]
  rw [integral_const_mul, integral_indicator hset]
  simp only [integral_const, probReal_univ, smul_eq_mul, measureReal_restrict_apply_univ,
    mul_one]
  rcases le_or_gt y 1 with h1 | h1
  · exact (mul_le_of_le_one_left measureReal_nonneg h1).trans measureReal_le_one
  rcases le_or_gt y (3 / 2) with h2 | h2
  · exact hprior.first_report y ⟨h1, h2⟩
  · have : {s | y ≤ 1 + val s / 2} = ∅ := eq_empty_of_forall_notMem fun s hs ↦ by
      have := (hval s).2; have hs : y ≤ 1 + val s / 2 := hs; linarith
    rw [this]; simp

omit [Countable K] [MeasurableSingletonClass K] in
/-- The rules of the informed firms are optimal after almost every history. -/
lemma informed (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hemb : MeasurableEmbedding val)
    (hprior : DigitPrior val bit ν R) {j : Fin 3} (hj : j = 1 ∨ j = 2) :
    ∃ κ, ((plan bit hbit).problem (measurableDemand (hval := hval) hemb.measurable)
        j).IsSequentiallyOptimal ν β ((plan bit hbit).rule j) κ ∧
      ∀ [TopologicalSpace S], Concentrates ν κ := by
  obtain ⟨dec, hdec, hdecv⟩ := hemb.exists_measurable_extend measurable_id fun _ ↦
    (nonempty_of_isProbabilityMeasure ν)
  have hrep : ∀ s, (plan bit hbit).report (economy hval) j s = val s / 2 := by
    rcases hj with rfl | rfl
    exacts [fun s ↦ (report_eq s).1, fun s ↦ (report_eq s).2]
  have hst : ∀ y s t, 1 ≤ t → (y - market.k j) *
      (economy hval).σ j y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
        y * if y ≤ price₂ bit t (val s) then 1 else 0 := by
    intro y s t ht
    rw [sales_eq s ht, show market.k j = 0 from rfl, sub_zero]
    rcases hj with rfl | rfl <;> rfl
  obtain ⟨κ, hκ, hκ'⟩ := (plan bit hbit).exists_isSequentiallyOptimal_informed
    (hE := measurableDemand (hval := hval) hemb.measurable) (j := j)
    (ν := ν) hβ0 hβ1 (dec := fun q ↦ dec (2 * q)) (hdec.comp (measurable_const.mul measurable_id))
    (fun s ↦ by
      rw [hrep, show 2 * (val s / 2) = val s by ring]; exact congrFun hdecv s)
    (first_best hemb.measurable hprior hj) fun t ht s y hy ↦ by
      have h1 : (plan bit hbit).price (economy hval) s t j = price₂ bit t (val s) := by
        rw [price_eq s ht]; rcases hj with rfl | rfl <;> rfl
      have := price₂_mem bit t (val s)
      rw [hst _ s t ht, hst _ s t ht, h1, ite_eq_left le_rfl]
      split_ifs <;> linarith
  exact ⟨κ, hκ, hκ'⟩

/-- The rules of the sellers of the first good are optimal after almost every history. -/
lemma uninformed (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hm : Measurable val)
    (hprior : DigitPrior val bit ν R) :
    ∃ κ, ((plan bit hbit).problem (measurableDemand (hval := hval) hm) 0).IsSequentiallyOptimal ν β
        ((plan bit hbit).rule 0) κ ∧
      ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
        Concentrates ν κ := by
  obtain ⟨-, hR, hmono, hpos, hRb, hdec, hhalf⟩ := hprior
  have hk : market.k 0 = 0 := rfl
  have hst : ∀ y s t, 1 ≤ t → (y - market.k 0) *
      (economy hval).σ 0 y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
        y * if y ≤ (if s ∈ {s | val s ≠ 0 ∧ bit t (val s) = 1} then 3 / 2 else 1)
          then 1 else 0 := by
    intro y s t ht
    rw [sales_eq s ht, hk, sub_zero]; rfl
  refine (plan bit hbit).exists_isSequentiallyOptimal_uninformed
    (hE := measurableDemand (hval := hval) hm) (j := 0) hβ0 hβ1 hR hmono hpos ?_ ?_ ?_ ?_
  · intro t s s' h u hu
    have h1 : (plan bit hbit).price (economy hval) s u =
        (plan bit hbit).price (economy hval) s' u := by
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · rw [price_zero, price_zero]
      · rw [price_eq s hu0, price_eq s' hu0, hRb t s s' h u hu0 hu]
    exact ⟨h1, by rw [h1]; exact v_zero_congr _ s s'⟩
  · intro t ht
    obtain ⟨ρ, hρ, hρs⟩ := hdec t ht
    refine ⟨fun o ↦ ρ fun u ↦ if h : 1 ≤ u ∧ u < t then o ⟨u, h.2⟩ 1 else 0, ?_, fun s ↦ ?_⟩
    · refine hρ.comp (measurable_pi_iff.2 fun u ↦ ?_)
      by_cases h : 1 ≤ u ∧ u < t
      · simp only [h, and_self, dite_true]
        exact (measurable_pi_apply 1).comp (measurable_pi_apply _)
      · simp only [h, dite_false]; exact measurable_const
    · rw [← hρs s]
      refine congrArg ρ (funext fun u ↦ ?_)
      by_cases h : 1 ≤ u ∧ u < t
      · simp only [h, and_self, dite_true, ite_true]
        rw [price_eq s h.1]; rfl
      · simp only [h, dite_false, ite_false]
  · intro y hy
    have e : ∀ y s, (y - market.k 0) * (economy hval).σ 0 y (market.uni (plan bit hbit).p0) s =
        y * if y ≤ 1 then 1 else 0 := fun y s ↦ by rw [sales_zero, hk, sub_zero]; rfl
    have hp0 : (plan bit hbit).p0 0 = 1 := rfl
    simp only [e, hp0, le_refl, ite_true, mul_one, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    split_ifs with h
    · linarith
    · norm_num
  · intro t ht s y hy
    have hy0 : 0 ≤ y := hy.1
    have hH : MeasurableSet {z | val z ≠ 0 ∧ bit t (val z) = 1} :=
      (hm (measurableSet_singleton 0)).compl.inter (((hbit t).comp hm) (measurableSet_singleton 1))
    have hp0 : (plan bit hbit).price (economy hval) s t 0 = 1 := by rw [price_eq s ht]; rfl
    simp only [hst _ _ t ht, hp0]
    rw [setIntegral_threshold hH (by norm_num), setIntegral_threshold hH (by norm_num),
      ite_eq_left le_rfl]
    have h2 := hhalf t ht s
    set m := ν.real (R t ⁻¹' {R t s})
    have hm : 0 ≤ m := measureReal_nonneg
    split_ifs with h3 h4
    · exact mul_le_mul_of_nonneg_right h3 hm
    · nlinarith
    · linarith

/-- **The equilibrium with three goods.** Under the assumptions of `TwoGoods.DigitPrior`, the plan
is a Nash equilibrium. The rules are optimal after almost every history, and the beliefs of all
firms concentrate on the realised economy if `R t s` confines it to small neighbourhoods. -/
theorem nash (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hemb : MeasurableEmbedding val)
    (hprior : DigitPrior val bit ν R) :
    (economy hval).IsNash ownC measurable_ownC noSignal (ν.map fun s _ ↦ s) β
        (fun j _ ↦ (plan bit hbit).rule j) ((plan bit hbit).asks (economy hval)) ∧
      ∀ j, ∃ κ, ((plan bit hbit).problem (measurableDemand (hval := hval) hemb.measurable)
          j).IsSequentiallyOptimal ν β ((plan bit hbit).rule j) κ ∧
        ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
          Concentrates ν κ := by
  have hkey : ∀ j, ∃ κ, ((plan bit hbit).problem (measurableDemand (hval := hval) hemb.measurable)
        j).IsSequentiallyOptimal ν β ((plan bit hbit).rule j) κ ∧
      ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
        Concentrates ν κ := by
    refine Fin.forall_fin_succ.2 ⟨uninformed hβ0 hβ1 hemb.measurable hprior,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · obtain ⟨κ, h1, h2⟩ := informed (hval := hval) (hbit := hbit) hβ0 hβ1 hemb hprior (Or.inl rfl)
      exact ⟨κ, h1, fun _ ↦ h2⟩
    · obtain ⟨κ, h1, h2⟩ := informed (hval := hval) (hbit := hbit) hβ0 hβ1 hemb hprior (Or.inr rfl)
      exact ⟨κ, h1, fun _ ↦ h2⟩
  refine ⟨(plan bit hbit).isNash (hE := measurableDemand (hval := hval) hemb.measurable) hβ0 hβ1
    fun j ↦ ?_, hkey⟩
  obtain ⟨κ, hκ, -⟩ := hkey j
  exact hκ.isOptimal

end Nash

/-! ### The two priors -/

lemma continuous_clear (j : Fin 3) :
    Continuous fun z : (Fin 3 → ℝ) × OpenUnit ↦ clear z.1 (z.2 : ℝ) j := by
  have hp : ∀ l, Continuous fun z : (Fin 3 → ℝ) × OpenUnit ↦ z.1 l := fun l ↦
    (continuous_apply l).comp continuous_fst
  have hm : ∀ l, Continuous fun z : (Fin 3 → ℝ) × OpenUnit ↦ max 1 (z.1 l) := fun l ↦
    continuous_const.max (hp l)
  have hv : Continuous fun z : (Fin 3 → ℝ) × OpenUnit ↦ (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hG : ∀ l, Continuous fun z : (Fin 3 → ℝ) × OpenUnit ↦ G z.2 (z.1 0) (z.1 l) := fun l ↦
    ((hm l).add ((hv.mul (continuous_const.sub (hm l))).mul (continuous_const.sub (hm l)))).sub
      ((((hp 0).sub continuous_const).pow 2).mul ((continuous_excess.comp (hm l)).pow 2))
  simp only [clear_of_ne (TwoGoods.val_ne_zero _)]
  revert j
  exact Fin.forall_fin_succ.2
    ⟨continuous_const.add (((continuous_excess.comp (hp 1)).pow 2).const_mul 2),
    Fin.forall_fin_two.2 ⟨hG 2, hG 1⟩⟩

/-- Clearing prices are continuous in posted prices. -/
lemma continuousClearing (s : S) : (economy hval).ContinuousClearing s := by
  refine continuousClearing_meanEconomy (continuous_pi fun j ↦ ?_)
  have hG : ∀ l, Continuous fun p : Fin 3 → ℝ ↦ if val s = 0 then 1 else G (val s) (p 0) (p l) := by
    intro l
    have := continuous_excess
    split_ifs
    · exact continuous_const
    · unfold G; fun_prop
  revert j
  exact Fin.forall_fin_succ.2
    ⟨continuous_const.add (((continuous_excess.comp (continuous_apply 1)).pow 2).const_mul 2),
    Fin.forall_fin_two.2 ⟨hG 2, hG 1⟩⟩

lemma asks_zero (s : S) (j : Fin 3) (i : Firm) :
    (plan bit hbit).asks (economy hval) (fun _ ↦ s) 0 j i = 1 := by
  simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, price_zero]
  revert j
  exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

/-- **Proposition 2(iii), diffuse prior.** With three goods, each demand curve can be independent
of its own market's offers. Under (C), posteriors concentrate on the permanent parameter in a
Nash equilibrium with full sales and uniform asks within each market, yet the time average of
pricing error tends almost surely to `1/4`. A second equilibrium with the same initial asks
clears all markets from date `1`. Both constructions verify optimality under regular posteriors. -/
theorem exists_three_goods {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ E : Economy market OpenUnit,
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ j x, Continuous fun z : market.Posted × OpenUnit ↦ E.v j z.1 z.2 x) ∧
      (∀ j θ (P : market.Posted) Q, E.v j (Function.update P j Q) θ = E.v j P θ) ∧
      (∃ p, ∀ θ, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ ∧
          Concentrates volume κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ θ) t).posted θ) / T) atTop (𝓝 (1 / 4))) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ θ : OpenUnit, ∀ t, 1 ≤ t → E.Γ (a (fun _ ↦ θ) t).posted θ = 0) := by
  have hemb : MeasurableEmbedding (Subtype.val : OpenUnit → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  refine ⟨economy unit01_openUnit, meanEconomy_unitMarket,
    continuous_v_meanEconomy continuous_clear, v_indep,
    ⟨![1, 3 / 2, 3 / 2], fun θ ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [W_eq, ite_eq_right (TwoGoods.val_ne_zero θ)]
  · have := isRegular (hval := unit01_openUnit) θ
    rwa [ite_eq_right (TwoGoods.val_ne_zero θ)] at this
  · have hnash := nash (hval := unit01_openUnit) (hbit := measurable_digit) hβ0 hβ1 hemb
      TwoGoods.digitPrior_digit
    refine ⟨_, _, hnash.1, fun j ↦ ?_, asks_zero, sells_out,
      TwoGoods.tendsto_average_of_digit fun θ t ht ↦ Γ_eq θ ht⟩
    obtain ⟨κ, hκ, hκ'⟩ := hnash.2 j
    exact ⟨κ, ⟨_, hκ⟩, hκ' TwoGoods.eventually_block_mem⟩
  · have hnash := nash (hval := unit01_openUnit) (hbit := fun _ ↦ measurable_const) hβ0 hβ1 hemb
      TwoGoods.digitPrior_zero
    refine ⟨_, _, hnash.1, fun j ↦ ?_, asks_zero, sells_out, fun θ t ht ↦ ?_⟩
    · obtain ⟨κ, hκ, -⟩ := hnash.2 j
      exact ⟨κ, _, hκ⟩
    · rw [Γ_eq θ ht]; simp

/-- **Proposition 2(iii), finite prior.** The three-good construction removes dependence on a
good's own schedule while preserving the error calculations of part (ii). With `N = 2 ^ n` and `N
+ 1` equiprobable states, the sum over dates `1` through `n` has mean `(N / (N + 1)) * (n / 4)`
and maximum `n / 2`. The initial error is strictly below one. Markets clear after date `n`. -/
theorem exists_finite_prior {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∃ E : Economy market (Fin (2 ^ n + 1)),
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ θ, E.ContinuousClearing θ) ∧
      (∀ j θ (P : market.Posted) Q, E.v j (Function.update P j Q) θ = E.v j P θ) ∧
      (∀ θ, ∃ p, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → Fin (2 ^ n + 1)) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal ((uniformOn univ).map fun θ _ ↦ θ) β
          (fun j _ ↦ φ j) a ∧
        ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) =
          2 ^ n / (2 ^ n + 1) * (n / 4) ∧
        (∀ θ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧ E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        IsGreatest (range fun θ ↦ ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ) (n / 2) ∧
        ∀ θ, E.Γ (a (fun _ ↦ θ) 0).posted θ < 1 ∧
          ∀ t > n, E.Γ (a (fun _ ↦ θ) t).posted θ = 0 := by
  have hnash :=
    nash (hval := TwoGoods.unit01_finVal n) (hbit := TwoGoods.measurable_finBit n) hβ0 hβ1
    (TwoGoods.measurableEmbedding_finVal n) (TwoGoods.digitPrior_finBit n)
  obtain ⟨h1, h2, h3⟩ := TwoGoods.sum_of_finBit (n := n) fun L t ht ↦
    Γ_eq (hval := TwoGoods.unit01_finVal n) (hbit := TwoGoods.measurable_finBit n) L ht
  refine ⟨economy (TwoGoods.unit01_finVal n), meanEconomy_unitMarket, continuousClearing, v_indep,
    fun θ ↦ ⟨_, W_eq θ, isRegular θ⟩, _,
    _, hnash.1, h1, sells_out, h2, fun θ ↦ ⟨?_, fun t ht ↦ h3 θ t ht⟩⟩
  rw [Γ_zero]
  exact (TwoGoods.unit01_finVal n θ).2

end ThreeGoods

end PostedPrices
