/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PrivateLearning

/-!
# Proposition OA.8(i): the proof

This file continues `CompetitiveEquilibriumStability.Existence.PrivateLearning`. A firm *tests*
when its date-zero observation differs between `L` and `H`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PrivateSales

open Eco

section firm

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y}
  {hown : Measurable own} {Q : Posts} {β : ℝ}
  {φ : PricingRule (market.good ()) (market.Obs Unit Y)}

/-- What a firm that asks `y` sees of its own sales and customers. -/
def ownSee (own : ℝ × ℝ → Y) (P : market.Posted) (y : ℝ) (c : Eco) : Y :=
  own (economy.σ () y P c, economy.q () y P c)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- Low asks do not tell `L` from `H`. -/
lemma ownSee_low (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 + 1 / 1000) :
    ownSee own P y L = ownSee own P y H := by
  have hA : y ∈ (market.good ()).A := ⟨hy, by change y ≤ 4 / 3; linarith⟩
  refine hcoarse _ _ ?_ (q_pos hA ?_) (q_pos hA ?_)
  · change economy.σ () y P L = economy.σ () y P H
    rw [σ_eq_one (c := L) (by simp only [clear]; linarith),
      σ_eq_one (c := H) (by simp only [clear]; linarith)]
  · have := clear_le_m () P L; simp only [clear] at this; linarith
  · have := clear_le_m () P H; simp only [clear] at this; linarith

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- High asks tell `N` from `H`. -/
lemma ownSee_high (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    {P : market.Posted} {y : ℝ} (hy : 1 + 1 / 1000 < y) (hy' : y ≤ 4 / 3) :
    ownSee own P y N ≠ ownSee own P y H := by
  intro h
  have h1 := hsale _ _ h
  dsimp only at h1
  rw [σ_eq_zero (c := N) (by simpa [clear] using hy), σ_eq_one (c := H) hy'] at h1
  exact zero_ne_one h1

omit [MeasurableSingletonClass Y] in
/-- The asks of a rule are the same if the firm has done and seen the same. -/
lemma planOf_congr {t : ℕ} {θ θ' : ℕ → Eco}
    (h : ∀ s < t, (Q.planOf (own := own) (hown := hown) φ).y s θ =
        (Q.planOf (own := own) (hown := hown) φ).y s θ' ∧
      (Q.view own hown).see s ((Q.planOf (own := own) (hown := hown) φ).y s θ) θ =
        (Q.view own hown).see s ((Q.planOf (own := own) (hown := hown) φ).y s θ') θ') :
    (Q.planOf (own := own) (hown := hown) φ).y t θ =
      (Q.planOf (own := own) (hown := hown) φ).y t θ' := by
  refine congrArg φ ?_
  rw [View.hist_eq_record, View.hist_eq_record φ θ']
  exact View.record_eq_iff.2 h

variable (Q hown φ)

/-- The first ask of the firm. -/
def ask₀ : ℝ := (Q.planOf (own := own) (hown := hown) φ).y 0 (lift N N)
/-- The second ask of the firm. -/
def ask₁ (a : Eco) : ℝ := (Q.planOf (own := own) (hown := hown) φ).y 1 (lift a a)
/-- The third ask of the firm. -/
def ask₂ (a b : Eco) : ℝ := (Q.planOf (own := own) (hown := hown) φ).y 2 (lift a b)
/-- What the firm sees in period `0`. -/
def see₀ (a : Eco) : Y := ownSee own (Q.P 0 (lift N N)) (ask₀ hown Q φ) a

variable {Q hown φ}

omit [MeasurableSingletonClass Y] in
lemma ask₀_mem : 0 ≤ ask₀ hown Q φ ∧ ask₀ hown Q φ ≤ 4 / 3 := Plan.mem _ _ _
omit [MeasurableSingletonClass Y] in
lemma ask₁_mem (a : Eco) : 0 ≤ ask₁ hown Q φ a ∧ ask₁ hown Q φ a ≤ 4 / 3 := Plan.mem _ _ _
omit [MeasurableSingletonClass Y] in
lemma ask₂_mem (a b : Eco) : 0 ≤ ask₂ hown Q φ a b ∧ ask₂ hown Q φ a b ≤ 4 / 3 := Plan.mem _ _ _

omit [MeasurableSingletonClass Y] in
lemma y_zero (θ : ℕ → Eco) :
    (Q.planOf (own := own) (hown := hown) φ).y 0 θ = ask₀ hown Q φ :=
  Plan.past _ _ _ _ fun s hs ↦ absurd hs (by omega)

lemma P_zero (θ : ℕ → Eco) : Q.P 0 θ = Q.P 0 (lift N N) :=
  Q.past _ _ _ fun s hs ↦ absurd hs (by omega)

lemma P_one (θ : ℕ → Eco) : Q.P 1 θ = Q.P 1 (lift (θ 0) (θ 0)) :=
  Q.past _ _ _ fun s hs ↦ by obtain rfl : s = 0 := by omega
                             rfl

omit [MeasurableSingletonClass Y] in
lemma y_one (θ : ℕ → Eco) :
    (Q.planOf (own := own) (hown := hown) φ).y 1 θ = ask₁ hown Q φ (θ 0) :=
  Plan.past _ _ _ _ fun s hs ↦ by obtain rfl : s = 0 := by omega
                                  rfl

omit [MeasurableSingletonClass Y] in
lemma y_two (θ : ℕ → Eco) :
    (Q.planOf (own := own) (hown := hown) φ).y 2 θ = ask₂ hown Q φ (θ 0) (θ 1) :=
  Plan.past _ _ _ _ fun s hs ↦ by interval_cases s <;> rfl

omit [MeasurableSingletonClass Y] in
/-- What a firm sees in period `0`. -/
lemma see_zero (y : ℝ) (θ : ℕ → Eco) : (Q.view own hown).see 0 y θ =
    (Q.P 0 (lift N N), (), ownSee own (Q.P 0 (lift N N)) y (θ 0)) := by
  rw [Q.see, P_zero θ]; rfl

omit [MeasurableSingletonClass Y] in
lemma see_one (y : ℝ) (θ : ℕ → Eco) : (Q.view own hown).see 1 y θ =
    (Q.P 1 (lift (θ 0) (θ 0)), (), ownSee own (Q.P 1 (lift (θ 0) (θ 0))) y (θ 1)) := by
  rw [Q.see, P_one θ]; rfl

omit [MeasurableSingletonClass Y] in
lemma ask₁_congr {a a' : Eco} (h : see₀ hown Q φ a = see₀ hown Q φ a') :
    ask₁ hown Q φ a = ask₁ hown Q φ a' := by
  refine planOf_congr fun s hs ↦ ?_
  obtain rfl : s = 0 := by omega
  refine ⟨by rw [y_zero, y_zero], ?_⟩
  rw [y_zero, y_zero, see_zero, see_zero]
  exact Prod.ext rfl (Prod.ext rfl h)

omit [MeasurableSingletonClass Y] in
lemma ask₂_congr {a a' b b' : Eco} (h : see₀ hown Q φ a = see₀ hown Q φ a')
    (hP : Q.P 1 (lift a a) = Q.P 1 (lift a' a'))
    (h1 : ownSee own (Q.P 1 (lift a a)) (ask₁ hown Q φ a) b =
      ownSee own (Q.P 1 (lift a a)) (ask₁ hown Q φ a) b') :
    ask₂ hown Q φ a b = ask₂ hown Q φ a' b' := by
  refine planOf_congr fun s hs ↦ ?_
  interval_cases s
  · refine ⟨by rw [y_zero, y_zero], ?_⟩
    rw [y_zero, y_zero, see_zero, see_zero]
    exact Prod.ext rfl (Prod.ext rfl h)
  · have h2 : ask₁ hown Q φ a = ask₁ hown Q φ a' := ask₁_congr h
    refine ⟨by rw [y_one, y_one]; exact h2, ?_⟩
    rw [y_one, y_one, see_one, see_one]
    refine Prod.ext hP (Prod.ext rfl ?_)
    change ownSee own (Q.P 1 (lift a a)) (ask₁ hown Q φ a) b =
      ownSee own (Q.P 1 (lift a' a')) (ask₁ hown Q φ a') b'
    rw [← hP, ← h2, h1]

/-! ### Deviations -/

variable (own hown Q φ β) in
/-- No other rule gains `3/1000`. -/
def Content : Prop := ∀ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
  ∫ θ, (Q.view own hown).payoff β ψ [] θ ∂law <
    ∫ θ, (Q.view own hown).payoff β φ [] θ ∂law + 3 / 1000

/-- The value of the first three periods under the rule. -/
def firm₀ (Q : Posts) (y : ℝ) : ℝ :=
  4 / 5 * R H (Q.P 0 (lift N N)) y + 1 / 5 * R L (Q.P 0 (lift N N)) y

/-- The expected profit of the asks `f` in period `1`. -/
def firm₁ (Q : Posts) (f : Eco → ℝ) : ℝ :=
  4 / 5 * I H (fun a ↦ R H (Q.P 1 (lift a a)) (f a)) +
    1 / 5 * I L (fun a ↦ R L (Q.P 1 (lift a a)) (f a))

/-- The expected profit of the asks `f` in period `2`. -/
def firm₂ (Q : Posts) (f : Eco → Eco → ℝ) : ℝ :=
  4 / 5 * I H (fun a ↦ I H fun b ↦ R H (Q.P 2 (lift a b)) (f a b)) +
    1 / 5 * I L (fun a ↦ I L fun b ↦ R L (Q.P 2 (lift a b)) (f a b))

/-- What other asks in the first three periods bring. -/
lemma Content.lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ) (y : Plan)
    (hy : ∀ t, 3 ≤ t → ∀ θ, y.y t θ = 4 / 3)
    (hk : ∀ t < 3, ∀ θ θ', (∀ s < t, y.y s θ = y.y s θ' ∧ (Q.view own hown).see s (y.y s θ) θ =
      (Q.view own hown).see s (y.y s θ') θ') → y.y t θ = y.y t θ') :
    firm₀ Q (y.y 0 (lift N N)) + β * firm₁ Q (fun a ↦ y.y 1 (lift a a)) +
        β ^ 2 * firm₂ Q (fun a b ↦ y.y 2 (lift a b)) <
      firm₀ Q (ask₀ hown Q φ) + β * firm₁ Q (ask₁ hown Q φ) + β ^ 2 * firm₂ Q (ask₂ hown Q φ) +
        3 / 1000 := by
  have h1 := plan_lt Q hβ0 hβ1 h y hy hk
  simp only [Q.val_zero, Q.val_one, Q.val_two] at h1
  exact h1

/-- After it has seen `o` in period `0`, the firm could ask `x` in the periods `1` and `2`. -/
lemma Content.class_lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ) (o : Y) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 4 / 3) [∀ a, Decidable (see₀ hown Q φ a = o)] :
    β * firm₁ Q (fun a ↦ if see₀ hown Q φ a = o then x else ask₁ hown Q φ a) +
        β ^ 2 * firm₂ Q (fun a b ↦ if see₀ hown Q φ a = o then x else ask₂ hown Q φ a b) <
      β * firm₁ Q (ask₁ hown Q φ) + β ^ 2 * firm₂ Q (ask₂ hown Q φ) + 3 / 1000 := by
  set z := Q.planOf (own := own) (hown := hown) φ with hz
  let y : Plan :=
    { y := fun t θ ↦ if 3 ≤ t then 4 / 3 else if t = 0 then z.y 0 θ else
        if see₀ hown Q φ (θ 0) = o then x else z.y t θ
      mem := fun t θ ↦ by
        split_ifs
        · norm_num
        · exact z.mem _ _
        · exact ⟨hx, hx'⟩
        · exact z.mem _ _
      past := fun t θ θ' h ↦ by
        split_ifs with h1 h2 h3 h4 h4
        · rfl
        · exact z.past 0 θ θ' fun s hs ↦ absurd hs (by omega)
        · rfl
        · rw [h 0 (by omega)] at h3; exact absurd h3 h4
        · rw [h 0 (by omega)] at h3; exact absurd h4 h3
        · exact z.past t θ θ' h }
  have hy0 : ∀ θ, y.y 0 θ = z.y 0 θ := fun θ ↦ by simp [y]
  have hyin : ∀ t, t ≠ 0 → t < 3 → ∀ θ, see₀ hown Q φ (θ 0) = o → y.y t θ = x := by
    intro t h0 h3 θ hθ
    simp only [y]; rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_left hθ]
  have hyout : ∀ t, t < 3 → ∀ θ, see₀ hown Q φ (θ 0) ≠ o → y.y t θ = z.y t θ := by
    intro t h3 θ hθ
    simp only [y]; rw [ite_eq_right (by omega)]
    split_ifs with h0
    · rw [h0]
    · rfl
  have key := h.lt hβ0 hβ1 y (fun t ht θ ↦ ite_eq_left ht) (fun t ht θ θ' hs ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [hy0, hy0, hz, y_zero, y_zero]
    have h1 := (hs 0 h0).2
    rw [hy0, hy0, hz, y_zero, y_zero, see_zero, see_zero] at h1
    have h2 : see₀ hown Q φ (θ 0) = see₀ hown Q φ (θ' 0) := congrArg (fun o ↦ o.2.2) h1
    by_cases h3 : see₀ hown Q φ (θ 0) = o
    · rw [hyin t h0.ne' ht θ h3, hyin t h0.ne' ht θ' (h2 ▸ h3)]
    · have h4 : see₀ hown Q φ (θ' 0) ≠ o := h2 ▸ h3
      rw [hyout t ht θ h3, hyout t ht θ' h4]
      refine planOf_congr fun s hst ↦ ?_
      have h5 := hs s hst
      rw [hyout s (by omega) θ h3, hyout s (by omega) θ' h4] at h5
      exact h5)
  have e0 : y.y 0 (lift N N) = ask₀ hown Q φ := by rw [hy0, hz, y_zero]
  have e1 : ∀ a, y.y 1 (lift a a) = if see₀ hown Q φ a = o then x else ask₁ hown Q φ a := by
    intro a
    split_ifs with h1
    · exact hyin 1 one_ne_zero (by norm_num) _ h1
    · exact hyout 1 (by norm_num) _ h1
  have e2 : ∀ a b, y.y 2 (lift a b) = if see₀ hown Q φ a = o then x else ask₂ hown Q φ a b := by
    intro a b
    split_ifs with h1
    · exact hyin 2 two_ne_zero (by norm_num) _ h1
    · exact hyout 2 (by norm_num) _ h1
  simp only [e0, e1, e2] at key
  linarith

/-- A high ask brings little if `H` is not more likely than at the start. -/
lemma high_bounds {x : ℝ} (hx : 1 + 1 / 1000 < x) (hx' : x ≤ 4 / 3) :
    ∃ hH hL : ℝ, (∀ P, R H P x ≤ hH) ∧ (∀ P, R L P x ≤ hL) ∧ 4 * hH + hL ≤ 40 / 9 ∧ hL ≤ 8 / 9 := by
  rcases le_or_gt x (21 / 20 + 1 / 1000) with h | h
  · exact ⟨5 / 6 * x, 5 / 6 * x, fun P ↦ R_high hx, fun P ↦ R_high hx, by linarith, by linarith⟩
  · exact ⟨10 / 9, 0, fun P ↦ R_H_le (by linarith) hx', fun P ↦ (R_L_eq_zero h).le, by norm_num,
      by norm_num⟩

/-- After it has learned that the economy was `H`, a firm makes a high ask. -/
lemma Content.high_of_known (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ)
    (hN : see₀ hown Q φ N ≠ see₀ hown Q φ H) (hL : see₀ hown Q φ L ≠ see₀ hown Q φ H) :
    1 + 1 / 1000 < ask₁ hown Q φ H := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  have key := h.class_lt (by linarith) hβ1 (see₀ hown Q φ H) (x := 4 / 3) (by norm_num) le_rfl
  simp only [firm₁, firm₂, I, ite_eq_right hN, ite_eq_right hL, ite_true, R_H_top] at key
  have h1 :=
    R_le_self (D := H) (P := Q.P 1 (lift H H)) (ask₁_mem (hown := hown) (Q := Q) (φ := φ) H).1
  have h2 := R_H_le (P := Q.P 2 (lift H N)) (ask₂_mem (hown := hown) (Q := Q) (φ := φ) H N).1
    (ask₂_mem H N).2
  have h3 := R_H_le (P := Q.P 2 (lift H H)) (ask₂_mem (hown := hown) (Q := Q) (φ := φ) H H).1
    (ask₂_mem H H).2
  have h4 : β * (4 / 5 * (5 / 6) * (10 / 9 - (1 + 1 / 1000))) ≤
      β * (4 / 5 * (5 / 6) * (10 / 9 - R H (Q.P 1 (lift H H)) (ask₁ hown Q φ H))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 0 ≤ β ^ 2 * (4 / 5 * (5 / 6) * (1 / 6 * (10 / 9 - R H (Q.P 2 (lift H N))
      (ask₂ hown Q φ H N)) + 5 / 6 * (10 / 9 - R H (Q.P 2 (lift H H)) (ask₂ hown Q φ H H)))) :=
    mul_nonneg (sq_nonneg β) (by linarith)
  linarith

/-- A firm that does not know that the economy was `H` makes a low ask. -/
lemma Content.low_of_unknown (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ) (c : Eco)
    (hc1 : see₀ hown Q φ H = see₀ hown Q φ c → see₀ hown Q φ L = see₀ hown Q φ c)
    (hc2 : see₀ hown Q φ N = see₀ hown Q φ c ∨ see₀ hown Q φ L = see₀ hown Q φ c) :
    ask₁ hown Q φ c ≤ 1 + 1 / 1000 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  have key := h.class_lt (by linarith) hβ1 (see₀ hown Q φ c) (x := 1) (by norm_num) (by norm_num)
  obtain ⟨hH, hL, b1, b2, b3, b4⟩ := high_bounds hcon (ask₁_mem c).2
  have m2 := fun a b ↦ ask₂_mem (hown := hown) (Q := Q) (φ := φ) a b
  have cH := fun a b ↦ R_H_le (P := Q.P 2 (lift a b)) (m2 a b).1 (m2 a b).2
  have cL := fun a b ↦ R_L_le (P := Q.P 2 (lift a b)) (m2 a b).1
  have hin : ∀ a, see₀ hown Q φ a = see₀ hown Q φ c → ask₁ hown Q φ a = ask₁ hown Q φ c :=
    fun a ha ↦ ask₁_congr ha
  have hβ2 : β ^ 2 ≤ β := by nlinarith
  have hβ20 : 0 ≤ β ^ 2 := sq_nonneg β
  -- the gain in period `1` is `Δ₁`, the loss in period `2` at most `Δ₂`
  have final : ∀ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₂ → 1 / 30 * (1 / 9 - 1 / 1000) ≤ Δ₁ - Δ₂ →
      3 / 1000 ≤ β * Δ₁ - β ^ 2 * Δ₂ := by
    intro Δ₁ Δ₂ h0 h1
    have h2 := mul_le_mul_of_nonneg_right hβ2 h0
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ β)
    have h4 : 9 / 10 * (1 / 30 * (1 / 9 - 1 / 1000)) ≤ β * (1 / 30 * (1 / 9 - 1 / 1000)) :=
      mul_le_mul_of_nonneg_right hβ0 (by norm_num)
    linarith
  by_cases iN : see₀ hown Q φ N = see₀ hown Q φ c <;>
    by_cases iL : see₀ hown Q φ L = see₀ hown Q φ c <;>
    by_cases iH : see₀ hown Q φ H = see₀ hown Q φ c <;>
    simp only [firm₁, firm₂, I, iN, iL, iH, ite_true, ite_false, R_one] at key
  · -- nothing learned
    rw [hin N iN, hin L iL, hin H iH] at key
    have h1 := final (1 / 9) (4 / 5 * (1 / 9) + 1 / 5 * (1 / 1000)) (by norm_num) (by norm_num)
    have h2 : β * (1 / 9) ≤ β * (1 - (4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q φ c) +
        5 / 6 * R H (Q.P 1 (lift H H)) (ask₁ hown Q φ c)) +
        1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q φ c) +
        5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ c)))) :=
      mul_le_mul_of_nonneg_left (by
        have := b1 (Q.P 1 (lift N N)); have := b1 (Q.P 1 (lift H H))
        have := b2 (Q.P 1 (lift N N)); have := b2 (Q.P 1 (lift L L))
        linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (cH N N) hβ20
    have h4 := mul_le_mul_of_nonneg_left (cH N H) hβ20
    have h5 := mul_le_mul_of_nonneg_left (cH H N) hβ20
    have h6 := mul_le_mul_of_nonneg_left (cH H H) hβ20
    have h7 := mul_le_mul_of_nonneg_left (cL N N) hβ20
    have h8 := mul_le_mul_of_nonneg_left (cL N L) hβ20
    have h9 := mul_le_mul_of_nonneg_left (cL L N) hβ20
    have h10 := mul_le_mul_of_nonneg_left (cL L L) hβ20
    linarith
  · -- the economy was not `H`
    rw [hin N iN, hin L iL] at key
    have h1 := final ((2 / 15 + 1 / 5) / 9) (2 / 15 * (1 / 9) + 1 / 5 * (1 / 1000)) (by norm_num)
      (by norm_num)
    have h2 : β * ((2 / 15 + 1 / 5) / 9) ≤ β * (2 / 15 + 1 / 5 -
        (4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q φ c)) +
        1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q φ c) +
        5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ c)))) :=
      mul_le_mul_of_nonneg_left (by
        have := b1 (Q.P 1 (lift N N))
        have := b2 (Q.P 1 (lift N N)); have := b2 (Q.P 1 (lift L L))
        linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (cH N N) hβ20
    have h4 := mul_le_mul_of_nonneg_left (cH N H) hβ20
    have h7 := mul_le_mul_of_nonneg_left (cL N N) hβ20
    have h8 := mul_le_mul_of_nonneg_left (cL N L) hβ20
    have h9 := mul_le_mul_of_nonneg_left (cL L N) hβ20
    have h10 := mul_le_mul_of_nonneg_left (cL L L) hβ20
    linarith
  · exact absurd (hc1 iH) iL
  · -- the economy was `N`
    rw [hin N iN] at key
    have h1 := final ((2 / 15 + 1 / 30) / 9) (2 / 15 * (1 / 9) + 1 / 30 * (1 / 1000)) (by norm_num)
      (by norm_num)
    have h2 : β * ((2 / 15 + 1 / 30) / 9) ≤ β * (2 / 15 + 1 / 30 -
        (4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q φ c)) +
        1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q φ c)))) :=
      mul_le_mul_of_nonneg_left (by
        have := b1 (Q.P 1 (lift N N))
        have := b2 (Q.P 1 (lift N N))
        linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (cH N N) hβ20
    have h4 := mul_le_mul_of_nonneg_left (cH N H) hβ20
    have h7 := mul_le_mul_of_nonneg_left (cL N N) hβ20
    have h8 := mul_le_mul_of_nonneg_left (cL N L) hβ20
    linarith
  · -- the economy was not `N`
    rw [hin L iL, hin H iH] at key
    have h1 := final ((2 / 3 + 1 / 6) / 9) (2 / 3 * (1 / 9) + 1 / 6 * (1 / 1000)) (by norm_num)
      (by norm_num)
    have h2 : β * ((2 / 3 + 1 / 6) / 9) ≤ β * (2 / 3 + 1 / 6 -
        (4 / 5 * (5 / 6 * R H (Q.P 1 (lift H H)) (ask₁ hown Q φ c)) +
        1 / 5 * (5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ c)))) :=
      mul_le_mul_of_nonneg_left (by
        have := b1 (Q.P 1 (lift H H))
        have := b2 (Q.P 1 (lift L L))
        linarith) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (cH H N) hβ20
    have h6 := mul_le_mul_of_nonneg_left (cH H H) hβ20
    have h9 := mul_le_mul_of_nonneg_left (cL L N) hβ20
    have h10 := mul_le_mul_of_nonneg_left (cL L L) hβ20
    linarith
  · -- the economy was `L`
    rw [hin L iL] at key
    have h1 := final (1 / 6 / 9) (1 / 6 * (1 / 1000)) (by norm_num) (by norm_num)
    have h2 : β * (1 / 6 / 9) ≤ β * (1 / 6 -
        1 / 5 * (5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ c))) :=
      mul_le_mul_of_nonneg_left (by
        have := b2 (Q.P 1 (lift L L))
        linarith) (by linarith)
    have h9 := mul_le_mul_of_nonneg_left (cL L N) hβ20
    have h10 := mul_le_mul_of_nonneg_left (cL L L) hβ20
    linarith
  · exact absurd (hc1 iH) iL
  · exact (hc2.elim iN iL).elim

/-- The asks of a firm that does not know more about `L` and `H` bring at most `1 + b`. -/
lemma pair_le {P P' : market.Posted} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 4 / 3) :
    4 / 5 * R H P y + 1 / 5 * R L P' y ≤ 1 + 1 / 1000 := by
  rcases le_or_gt y (1 + 1 / 1000) with h | h
  · have h2 := R_le_self (D := H) (P := P) h0
    have h3 := R_le_self (D := L) (P := P') h0
    linarith
  · have h2 := high_le (p := 4 / 5) (q := 1 / 5) (P := P) (P' := P') (by norm_num) (by norm_num)
      (by norm_num) h h1
    linarith

/-- The third plan: ask `x₀` in period `0`, `x₁` in period `1` after `H`, `4 / 3` in period `2`
after `H`, and `1` in these periods otherwise. -/
def informedPlan (x₀ x₁ : ℝ) (h₀ : 0 ≤ x₀ ∧ x₀ ≤ 4 / 3) (h₁ : 0 ≤ x₁ ∧ x₁ ≤ 4 / 3) : Plan where
  y t θ := if t = 0 then x₀ else if 3 ≤ t then 4 / 3 else
    if θ 0 = H then (if t = 1 then x₁ else 4 / 3) else 1
  mem t θ := by split_ifs <;> first | exact h₀ | exact h₁ | norm_num
  past t θ θ' h := by
    by_cases h1 : t = 0
    · simp only [h1, ite_true]
    · rw [h 0 (by omega)]

/-- A firm that tests for `H` in period `0` cannot be content if others do so too. -/
lemma Content.false_of_test (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (hne : see₀ hown Q φ L ≠ see₀ hown Q φ H)
    (hN : ask₁ hown Q φ N ≤ 1 + 1 / 1000) (hL : ask₁ hown Q φ L ≤ 1 + 1 / 1000)
    (hPN : Q.P 1 (lift N N) ≠ Q.P 1 (lift H H)) (hPL : Q.P 1 (lift L L) ≠ Q.P 1 (lift H H)) :
    False := by
  have hy0 : 1 + 1 / 1000 < ask₀ hown Q φ := by
    by_contra hcon
    exact hne (ownSee_low hcoarse ask₀_mem.1 (not_lt.1 hcon))
  have hP : ∀ a, Q.P 1 (lift a a) = Q.P 1 (lift H H) ↔ a = H := by
    intro a
    cases a
    · simp [hPN]
    · simp [hPL]
    · simp
  have key := h.lt (by linarith) hβ1
    (informedPlan 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    (fun t ht θ ↦ by
      simp only [informedPlan]; rw [ite_eq_right (by omega), ite_eq_left ht])
    (fun t ht θ θ' hs ↦ by
      interval_cases t
      · rfl
      · simp only [informedPlan]; norm_num
      · have h1 := (hs 1 (by norm_num)).2
        rw [see_one, see_one] at h1
        have h2 : Q.P 1 (lift (θ 0) (θ 0)) = Q.P 1 (lift (θ' 0) (θ' 0)) :=
          congrArg (fun o ↦ o.1) h1
        have h3 : θ 0 = H ↔ θ' 0 = H := by rw [← hP, ← hP, h2]
        simp only [informedPlan, h3])
  have g0 : (informedPlan 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).y 0
      (lift N N) = 1 := rfl
  have g1 : ∀ a, (informedPlan 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).y 1
      (lift a a) = 1 := fun a ↦ by simp [informedPlan]
  have g2 : ∀ a b, (informedPlan 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).y 2
      (lift a b) = if a = H then 4 / 3 else 1 := fun a b ↦ by simp [informedPlan, lift]
  simp only [g0, g1, g2] at key
  have NH : (N = H) = False := by simp
  have LH : (L = H) = False := by simp
  simp only [firm₀, firm₁, firm₂, I, R_one, NH, LH, ite_true, ite_false, R_H_top] at key
  have b0 := high_le (p := 4 / 5) (q := 1 / 5) (P := Q.P 0 (lift N N)) (P' := Q.P 0 (lift N N))
    (by norm_num) (by norm_num) (by norm_num) hy0 ask₀_mem.2
  have m1 := fun a ↦ ask₁_mem (hown := hown) (Q := Q) (φ := φ) a
  have m2 := fun a b ↦ ask₂_mem (hown := hown) (Q := Q) (φ := φ) a b
  have cH := fun a b ↦ R_H_le (P := Q.P 2 (lift a b)) (m2 a b).1 (m2 a b).2
  have cL := fun a b ↦ R_L_le (P := Q.P 2 (lift a b)) (m2 a b).1
  have hβ : 0 ≤ β := by linarith
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith
  have e1 :=
    mul_le_mul_of_nonneg_left (show 4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q φ N)
      + 5 / 6 * R H (Q.P 1 (lift H H)) (ask₁ hown Q φ H)) +
      1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q φ N) +
        5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ L)) ≤
      1 / 3 * (1 + 1 / 1000) + 20 / 27 by
    have := (R_le_self (D := H) (P := Q.P 1 (lift N N)) (m1 N).1).trans hN
    have := (R_le_self (D := L) (P := Q.P 1 (lift N N)) (m1 N).1).trans hN
    have := (R_le_self (D := L) (P := Q.P 1 (lift L L)) (m1 L).1).trans hL
    have := R_H_le (P := Q.P 1 (lift H H)) (m1 H).1 (m1 H).2
    linarith) hβ
  have e2 := mul_le_mul_of_nonneg_left (show
      4 / 5 * (1 / 6 * (1 / 6 * R H (Q.P 2 (lift N N)) (ask₂ hown Q φ N N) +
        5 / 6 * R H (Q.P 2 (lift N H)) (ask₂ hown Q φ N H)) +
        5 / 6 * (1 / 6 * R H (Q.P 2 (lift H N)) (ask₂ hown Q φ H N) +
        5 / 6 * R H (Q.P 2 (lift H H)) (ask₂ hown Q φ H H))) +
      1 / 5 * (1 / 6 * (1 / 6 * R L (Q.P 2 (lift N N)) (ask₂ hown Q φ N N) +
        5 / 6 * R L (Q.P 2 (lift N L)) (ask₂ hown Q φ N L)) +
        5 / 6 * (1 / 6 * R L (Q.P 2 (lift L N)) (ask₂ hown Q φ L N) +
        5 / 6 * R L (Q.P 2 (lift L L)) (ask₂ hown Q φ L L))) ≤
      8 / 9 + 1 / 5 * (1 + 1 / 1000) by
    have := cH N N; have := cH N H; have := cH H N; have := cH H H
    have := cL N N; have := cL N L; have := cL L N; have := cL L L
    linarith) (sq_nonneg β)
  linarith

/-- A firm cannot be content if it does not test for `H` in period `0`. -/
lemma Content.false_of_no_test (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) (h : Content own hown Q β φ)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (heq : see₀ hown Q φ L = see₀ hown Q φ H)
    (hN : ask₁ hown Q φ N ≤ 1 + 1 / 1000) (hL : ask₁ hown Q φ L ≤ 1 + 1 / 1000)
    (hPL : Q.P 1 (lift L L) = Q.P 1 (lift H H)) : False := by
  have hLH : ask₁ hown Q φ L = ask₁ hown Q φ H := ask₁_congr heq
  have y1 : ask₂ hown Q φ N L = ask₂ hown Q φ N H :=
    ask₂_congr rfl rfl (ownSee_low hcoarse (ask₁_mem N).1 hN)
  have y2 : ask₂ hown Q φ L N = ask₂ hown Q φ H N := ask₂_congr heq hPL rfl
  have y3 : ask₂ hown Q φ L L = ask₂ hown Q φ H H :=
    ask₂_congr heq hPL (ownSee_low hcoarse (ask₁_mem L).1 hL)
  have hσ : ∀ P : market.Posted, ∀ a, economy.σ () (4 / 3) P a = if a = H then 1 else 0 := by
    intro P a
    cases a
    · exact σ_eq_zero (by norm_num [clear])
    · exact σ_eq_zero (by norm_num [clear])
    · exact σ_eq_one (by norm_num [clear])
  have key := h.lt (by linarith) hβ1
    (informedPlan (4 / 3) (4 / 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    (fun t ht θ ↦ by
      simp only [informedPlan]; rw [ite_eq_right (by omega), ite_eq_left ht])
    (fun t ht θ θ' hs ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rfl
      have h1 := (hs 0 h0).2
      rw [see_zero, see_zero] at h1
      have h2 := hsale _ _ (congrArg (fun o ↦ o.2.2) h1)
      have g : ∀ θ, (informedPlan (4 / 3) (4 / 3) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩).y 0 θ = 4 / 3 := fun _ ↦ rfl
      simp only [g, hσ] at h2
      have h3 : θ 0 = H ↔ θ' 0 = H := by
        by_cases a1 : θ 0 = H <;> by_cases a2 : θ' 0 = H <;> simp [a1, a2] at h2 ⊢
      simp only [informedPlan, h3])
  have g0 : (informedPlan (4 / 3) (4 / 3) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩).y 0 (lift N N) = 4 / 3 := rfl
  have g1 : ∀ a, (informedPlan (4 / 3) (4 / 3) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩).y 1 (lift a a) = if a = H then 4 / 3 else 1 :=
    fun a ↦ by simp [informedPlan, lift]
  have g2 : ∀ a b, (informedPlan (4 / 3) (4 / 3) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩).y 2 (lift a b) = if a = H then 4 / 3 else 1 :=
    fun a b ↦ by simp [informedPlan, lift]
  simp only [g0, g1, g2] at key
  have NH : (N = H) = False := by simp
  have LH : (L = H) = False := by simp
  simp only [firm₀, firm₁, firm₂, I, R_one, NH, LH, ite_true, ite_false, R_H_top, R_L_top] at key
  rw [y1, y2, y3, ← hLH] at key
  have b0 := pair_le (P := Q.P 0 (lift N N)) (P' := Q.P 0 (lift N N))
    (ask₀_mem (hown := hown) (Q := Q) (φ := φ)).1 ask₀_mem.2
  have m1 := fun a ↦ ask₁_mem (hown := hown) (Q := Q) (φ := φ) a
  have m2 := fun a b ↦ ask₂_mem (hown := hown) (Q := Q) (φ := φ) a b
  have hβ : 0 ≤ β := by linarith
  have e1 :=
    mul_le_mul_of_nonneg_left (show 4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q φ N)
      + 5 / 6 * R H (Q.P 1 (lift H H)) (ask₁ hown Q φ L)) +
      1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q φ N) +
        5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q φ L)) ≤ 1 + 1 / 1000 by
    have := (R_le_self (D := H) (P := Q.P 1 (lift N N)) (m1 N).1).trans hN
    have := (R_le_self (D := L) (P := Q.P 1 (lift N N)) (m1 N).1).trans hN
    have := (R_le_self (D := L) (P := Q.P 1 (lift L L)) (m1 L).1).trans hL
    have := (R_le_self (D := H) (P := Q.P 1 (lift H H)) (m1 L).1).trans hL
    linarith) hβ
  have e2 := mul_le_mul_of_nonneg_left (show
      4 / 5 * (1 / 6 * (1 / 6 * R H (Q.P 2 (lift N N)) (ask₂ hown Q φ N N) +
        5 / 6 * R H (Q.P 2 (lift N H)) (ask₂ hown Q φ N H)) +
        5 / 6 * (1 / 6 * R H (Q.P 2 (lift H N)) (ask₂ hown Q φ H N) +
        5 / 6 * R H (Q.P 2 (lift H H)) (ask₂ hown Q φ H H))) +
      1 / 5 * (1 / 6 * (1 / 6 * R L (Q.P 2 (lift N N)) (ask₂ hown Q φ N N) +
        5 / 6 * R L (Q.P 2 (lift N L)) (ask₂ hown Q φ N H)) +
        5 / 6 * (1 / 6 * R L (Q.P 2 (lift L N)) (ask₂ hown Q φ H N) +
        5 / 6 * R L (Q.P 2 (lift L L)) (ask₂ hown Q φ H H))) ≤ 1 + 1 / 1000 by
    have := pair_le (P := Q.P 2 (lift N N)) (P' := Q.P 2 (lift N N)) (m2 N N).1 (m2 N N).2
    have := pair_le (P := Q.P 2 (lift N H)) (P' := Q.P 2 (lift N L)) (m2 N H).1 (m2 N H).2
    have := pair_le (P := Q.P 2 (lift H N)) (P' := Q.P 2 (lift L N)) (m2 H N).1 (m2 H N).2
    have := pair_le (P := Q.P 2 (lift H H)) (P' := Q.P 2 (lift L L)) (m2 H H).1 (m2 H H).2
    linarith) (sq_nonneg β)
  have hβ2 : 81 / 100 ≤ β ^ 2 := by nlinarith
  linarith

end firm

/-! ### The two cases -/

section main

variable {Y : Type*} [MeasurableSpace Y] {own : ℝ × ℝ → Y} {hown : Measurable own} {β : ℝ}
  {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y)}
  {a : (ℕ → Eco) → ℕ → market.Asks}

lemma lawGiven_ne {D : Eco} [∀ t, IsProbabilityMeasure (period D t)] {c d : Eco}
    (hc : c = N ∨ c = D) (hd : d = N ∨ d = D) :
    0 < (lawGiven D).real {θ | θ 0 = c ∧ θ 1 = d} := by
  have h := lawGiven_past D 2 (lift c d)
  have h1 : {θ' : ℕ → Eco | ∀ s < 2, θ' s = lift c d s} = {θ | θ 0 = c ∧ θ 1 = d} := by
    ext θ
    simp only [mem_ofPred_eq]
    constructor
    · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
    · rintro ⟨h0, h1⟩ s hs
      interval_cases s
      · exact h0
      · exact h1
  rw [h1, Finset.prod_range_succ, Finset.prod_range_one] at h
  rw [h]
  have h2 : ∀ t < 2, ∀ e : Eco, e = N ∨ e = D → 0 < prob D t e := by
    intro t ht e he
    unfold prob
    rw [ite_eq_left (by omega)]
    rcases he with rfl | rfl
    · norm_num
    · split_ifs with h1 h2
      · norm_num
      · norm_num
      · exact absurd rfl h2
  exact mul_pos (h2 0 (by norm_num) _ hc) (h2 1 (by norm_num) _ hd)

/-- What holds with probability one holds for some sequence with the given first economies. -/
lemma exists_of_ae {p : (ℕ → Eco) → Prop} (h : ∀ᵐ θ ∂law, p θ) {D c d : Eco} (hD : D ≠ N)
    (hc : c = N ∨ c = D) (hd : d = N ∨ d = D) : ∃ θ, p θ ∧ θ 0 = c ∧ θ 1 = d := by
  have h1 : 0 < law.real {θ | θ 0 = c ∧ θ 1 = d} := by
    rw [law_real]
    cases D
    · exact absurd rfl hD
    · have := lawGiven_ne (D := L) hc hd
      have : 0 ≤ (lawGiven H).real {θ | θ 0 = c ∧ θ 1 = d} := measureReal_nonneg
      linarith
    · have := lawGiven_ne (D := H) hc hd
      have : 0 ≤ (lawGiven L).real {θ | θ 0 = c ∧ θ 1 = d} := measureReal_nonneg
      linarith
  by_contra hcon
  push Not at hcon
  have h2 : law {θ | θ 0 = c ∧ θ 1 = d} = 0 :=
    measure_mono_null (t := {θ | ¬ p θ}) (fun θ hθ hp ↦ hcon θ hp hθ.1 hθ.2) h
  rw [measureReal_def, h2] at h1
  exact lt_irrefl _ h1

lemma supply_eq_one_iff {g : Good} {a : AskProfile g} {y : ℝ} :
    a.supply y = 1 ↔ ∀ᵐ i, a i ≤ y := by
  have hm : NullMeasurableSet {i : Firm | a i ≤ y} :=
    a.aemeasurable.nullMeasurable measurableSet_Iic
  rw [AskProfile.supply, measureReal_def, ENNReal.toReal_eq_one_iff, ← prob_compl_eq_zero_iff₀ hm]
  exact Iff.rfl

/-- Posted prices are functions of the past, and firms face the decision problem `Posts.view`. -/
lemma exists_posts
    (h : ∀ᵐ θ ∂law, economy.Follows own hown noSignal φ (ae volume) (a θ) θ) :
    ∃ Q : Posts, ∀ᵐ θ ∂law, (∀ t, (a θ t).posted = Q.P t θ) ∧
      economy.truth () (noSignal ()) (a θ) θ = Q.truth θ ∧
      ∀ t, ∀ᵐ i, a θ t () i = (Q.planOf (own := own) (hown := hown) (φ () i)).y t θ := by
  set Ω₀ : Set (ℕ → Eco) := {θ | economy.Follows own hown noSignal φ (ae volume) (a θ) θ} with hΩ
  have hk : ∀ t, KnownAt Ω₀ t fun θ ↦ (a θ t).posted := fun t θ hθ θ' hθ' h ↦
    Economy.Follows.posted_eq (fun _ _ _ _ _ ↦ rfl) hθ hθ' h
  have : Nonempty market.Posted := ⟨market.uni fun _ ↦ 1⟩
  choose G hG using fun t ↦ (hk t).exists_eq
  let Q : Posts :=
    { P := fun t θ ↦ G t (pre t θ)
      past := fun t θ θ' h ↦ congrArg (G t) (pre_eq_iff.2 h) }
  refine ⟨Q, h.mono fun θ hθ ↦ ?_⟩
  have h1 : ∀ t, (a θ t).posted = Q.P t θ := fun t ↦ hG t θ hθ
  have h2 : economy.truth () (noSignal ()) (a θ) θ = Q.truth θ := by
    funext t
    simp only [Economy.truth, Posts.truth, h1 t, noSignal]
  refine ⟨h1, h2, fun t ↦ (hθ t ()).mono fun i hi ↦ ?_⟩
  rw [hi]
  change φ () i _ = φ () i _
  rw [Posts.view, View.comap_hist, ← h2]

private lemma integral_payoff_of_truth {Q : Posts} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hq : ∀ᵐ θ ∂law, economy.truth () (noSignal ()) (a θ) θ = Q.truth θ)
    (χ : PricingRule (market.good ()) (market.Obs Unit Y)) :
    ∫ ω, (market.view own hown ()).payoff β χ [] ω ∂(economy.belief noSignal law a ()) =
      ∫ θ, (Q.view own hown).payoff β χ [] θ ∂law := by
  have hbelief : economy.belief noSignal law a () = law.map Q.truth := Measure.map_congr hq
  rw [hbelief, integral_map Q.measurable_truth.aemeasurable
    (View.measurable_payoff hβ0 hβ1 χ []).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦
    (View.comap_payoff (hf := Q.measurable_truth) χ [] θ).symm)

/-- The first three draws determine the whole path almost surely. -/
private lemma ae_countable_paths : ∃ S : Set (ℕ → Eco), S.Countable ∧ ∀ᵐ θ ∂law, θ ∈ S := by
  let extend (x : Fin 3 → Eco) (t : ℕ) := if h : t < 3 then x ⟨t, h⟩ else H
  refine ⟨range extend, countable_range _, ?_⟩
  have he : ∀ᵐ θ ∂law, ∀ t, 3 ≤ t → θ t = H := by
    refine ae_all_iff.mpr fun t ↦ ?_
    by_cases ht : 3 ≤ t
    · simp only [ht, true_implies, law, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure (ae_H ht H) _, Measure.ae_smul_measure (ae_H ht L) _⟩
    · exact Eventually.of_forall fun _ ht' ↦ (ht ht').elim
  filter_upwards [he] with θ hθ
  refine ⟨fun t ↦ θ t, funext fun t ↦ ?_⟩
  by_cases ht : t < 3
  · simp [extend, ht]
  · simp [extend, ht, hθ t (le_of_not_gt ht)]

/-- A firm's expected profit is measurable up to null sets. On paths where firms follow the
rules, the observable asks give measurable versions of each period's profit. -/
lemma aemeasurable_expected_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : ∀ᵐ θ ∂law, economy.Follows own hown noSignal φ (ae volume) (a θ) θ) :
    AEMeasurable (fun i ↦ ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω
      ∂(economy.belief noSignal law a ())) volume := by
  obtain ⟨Q, hQ⟩ := exists_posts h
  obtain ⟨S, hc, hs⟩ := ae_countable_paths
  let G := {θ ∈ S | ∀ t, ∀ᵐ i, a θ t () i =
    (Q.planOf (own := own) (hown := hown) (φ () i)).y t θ}
  have hG : G.Countable := hc.mono fun _ hθ ↦ hθ.1
  have hfull : ∀ᵐ θ ∂law, θ ∈ G := hs.and (hQ.mono fun _ hθ ↦ hθ.2.2)
  let V := Q.view own hown
  have hval (i : Firm) :
      ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω ∂(economy.belief noSignal law a ()) =
        ∑' θ : G, law.real {(θ : ℕ → Eco)} • V.payoff β (φ () i) [] θ := by
    rw [integral_payoff_of_truth hβ0 hβ1 (hQ.mono fun _ hθ ↦ hθ.2.1),
      ← setIntegral_countable _ hG (View.integrable_payoff hβ0 hβ1 law (φ () i) []).integrableOn,
      Measure.restrict_eq_self_of_ae_mem hfull]
  have : Countable G := hG
  simp only [hval]
  simp only [View.payoff_eq, smul_eq_mul]
  refine AEMeasurable.tsum fun θ ↦ aemeasurable_const.mul ?_
  refine AEMeasurable.tsum fun t ↦ aemeasurable_const.mul ?_
  have hm : AEMeasurable (fun i ↦ φ () i (V.hist (φ () i) θ t)) volume :=
    (a θ t ()).aemeasurable.congr (θ.property.2 t)
  simp only [View.laterProfit_eq, List.length_nil, zero_add]
  exact (View.measurable_profit (V := V) measurable_id (measurable_const (a := θ.val)) t)
    |>.comp_aemeasurable hm

variable [MeasurableSingletonClass Y]

/-- **Proposition OA.8(i).** Suppose `9 / 10 ≤ β < 1`. Sellers observe posted prices, their own
sales and at most whether they turned any customers away. If almost surely almost every seller
follows its rule, the set of sellers who can gain at least `3 / 1000` by deviating has positive
outer measure. `exists_measurable_gain` gives a measurable subset of positive volume. -/
theorem exists_gain (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (h : ∀ᵐ θ ∂law, economy.Follows own hown noSignal φ (ae volume) (a θ) θ) :
    ¬ ∀ᵐ i, ∀ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
      ∫ ω, (market.view own hown ()).payoff β ψ [] ω ∂(economy.belief noSignal law a ()) <
        ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω ∂(economy.belief noSignal law a ()) +
          3 / 1000 := by
  intro hcon
  have hβ : 0 ≤ β := by linarith
  obtain ⟨Q, hQ⟩ := exists_posts h
  have hcontent : ∀ᵐ i, Content own hown Q β (φ () i) := by
    filter_upwards [hcon] with i hi ψ
    have e := integral_payoff_of_truth (hown := hown) hβ hβ1 (hQ.mono fun _ hθ ↦ hθ.2.1)
    have := hi ψ
    rwa [e, e] at this
  -- posted prices in period `1`
  have hP : ∀ c, ∃ θ, (a θ 1).posted = Q.P 1 (lift c c) ∧
      ∀ᵐ i, a θ 1 () i = ask₁ hown Q (φ () i) c := by
    intro c
    obtain ⟨D, hD, hc⟩ : ∃ D : Eco, D ≠ N ∧ (c = N ∨ c = D) := by
      cases c
      · exact ⟨H, by decide, Or.inl rfl⟩
      · exact ⟨L, by decide, Or.inr rfl⟩
      · exact ⟨H, by decide, Or.inr rfl⟩
    obtain ⟨θ, hθ, h0, -⟩ := exists_of_ae hQ hD hc (Or.inl rfl : N = N ∨ N = D)
    refine ⟨θ, by rw [hθ.1 1, P_one θ, h0], (hθ.2.2 1).mono fun i hi ↦ ?_⟩
    rw [hi, y_one, h0]
  have hlow : ∀ᵐ i, ask₁ hown Q (φ () i) N ≤ 1 + 1 / 1000 ∧
      ask₁ hown Q (φ () i) L ≤ 1 + 1 / 1000 := by
    filter_upwards [hcontent] with i hi
    refine ⟨hi.low_of_unknown hβ0 hβ1 N (fun hH ↦ ?_) (Or.inl rfl),
      hi.low_of_unknown hβ0 hβ1 L (fun _ ↦ rfl) (Or.inr rfl)⟩
    rw [← hH]
    refine ownSee_low hcoarse ask₀_mem.1 ?_
    by_contra hc
    exact ownSee_high hsale (not_le.1 hc) ask₀_mem.2 hH.symm
  by_cases hall : ∀ᵐ i, see₀ hown Q (φ () i) L = see₀ hown Q (φ () i) H
  · -- almost no firm tests
    have hPL : Q.P 1 (lift L L) = Q.P 1 (lift H H) := by
      obtain ⟨θ, h1, h2⟩ := hP L
      obtain ⟨θ', h1', h2'⟩ := hP H
      rw [← h1, ← h1']
      funext j
      refine AskProfile.posted_congr ?_
      filter_upwards [h2, h2', hall] with i e1 e2 e3
      change a θ 1 () i = a θ' 1 () i
      rw [e1, e2, ask₁_congr e3]
    obtain ⟨i, hi, hl, hs⟩ := (hcontent.and (hlow.and hall)).exists
    exact hi.false_of_no_test hβ0 hβ1 hsale hcoarse hs hl.1 hl.2 hPL
  · -- some firms test, and prices in period `1` tell others whether the economy was `H`
    have hhigh : ∀ᵐ i, see₀ hown Q (φ () i) L ≠ see₀ hown Q (φ () i) H →
        1 + 1 / 1000 < ask₁ hown Q (φ () i) H := by
      filter_upwards [hcontent] with i hi hne
      refine hi.high_of_known hβ0 hβ1 (ownSee_high hsale ?_ ask₀_mem.2) hne
      by_contra hc
      exact hne (ownSee_low hcoarse ask₀_mem.1 (not_lt.1 hc))
    have hne : ∀ c, (∀ᵐ i, ask₁ hown Q (φ () i) c ≤ 1 + 1 / 1000) →
        Q.P 1 (lift c c) ≠ Q.P 1 (lift H H) := by
      intro c hc heq
      obtain ⟨θ, h1, h2⟩ := hP c
      obtain ⟨θ', h1', h2'⟩ := hP H
      have s1 : (a θ 1 ()).supply (1 + 1 / 1000) = 1 :=
        supply_eq_one_iff.2 ((h2.and hc).mono fun i e ↦ e.1.trans_le e.2)
      have s2 : (a θ' 1 ()).supply (1 + 1 / 1000) = 1 := by
        refine Eq.trans ?_ s1
        rw [← AskProfile.supply_posted, ← AskProfile.supply_posted]
        have e : (a θ 1).posted () = (a θ' 1).posted () := by rw [h1, h1', heq]
        exact congrArg (fun P : PostedPrice (market.good ()) ↦ P.supply (1 + 1 / 1000)) e.symm
      refine hall ?_
      have s3 : ∀ᵐ i, a θ' 1 () i ≤ 1 + 1 / 1000 := supply_eq_one_iff.1 s2
      filter_upwards [s3, h2', hhigh] with i e1 e2 e3
      by_contra hn
      exact absurd (e3 hn) (not_lt.2 (e2 ▸ e1))
    have hex : ∃ᵐ i, ¬ see₀ hown Q (φ () i) L = see₀ hown Q (φ () i) H := by
      exact not_eventually.1 hall
    obtain ⟨i, hs, hi, hl⟩ := (hex.and_eventually (hcontent.and hlow)).exists
    exact hi.false_of_test hβ0 hβ1 hcoarse hs hl.1 hl.2 (hne N (hlow.mono fun _ h ↦ h.1))
      (hne L (hlow.mono fun _ h ↦ h.2))

/-- **Proposition OA.8(i)** with a measurable positive-volume set of firms. Each seller in
the set can gain at least `3 / 1000` by deviating. -/
theorem exists_measurable_gain (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (h : ∀ᵐ θ ∂law, economy.Follows own hown noSignal φ (ae volume) (a θ) θ) :
    ∃ G : Set Firm, MeasurableSet G ∧ 0 < volume G ∧
      ∀ i ∈ G, ∃ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
        ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω ∂(economy.belief noSignal law a ()) +
          3 / 1000 ≤
          ∫ ω, (market.view own hown ()).payoff β ψ [] ω ∂(economy.belief noSignal law a ()) := by
  let u (χ : PricingRule (market.good ()) (market.Obs Unit Y)) :=
    ∫ ω, (market.view own hown ()).payoff β χ [] ω ∂(economy.belief noSignal law a ())
  let S := {x : ℝ | ∃ ψ, x + 3 / 1000 ≤ u ψ}
  have hs : IsLowerSet S := by
    rintro x y hxy ⟨ψ, hψ⟩
    exact ⟨ψ, le_trans (add_le_add_left hxy _) hψ⟩
  have hm : NullMeasurableSet {i | u (φ () i) ∈ S} volume :=
    (aemeasurable_expected_payoff (by linarith : 0 ≤ β) hβ1 h).nullMeasurable
      hs.ordConnected.measurableSet
  obtain ⟨G, hsub, hG, he⟩ := hm.exists_measurable_subset_ae_eq
  refine ⟨G, hG, pos_iff_ne_zero.mpr fun hz ↦ ?_, fun i hi ↦ hsub hi⟩
  rw [measure_congr he] at hz
  refine exists_gain hβ0 hβ1 hsale hcoarse h ((measure_eq_zero_iff_ae_notMem.mp hz).mono ?_)
  exact fun i hi ψ ↦ lt_of_not_ge fun hψ ↦ hi ⟨ψ, hψ⟩

/-- **Proposition OA.8(i)**: there is no Nash equilibrium. -/
theorem not_isAENash (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z') :
    ¬ economy.IsAENash own hown noSignal law β φ a := by
  intro h
  have := h.isProbabilityMeasure_belief ()
  refine exists_gain hβ0 hβ1 hsale hcoarse h.follows ((h.optimal ()).mono fun i hi ψ ↦ ?_)
  have h1 := hi.integral_payoff_le ψ
  exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ (by norm_num))

/-- **Proposition OA.8(i)** under (S): there is no Nash equilibrium if each firm sees only what it
sells itself. -/
theorem not_isAENash_ownS {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit ℝ)}
    (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) :
    ¬ economy.IsAENash ownS measurable_ownS noSignal law β φ a :=
  not_isAENash hβ0 hβ1 (fun _ _ h ↦ h) fun _ _ h _ _ ↦ h

/-- **Proposition OA.8(i)** under (C⁻): there is no Nash equilibrium if each firm sees what it sells
and whether it turns customers away. -/
theorem not_isAENash_ownCminus
    {φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × Prop))}
    (hβ0 : 9 / 10 ≤ β) (hβ1 : β < 1) :
    ¬ economy.IsAENash ownCminus measurable_ownCminus noSignal law β φ a :=
  not_isAENash hβ0 hβ1 (fun z z' (h : (z.1, 0 < z.2) = (z'.1, 0 < z'.2)) ↦ (Prod.ext_iff.1 h).1)
    fun _ _ h h1 h2 ↦
    Prod.ext h (propext ⟨fun _ ↦ h2, fun _ ↦ h1⟩)

end main

end PrivateSales

end PostedPrices
