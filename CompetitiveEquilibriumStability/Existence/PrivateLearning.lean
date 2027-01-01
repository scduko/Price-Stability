/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PrivateSales
public import CompetitiveEquilibriumStability.Existence.Feasible

/-!
# Proposition OA.8(i): there need not be an equilibrium

Sellers observe posted prices and their own sales, possibly supplemented by an indicator of
turnaways. A test that distinguishes `H` sacrifices a sale in `N`. If other sellers wait, the
information can be used twice. If they test, their subsequent asks reveal the outcome for free.

For every rule profile and `β ≥ 9/10`, a positive-measure set of sellers each has a deviation
with a payoff gain of at least `3/1000`.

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

/-! ### What an ask brings in a period -/

/-- An ask of more than the highest value of a buyer is not sold. -/
lemma σ_eq_zero {j : Unit} {P : market.Posted} {c : Eco} {y : ℝ} (h : clear c + 1 / 1000 < y) :
    economy.σ j y P c = 0 := by
  refine share_of_gt (lt_of_le_of_lt ?_ h)
  have h1 := marginalValue_sub_clearing_le (P j) (economy.v j P c)
  have h2 : (economy.v j P c).clearing = clear c := linearEconomy.c_eq j P c
  have h3 := sales_nonneg (P j) (economy.v j P c)
  have h4 : (market.good j).B = 1 / 1000 := rfl
  rw [h2, h4] at h1
  linarith

/-- An ask of at most the clearing price is sold. -/
lemma σ_eq_one {j : Unit} {P : market.Posted} {c : Eco} {y : ℝ} (h : y ≤ clear c) :
    economy.σ j y P c = 1 := by
  have h2 : (economy.v j P c).clearing = clear c := linearEconomy.c_eq j P c
  have h1 := clearing_le_marginalValue (P j) (economy.v j P c)
  rw [h2] at h1
  rcases (h.trans h1).lt_or_eq with h3 | h3
  · exact share_of_lt h3
  · refine share_eq_one_of_sales _ _ (le_antisymm (sales_le_one _ _) ?_) h3.le
    have h4 := le_marginalValue_sub_clearing (P j) (economy.v j P c)
    have h5 : (market.good j).b = 1 / 1000 := rfl
    rw [h2, h5, ← h3] at h4
    linarith

/-- An ask below the marginal value is sold and turns customers away. -/
lemma q_pos {j : Unit} {P : market.Posted} {c : Eco} {y : ℝ} (hy : y ∈ (market.good j).A)
    (h : y < economy.m j P c) : 0 < economy.q j y P c := (turnedAway_pos_iff _ _ hy).2 h

lemma clear_le_m (j : Unit) (P : market.Posted) (c : Eco) : clear c ≤ economy.m j P c := by
  have h2 : (economy.v j P c).clearing = clear c := linearEconomy.c_eq j P c
  rw [← h2]; exact clearing_le_marginalValue _ _

lemma m_L_le_m_H (P : market.Posted) (j : Unit) : economy.m j P L ≤ economy.m j P H := by
  have h1 := marginalValue_sub_clearing_le (P j) (economy.v j P L)
  have h2 : (economy.v j P L).clearing = clear L := linearEconomy.c_eq j P L
  have h3 := sales_nonneg (P j) (economy.v j P L)
  have h4 : (market.good j).B = 1 / 1000 := rfl
  have h5 := clear_le_m j P H
  rw [h2, h4] at h1
  change marginalValue _ _ ≤ _
  simp only [clear] at h1 h5
  linarith

/-- The expected profit of a period if `D` was drawn. -/
def R (D : Eco) (P : market.Posted) (y : ℝ) : ℝ :=
  1 / 6 * (y * economy.σ () y P N) + 5 / 6 * (y * economy.σ () y P D)

lemma mul_σ_mem {P : market.Posted} {c : Eco} {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y * economy.σ () y P c ∧ y * economy.σ () y P c ≤ y :=
  ⟨mul_nonneg hy (share_nonneg _ _ _), mul_le_of_le_one_right hy (share_le_one _ _ _)⟩

lemma R_nonneg {D : Eco} {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) : 0 ≤ R D P y := by
  have h1 := (mul_σ_mem (P := P) (c := N) hy).1
  have h2 := (mul_σ_mem (P := P) (c := D) hy).1
  unfold R; linarith

lemma R_le_self {D : Eco} {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) : R D P y ≤ y := by
  have h1 := (mul_σ_mem (P := P) (c := N) hy).2
  have h2 := (mul_σ_mem (P := P) (c := D) hy).2
  unfold R; linarith

/-- A high ask is not sold in `N`. -/
lemma R_high {D : Eco} {P : market.Posted} {y : ℝ} (hy : 1 + 1 / 1000 < y) :
    R D P y ≤ 5 / 6 * y := by
  have h1 : economy.σ () y P N = 0 := σ_eq_zero (by simpa [clear] using hy)
  have h2 := (mul_σ_mem (P := P) (c := D) (by linarith : 0 ≤ y)).2
  unfold R; rw [h1]; linarith

lemma R_H_le {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 4 / 3) : R H P y ≤ 10 / 9 := by
  rcases le_or_gt y (1 + 1 / 1000) with h | h
  · have := R_le_self (D := H) (P := P) hy; linarith
  · have := R_high (D := H) (P := P) h; linarith

/-- A very high ask is not sold in `L` either. -/
lemma R_L_eq_zero {P : market.Posted} {y : ℝ} (hy : 21 / 20 + 1 / 1000 < y) : R L P y = 0 := by
  have h1 : economy.σ () y P N = 0 := σ_eq_zero (by simp only [clear]; linarith)
  have h2 : economy.σ () y P L = 0 := σ_eq_zero (by simpa [clear] using hy)
  unfold R; rw [h1, h2]; ring

lemma R_L_le {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) : R L P y ≤ 1 + 1 / 1000 := by
  rcases le_or_gt y (1 + 1 / 1000) with h | h
  · have := R_le_self (D := L) (P := P) hy; linarith
  rcases le_or_gt y (21 / 20 + 1 / 1000) with h' | h'
  · have := R_high (D := L) (P := P) h; linarith
  · rw [R_L_eq_zero h']; norm_num

lemma R_one (D : Eco) (P : market.Posted) : R D P 1 = 1 := by
  unfold R; rw [σ_eq_one (one_le_clear N), σ_eq_one (one_le_clear D)]; norm_num

lemma R_H_top (P : market.Posted) : R H P (4 / 3) = 10 / 9 := by
  unfold R
  rw [σ_eq_zero (c := N) (by norm_num [clear]), σ_eq_one (c := H) (by norm_num [clear])]; norm_num

lemma R_L_top (P : market.Posted) : R L P (4 / 3) = 0 := R_L_eq_zero (by norm_num)

/-- If `H` was drawn with a probability of at most `4/5`, a high ask brings at most `8/9`. -/
lemma high_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ 4 * q) {P P' : market.Posted} {y : ℝ}
    (hy : 1 + 1 / 1000 < y) (hy' : y ≤ 4 / 3) : p * R H P y + q * R L P' y ≤ 8 / 9 * (p + q) := by
  have h1 := mul_le_mul_of_nonneg_left (R_high (D := H) (P := P) hy) hp
  rcases le_or_gt y (21 / 20 + 1 / 1000) with h | h
  · have h2 := mul_le_mul_of_nonneg_left (R_high (D := L) (P := P') hy) hq
    have h3 : (p + q) * (5 / 6 * y) ≤ (p + q) * (8 / 9) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · rw [R_L_eq_zero h, mul_zero, add_zero]
    have h3 : p * (5 / 6 * y) ≤ p * (10 / 9) := mul_le_mul_of_nonneg_left (by linarith) hp
    linarith

/-! ### Expectations -/

/-- The expectation over the economy of one of the first three periods if `D` was drawn. -/
def I (D : Eco) (f : Eco → ℝ) : ℝ := 1 / 6 * f N + 5 / 6 * f D

lemma I_const (D : Eco) (x : ℝ) : I D (fun _ ↦ x) = x := by unfold I; ring

lemma sum_prob_mul {D : Eco} (hD : D ≠ N) {t : ℕ} (ht : t < 3) (f : Eco → ℝ) :
    ∑ c, prob D t c * f c = I D f := by
  rw [sum_eco]
  simp only [prob, ite_eq_left ht, I]
  cases D
  · exact absurd rfl hD
  · simp
  · simp

/-- A path with the given first two economies. -/
def lift (a b : Eco) : ℕ → Eco := fun s ↦ if s = 0 then a else b

lemma integral_three {D : Eco} [∀ t, IsProbabilityMeasure (period D t)] (hD : D ≠ N)
    (F : Eco → Eco → Eco → ℝ) : ∫ θ, F (θ 0) (θ 1) (θ 2) ∂(lawGiven D) =
      I D fun a ↦ I D fun b ↦ I D fun c ↦ F a b c := by
  have h1 := integral_comp_eq_sum (μ := lawGiven D) (g := fun θ : ℕ → Eco ↦ (θ 0, θ 1, θ 2))
    ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))
    fun z ↦ F z.1 z.2.1 z.2.2
  refine h1.trans ?_
  have h2 : ∀ a b c, (lawGiven D).real {θ : ℕ → Eco | (θ 0, θ 1, θ 2) = (a, b, c)} =
      prob D 0 a * (prob D 1 b * prob D 2 c) := by
    intro a b c
    let θ₁ : ℕ → Eco := fun s ↦ if s = 0 then a else if s = 1 then b else c
    have h3 : {θ : ℕ → Eco | (θ 0, θ 1, θ 2) = (a, b, c)} = {θ | ∀ s < 3, θ s = θ₁ s} := by
      ext θ
      simp only [mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨h4, h5, h6⟩ s hs
        interval_cases s
        · exact h4
        · exact h5
        · exact h6
      · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)⟩
    rw [h3, lawGiven_past, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      mul_assoc]
    rfl
  simp only [Fintype.sum_prod_type, h2]
  rw [← sum_prob_mul hD (t := 0) (by norm_num)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sum_prob_mul hD (t := 1) (by norm_num), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← sum_prob_mul hD (t := 2) (by norm_num), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

lemma integral_law {f : (ℕ → Eco) → ℝ} (hH : Integrable f (lawGiven H))
    (hL : Integrable f (lawGiven L)) :
    ∫ θ, f θ ∂law = 4 / 5 * ∫ θ, f θ ∂(lawGiven H) + 1 / 5 * ∫ θ, f θ ∂(lawGiven L) := by
  rw [law, integral_add_measure (hH.smul_measure ENNReal.ofReal_ne_top)
    (hL.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      smul_eq_mul]

/-- From period `3` on, the economy is `H`. -/
lemma ae_H {t : ℕ} (ht : 3 ≤ t) (D : Eco) [∀ t, IsProbabilityMeasure (period D t)] :
    ∀ᵐ θ ∂(lawGiven D), θ t = H := by
  have h1 : period D t {H} = 1 := by
    rw [period_singleton, prob, ite_eq_right (by omega), ite_eq_left rfl, ENNReal.ofReal_one]
  have h2 : (lawGiven D).map (fun θ ↦ θ t) = period D t := Measure.infinitePi_map_eval _ t
  have h3 : ∀ᵐ c ∂((lawGiven D).map fun θ ↦ θ t), c = H := by
    rw [h2]
    exact (mem_ae_iff_prob_eq_one (measurableSet_singleton H)).2 h1
  exact ae_of_ae_map (measurable_pi_apply t).aemeasurable h3

/-! ### The decision problem of a firm -/

section problem

variable {Y : Type*} [MeasurableSpace Y] {own : ℝ × ℝ → Y} {hown : Measurable own}

/-- Posted prices that depend on past economies. -/
structure Posts where
  /-- The posted prices of period `t`. -/
  P : ℕ → (ℕ → Eco) → market.Posted
  past : ∀ t θ θ', (∀ s < t, θ s = θ' s) → P t θ = P t θ'

variable (Q : Posts)

/-- The market conditions. -/
def Posts.truth (θ : ℕ → Eco) (t : ℕ) : market.Cond () Unit :=
  (Q.P t θ, economy.v () (Q.P t θ) (θ t), ())

lemma Posts.measurable_truth : Measurable Q.truth := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  have : Nonempty (market.Cond () Unit) := ⟨Q.truth (fun _ ↦ N) t⟩
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := pre (Θ := Eco) (t + 1))
    fun θ ↦ Q.truth θ t).1 fun θ θ' h ↦ by
      have h1 := pre_eq_iff.1 h
      have h2 := Q.past t θ θ' fun s hs ↦ h1 s (by omega)
      simp only [Posts.truth, h2, h1 t (Nat.lt_succ_self t)]
  rw [hG]
  exact (measurable_of_countable G).comp (measurable_pre _)

variable (own hown) in
/-- The decision problem of a firm at these posted prices. -/
def Posts.view : View (market.good ()) (ℕ → Eco) (market.Obs Unit Y) :=
  (market.view own hown ()).comap Q.truth Q.measurable_truth

lemma Posts.see (t : ℕ) (y : ℝ) (θ : ℕ → Eco) : (Q.view own hown).see t y θ =
    (Q.P t θ, (), own (economy.σ () y (Q.P t θ) (θ t), economy.q () y (Q.P t θ) (θ t))) := rfl

lemma Posts.profit (t : ℕ) (y : ℝ) (θ : ℕ → Eco) :
    (Q.view own hown).profit t y θ = y * economy.σ () y (Q.P t θ) (θ t) := by
  change (y - 0) * _ = _
  rw [sub_zero]; rfl

/-- A plan: asks that depend on past economies. -/
structure Plan where
  /-- The ask in period `t`. -/
  y : ℕ → (ℕ → Eco) → ℝ
  mem : ∀ t θ, 0 ≤ y t θ ∧ y t θ ≤ 4 / 3
  past : ∀ t θ θ', (∀ s < t, θ s = θ' s) → y t θ = y t θ'

/-- The expected profit of period `t`. -/
def Posts.val (y : Plan) (t : ℕ) : ℝ := ∫ θ, y.y t θ * economy.σ () (y.y t θ) (Q.P t θ) (θ t) ∂law

lemma Posts.knownAt_profit (y : Plan) (t : ℕ) : KnownAt univ (t + 1)
    fun θ ↦ y.y t θ * economy.σ () (y.y t θ) (Q.P t θ) (θ t) := fun θ _ θ' _ h ↦ by
  have h1 : ∀ s < t, θ s = θ' s := fun s hs ↦ h s (by omega)
  simp only [y.past t θ θ' h1, Q.past t θ θ' h1, h t (Nat.lt_succ_self t)]

lemma Posts.val_eq (y : Plan) (t : ℕ) : Q.val y t =
    4 / 5 * ∫ θ, y.y t θ * economy.σ () (y.y t θ) (Q.P t θ) (θ t) ∂(lawGiven H) +
      1 / 5 * ∫ θ, y.y t θ * economy.σ () (y.y t θ) (Q.P t θ) (θ t) ∂(lawGiven L) :=
  integral_law ((Q.knownAt_profit y t).integrable (by simp))
    ((Q.knownAt_profit y t).integrable (by simp))

/-- The expected profit of the first period. -/
lemma Posts.val_zero (y : Plan) : Q.val y 0 =
    4 / 5 * R H (Q.P 0 (lift N N)) (y.y 0 (lift N N)) +
      1 / 5 * R L (Q.P 0 (lift N N)) (y.y 0 (lift N N)) := by
  have h1 : ∀ θ, y.y 0 θ * economy.σ () (y.y 0 θ) (Q.P 0 θ) (θ 0) = (fun a _ _ ↦
      y.y 0 (lift N N) * economy.σ () (y.y 0 (lift N N)) (Q.P 0 (lift N N)) a) (θ 0) (θ 1) (θ 2) :=
    fun θ ↦ by
      rw [y.past 0 θ (lift N N) fun s hs ↦ absurd hs (by omega),
        Q.past 0 θ (lift N N) fun s hs ↦ absurd hs (by omega)]
  rw [Q.val_eq]
  simp only [h1]
  rw [integral_three (by decide) fun a _ _ ↦
      y.y 0 (lift N N) * economy.σ () (y.y 0 (lift N N)) (Q.P 0 (lift N N)) a,
    integral_three (by decide) fun a _ _ ↦
      y.y 0 (lift N N) * economy.σ () (y.y 0 (lift N N)) (Q.P 0 (lift N N)) a]
  simp only [I_const]
  rfl

/-- The expected profit of the second period. -/
lemma Posts.val_one (y : Plan) : Q.val y 1 =
    4 / 5 * I H (fun a ↦ R H (Q.P 1 (lift a a)) (y.y 1 (lift a a))) +
      1 / 5 * I L (fun a ↦ R L (Q.P 1 (lift a a)) (y.y 1 (lift a a))) := by
  have h1 : ∀ θ, y.y 1 θ * economy.σ () (y.y 1 θ) (Q.P 1 θ) (θ 1) = (fun a b _ ↦
      y.y 1 (lift a a) * economy.σ () (y.y 1 (lift a a)) (Q.P 1 (lift a a)) b) (θ 0) (θ 1) (θ 2) :=
    fun θ ↦ by
      have h2 : ∀ s < 1, θ s = lift (θ 0) (θ 0) s := fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rfl
      rw [y.past 1 θ _ h2, Q.past 1 θ _ h2]
  rw [Q.val_eq]
  simp only [h1]
  rw [integral_three (by decide) fun a b _ ↦
      y.y 1 (lift a a) * economy.σ () (y.y 1 (lift a a)) (Q.P 1 (lift a a)) b,
    integral_three (by decide) fun a b _ ↦
      y.y 1 (lift a a) * economy.σ () (y.y 1 (lift a a)) (Q.P 1 (lift a a)) b]
  simp only [I_const]
  rfl

/-- The expected profit of the third period. -/
lemma Posts.val_two (y : Plan) : Q.val y 2 =
    4 / 5 * I H (fun a ↦ I H fun b ↦ R H (Q.P 2 (lift a b)) (y.y 2 (lift a b))) +
      1 / 5 * I L (fun a ↦ I L fun b ↦ R L (Q.P 2 (lift a b)) (y.y 2 (lift a b))) := by
  have h1 : ∀ θ, y.y 2 θ * economy.σ () (y.y 2 θ) (Q.P 2 θ) (θ 2) = (fun a b c ↦
      y.y 2 (lift a b) * economy.σ () (y.y 2 (lift a b)) (Q.P 2 (lift a b)) c) (θ 0) (θ 1) (θ 2) :=
    fun θ ↦ by
      have h2 : ∀ s < 2, θ s = lift (θ 0) (θ 1) s := fun s hs ↦ by
        interval_cases s <;> rfl
      rw [y.past 2 θ _ h2, Q.past 2 θ _ h2]
  rw [Q.val_eq]
  simp only [h1]
  rw [integral_three (by decide) fun a b c ↦
      y.y 2 (lift a b) * economy.σ () (y.y 2 (lift a b)) (Q.P 2 (lift a b)) c,
    integral_three (by decide) fun a b c ↦
      y.y 2 (lift a b) * economy.σ () (y.y 2 (lift a b)) (Q.P 2 (lift a b)) c]
  rfl

lemma Posts.val_nonneg (y : Plan) (t : ℕ) : 0 ≤ Q.val y t :=
  integral_nonneg fun θ ↦ mul_nonneg (y.mem t θ).1 (share_nonneg _ _ _)

lemma Posts.val_le (y : Plan) (t : ℕ) : Q.val y t ≤ 4 / 3 := by
  refine (integral_mono ((Q.knownAt_profit y t).integrable (by simp)) (integrable_const (4 / 3))
    fun θ ↦ ?_).trans (by simp)
  exact (mul_le_of_le_one_right (y.mem t θ).1 (share_le_one _ _ _)).trans (y.mem t θ).2

/-- From period `3` on, the ask `4/3` is always sold. -/
lemma Posts.val_late (y : Plan) {t : ℕ} (ht : 3 ≤ t) (hy : ∀ θ, y.y t θ = 4 / 3) :
    Q.val y t = 4 / 3 := by
  have h1 : ∀ (D : Eco) [∀ t, IsProbabilityMeasure (period D t)],
      ∫ θ, y.y t θ * economy.σ () (y.y t θ) (Q.P t θ) (θ t) ∂(lawGiven D) = 4 / 3 := by
    intro D _
    rw [integral_congr_ae (g := fun _ ↦ (4 / 3 : ℝ))]
    · simp
    · filter_upwards [ae_H ht D] with θ hθ
      rw [hy, hθ, σ_eq_one (y := 4 / 3) (c := H) (by norm_num [clear]), mul_one]
  rw [Q.val_eq, h1, h1]; norm_num

variable {β : ℝ}

/-- The present value of the periods from `3` on if demand is high in all of them. -/
def late (β : ℝ) : ℝ := ∑' n : ℕ, β ^ (n + 3) * (4 / 3)

lemma summable_val (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : Plan) : Summable fun t ↦ β ^ t * Q.val y t :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hβ0 t) (Q.val_nonneg y t))
    (fun t ↦ mul_le_mul_of_nonneg_left (Q.val_le y t) (pow_nonneg hβ0 t))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)

lemma sum_val (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : Plan) : ∑' t, β ^ t * Q.val y t =
    Q.val y 0 + β * Q.val y 1 + β ^ 2 * Q.val y 2 + ∑' n, β ^ (n + 3) * Q.val y (n + 3) := by
  rw [← (summable_val Q hβ0 hβ1 y).sum_add_tsum_nat_add 3]
  simp [Finset.sum_range_succ]

lemma sum_val_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : Plan) : ∑' t, β ^ t * Q.val y t ≤
    Q.val y 0 + β * Q.val y 1 + β ^ 2 * Q.val y 2 + late β := by
  rw [sum_val Q hβ0 hβ1]
  refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n ↦ ?_)
    ((summable_nat_add_iff 3).2 (summable_val Q hβ0 hβ1 y)) ?_)
  · exact mul_le_mul_of_nonneg_left (Q.val_le y _) (pow_nonneg hβ0 _)
  · exact (summable_nat_add_iff (f := fun n ↦ β ^ n * (4 / 3)) 3).2
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)

lemma sum_val_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : Plan) (hy : ∀ t, 3 ≤ t → ∀ θ, y.y t θ = 4 / 3) :
    ∑' t, β ^ t * Q.val y t =
      Q.val y 0 + β * Q.val y 1 + β ^ 2 * Q.val y 2 + late β := by
  rw [sum_val Q hβ0 hβ1]
  congr 1
  exact tsum_congr fun n ↦ by rw [Q.val_late y (by omega) (hy _ (by omega))]

/-- The plan that a pricing rule yields. -/
def Posts.planOf (φ : PricingRule (market.good ()) (market.Obs Unit Y)) : Plan where
  y t θ := φ ((Q.view own hown).hist φ θ t)
  mem _ _ := φ.mem _
  past t θ θ' h := by
    refine congrArg φ ?_
    rw [Posts.view, View.comap_hist, View.comap_hist]
    refine Market.view_hist_congr φ fun s hs ↦ ?_
    simp only [Posts.truth, Q.past s θ θ' fun r hr ↦ h r (by omega), h s hs]

lemma integral_payoff_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (φ : PricingRule (market.good ()) (market.Obs Unit Y)) :
    ∫ θ, (Q.view own hown).payoff β φ [] θ ∂law =
      ∑' t, β ^ t * Q.val (Q.planOf (own := own) (hown := hown) φ) t := by
  rw [View.integral_payoff hβ0 hβ1]
  refine tsum_congr fun t ↦ ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  change (Q.view own hown).profit (0 + t) (φ ((Q.view own hown).hist φ θ t)) θ = _
  rw [zero_add, Q.profit]
  rfl

/-- A plan that a firm can carry out, and that asks `4/3` from period `3` on, brings no more than
the value of a rule plus `3/1000` in the first three periods if no deviation from this rule gains
`3/1000`. -/
lemma plan_lt [MeasurableSingletonClass Y] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φ : PricingRule (market.good ()) (market.Obs Unit Y)}
    (hφ : ∀ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
      ∫ θ, (Q.view own hown).payoff β ψ [] θ ∂law <
        ∫ θ, (Q.view own hown).payoff β φ [] θ ∂law + 3 / 1000)
    (y : Plan) (hy : ∀ t, 3 ≤ t → ∀ θ, y.y t θ = 4 / 3)
    (hk : ∀ t < 3, ∀ θ θ', (∀ s < t, y.y s θ = y.y s θ' ∧ (Q.view own hown).see s (y.y s θ) θ =
      (Q.view own hown).see s (y.y s θ') θ') → y.y t θ = y.y t θ') :
    let z := Q.planOf (own := own) (hown := hown) φ
    Q.val y 0 + β * Q.val y 1 + β ^ 2 * Q.val y 2 <
      Q.val z 0 + β * Q.val z 1 + β ^ 2 * Q.val z 2 + 3 / 1000 := by
  intro z
  obtain ⟨ψ, hψ⟩ := View.exists_rule (V := Q.view own hown) y.y (fun t θ ↦ y.mem t θ)
    (fun t ↦ Economy.countable_range_of_knownAt (t := t) fun θ θ' h ↦ by
      refine View.record_eq_iff.2 fun s hs ↦ ?_
      have h1 := y.past s θ θ' fun r hr ↦ h r (by omega)
      have h2 := Q.past s θ θ' fun r hr ↦ h r (by omega)
      exact ⟨h1, by rw [Q.see, Q.see, h1, h2, h s hs]⟩)
    (fun t θ θ' h ↦ by
      rcases lt_or_ge t 3 with ht | ht
      · exact hk t ht θ θ' (View.record_eq_iff.1 h)
      · rw [hy t ht, hy t ht])
  have h1 := hφ ψ
  rw [integral_payoff_eq Q hβ0 hβ1, integral_payoff_eq Q hβ0 hβ1] at h1
  have h2 : ∀ t, Q.val (Q.planOf (own := own) (hown := hown) ψ) t = Q.val y t := by
    intro t
    unfold Posts.val
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have : (Q.planOf (own := own) (hown := hown) ψ).y t θ = y.y t θ := hψ θ t
    simp only [this]
  simp only [h2] at h1
  rw [sum_val_eq Q hβ0 hβ1 y hy] at h1
  have h3 := sum_val_le Q hβ0 hβ1 z
  linarith

end problem

end PrivateSales

end PostedPrices
