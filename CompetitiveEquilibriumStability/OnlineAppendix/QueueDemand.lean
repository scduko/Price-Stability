/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Prediction.ForecastSize
public import CompetitiveEquilibriumStability.Recovery.Rules
public import PostedPrices.Models.MeanMarket

/-!
# A small difference in the queue: demand (Online Appendix OA.4)

The proof of Proposition OA.3 needs a permanent random state that shows up in demand only at
particular prices. This file constructs the demand curves.

* `QueueInformation.wiggle d x p`: the function `τ_j` of the paper. At the price
  `node n = 1 + 2⁻ⁿ / 8`, it is `d 2⁻ⁿ x n`. It is linear between two such prices and zero outside
  of `(1, 5/4)`;
* `QueueInformation.curve`: inverse demand (OA.10), with a small triangular perturbation;
* `QueueInformation.clear`: the clearing prices (OA.9). The prices `(2,2)` are the only fixed point;
* `QueueInformation.economy`: the economies, with `QueueInformation.continuous_v`,
  `QueueInformation.W_eq` and `QueueInformation.isRegular`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace QueueInformation

/-! ### Interpolation between test prices -/

/-- The prices `1 + 2⁻ⁿ / 8` of the tests. -/
def node (n : ℕ) : ℝ := 1 + (1 / 2) ^ n / 8

lemma node_mem (n : ℕ) : 1 < node n ∧ node n ≤ 9 / 8 := by
  have h0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold node; constructor <;> linarith

/-- A function that is one at `1`, zero up to `1/2` and from `2` on, and linear in between. -/
def tent (z : ℝ) : ℝ := max 0 (min (2 * z - 1) (2 - z))

lemma tent_nonneg (z : ℝ) : 0 ≤ tent z := le_max_left _ _

lemma tent_of_le {z : ℝ} (h : z ≤ 1 / 2) : tent z = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

lemma tent_of_ge {z : ℝ} (h : 2 ≤ z) : tent z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

lemma tent_one : tent 1 = 1 := by norm_num [tent]

lemma continuous_tent : Continuous tent := by unfold tent; fun_prop

/-- At most two of the functions `z ↦ tent (2ⁿ z)` are positive at the same point, and they add up
to at most one. -/
lemma sum_tent_le (N : ℕ) : ∀ z : ℝ, ∑ n ∈ Finset.range N, tent (2 ^ n * z) ≤ 1 ∧
    (1 ≤ z → ∑ n ∈ Finset.range N, tent (2 ^ n * z) ≤ max 0 (2 - z)) := by
  induction N with
  | zero => intro z; simp
  | succ N ih =>
    intro z
    have e : ∑ n ∈ Finset.range (N + 1), tent (2 ^ n * z) =
        ∑ n ∈ Finset.range N, tent (2 ^ n * (2 * z)) + tent z := by
      rw [Finset.sum_range_succ', pow_zero, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ]; ring_nf
    rw [e]
    obtain ⟨h1, h2⟩ := ih (2 * z)
    have h3 : 1 ≤ z → ∑ n ∈ Finset.range N, tent (2 ^ n * (2 * z)) + tent z ≤ max 0 (2 - z) :=
      fun hz ↦ by
      have h4 := h2 (by linarith)
      rw [max_eq_left (by linarith)] at h4
      have h5 : tent z ≤ max 0 (2 - z) := max_le_max le_rfl (min_le_right _ _)
      linarith
    refine ⟨?_, h3⟩
    rcases le_total 1 z with hz | hz
    · exact (h3 hz).trans (max_le zero_le_one (by linarith))
    rcases le_total z (1 / 2) with hz' | hz'
    · rw [tent_of_le hz', add_zero]; exact h1
    · have h4 := h2 (by linarith)
      rw [max_eq_right (by linarith)] at h4
      have h5 : tent z ≤ 2 * z - 1 := max_le (by linarith) (min_le_left _ _)
      linarith

/-- The function `τ_j` of the paper for the draws `x n`: it takes the value `d 2⁻ⁿ x n` at
`node n`. -/
def wiggle (d : ℝ) (x : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑' n, d * (1 / 2) ^ n * x n * tent (2 ^ n * (8 * (p - 1)))

section Wiggle

variable {d : ℝ} (hd : 0 ≤ d) {x : ℕ → ℝ} (hx : ∀ n, |x n| ≤ 1)

lemma tent_le_one (z : ℝ) : tent z ≤ 1 := by
  have := (sum_tent_le 1 z).1
  simpa using this

lemma summable_bound (d : ℝ) : Summable fun n : ℕ ↦ d * (1 / 2) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left d

include hd hx

lemma abs_term_le (p : ℝ) (n : ℕ) : |d * (1 / 2) ^ n * x n * tent (2 ^ n * (8 * (p - 1)))| ≤
    d * (1 / 2) ^ n := by
  have h0 : 0 ≤ d * (1 / 2) ^ n := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (tent_nonneg _)]
  calc _ ≤ d * (1 / 2) ^ n * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx n) h0) (tent_le_one _) (tent_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma summable_wiggle (p : ℝ) :
    Summable fun n ↦ d * (1 / 2) ^ n * x n * tent (2 ^ n * (8 * (p - 1))) :=
  Summable.of_norm_bounded (summable_bound d) fun n ↦ abs_term_le hd hx p n

/-- The perturbation is small. -/
lemma abs_wiggle_le (p : ℝ) : |wiggle d x p| ≤ d := by
  have h1 := (summable_wiggle hd hx p).hasSum.tendsto_sum_nat
  refine le_of_tendsto h1.abs (Eventually.of_forall fun N ↦ ?_)
  calc |∑ n ∈ Finset.range N, d * (1 / 2) ^ n * x n * tent (2 ^ n * (8 * (p - 1)))|
      ≤ ∑ n ∈ Finset.range N, d * tent (2 ^ n * (8 * (p - 1))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg h3,
          abs_of_nonneg (tent_nonneg _)]
        calc _ ≤ d * 1 * 1 * tent (2 ^ n * (8 * (p - 1))) := by
              gcongr
              exacts [tent_nonneg _, hx n]
          _ = _ := by ring
    _ ≤ d := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right hd (sum_tent_le N _).1

omit hd hx in
/-- At the price of the `n`th test, only the `n`th draw matters. -/
lemma wiggle_node (d : ℝ) (x : ℕ → ℝ) (n : ℕ) : wiggle d x (node n) = d * (1 / 2) ^ n * x n := by
  have e : ∀ m : ℕ, (2 : ℝ) ^ m * (8 * (node n - 1)) = 2 ^ m * (1 / 2) ^ n := fun m ↦ by
    unfold node; ring
  rw [wiggle, tsum_eq_single n]
  · rw [e, ← mul_pow]; norm_num [tent_one]
  · intro m hm
    rw [e]
    have : tent (2 ^ m * (1 / 2) ^ n) = 0 := by
      rcases lt_or_gt_of_ne hm with h | h
      · refine tent_of_le ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        have h1 : (2 : ℝ) ^ m * (1 / 2) ^ (m + k + 1) = (1 / 2) ^ k * (1 / 2) := by
          rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
        rw [h1]
        have h2 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · refine tent_of_ge ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        have h1 : (2 : ℝ) ^ (n + k + 1) * (1 / 2) ^ n = 2 ^ k * 2 := by
          have : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
          rw [pow_succ, pow_add]; linear_combination (2 ^ k * 2 : ℝ) * this
        rw [h1]
        have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        linarith
    rw [this, mul_zero]

omit hd hx in
/-- At high prices, the draws do not matter. -/
lemma wiggle_of_ge (d : ℝ) (x : ℕ → ℝ) {p : ℝ} (h : 5 / 4 ≤ p) : wiggle d x p = 0 := by
  rw [wiggle, ← tsum_zero (β := ℕ)]
  refine tsum_congr fun n ↦ ?_
  rw [tent_of_ge, mul_zero]
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

end Wiggle

/-! ### Demand curves -/

/-- The number `τ`, moved towards zero by `s`. This is `sgn(τ) (|τ| - s)₊` if `s ≥ 0`. -/
def soft (τ s : ℝ) : ℝ := max (τ - s) 0 - max (-τ - s) 0

lemma soft_eq (τ : ℝ) {s : ℝ} (hs : 0 ≤ s) : soft τ s = SignType.sign τ * max (|τ| - s) 0 := by
  unfold soft
  rcases lt_trichotomy τ 0 with h | rfl | h
  · rw [max_eq_right (by linarith), sign_neg h, abs_of_neg h]; simp
  · simp
  · rw [max_eq_right (a := -τ - s) (by linarith), sign_pos h, abs_of_pos h]; simp

lemma soft_of_abs_le {τ s : ℝ} (h : |τ| ≤ s) : soft τ s = 0 := by
  have := abs_le.1 h
  rw [soft, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

lemma abs_soft_sub_le (τ : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |soft τ s - soft τ s'| ≤ |s - s'| := by
  unfold soft
  rcases le_total 0 τ with h | h
  · rw [max_eq_right (a := -τ - s) (by linarith), max_eq_right (a := -τ - s') (by linarith),
      sub_zero, sub_zero]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [abs_sub_comm]; congr 1; ring
  · rw [max_eq_right (a := τ - s) (by linarith), max_eq_right (a := τ - s') (by linarith), zero_sub,
      zero_sub, neg_sub_neg]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring

lemma continuous_soft : Continuous fun z : ℝ × ℝ ↦ soft z.1 z.2 := by unfold soft; fun_prop

/-- The market with two goods: `k_j = 0`, `A_j = [0,3]`, `κ = 1`, `b = 1/2` and `B = 3/2`. -/
def market : Market (Fin 2) where
  k _ := 0
  abar _ := 3
  κ := 1
  b := 1 / 2
  B := 3 / 2
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := by norm_num
  b_le_B := by norm_num
  le_abar _ := by norm_num

/-- The perturbation of inverse demand at the quantity `x`. -/
def bump (d τ x : ℝ) : ℝ := soft τ |x - 1 - d| / 2

lemma abs_bump_sub_le (d τ x x' : ℝ) : |bump d τ x - bump d τ x'| ≤ |x - x'| / 2 := by
  have h1 := abs_soft_sub_le τ (abs_nonneg (x - 1 - d)) (abs_nonneg (x' - 1 - d))
  have h2 : |(|x - 1 - d| - |x' - 1 - d|)| ≤ |x - x'| := by
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    congr 1; ring
  rw [bump, bump, ← sub_div, abs_div, abs_two]
  linarith

lemma continuous_bump (d : ℝ) : Continuous fun z : ℝ × ℝ ↦ bump d z.1 z.2 :=
  (continuous_soft.comp (continuous_fst.prodMk
    ((continuous_snd.sub continuous_const).sub continuous_const).abs)).div_const 2

/-- Inverse demand at positive quantities. -/
def inverse (d c τ x : ℝ) : ℝ := c + (1 - x) + bump d τ x

lemma continuous_inverse (d c τ : ℝ) : Continuous (inverse d c τ) := by
  unfold inverse bump soft; fun_prop

lemma inverse_sub (d c τ : ℝ) {x x' : ℝ} (h : x ≤ x') :
    1 / 2 * (x' - x) ≤ inverse d c τ x - inverse d c τ x' ∧
      inverse d c τ x - inverse d c τ x' ≤ 3 / 2 * (x' - x) := by
  have h1 := abs_le.1 (abs_bump_sub_le d τ x x')
  rw [abs_of_nonpos (sub_nonpos.2 h)] at h1
  unfold inverse
  constructor <;> linarith [h1.1, h1.2]

lemma inverse_one {d : ℝ} (hd : 0 ≤ d) (c : ℝ) {τ : ℝ} (hτ : |τ| ≤ d) : inverse d c τ 1 = c := by
  have h1 : bump d τ 1 = 0 := by
    rw [bump, soft_of_abs_le, zero_div]
    rwa [show (1 : ℝ) - 1 - d = -d by ring, abs_neg, abs_of_nonneg hd]
  rw [inverse, h1]; ring

/-- **Inverse demand (OA.10)**: `c + 1 - x + sgn(τ) (|τ| - |x - 1 - d|)₊ / 2`. -/
def curve (j : Fin 2) (d : ℝ) (hd : 0 ≤ d) (c τ : ℝ) (hc : 1 ≤ c ∧ c ≤ 3) (hτ : |τ| ≤ d) :
    DemandCurve (market.good j) where
  toFun x := if 0 < x then inverse d c τ x else 0
  eq_zero' x hx := ite_eq_right (not_lt.2 hx)
  cont' := (continuous_inverse d c τ).continuousOn.congr fun x hx ↦ ite_eq_left hx
  anti' x hx x' hx' h := by
    have h1 : 1 / 2 * (x' - x) ≤ _ := (inverse_sub d c τ h).1
    have h2 : inverse d c τ x' ≤ inverse d c τ x := by linarith
    exact (ite_eq_left (mem_Ioi.1 hx')).trans_le (h2.trans_eq (ite_eq_left (mem_Ioi.1 hx)).symm)
  one_mem' := by
    have h1 : (if (0 : ℝ) < 1 then inverse d c τ 1 else 0) = c :=
      (ite_eq_left one_pos).trans (inverse_one hd c hτ)
    rw [h1]
    exact ⟨(zero_add (1 : ℝ)).trans_le hc.1, hc.2⟩
  slope' x x' hx h _ _ := by
    have h1 := inverse_sub d c τ h.le
    have e : (if 0 < x then inverse d c τ x else 0) - (if 0 < x' then inverse d c τ x' else 0) =
        inverse d c τ x - inverse d c τ x' := by rw [ite_eq_left hx, ite_eq_left (hx.trans h)]
    rw [e]
    exact h1

section Curve

variable {j : Fin 2} {d : ℝ} {hd : 0 ≤ d} {c τ : ℝ} {hc : 1 ≤ c ∧ c ≤ 3} {hτ : |τ| ≤ d}

lemma curve_apply {x : ℝ} (hx : 0 < x) : curve j d hd c τ hc hτ x = c + (1 - x) + bump d τ x :=
  ite_eq_left hx

lemma clearing_curve : (curve j d hd c τ hc hτ).clearing = c :=
  (curve_apply one_pos).trans (inverse_one hd c hτ)

/-- Demand at the test price `c - d` is `1 + d + τ / 3`. So it shows `τ`. -/
lemma demand_test (hcd : 0 ≤ c - d) : (curve j d hd c τ hc hτ).demand (c - d) = 1 + d + τ / 3 := by
  have h := abs_le.1 hτ
  refine DemandCurve.demand_eq_of_apply _ (by linarith) ⟨hcd, ?_⟩ ?_
  · change c - d ≤ 3; linarith [hc.2]
  have h1 : (SignType.sign τ : ℝ) * |τ| = τ := sign_mul_abs τ
  have h2 : |τ / 3| = |τ| / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [curve_apply (by linarith), bump, soft_eq τ (abs_nonneg _),
    show 1 + d + τ / 3 - 1 - d = τ / 3 by ring, h2, max_eq_left (by linarith [abs_nonneg τ])]
  linear_combination (1 / 3 : ℝ) * h1

/-- Demand at the price `c - d + w` is `1 + d - w` if `|τ| ≤ w`. So it does not show `τ`. -/
lemma demand_above {w : ℝ} (hcd : 0 ≤ c - d) (hw : |τ| ≤ w) (hwd : w ≤ d) :
    (curve j d hd c τ hc hτ).demand (c - d + w) = 1 + d - w := by
  have hw0 : 0 ≤ w := (abs_nonneg τ).trans hw
  refine DemandCurve.demand_eq_of_apply _ (by linarith) ⟨?_, ?_⟩ ?_
  · change 0 ≤ c - d + w; linarith
  · change c - d + w ≤ 3; linarith [hc.2]
  rw [curve_apply (by linarith), bump, soft_of_abs_le]
  · ring
  · rwa [show 1 + d - w - 1 - d = -w by ring, abs_neg, abs_of_nonneg hw0]

end Curve

/-! ### Clearing prices -/

/-- The function `ℓ`: one up to `5/4`, zero from `3/2` on, and linear in between. -/
def ell (p : ℝ) : ℝ := max 0 (min 1 (6 - 4 * p))

lemma ell_of_le {p : ℝ} (h : p ≤ 5 / 4) : ell p = 1 := by
  rw [ell, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ell_of_ge {p : ℝ} (h : 3 / 2 ≤ p) : ell p = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

lemma ell_mem (p : ℝ) : 0 ≤ ell p ∧ ell p ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **Clearing prices (OA.9)** as a function of mean asks. The other good is `1 - j`. -/
def clear (d : ℝ) (p : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  min 2 (max 1 (p j + d * max (ell (p j)) (1 - ell (p (1 - j)))))

lemma clear_mem (d : ℝ) (p : Fin 2 → ℝ) (j : Fin 2) : 1 ≤ clear d p j ∧ clear d p j ≤ 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma continuous_clear (d : ℝ) (j : Fin 2) : Continuous fun p ↦ clear d p j := by
  unfold clear ell; fun_prop

/-- At a test price, the clearing price is higher by `d`. -/
lemma clear_test {d : ℝ} (hd : 0 ≤ d) (hd8 : d ≤ 1 / 8) {p : Fin 2 → ℝ} {j : Fin 2} (h1 : 1 ≤ p j)
    (h2 : p j ≤ 5 / 4) : clear d p j = p j + d := by
  have h3 : max 1 (1 - ell (p (1 - j))) = 1 := max_eq_left (by linarith [(ell_mem (p (1 - j))).1])
  rw [clear, ell_of_le h2, h3, mul_one, max_eq_right (by linarith), min_eq_right (by linarith)]

/-- While the other market posts a test price, all prices between `3/2` and `2` clear the market. -/
lemma clear_other (d : ℝ) {p : Fin 2 → ℝ} {j : Fin 2} (h1 : 3 / 2 ≤ p j) (h2 : p j ≤ 2)
    (h3 : p (1 - j) ≤ 5 / 4) : clear d p j = p j := by
  rw [clear, ell_of_ge h1, ell_of_le h3, sub_self, max_self, mul_zero, add_zero,
    max_eq_right (by linarith), min_eq_right h2]

/-- Near `(2,2)`, clearing prices are constant. -/
lemma clear_near {d : ℝ} (hd8 : d ≤ 1 / 8) {p : Fin 2 → ℝ} (h : ∀ j, 2 - d ≤ p j) (j : Fin 2) :
    clear d p j = 2 := by
  have h1 := h j
  have h2 := h (1 - j)
  rw [clear, ell_of_ge (by linarith), ell_of_ge (by linarith), sub_zero,
    max_eq_right zero_le_one, mul_one]
  exact min_eq_left (le_max_of_le_right (by linarith))

/-- **The only fixed point is `(2,2)`.** -/
lemma clear_eq_iff {d : ℝ} (hd : 0 < d) (hd8 : d ≤ 1 / 8) {p : Fin 2 → ℝ} :
    clear d p = p ↔ p = fun _ ↦ 2 := by
  constructor
  · intro h
    have key : ∀ j, p j < 2 → 3 / 2 ≤ p j ∧ p (1 - j) ≤ 5 / 4 := fun j hj ↦ by
      have h1 : clear d p j = p j := congrFun h j
      have h2 := (clear_mem d p j).1
      set m := max (ell (p j)) (1 - ell (p (1 - j))) with hm
      have h3 : p j + d * m ≤ p j := by
        rw [clear, ← hm] at h1
        rcases min_choice 2 (max 1 (p j + d * m)) with h4 | h4
        · rw [h4] at h1; linarith
        · rw [h4] at h1; exact (le_max_right _ _).trans_eq h1
      have h4 : m ≤ 0 := by nlinarith
      have h5 : ell (p j) ≤ 0 := (le_max_left _ _).trans h4
      have h6 : 1 - ell (p (1 - j)) ≤ 0 := (le_max_right _ _).trans h4
      constructor
      · by_contra h7
        push Not at h7
        have : 0 < ell (p j) := lt_max_of_lt_right (lt_min one_pos (by linarith))
        linarith
      · by_contra h7
        push Not at h7
        have : ell (p (1 - j)) < 1 := max_lt zero_lt_one ((min_le_right _ _).trans_lt (by linarith))
        linarith
    funext j
    have h1 : p j ≤ 2 := (congrFun h j).symm.trans_le (clear_mem d p j).2
    refine h1.antisymm (le_of_not_gt fun h2 ↦ ?_)
    have h3 := key j h2
    have h4 := key (1 - j) (by linarith [h3.2])
    linarith [h3.2, h4.1]
  · rintro rfl
    exact funext fun j ↦ clear_near hd8 (fun _ ↦ by linarith) j

/-! ### The economies -/

/-- A state consists of independent draws from the unit interval, one for each good and each `n`. -/
abbrev State : Type := Fin 2 × ℕ → unitInterval

/-- The draw `U_{jn}`, a number between minus one and one. -/
def draw (s : State) (j : Fin 2) (n : ℕ) : ℝ := 2 * (s (j, n) : ℝ) - 1

lemma abs_draw_le (s : State) (j : Fin 2) (n : ℕ) : |draw s j n| ≤ 1 := by
  have h := (s (j, n)).2
  unfold draw; rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- A number `d` as in the proof. -/
structure Admissible (d : ℝ) : Prop where
  pos : 0 < d
  le : d ≤ 1 / 8

variable {d : ℝ} (hd : Admissible d)

lemma clear_mem' (d : ℝ) (p : Fin 2 → ℝ) (j : Fin 2) : 1 ≤ clear d p j ∧ clear d p j ≤ 3 :=
  ⟨(clear_mem d _ j).1, (clear_mem d _ j).2.trans (by norm_num)⟩

include hd in
lemma abs_wiggle_draw_le (s : State) (j : Fin 2) (p : ℝ) : |wiggle d (draw s j) p| ≤ d :=
  abs_wiggle_le hd.pos.le (abs_draw_le s j) p

/-- The economies of Proposition OA.3. -/
def economy : Economy market State where
  v j P s :=
    curve j d hd.pos.le (clear d (market.means P) j) (wiggle d (draw s j) (market.means P j))
    (clear_mem' d _ j) (abs_wiggle_draw_le hd s j _)

lemma c_eq (j : Fin 2) (P : market.Posted) (s : State) :
    (economy hd).c j P s = clear d (market.means P) j :=
  clearing_curve (hd := hd.pos.le) (hc := clear_mem' d _ j) (hτ := abs_wiggle_draw_le hd s j _)

lemma cu_eq {p : Fin 2 → ℝ} (hp : p ∈ market.A) (s : State) : (economy hd).cu p s = clear d p :=
  funext fun j ↦ (c_eq hd j _ s).trans (by rw [Market.means_uni hp])

lemma mem_A {p : Fin 2 → ℝ} : p ∈ market.A ↔ ∀ j, 0 ≤ p j ∧ p j ≤ 3 := Iff.rfl

include hd in
lemma continuous_wiggle (j : Fin 2) : Continuous fun z : ℝ × State ↦ wiggle d (draw z.2 j) z.1 := by
  refine continuous_tsum (u := fun n ↦ d * (1 / 2) ^ n) (fun n ↦ ?_) (summable_bound d) fun n z ↦
    abs_term_le hd.pos.le (abs_draw_le z.2 j) z.1 n
  have h1 : Continuous fun z : ℝ × State ↦ draw z.2 j n :=
    (continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply (j, n)).comp continuous_snd))).sub continuous_const
  exact (continuous_const.mul h1).mul (continuous_tent.comp (by fun_prop))

/-- For fixed positive quantity, inverse demand varies continuously with the pair consisting of
the schedule and the state. -/
theorem continuous_v (j : Fin 2) {x : ℝ} (hx : 0 < x) :
    Continuous fun z : market.Posted × State ↦ (economy hd).v j z.1 z.2 x := by
  have h1 : Continuous fun z : market.Posted × State ↦ market.means z.1 :=
    Market.continuous_means.comp continuous_fst
  have h2 : Continuous fun z : market.Posted × State ↦ clear d (market.means z.1) j :=
    (continuous_clear d j).comp h1
  have h3 : Continuous fun z : market.Posted × State ↦ (market.means z.1 j, z.2) :=
    ((continuous_apply j).comp h1).prodMk continuous_snd
  have h4 : Continuous fun z : market.Posted × State ↦ wiggle d (draw z.2 j) (market.means z.1 j) :=
    Continuous.comp (g := fun z : ℝ × State ↦ wiggle d (draw z.2 j) z.1)
      (f := fun z : market.Posted × State ↦ (market.means z.1 j, z.2)) (continuous_wiggle hd j) h3
  have h5 : Continuous fun z : market.Posted × State ↦
      bump d (wiggle d (draw z.2 j) (market.means z.1 j)) x := by
    unfold bump soft; fun_prop
  have h6 : (fun z : market.Posted × State ↦ (economy hd).v j z.1 z.2 x) = fun z ↦
      clear d (market.means z.1) j + (1 - x) +
        bump d (wiggle d (draw z.2 j) (market.means z.1 j)) x :=
    funext fun z ↦ curve_apply (hd := hd.pos.le) (hc := clear_mem' d _ j)
      (hτ := abs_wiggle_draw_le hd z.2 j _) hx
  rw [h6]
  exact (h2.add continuous_const).add h5

lemma two_mem : (fun _ ↦ 2 : Fin 2 → ℝ) ∈ market.A := mem_A.2 fun _ ↦ by norm_num

/-- The competitive price vector is unique and independent of the state. -/
theorem W_eq (s : State) : (economy hd).W s = {fun _ ↦ 2} := by
  ext p
  rw [Economy.mem_W_iff, mem_singleton_iff, ← clear_eq_iff hd.pos hd.le]
  constructor
  · rintro ⟨h1, h2⟩; rwa [cu_eq hd h1] at h2
  · intro h
    have h1 : p ∈ market.A := by rw [(clear_eq_iff hd.pos hd.le).1 h]; exact two_mem
    exact ⟨h1, (cu_eq hd h1 s).trans h⟩

/-- This equilibrium is regular. -/
theorem isRegular (s : State) : (economy hd).IsRegular s fun _ ↦ 2 := by
  have hd0 := hd.pos
  have hd8 := hd.le
  set N : Set (Fin 2 → ℝ) := univ.pi fun _ ↦ Ioo (2 - d) 3 with hN
  have hNo : IsOpen N := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hNA : N ⊆ market.A := fun p hp ↦ mem_A.2 fun j ↦
    ⟨by linarith [(hp j (mem_univ j)).1], (hp j (mem_univ j)).2.le⟩
  have h2N : (fun _ ↦ 2 : Fin 2 → ℝ) ∈ N := fun _ _ ↦ ⟨by linarith, by norm_num⟩
  refine ⟨by rw [W_eq]; rfl, mem_interior.2 ⟨N, hNA, hNo, h2N⟩, N, hNo, h2N, hNA, fun _ _ ↦ 2,
    contDiffOn_const, rfl, ⟨ContinuousLinearEquiv.neg ℝ, ?_⟩, fun p hp _ ↦ ?_⟩
  · ext v j; simp
  · rw [cu_eq hd (hNA hp)]
    exact funext fun j ↦ clear_near hd8 (fun l ↦ (hp l (mem_univ l)).1.le) j

end QueueInformation

end PostedPrices
