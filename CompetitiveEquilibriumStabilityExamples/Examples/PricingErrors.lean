/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.PSeries
public import PostedPrices.Models.MeanMarket

/-!
# Pricing errors and the distance to equilibrium

The pricing error `Γ(P, θ)` measures how far asks are from the prices that would clear each market
at the posted prices `P`. This is not the distance to the set of equilibria, because clearing prices
move with posted prices. This file formalizes the comparison in Section 2.3 of the paper and its
footnote.

* `CubicGood.Γ_eq` computes the error as `|p - 1|³/4` for the clearing map
  `p ↦ p - (p - 1)³/4` on `[0,2]`. Its unique fixed point is `1`.
* `CubicGood.summable_Γ_not_summable_dist` gives a sequence with summable errors
  and nonsummable distances to the competitive price.
* `Economy.exists_dist_le_Γ`: the footnote. If clearing prices are Lipschitz and the derivative of
  `c(p) - p` is injective at every equilibrium, the error and distance have the same order.
  `Economy.exists_dist_le_Γ_of_contDiffAt` has the hypotheses of the paper.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-! ### The example -/

namespace CubicGood

/-- One good with asks in `[0,2]`, `k = 0`, `κ = 1/4` and `b = B = 1`. -/
def market : Market Unit where
  k _ := 0
  abar _ := 2
  κ := 1 / 4
  b := 1
  B := 1
  k_nonneg _ := le_rfl
  κ_pos := by norm_num
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar _ := by norm_num

/-- The clearing price `p - (p - 1)³/4`. -/
def clear (p : Unit → ℝ) (_ : Unit) (_ : Unit) : ℝ := p () - (p () - 1) ^ 3 / 4

lemma feasible : market.Feasible clear := by
  intro p hp θ j
  obtain ⟨h0, h2⟩ := hp ()
  change 0 ≤ p () at h0
  change p () ≤ 2 at h2
  change 0 + 1 / 4 ≤ p () - (p () - 1) ^ 3 / 4 ∧ p () - (p () - 1) ^ 3 / 4 ≤ 2
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) h0]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

/-- The economy with these clearing prices, where `p` is the mean ask. -/
def economy : Economy market Unit := meanEconomy market clear feasible

/-- The only equilibrium is `1`. -/
theorem W_eq : economy.W () = {fun _ ↦ 1} := by
  ext p
  rw [economy, mem_W_meanEconomy, mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have h1 : p () - (p () - 1) ^ 3 / 4 = p () := congrFun h ()
    have h2 : (p () - 1) ^ 3 = 0 := by linarith
    funext j
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h2
    change p () = 1
    linarith
  · rintro rfl
    refine ⟨fun _ ↦ ⟨zero_le_one, one_le_two⟩, funext fun _ ↦ ?_⟩
    simp [clear]

lemma mem_A {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 2) : (fun _ ↦ p) ∈ market.A := fun _ ↦ hp

/-- The pricing error at the uniform price `p` is `|p - 1|³/4`. -/
theorem Γ_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 2) :
    economy.Γ (market.uni fun _ ↦ p) () = |p - 1| ^ 3 / 4 := by
  rw [Economy.Γ_uni _ (mem_A hp)]
  simp only [Finset.univ_unique, Finset.sum_singleton, economy, cu_meanEconomy (mem_A hp), clear]
  rw [show p - (p - (p - 1) ^ 3 / 4) = (p - 1) ^ 3 / 4 by ring, abs_div, abs_pow]
  norm_num

/-- **Summable error with nonsummable distance.** The competitive price is one. Along the path `1
+ 1/(t+1)` the distance decays harmonically while the pricing error decays cubically. -/
theorem summable_Γ_not_summable_dist :
    (∀ t : ℕ, (fun _ ↦ 1 + 1 / ((t : ℝ) + 1)) ∈ market.A) ∧
      Summable (fun t : ℕ ↦ economy.Γ (market.uni fun _ ↦ 1 + 1 / ((t : ℝ) + 1)) ()) ∧
      ¬ Summable (fun t : ℕ ↦ |(1 + 1 / ((t : ℝ) + 1)) - 1|) := by
  have h0 : ∀ t : ℕ, 0 < 1 / ((t : ℝ) + 1) := fun t ↦ by positivity
  have h1 : ∀ t : ℕ, 1 / ((t : ℝ) + 1) ≤ 1 := fun t ↦
    (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hm : ∀ t : ℕ, 1 + 1 / ((t : ℝ) + 1) ∈ Icc (0 : ℝ) 2 := fun t ↦
    ⟨by linarith [h0 t], by linarith [h1 t]⟩
  refine ⟨fun t ↦ mem_A (hm t), ?_, ?_⟩
  · have h2 : Summable fun t : ℕ ↦ (1 / ((t : ℝ) + 1) ^ 3) / 4 := by
      refine Summable.div_const ?_ 4
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
      simpa using this
    refine h2.congr fun t ↦ ?_
    rw [Γ_eq (hm t), add_sub_cancel_left, abs_of_pos (h0 t), div_pow, one_pow]
  · have h2 : (fun t : ℕ ↦ |(1 + 1 / ((t : ℝ) + 1)) - 1|) = fun t : ℕ ↦ 1 / ((t : ℝ) + 1) :=
      funext fun t ↦ by rw [add_sub_cancel_left, abs_of_pos (h0 t)]
    rw [h2]
    intro h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using h

end CubicGood

/-! ### When the error and distance have the same order -/

/-- A map whose derivative at a zero `p` is injective is at least of the order of the distance to
`p` near `p`. -/
lemma exists_mul_norm_le_of_injective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {D : V →L[ℝ] W}
    {s : Set V} {p : V} (hf : f p = 0) (hD : HasFDerivWithinAt f D s p)
    (hinj : Function.Injective D) : ∃ c > 0, ∀ᶠ q in 𝓝[s] p, c * ‖q - p‖ ≤ ‖f q‖ := by
  obtain ⟨K, hK, hanti⟩ := (D : V →ₗ[ℝ] W).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  have h1 := hD.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  filter_upwards [h1] with q hq
  rw [hf, sub_zero] at hq
  have h2 : ‖q - p‖ ≤ K * ‖D (q - p)‖ := by
    have := hanti.le_mul_dist (q - p) 0
    simpa using this
  have h3 : ‖D (q - p)‖ ≤ ‖f q‖ + ‖f q - D (q - p)‖ := by
    have := norm_sub_le (f q) (f q - D (q - p))
    rwa [sub_sub_cancel] at this
  have h4 : 1 / (2 * K) * ‖q - p‖ = ‖q - p‖ / (2 * K) := by ring
  have h5 : ‖q - p‖ / K ≤ ‖D (q - p)‖ := (div_le_iff₀' hK').2 h2
  have h6 : ‖q - p‖ / K = 2 * (‖q - p‖ / (2 * K)) := by field_simp
  rw [h4] at hq ⊢
  linarith

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} (E : Economy M Θ) {θ : Θ}

/-- The distance of uniform prices to the set of equilibria is of the order of `c(p) - p`. -/
lemma exists_infDist_le_residual (hne : (E.W θ).Nonempty)
    (hc : ContinuousOn (fun p ↦ E.cu p θ) M.A)
    (hD : ∀ p ∈ E.W θ, ∃ D : (J → ℝ) →L[ℝ] (J → ℝ),
      HasFDerivWithinAt (fun p ↦ E.cu p θ - p) D M.A p ∧ Function.Injective D) :
    ∃ C > 0, ∀ p ∈ M.A, Metric.infDist p (E.W θ) ≤ C * ‖E.cu p θ - p‖ := by
  by_contra hcon
  push Not at hcon
  -- a sequence of prices for which no constant works
  choose q hqA hq using fun n : ℕ ↦ hcon ((n : ℝ) + 1) (by positivity)
  obtain ⟨p, hpA, φ, hφ, hlim⟩ := M.isCompact_A.tendsto_subseq hqA
  have hlimA : Tendsto (q ∘ φ) atTop (𝓝[M.A] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ hqA _⟩
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨R, hR⟩ := M.isCompact_A.isBounded.exists_norm_le
  -- residuals converge to zero
  have hbound : ∀ n, ‖E.cu (q (φ n)) θ - q (φ n)‖ ≤ (2 * R) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have h1 := hq (φ n)
    have h2 : Metric.infDist (q (φ n)) (E.W θ) ≤ 2 * R := by
      refine (Metric.infDist_le_dist_of_mem hw₀).trans ?_
      rw [dist_eq_norm]
      linarith [norm_sub_le (q (φ n)) w₀, hR _ (hqA (φ n)), hR _ hw₀.1]
    have h3 : (n : ℝ) + 1 ≤ φ n + 1 := by
      have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
      linarith
    have h4 : ((n : ℝ) + 1) * ‖E.cu (q (φ n)) θ - q (φ n)‖ ≤ 2 * R :=
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (h1.le.trans h2)
    rw [mul_one_div, le_div_iff₀' (by positivity)]
    exact h4
  have hzero : Tendsto (fun n ↦ ‖E.cu (q (φ n)) θ - q (φ n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) hbound ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * R)
    rwa [mul_zero] at this
  -- hence the limit is an equilibrium
  have hpW : p ∈ E.W θ := by
    refine E.mem_W_iff.2 ⟨hpA, ?_⟩
    have h1 : Tendsto (fun n ↦ ‖E.cu (q (φ n)) θ - q (φ n)‖) atTop (𝓝 ‖E.cu p θ - p‖) :=
      (((hc p hpA).tendsto.comp hlimA).sub hlim).norm
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h1 hzero))
  -- near it, residuals are of the order of the distance
  obtain ⟨D, hDp, hinj⟩ := hD p hpW
  obtain ⟨c, hc0, hev⟩ := exists_mul_norm_le_of_injective
    (f := fun p ↦ E.cu p θ - p) (sub_eq_zero.2 (E.mem_W_iff.1 hpW).2) hDp hinj
  obtain ⟨n, hn1, hn2⟩ := ((hlimA.eventually hev).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / c))).exists
  have h1 := hq (φ n)
  have h2 : Metric.infDist (q (φ n)) (E.W θ) ≤ ‖q (φ n) - p‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpW
  have h3 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  have h4 : 1 / c ≤ (φ n : ℝ) + 1 := by linarith
  have h5 : 1 / c * ‖E.cu (q (φ n)) θ - q (φ n)‖ < ‖q (φ n) - p‖ :=
    (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans_lt (h1.trans_le h2)
  have h6 : 1 / c * (c * ‖q (φ n) - p‖) ≤ 1 / c * ‖E.cu (q (φ n)) θ - q (φ n)‖ :=
    mul_le_mul_of_nonneg_left hn1 (by positivity)
  rw [← mul_assoc, one_div_mul_cancel hc0.ne', one_mul] at h6
  linarith

/-- **The footnote in Section 2.3**. Suppose that clearing prices are Lipschitz functions of posted
prices and that the derivative of `c(p) - p` is injective at every equilibrium. Then the pricing
error and the distance to the set of equilibria are of the same order. The derivative is the one
within `A`. If the equilibrium lies in the interior of `A`, it is the usual one, and injectivity
means that `D_p c - I` is invertible. -/
theorem exists_dist_le_Γ {L : NNReal} (hL : ∀ j, LipschitzWith L fun P ↦ E.c j P θ)
    (hD : ∀ p ∈ E.W θ, ∃ D : (J → ℝ) →L[ℝ] (J → ℝ),
      HasFDerivWithinAt (fun p ↦ E.cu p θ - p) D M.A p ∧ Function.Injective D) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ P : M.Posted,
      E.Γ P θ ≤ C₁ * Metric.infDist P (M.uni '' E.W θ) ∧
        Metric.infDist P (M.uni '' E.W θ) ≤ C₂ * E.Γ P θ := by
  have hcont : E.ContinuousClearing θ := fun j ↦ (hL j).continuous
  have hne : (E.W θ).Nonempty := hcont.nonempty_W
  have hcu : ContinuousOn (fun p ↦ E.cu p θ) M.A := hcont.continuous_cu.continuousOn
  obtain ⟨C, hC, hres⟩ := E.exists_infDist_le_residual hne hcu hD
  have hunif : ∀ {j : J} {y y' : ℝ} (hy : y ∈ (M.good j).A) (hy' : y' ∈ (M.good j).A),
      dist (PostedPrice.uniform y hy) (PostedPrice.uniform y' hy') = |y - y'| := fun hy hy' ↦
    PostedPrice.dist_uniform hy hy'
  have hdistuni : ∀ p ∈ M.A, ∀ p' ∈ M.A, dist (M.uni p) (M.uni p') = dist p p' := by
    intro p hp p' hp'
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_)
      ((dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_)
    · rw [M.uni_apply (hp j), M.uni_apply (hp' j), hunif, ← Real.dist_eq]
      exact dist_le_pi_dist p p' j
    · have := dist_le_pi_dist (M.uni p) (M.uni p') j
      rwa [M.uni_apply (hp j), M.uni_apply (hp' j), hunif, ← Real.dist_eq] at this
  refine ⟨Fintype.card J * (1 + L) + 1, by positivity, 1 + C * L, by positivity, fun P ↦ ⟨?_, ?_⟩⟩
  · -- the pricing error is Lipschitz and vanishes at equilibria
    have hne' : (M.uni '' E.W θ).Nonempty := hne.image _
    have hbd : ∀ P' ∈ M.uni '' E.W θ, E.Γ P θ ≤ Fintype.card J * (1 + L) * dist P P' := by
      rintro _ ⟨w, hw, rfl⟩
      rw [E.Γ_eq_sum_dist]
      have h1 : ∀ j, dist (P j) (PostedPrice.uniform (E.c j P θ) (E.c_mem_A j P θ)) ≤
          (1 + L) * dist P (M.uni w) := fun j ↦ by
        refine (dist_triangle _ (M.uni w j) _).trans ?_
        have h2 := dist_le_pi_dist P (M.uni w) j
        have h3 : dist (M.uni w j) (PostedPrice.uniform (E.c j P θ) (E.c_mem_A j P θ)) ≤
            L * dist P (M.uni w) := by
          rw [M.uni_apply (hw.1 j), hunif]
          have h4 := (hL j).dist_le_mul P (M.uni w)
          rw [Real.dist_eq, hw.2 j, abs_sub_comm] at h4
          exact h4
        linarith
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ h1 j).trans_eq ?_
      rw [nsmul_eq_mul, Finset.card_univ]; ring
    have h0 : 0 ≤ Metric.infDist P (M.uni '' E.W θ) := Metric.infDist_nonneg
    have hK0 : (0 : ℝ) ≤ Fintype.card J * (1 + L) := by positivity
    have h5 : E.Γ P θ ≤ Fintype.card J * (1 + L) * Metric.infDist P (M.uni '' E.W θ) := by
      rcases hK0.eq_or_lt with h6 | h6
      · obtain ⟨P', hP'⟩ := hne'
        have := hbd P' hP'
        rw [← h6, zero_mul] at this ⊢
        exact this
      · rw [← div_le_iff₀' h6]
        exact (Metric.le_infDist hne').2 fun P' hP' ↦ (div_le_iff₀' h6).2 (hbd P' hP')
    linarith
  · -- the clearing prices are close to `P` and almost an equilibrium
    set p : J → ℝ := fun j ↦ E.c j P θ with hp
    have hpA : p ∈ M.A := fun j ↦ E.c_mem_A j P θ
    have h1 : dist P (M.uni p) ≤ E.Γ P θ := by
      refine (M.dist_le_sum P (M.uni p)).1.trans_eq ?_
      rw [E.Γ_eq_sum_dist]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [M.uni_apply (hpA j)]
    have h2 : ‖E.cu p θ - p‖ ≤ L * dist P (M.uni p) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
      have := (hL j).dist_le_mul (M.uni p) P
      rwa [dist_comm (M.uni p), Real.dist_eq] at this
    have h3 := hres p hpA
    have h4 : Metric.infDist (M.uni p) (M.uni '' E.W θ) ≤ Metric.infDist p (E.W θ) := by
      refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
      rw [← hdistuni p hpA w hw.1]
      exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hw)
    have h5 : Metric.infDist P (M.uni '' E.W θ) ≤
        Metric.infDist (M.uni p) (M.uni '' E.W θ) + dist P (M.uni p) :=
      Metric.infDist_le_infDist_add_dist
    have h6 : C * ‖E.cu p θ - p‖ ≤ C * (L * E.Γ P θ) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 L.2)) hC.le
    calc Metric.infDist P (M.uni '' E.W θ) ≤ C * (L * E.Γ P θ) + E.Γ P θ := by linarith
      _ = (1 + C * L) * E.Γ P θ := by ring

/-- The footnote in the words of the paper: clearing prices are Lipschitz, every equilibrium is
interior, clearing prices are continuously differentiable near it at uniform prices, and `D_p c - I`
is invertible there. -/
theorem exists_dist_le_Γ_of_contDiffAt {L : NNReal} (hL : ∀ j, LipschitzWith L fun P ↦ E.c j P θ)
    (hW : ∀ p ∈ E.W θ, p ∈ interior M.A ∧ ContDiffAt ℝ 1 (fun p ↦ E.cu p θ) p ∧
      ∃ D : (J → ℝ) ≃L[ℝ] (J → ℝ), (D : (J → ℝ) →L[ℝ] (J → ℝ)) =
        fderiv ℝ (fun p ↦ E.cu p θ) p - ContinuousLinearMap.id ℝ (J → ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ P : M.Posted,
      E.Γ P θ ≤ C₁ * Metric.infDist P (M.uni '' E.W θ) ∧
        Metric.infDist P (M.uni '' E.W θ) ≤ C₂ * E.Γ P θ := by
  refine E.exists_dist_le_Γ hL fun p hp ↦ ?_
  obtain ⟨-, hc, D, hD⟩ := hW p hp
  refine ⟨D, ?_, D.injective⟩
  rw [hD]
  exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.sub (hasFDerivAt_id p)).hasFDerivWithinAt

end Economy

end PostedPrices
