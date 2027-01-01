/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.DiffusePrior
public import CompetitiveEquilibriumStability.DiffusePriors.ThreeGoods
public import CompetitiveEquilibriumStability.DiffusePriors.WideRange
public import CompetitiveEquilibriumStability.Textbook.Adjustment

/-!
# Local stability in the examples with persistent errors

In the examples in which optimal learning leads to persistent pricing errors, the unique equilibrium
is asymptotically stable if firms clear each market at last period's demand. This is the last remark
of Section 6 and, for the example with two goods in Online Appendix OA.5.2, a corresponding remark.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- An equilibrium is asymptotically stable for the adjustment process if the derivative of clearing
prices there has no eigenvector for a complex number of modulus one or more. -/
lemma isAsymptoticallyStableAt_of_hasFDerivAt {J : Type*} [Fintype J] [DecidableEq J] {M : Market J}
    {Θ : Type*} (E : Economy M Θ) {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ) {D : (J → ℝ) →L[ℝ] (J → ℝ)}
    (hD : HasFDerivAt (fun p ↦ E.cu p θ) D p)
    (h : ∀ (μ : ℂ) (x : J → ℂ), cmap D x = μ • x → 1 ≤ ‖μ‖ → x = 0) :
    IsAsymptoticallyStableAt (fun p ↦ E.cu p θ) p := by
  refine E.isAsymptoticallyStableAt_adjustment hp hD.differentiableAt fun μ hμ ↦ ?_
  rw [hD.fderiv, ← spectrum_cmap, mem_spectrum_iff] at hμ
  obtain ⟨x, hx, h1⟩ := hμ
  by_contra hcon
  exact hx (h μ x h1 (not_lt.1 hcon))

/-- A complex vector is the sum of its real part and `i` times its imaginary part. -/
lemma cmap_apply {J : Type*} [Fintype J] [DecidableEq J] (D : (J → ℝ) →L[ℝ] (J → ℝ)) (x : J → ℂ) :
    cmap D x = cvec (D fun j ↦ (x j).re) + Complex.I • cvec (D fun j ↦ (x j).im) := by
  have h : x = cvec (fun j ↦ (x j).re) + Complex.I • cvec (fun j ↦ (x j).im) := by
    funext j
    simp only [cvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im (x j)).symm
  conv_lhs => rw [h]
  rw [map_add, map_smul, cmap_cvec, cmap_cvec]

namespace WideRange

/-- In the example of Online Appendix OA.5.2, the equilibrium is asymptotically stable. -/
theorem isAsymptoticallyStableAt (s : State) :
    IsAsymptoticallyStableAt (fun p ↦ economy.cu p s) ![15 / 4, 15 / 4] := by
  refine isAsymptoticallyStableAt_of_hasFDerivAt economy (by rw [W_eq]; exact mem_singleton _)
    (hasFDerivAt_cu s) fun μ x h hμ ↦ ?_
  have h0 : μ • x = 0 := by
    rw [← h, cmap_apply]; funext j; simp [cvec]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · rw [h1, norm_zero] at hμ; linarith
  · exact h1

end WideRange

namespace ThreeGoods

variable {S : Type*} {val : S → ℝ} {hval : TwoGoods.Unit01 val}

/-- In the economies of Proposition 2(iii), the equilibrium is asymptotically stable. -/
theorem isAsymptoticallyStableAt (s : S) (hs : val s ≠ 0) :
    IsAsymptoticallyStableAt (fun p ↦ (economy hval).cu p s) ![1, 3 / 2, 3 / 2] := by
  have hpW : (![1, 3 / 2, 3 / 2] : Fin 3 → ℝ) ∈ (economy hval).W s := by
    rw [W_eq, ite_eq_right hs]; exact mem_singleton _
  have hint := (isRegular (hval := hval) s).2.1
  rw [ite_eq_right hs] at hint
  have hD : HasFDerivAt (fun p ↦ (economy hval).cu p s) (deriv (val s)) ![1, 3 / 2, 3 / 2] := by
    refine (hasFDerivAt_smooth (val s)).congr_of_eventuallyEq ?_
    filter_upwards [clear_eq_smooth hs, isOpen_interior.mem_nhds hint] with q hq hqA
    rw [cu_eq (interior_subset hqA), hq]
  refine isAsymptoticallyStableAt_of_hasFDerivAt (economy hval) hpW hD fun μ x h hμ ↦ ?_
  have hθ : val s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (hval s).1 (Ne.symm hs), (hval s).2⟩
  generalize val s = θ at h hθ
  have hd : ∀ v : Fin 3 → ℝ, deriv θ v = ![0, (1 - θ / 2) * v 2, (1 - θ / 2) * v 1] := by
    intro v; funext j; revert j
    exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
  rw [cmap_apply, hd, hd] at h
  set c : ℝ := 1 - θ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith [hθ.2]
  have hc1 : c < 1 := by rw [hc]; linarith [hθ.1]
  have e0 : 0 = μ * x 0 := by have := congrFun h 0; simpa [cvec] using this
  have e1 : (c : ℂ) * x 2 = μ * x 1 := by
    have : (c : ℂ) * (x 2).re + Complex.I * (c * (x 2).im) = μ * x 1 := by
      simpa [cvec] using congrFun h 1
    rw [← this]
    conv_lhs => rw [← Complex.re_add_im (x 2)]
    ring
  have e2 : (c : ℂ) * x 1 = μ * x 2 := by
    have : (c : ℂ) * (x 1).re + Complex.I * (c * (x 1).im) = μ * x 2 := by
      simpa [cvec] using congrFun h 2
    rw [← this]
    conv_lhs => rw [← Complex.re_add_im (x 1)]
    ring
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; linarith
  have n1 := congrArg norm e1
  have n2 := congrArg norm e2
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at n1 n2
  have a1 := norm_nonneg (x 1)
  have a2 := norm_nonneg (x 2)
  have b1 : ‖x 1‖ ≤ ‖μ‖ * ‖x 1‖ := le_mul_of_one_le_left a1 hμ
  have b2 : ‖x 2‖ ≤ ‖μ‖ * ‖x 2‖ := le_mul_of_one_le_left a2 hμ
  have z1 : ‖x 1‖ + ‖x 2‖ ≤ 0 := by nlinarith
  funext j
  revert j
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact (mul_eq_zero.1 e0.symm).resolve_left hμ0
  · exact norm_eq_zero.1 (by change ‖x 1‖ = 0; linarith)
  · exact norm_eq_zero.1 (by change ‖x 2‖ = 0; linarith)

/-- The derivative of clearing prices at the equilibrium has eigenvalues `0` and `±(1 - θ/2)`, with
eigenvectors `(1,0,0)` and `(0,1,±1)`. These three vectors form a basis, so there are no others. -/
theorem eigenvalues (θ : ℝ) :
    deriv θ ![1, 0, 0] = (0 : ℝ) • ![1, 0, 0] ∧
      deriv θ ![0, 1, 1] = (1 - θ / 2) • ![0, 1, 1] ∧
      deriv θ ![0, 1, -1] = (-(1 - θ / 2)) • ![0, 1, -1] := by
  have hd : ∀ v : Fin 3 → ℝ, deriv θ v = ![0, (1 - θ / 2) * v 2, (1 - θ / 2) * v 1] := by
    intro v; funext j; revert j
    exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [hd] <;> funext j <;> fin_cases j <;> simp

end ThreeGoods

namespace TwoGoods

variable {S : Type*} {val : S → ℝ} {hval : Unit01 val}

/-- The derivative of clearing prices at the equilibrium `(1, 3/2)` in the economies of Proposition
2: it is diagonal with entries `0` and `1 - u/2`. -/
def deriv (u : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![0,
    (1 - u / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]

lemma deriv_apply (u : ℝ) (v : Fin 2 → ℝ) : deriv u v = ![0, (1 - u / 2) * v 1] := by
  funext j; revert j
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- `Dc` at the equilibrium `(1, 3/2)`. Hence the derivative of `c(p) - p` is diagonal with entries
`-1` and `-u/2`, as the proof of Proposition 2 says. -/
theorem hasFDerivAt_cu (s : S) (h0 : val s ≠ 0) :
    HasFDerivAt (fun p ↦ (economy hval).cu p s) (deriv (val s)) ![1, 3 / 2] := by
  have hpW : (![1, 3 / 2] : Fin 2 → ℝ) ∈ (economy hval).W s := by
    rw [W_eq, ite_eq_right h0]; exact mem_singleton _
  have hint : (![1, 3 / 2] : Fin 2 → ℝ) ∈ interior market.A := by
    have := (isRegular (hval := hval) s).2.1
    rwa [ite_eq_right h0] at this
  have p0 : (![1, 3 / 2] : Fin 2 → ℝ) 0 = 1 := rfl
  have p1 : (![1, 3 / 2] : Fin 2 → ℝ) 1 = 3 / 2 := rfl
  generalize (![1, 3 / 2] : Fin 2 → ℝ) = p at *
  set u := val s with hu
  have d1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1) (ContinuousLinearMap.proj (R := ℝ) 1) p :=
    hasFDerivAt_apply 1 p
  have d0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0) (ContinuousLinearMap.proj (R := ℝ) 0) p :=
    hasFDerivAt_apply 0 p
  have dh : HasFDerivAt (fun q : Fin 2 → ℝ ↦ excess (q 1) ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p := by
    have := (hasDerivAt_excess_sq (p 1)).comp_hasFDerivAt p d1
    rw [p1, excess_of_le le_rfl, mul_zero, zero_smul] at this
    exact this
  have dsq : HasFDerivAt (fun q : Fin 2 → ℝ ↦ (q 0 - 1) ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (p 0 - 1)) (p 0) := by
      convert ((hasDerivAt_id' (p 0)).sub_const (1 : ℝ)).fun_pow 2 using 1
      simp
    have := h1.comp_hasFDerivAt p d0
    rw [p0, sub_self, mul_zero, zero_smul] at this
    exact this
  have dw : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 + u * (3 / 2 - q 1) * (2 - q 1))
      ((1 - u / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z + u * (3 / 2 - z) * (2 - z)) (1 - u / 2) (p 1) := by
      have h2 :=
        (hasDerivAt_id' (p 1)).fun_add ((((hasDerivAt_id' (p 1)).const_sub (3 / 2)).const_mul
        u).fun_mul ((hasDerivAt_id' (p 1)).const_sub 2))
      convert h2 using 1
      rw [p1]; ring
    exact h1.comp_hasFDerivAt p d1
  have hL : HasFDerivAt (fun q : Fin 2 → ℝ ↦ (![1 + 2 * excess (q 1) ^ 2,
      q 1 + u * (3 / 2 - q 1) * (2 - q 1) - (q 0 - 1) ^ 2 * excess (q 1) ^ 2] : Fin 2 → ℝ))
      (deriv u) p := by
    rw [hasFDerivAt_pi']
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h3 := (dh.const_mul 2).const_add 1
      rw [smul_zero] at h3
      exact h3
    · have h3 := dw.fun_sub (dsq.fun_mul dh)
      rw [smul_zero, smul_zero, add_zero, sub_zero] at h3
      exact h3
  refine hL.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ q in 𝓝 p, 1 < q 1 :=
    (continuous_apply 1).continuousAt.eventually_const_lt (by change 1 < p 1; rw [p1]; norm_num)
  filter_upwards [h1, isOpen_interior.mem_nhds hint] with q hq hqA
  rw [cu_eq (interior_subset hqA)]
  simp only [clear, ← hu, h0, ite_false, max_eq_right hq.le]

/-- **The equilibrium in the economies of Proposition 2 is asymptotically stable** if firms clear
each market at last period's demand, although errors persist in a Nash equilibrium. -/
theorem isAsymptoticallyStableAt (s : S) (h0 : val s ≠ 0) :
    IsAsymptoticallyStableAt (fun p ↦ (economy hval).cu p s) ![1, 3 / 2] := by
  refine isAsymptoticallyStableAt_of_hasFDerivAt (economy hval)
    (by rw [W_eq, ite_eq_right h0]; exact mem_singleton _) (hasFDerivAt_cu s h0) fun μ x h hμ ↦ ?_
  rw [cmap_apply, deriv_apply, deriv_apply] at h
  obtain ⟨hu0, hu1⟩ := hval s
  have hu0 : 0 < val s := lt_of_le_of_ne hu0 (Ne.symm h0)
  set c : ℝ := 1 - val s / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have e0 : 0 = μ * x 0 := by have := congrFun h 0; simpa [cvec] using this
  have e1 : (c : ℂ) * x 1 = μ * x 1 := by
    have : (c : ℂ) * (x 1).re + Complex.I * (c * (x 1).im) = μ * x 1 := by
      simpa [cvec] using congrFun h 1
    rw [← this]
    conv_lhs => rw [← Complex.re_add_im (x 1)]
    ring
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; linarith
  funext j
  revert j
  refine Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 e0.symm).resolve_left hμ0, ?_⟩
  by_contra hx
  have h2 := mul_right_cancel₀ hx e1
  rw [← h2, Complex.norm_real, Real.norm_of_nonneg hc0.le] at hμ
  linarith

end TwoGoods

end PostedPrices
