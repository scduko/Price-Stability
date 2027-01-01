/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Recovery.Rules
public import PostedPrices.Models.Linear

/-!
# The example of Figure 1: two substitutes

There are two goods with `A_j = [0,2]`, `b = B = 1` and `κ = 1/2`. The clearing prices are
`c₁ = (1 + p₂)/2` and `c₂ = (1 + p₁)/2`, where the mean asks replace the prices if asks are
dispersed.

* `TwoSubstitutes.W_eq`: the only equilibrium is `(1,1)`;
* `TwoSubstitutes.excessDemand_iff`: there is excess demand for both goods in the open cone
  `p₁ < (1 + p₂)/2`, `p₂ < (1 + p₁)/2`, which has `(1,1)` as its tip. If firms see only prices and
  sales and prices have settled at a point in the cone, switching to this economy preserves every
  ask (`TwoSubstitutes.stays`);
* `TwoSubstitutes.eigenvalues`: near `(1,1)`, excess demand is linear in prices, with the
  eigenvalues `-1/2` and `-3/2`;
* `TwoSubstitutes.tendsto_of_ode`: under continuous adjustment `ṗ = Z(p)`, prices return to `(1,1)`
  from everywhere in `A`, exponentially fast.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace TwoSubstitutes

/-- Two goods with asks in `[0,2]`, `k = 0`, `κ = 1/2` and `b = B = 1`. -/
def market : Market (Fin 2) where
  k _ := 0
  abar _ := 2
  κ := 1 / 2
  b := 1
  B := 1
  k_nonneg _ := le_rfl
  κ_pos := by norm_num
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar _ := by norm_num

/-- The other good. -/
def other (j : Fin 2) : Fin 2 := 1 - j

@[simp] lemma other_zero : other 0 = 1 := rfl
@[simp] lemma other_one : other 1 = 0 := rfl

/-- The clearing prices. -/
def clear (p : Fin 2 → ℝ) (_ : Unit) (j : Fin 2) : ℝ := (1 + p (other j)) / 2

lemma clear_mem {p : Fin 2 → ℝ} (hp : p ∈ market.A) (j : Fin 2) :
    (1 + p (other j)) / 2 ∈ Icc ((market.good j).k + (market.good j).κ) (market.good j).abar := by
  obtain ⟨h0, h2⟩ := hp (other j)
  change 0 ≤ p (other j) at h0
  change p (other j) ≤ 2 at h2
  change 0 + 1 / 2 ≤ (1 + p (other j)) / 2 ∧ (1 + p (other j)) / 2 ≤ 2
  constructor <;> linarith

lemma feasible : market.Feasible clear := fun _ hp (_ : Unit) j ↦ clear_mem hp j

/-- The economy. -/
def economy : Economy market Unit := meanEconomy market clear feasible

variable {p : Fin 2 → ℝ}

lemma mem_A_iff : p ∈ market.A ↔ ∀ j, 0 ≤ p j ∧ p j ≤ 2 := Iff.rfl

lemma cu_eq (hp : p ∈ market.A) (j : Fin 2) : economy.cu p () j = (1 + p (other j)) / 2 :=
  congrFun (cu_meanEconomy hp ()) j

/-- The only equilibrium is `(1,1)`. -/
theorem W_eq : economy.W () = {fun _ ↦ 1} := by
  ext p
  rw [economy, mem_W_meanEconomy, mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have h0 : (1 + p 1) / 2 = p 0 := congrFun h 0
    have h1 : (1 + p 0) / 2 = p 1 := congrFun h 1
    funext j
    fin_cases j
    · change p 0 = 1; linarith
    · change p 1 = 1; linarith
  · rintro rfl
    exact ⟨fun _ ↦ ⟨zero_le_one, one_le_two⟩, funext fun _ ↦ by simp [clear]⟩

/-- **The shaded area of Figure 1**: the prices at which there is excess demand for both goods. -/
theorem excessDemand_iff (hp : p ∈ market.A) :
    (∀ j, 0 < economy.Z j p ()) ↔ p 0 < (1 + p 1) / 2 ∧ p 1 < (1 + p 0) / 2 := by
  simp only [economy.Z_pos_iff hp, cu_eq hp, Fin.forall_fin_two, other_zero, other_one]

/-- The point `(1,1)` is the tip of this cone, which contains the prices `(1 - s, 1 - s)` for
`s > 0`. -/
theorem cone_nonempty {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (fun _ ↦ 1 - s) ∈ market.A ∧ ∀ j, 0 < economy.Z j (fun _ ↦ 1 - s) () := by
  have hA : (fun _ : Fin 2 ↦ 1 - s) ∈ market.A := mem_A_iff.2 fun _ ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨hA, (excessDemand_iff hA).2 ⟨by linarith [hs.1], by linarith [hs.1]⟩⟩

/-- If firms use only prices and sales and prices have settled in the cone in another economy, they
do not move after a switch to this one. Here `E` is any family of economies that contains this one
as `θ`. -/
theorem stays {Θ : Type*} {E : Economy market Θ} {θ θ₀ : Θ}
    (hE : ∀ j P, E.v j P θ = economy.v j P ()) {Φ : RuleProfile market} {η : ℕ → Θ} {T : ℕ}
    (hpW : p ∈ E.W θ₀) (hs : E.Settled Φ η T θ₀ p) (h0 : p 0 < (1 + p 1) / 2)
    (h1 : p 1 < (1 + p 0) / 2) :
    ∀ t ≥ T, ∀ j i, E.asks Φ (Economy.switch η T θ) t j i = p j := by
  refine Economy.stays_of_settled hpW hs fun j ↦ ?_
  have h2 := ((excessDemand_iff hpW.1).2 ⟨h0, h1⟩ j).le
  have h3 : E.Z j p θ = economy.Z j p () := by unfold Economy.Z Economy.D; rw [hE]
  rw [h3]; exact h2

/-- Excess demand at uniform prices. -/
theorem Z_eq (hp : p ∈ market.A) (j : Fin 2) :
    economy.Z j p () = max ((1 + p (other j)) / 2 - p j) (-1) := by
  have h : economy.v j (market.uni p) () =
      DemandCurve.linear (g := market.good j) ((1 + p (other j)) / 2) 1
        (clear_mem hp j) ⟨le_rfl, le_rfl⟩ := by
    refine DemandCurve.ext_Ioi fun x hx ↦ ?_
    rw [DemandCurve.linear_apply hx]
    refine (v_meanEconomy_apply (hC := feasible) j _ () hx).trans ?_
    rw [Market.means_uni hp]
    rfl
  unfold Economy.Z Economy.D
  rw [h]
  rcases lt_or_ge (p j) ((1 + p (other j)) / 2 + 1) with h1 | h1
  · rw [DemandCurve.demand_linear (hp j).1 h1, max_eq_left (by linarith)]; ring
  · rw [DemandCurve.demand_linear_eq_zero h1, max_eq_right (by linarith)]; ring

/-- The linear map `x ↦ (x₂/2 - x₁, x₁/2 - x₂)`. -/
def lin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (other j) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j

lemma lin_apply (x : Fin 2 → ℝ) (j : Fin 2) : lin x j = 1 / 2 * x (other j) - x j := by
  simp [lin]

/-- **The linear system around `(1,1)`**. Near `(1,1)`, `Z(p) = D (p - (1,1))`, and `D` has the
eigenvalues `-1/2` and `-3/2`, with the eigenvectors `(1,1)` and `(1,-1)`. -/
theorem eigenvalues :
    HasFDerivAt (fun p j ↦ economy.Z j p ()) lin (fun _ ↦ 1) ∧
      lin ![1, 1] = (-1 / 2 : ℝ) • ![1, 1] ∧ lin ![1, -1] = (-3 / 2 : ℝ) • ![1, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ lin (p - fun _ ↦ 1)) lin (fun _ ↦ 1) := by
      have := lin.hasFDerivAt.comp (fun _ ↦ (1 : ℝ) : Fin 2 → ℝ)
        ((hasFDerivAt_id (𝕜 := ℝ) (fun _ ↦ (1 : ℝ) : Fin 2 → ℝ)).sub_const (fun _ ↦ 1))
      rwa [ContinuousLinearMap.comp_id] at this
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ p : Fin 2 → ℝ in 𝓝 (fun _ ↦ 1), ∀ j, p j ∈ Ioo (1 / 2 : ℝ) (3 / 2) :=
      eventually_all.2 fun j ↦ (continuous_apply j).continuousAt.eventually_mem
        (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h2] with p hp
    have hA : p ∈ market.A := mem_A_iff.2 fun j ↦ ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩
    funext j
    rw [Z_eq hA, max_eq_left (by linarith [(hp j).2, (hp (other j)).1]), lin_apply]
    simp only [Pi.sub_apply]
    ring
  · ext j; rw [lin_apply]; fin_cases j <;> simp <;> norm_num
  · ext j; rw [lin_apply]; fin_cases j <;> simp <;> norm_num

/-- Along the adjustment direction `Z`, the derivative of squared Euclidean distance to `(1,1)` is
at most the negative of that squared distance. -/
lemma dissipation (hp : p ∈ market.A) :
    2 * ((p 0 - 1) * economy.Z 0 p () + (p 1 - 1) * economy.Z 1 p ()) ≤
      -((p 0 - 1) ^ 2 + (p 1 - 1) ^ 2) := by
  obtain ⟨a0, a2⟩ := mem_A_iff.1 hp 0
  obtain ⟨b0, b2⟩ := mem_A_iff.1 hp 1
  rw [Z_eq hp, Z_eq hp, other_zero, other_one]
  rcases le_total (-1) ((1 + p 1) / 2 - p 0) with h | h <;>
    rcases le_total (-1) ((1 + p 0) / 2 - p 1) with h' | h'
  · rw [max_eq_left h, max_eq_left h']
    nlinarith [sq_nonneg (p 0 - p 1)]
  · rw [max_eq_left h, max_eq_right h']
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 0 + p 1 - 2),
      mul_nonneg (sub_nonneg.2 b2) (by linarith : 0 ≤ p 1 - 1)]
  · rw [max_eq_right h, max_eq_left h']
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 0 + p 1 - 2),
      mul_nonneg (sub_nonneg.2 a2) (by linarith : 0 ≤ p 0 - 1)]
  · exfalso; linarith

/-- **Prices return to `(1,1)` under continuous adjustment**. If `ṗ(t) = Z(p(t))` for `t ≥ 0`, then
the squared distance to `(1,1)` at time `t` is at most `e^{-t}` times that at time `0`. -/
theorem sq_dist_le_of_ode {p : ℝ → Fin 2 → ℝ} (hA : ∀ t, 0 ≤ t → p t ∈ market.A)
    (hode : ∀ t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s ↦ p s j) (economy.Z j (p t) ()) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (p t 0 - 1) ^ 2 + (p t 1 - 1) ^ 2 ≤
      Real.exp (-t) * ((p 0 0 - 1) ^ 2 + (p 0 1 - 1) ^ 2) := by
  -- `e^t` times the squared distance does not increase
  set f : ℝ → ℝ := fun s ↦ Real.exp s * ((p s 0 - 1) ^ 2 + (p s 1 - 1) ^ 2) with hf
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt f
      (Real.exp s * ((p s 0 - 1) ^ 2 + (p s 1 - 1) ^ 2) +
        Real.exp s * (2 * ((p s 0 - 1) * economy.Z 0 (p s) () +
          (p s 1 - 1) * economy.Z 1 (p s) ()))) (Ici 0) s := by
    intro s hs
    have h0 := ((hode s hs 0).sub_const 1).pow 2
    have h1 := ((hode s hs 1).sub_const 1).pow 2
    have h2 := (Real.hasDerivAt_exp s).hasDerivWithinAt (s := Ici 0) |>.mul (h0.add h1)
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ (hd s hs).continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact ((hd s (le_of_lt hs)).hasDerivAt
        (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : (0 : ℝ) ≤ s := le_of_lt hs
      rw [((hd s hs').hasDerivAt (Ici_mem_nhds hs)).deriv]
      have := dissipation (hA s hs')
      nlinarith [Real.exp_pos s]
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [hf, Real.exp_zero, one_mul] at h1
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos t)]
  exact h1

/-- Every solution of `ṗ = Z(p)` in `A` converges to `(1,1)`. -/
theorem tendsto_of_ode {p : ℝ → Fin 2 → ℝ} (hA : ∀ t, 0 ≤ t → p t ∈ market.A)
    (hode : ∀ t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s ↦ p s j) (economy.Z j (p t) ()) (Ici 0) t) :
    Tendsto p atTop (𝓝 fun _ ↦ 1) := by
  have h1 :
      Tendsto (fun t : ℝ ↦ Real.exp (-t) * ((p 0 0 - 1) ^ 2 + (p 0 1 - 1) ^ 2)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((p 0 0 - 1) ^ 2 + (p 0 1 - 1) ^ 2)
    rwa [zero_mul] at this
  have h2 : Tendsto (fun t ↦ (p t 0 - 1) ^ 2 + (p t 1 - 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht using sq_dist_le_of_ode hA hode ht
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  have h3 : Tendsto (fun t ↦ (p t j - 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ sq_nonneg _) (fun t ↦ ?_) h2
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have h4 := h3.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  have h5 := (tendsto_zero_iff_abs_tendsto_zero _).2 h4
  have h6 := h5.add_const 1
  simpa using h6

/-- The solution that starts at `(1 + u + w, 1 + u - w)`, for small `u` and `w`: the two components
of the deviation shrink at the rates `1/2` and `3/2`. -/
def path (u w : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![1 + u * Real.exp (-t / 2) + w * Real.exp (-3 * t / 2),
    1 + u * Real.exp (-t / 2) - w * Real.exp (-3 * t / 2)]

/-- These paths solve `ṗ = Z(p)` and stay in `A`. -/
theorem path_solves {u w : ℝ} (h : |u| + |w| ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    path u w t ∈ market.A ∧
      ∀ j, HasDerivAt (fun s ↦ path u w s j) (economy.Z j (path u w t) ()) t := by
  have e1 : ∀ z : ℝ, 0 ≤ z → |u * Real.exp (-z / 2)| ≤ |u| := fun z hz ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  have e2 : |w * Real.exp (-3 * t / 2)| ≤ |w| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨a1, a2⟩ := abs_le.1 (e1 t ht)
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  have hA : path u w t ∈ market.A := mem_A_iff.2 fun j ↦ by
    fin_cases j
    · change 0 ≤ 1 + u * _ + w * _ ∧ 1 + u * _ + w * _ ≤ 2
      constructor <;> linarith
    · change 0 ≤ 1 + u * _ - w * _ ∧ 1 + u * _ - w * _ ≤ 2
      constructor <;> linarith
  have d1 : HasDerivAt (fun s : ℝ ↦ u * Real.exp (-s / 2)) (u * (Real.exp (-t / 2) * (-1 / 2))) t :=
    (((hasDerivAt_id t).neg.div_const 2).exp).const_mul u
  have d2 : HasDerivAt (fun s : ℝ ↦ w * Real.exp (-3 * s / 2))
      (w * (Real.exp (-3 * t / 2) * (-3 / 2))) t := by
    have h1 := ((((hasDerivAt_id t).const_mul (-3 : ℝ)).div_const 2).exp).const_mul w
    simp only [mul_one, id_eq] at h1
    exact h1
  refine ⟨hA, fun j ↦ ?_⟩
  rw [Z_eq hA]
  fin_cases j
  · change HasDerivAt (fun s ↦ 1 + u * Real.exp (-s / 2) + w * Real.exp (-3 * s / 2))
      (max ((1 + (1 + u * Real.exp (-t / 2) - w * Real.exp (-3 * t / 2))) / 2 -
        (1 + u * Real.exp (-t / 2) + w * Real.exp (-3 * t / 2))) (-1)) t
    rw [max_eq_left (by linarith)]
    refine ((d1.const_add 1).add d2).congr_deriv ?_
    ring
  · change HasDerivAt (fun s ↦ 1 + u * Real.exp (-s / 2) - w * Real.exp (-3 * s / 2))
      (max ((1 + (1 + u * Real.exp (-t / 2) + w * Real.exp (-3 * t / 2))) / 2 -
        (1 + u * Real.exp (-t / 2) - w * Real.exp (-3 * t / 2))) (-1)) t
    rw [max_eq_left (by linarith)]
    refine ((d1.const_add 1).sub d2).congr_deriv ?_
    ring

end TwoSubstitutes

end PostedPrices
