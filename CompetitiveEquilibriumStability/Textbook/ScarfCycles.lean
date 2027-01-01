/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import CompetitiveEquilibriumStability.Textbook.Scarf
public import CompetitiveEquilibriumStability.Textbook.Cycles

/-!
# Continuous adjustment in Scarf's example (Section 6)

The proof of Corollary 5(i) contains two remarks about the example of Scarf with the third price
fixed.

* `Scarf.bounds_needed` (footnote): without bounds on clearing prices, Assumption 1(i) fails,
  whatever the numbers `k`, `κ` and `ā` are;
* `Scarf.energy`, `Scarf.sum_grad_mul_flow`, `Scarf.sq_dist_le_energy`, `Scarf.hessian`: under the
  continuous process `ṗ = Z(p)`, the function `H(p) = (p₁² + p₂²)/2 - ln p₁ - ln p₂` is constant,
  and it has a strict minimum with a positive definite second derivative at the equilibrium `(1,1)`;
* `Scarf.isLyapunovStable`, `Scarf.cycles`: so prices that start near the equilibrium stay near it,
  but unless they start in the equilibrium, they return to their starting point again and again and
  do not converge.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
* Herbert Scarf (1960), *Some Examples of Global Instability of the Competitive Equilibrium*,
  *International Economic Review* **1**(3), 157–172.
-/

open Set Filter Topology Metric

@[expose] public noncomputable section

namespace PostedPrices

namespace Scarf

/-! ### The bounds on clearing prices -/

/-- **Footnote to Corollary 5.** Without bounds on clearing prices, Assumption 1(i) fails in Scarf's
example, whatever the lowest and highest asks `k` and `ā` and the margin `κ` are. -/
theorem bounds_needed {k abar : Fin 2 → ℝ} {κ : ℝ} (hk : ∀ j, 0 ≤ k j) (hκ : 0 < κ)
    (h : ∀ j, k j + κ ≤ abar j) :
    ¬ ∀ p : Fin 2 → ℝ, (∀ j, p j ∈ Icc (k j) (abar j)) → ∀ j, clear p j ∈ Icc (k j + κ)
    (abar j) := by
  intro H
  set x := abar 1 with hx
  have hx0 : 0 ≤ x := by linarith [hk 1, h 1]
  have key : ∀ y, 0 ≤ y → (y < clear ![y, x] 0 → x < 1) ∧
      (0 < y → clear ![y, x] 0 ≤ y → 1 ≤ x) := by
    intro y hy
    have e : clear ![y, x] 0 = ((y - x) + √((y - x) ^ 2 + 4 * y)) / 2 := (clear_closed_form _).1
    constructor
    · intro h1
      rw [e] at h1
      have h2 : y + x < √((y - x) ^ 2 + 4 * y) := by linarith
      have h3 := (Real.lt_sqrt (by linarith)).1 h2
      by_contra h4
      nlinarith [mul_nonneg hy (sub_nonneg.2 (not_lt.1 h4))]
    · intro hy0 h1
      rw [e] at h1
      have h2 : √((y - x) ^ 2 + 4 * y) ≤ y + x := by linarith
      have h3 := (Real.sqrt_le_left (by linarith)).1 h2
      by_contra h4
      nlinarith [mul_pos hy0 (sub_pos.2 (not_le.1 h4))]
  have hmem : ∀ y ∈ Icc (k 0) (abar 0), ∀ j, (![y, x] : Fin 2 → ℝ) j ∈ Icc (k j) (abar j) :=
    fun y hy ↦
    Fin.forall_fin_two.2 ⟨hy, ⟨by change k 1 ≤ x; linarith [h 1], le_rfl⟩⟩
  have h0 := h 0
  have h1 := H _ (hmem (k 0) ⟨le_rfl, by linarith⟩) 0
  have h2 := H _ (hmem (abar 0) ⟨by linarith, le_rfl⟩) 0
  have h3 := (key (k 0) (hk 0)).1 (by linarith [h1.1])
  have h4 := (key (abar 0) (by linarith [hk 0])).2 (by linarith [hk 0]) h2.2
  linarith

/-! ### The first integral -/

/-- The equilibrium prices. -/
abbrev center : Fin 2 → ℝ := fun _ ↦ 1

/-- Excess demand in Scarf's example, see `excess_demand`. -/
def flow (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 * (1 - p 1) / ((1 + p 0) * (p 0 + p 1)), p 1 * (p 0 - 1) / ((1 + p 1) * (p 0 + p 1))]

/-- The function `H(p) = (p₁² + p₂²)/2 - ln p₁ - ln p₂`. -/
def energy (p : Fin 2 → ℝ) : ℝ := ((p 0) ^ 2 + (p 1) ^ 2) / 2 - Real.log (p 0) - Real.log (p 1)

/-- The gradient of `H`. -/
def grad (p : Fin 2 → ℝ) (j : Fin 2) : ℝ := p j - (p j)⁻¹

/-- `H` is constant along the process `ṗ = Z(p)`: excess demand is orthogonal to the gradient of
`H`. -/
theorem sum_grad_mul_flow {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1) :
    ∑ j, grad p j * flow p j = 0 := by
  rw [Fin.sum_univ_two]
  change (p 0 - (p 0)⁻¹) * (p 0 * (1 - p 1) / ((1 + p 0) * (p 0 + p 1))) +
    (p 1 - (p 1)⁻¹) * (p 1 * (p 0 - 1) / ((1 + p 1) * (p 0 + p 1))) = 0
  field_simp; ring

lemma energy_center : energy center = 1 := by simp [energy]

/-- `H` has a strict minimum at the equilibrium. -/
theorem sq_dist_le_energy {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1) :
    (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 ≤ 2 * (energy p - energy center) := by
  rw [energy_center, energy]
  nlinarith [Real.log_le_sub_one_of_pos h0, Real.log_le_sub_one_of_pos h1]

/-- The derivative of `H` is `grad`, and its second derivative at the equilibrium is twice the
identity, which is positive definite. -/
theorem hessian : (∀ p : Fin 2 → ℝ, 0 < p 0 → 0 < p 1 →
      HasFDerivAt energy
        (∑ j, grad p j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) p) ∧
    HasFDerivAt grad ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) center := by
  have hpr : ∀ (p : Fin 2 → ℝ) (j : Fin 2), HasFDerivAt (fun q : Fin 2 → ℝ ↦ q j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) p := fun p j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  constructor
  · intro p h0 h1
    have hg : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - Real.log y) (x - x⁻¹) x :=
      fun x hx ↦ by
      refine (((hasDerivAt_pow 2 x).div_const 2).sub (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
      norm_num
    have h2 := ((hg _ h0).comp_hasFDerivAt p (hpr p 0)).add ((hg _ h1).comp_hasFDerivAt p (hpr p 1))
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    · rw [Fin.sum_univ_two]; rfl
    · change energy q = ((q 0) ^ 2 / 2 - Real.log (q 0)) + ((q 1) ^ 2 / 2 - Real.log (q 1))
      unfold energy; ring
  · refine hasFDerivAt_pi'.2 fun j ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ x - x⁻¹) 2 1 := by
      have := (hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_inv one_ne_zero)
      refine this.congr_deriv ?_; norm_num
    have h2 : HasDerivAt (fun x : ℝ ↦ x - x⁻¹) 2 (center j) := h1
    refine (h2.comp_hasFDerivAt center (hpr center j)).congr_fderiv ?_
    ext x; simp

/-! ### Near the equilibrium, excess demand is as in Scarf's example -/

variable {π : Params}

lemma dist_center_lt {p : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε) : dist p center < ε ↔
    ∀ j, |p j - 1| < ε := by
  rw [dist_pi_lt_iff hε]; rfl

variable (π) in
theorem exists_Z_eq_flow : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ p, dist p center < ε → ∀ j, (economy π).Z j p () = flow p j := by
  have h1 : ∀ᶠ p in 𝓝 center, p ∈ (market π).A := mem_interior_iff_mem_nhds.1 one_mem_interior
  have h2 : ∀ᶠ p in 𝓝 center, ∀ j, clear p j ∈ Icc (π.k + π.κ) π.abar := by
    refine eventually_all.2 fun j ↦ ?_
    have h3 : Tendsto (fun p ↦ clear p j) (𝓝 center) (𝓝 1) := by
      have := (continuous_clear j).tendsto center
      rwa [show clear center j = 1 from congrFun clear_one j] at this
    exact h3 (Icc_mem_nhds π.lt_one π.one_lt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, fun p hp j ↦ ?_⟩
  obtain ⟨hA, hc⟩ := hball (hp.trans_le (min_le_left _ _))
  have hpos : ∀ j, 0 < p j := fun j ↦ by
    have := (dist_center_lt (by norm_num)).1 (hp.trans_le (min_le_right _ _)) j
    linarith [(abs_lt.1 this).1]
  have hm : (market π).means ((market π).uni p) = p := Market.means_uni hA
  have hZ : (economy π).Z j p () = scarfDemand j (p j) p - 1 := by
    unfold Economy.Z
    rw [demand_eq j _ (by rw [hm]; exact hc j) (hA j), hm]
  rw [hZ]
  obtain ⟨e0, e1⟩ := excess_demand (hpos 0) (hpos 1)
  revert j
  exact fun j ↦ by
    revert j
    exact Fin.forall_fin_two.2 ⟨fun _ ↦ e0, fun _ ↦ e1⟩

/-- Prices `p` follow the process `ṗ = G(p)` from time `0` on. -/
def Solves (G : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s ↦ p s j) (G (p t) j) (Ici 0) t

variable {G : (Fin 2 → ℝ) → Fin 2 → ℝ} {p : ℝ → Fin 2 → ℝ} {ε₀ : ℝ}

lemma Solves.continuousOn (h : Solves G p) : ContinuousOn p (Ici 0) :=
  continuousOn_pi.2 fun j t ht ↦ (h t ht j).continuousWithinAt

/-- As long as prices are close to the equilibrium, `H` does not change. -/
lemma energy_eq (hG : ∀ q, dist q center < ε₀ → G q = flow q) (hε₀ : ε₀ ≤ 1 / 4)
    (h : Solves G p) {T : ℝ}
    (hT : ∀ t ∈ Icc 0 T, dist (p t) center < ε₀) : ∀ t ∈ Icc 0 T, energy (p t) = energy (p 0) := by
  have hpos : ∀ t ∈ Icc 0 T, ∀ j, 0 < p t j := fun t ht j ↦ by
    have h1 := (dist_center_lt (by norm_num)).1 ((hT t ht).trans_le hε₀) j
    linarith [(abs_lt.1 h1).1]
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ energy (p s)) 0 (Ici 0) t := fun t ht ↦ by
    have h0 := hpos t ht 0
    have h1 := hpos t ht 1
    have e0 := h t ht.1 0
    have e1 := h t ht.1 1
    rw [hG _ (hT t ht)] at e0 e1
    have h2 :=
      ((((e0.pow 2).add (e1.pow 2)).mul_const (1 / 2 : ℝ)).sub (e0.log h0.ne')).sub (e1.log h1.ne')
    refine (h2.congr_deriv ?_).congr_of_mem (fun s _ ↦ ?_) ht.1
    · have h3 := sum_grad_mul_flow h0 h1
      rw [Fin.sum_univ_two] at h3
      unfold grad at h3
      simp only [div_eq_mul_inv]
      push_cast
      linear_combination h3
    · change energy (p s) =
        ((p s 0) ^ 2 + (p s 1) ^ 2) * (1 / 2) - Real.log (p s 0) - Real.log (p s 1)
      unfold energy; ring
  exact constant_of_has_deriv_right_zero
    (fun t ht ↦ (hd t ht).continuousWithinAt.mono Icc_subset_Ici_self)
    fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).mono fun s (hs : t ≤ s) ↦ ht.1.trans hs

/-- Prices that start with a value of `H` close to its minimum stay close to the equilibrium. -/
lemma dist_lt_of_energy (hG : ∀ q, dist q center < ε₀ → G q = flow q) (hε₀ : ε₀ ≤ 1 / 4)
    (h : Solves G p) {ε : ℝ}
    (hε : 0 < ε) (hεε₀ : ε < ε₀) (h0 : dist (p 0) center < ε)
    (hE : 2 * (energy (p 0) - energy center) < ε ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    dist (p t) center < ε := by
  by_contra hne
  rw [not_lt] at hne
  have hcont' : ContinuousOn p (Icc 0 t) := h.continuousOn.mono Icc_subset_Ici_self
  have hcont : ContinuousOn (fun s ↦ dist (p s) center) (Icc 0 t) :=
    continuous_dist.comp_continuousOn (hcont'.prodMk continuousOn_const)
  obtain ⟨τ, hτ, hτε⟩ := intermediate_value_Icc ht hcont ⟨h0.le, hne⟩
  -- the first time at which the distance is `ε`
  set A := Icc 0 t ∩ (fun s ↦ dist (p s) center) ⁻¹' {ε} with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hs := hAc.sInf_mem ⟨τ, hτ, hτε⟩
  set s := sInf A with hsdef
  have hbefore : ∀ r ∈ Icc 0 s, dist (p r) center < ε₀ := by
    intro r hr
    by_contra h1
    rw [not_lt] at h1
    obtain ⟨r', hr', hr'ε⟩ := intermediate_value_Icc hr.1
      (hcont.mono (Icc_subset_Icc_right (hr.2.trans hs.1.2))) ⟨h0.le, hεε₀.le.trans h1⟩
    have h2 : s ≤ r' := csInf_le hAc.bddBelow ⟨⟨hr'.1, hr'.2.trans (hr.2.trans hs.1.2)⟩, hr'ε⟩
    have h3 : r = s := le_antisymm hr.2 (h2.trans hr'.2)
    have h4 : dist (p s) center = ε := hs.2
    rw [h3, h4] at h1; linarith
  have h1 := energy_eq hG hε₀ h hbefore s ⟨hs.1.1, le_rfl⟩
  have h2 : dist (p s) center = ε := hs.2
  have hpos : ∀ j, 0 < p s j := fun j ↦ by
    have h3 := (dist_center_lt (by norm_num)).1 ((hbefore s ⟨hs.1.1, le_rfl⟩).trans_le hε₀) j
    linarith [(abs_lt.1 h3).1]
  have h3 := sq_dist_le_energy (hpos 0) (hpos 1)
  rw [h1] at h3
  have h4 : ∀ j, |p s j - 1| < ε := by
    have h5 : ∀ j, (p s j - 1) ^ 2 < ε ^ 2 := Fin.forall_fin_two.2
      ⟨by nlinarith [sq_nonneg (p s 1 - 1)], by nlinarith [sq_nonneg (p s 0 - 1)]⟩
    exact fun j ↦ abs_lt_of_sq_lt_sq (h5 j) hε.le
  exact absurd h2 (((dist_center_lt hε).2 h4).ne)

lemma continuousAt_energy : ContinuousAt energy center := by
  have h (j : Fin 2) : ContinuousAt (fun p : Fin 2 → ℝ ↦ p j) center :=
    (continuous_apply j).continuousAt
  unfold energy
  exact (((((h 0).pow 2).add ((h 1).pow 2)).div_const 2).sub ((h 0).log one_ne_zero)).sub
    ((h 1).log one_ne_zero)

/-- A neighbourhood of the equilibrium from which prices never leave the `ε`-ball. -/
lemma exists_delta (hε₀ : ε₀ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε < ε₀) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧
    ∀ (G : (Fin 2 → ℝ) → Fin 2 → ℝ) p, (∀ q, dist q center < ε₀ → G q = flow q) → Solves G p →
      dist (p 0) center < δ → ∀ t, 0 ≤ t → dist (p t) center < ε := by
  have h1 : ∀ᶠ q in 𝓝 center, 2 * (energy q - energy center) < ε ^ 2 := by
    have : ContinuousAt (fun q ↦ 2 * (energy q - energy center)) center :=
      continuousAt_const.mul (continuousAt_energy.sub continuousAt_const)
    refine this.eventually_lt continuousAt_const ?_
    simp only [sub_self, mul_zero]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun G p hG hp h0 t ht ↦
    dist_lt_of_energy hG hε₀ hp hε hεε₀ (h0.trans_le (min_le_right _ _))
      (hball (h0.trans_le (min_le_left _ _))) ht⟩

variable (π) in
/-- **Section 6, Lyapunov stability.** Under the continuous process `ṗ = Z(p)` in the bounded
version of Scarf's economy, prices that start close enough to the equilibrium stay as close to it as
one likes. -/
theorem isLyapunovStable {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ p : ℝ → Fin 2 → ℝ,
    Solves (fun q j ↦ (economy π).Z j q ()) p → dist (p 0) center < δ → ∀ t, 0 ≤ t → dist
      (p t) center < ε := by
  obtain ⟨ε₀, h0, h1, h2⟩ := exists_Z_eq_flow π
  obtain ⟨δ, hδ, -, h3⟩ := exists_delta h1 (ε := min ε (ε₀ / 2)) (lt_min hε (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))
  exact ⟨δ, hδ, fun p hp hp0 t ht ↦
    (h3 _ p (fun q hq ↦ funext (h2 q hq)) hp hp0 t ht).trans_le (min_le_left _ _)⟩

/-! ### Cycles -/

lemma pos_of_dist {q : Fin 2 → ℝ} (h : dist q center ≤ 1 / 4) (j : Fin 2) : 3 / 4 ≤ q j ∧
    q j ≤ 5 / 4 := by
  have h1 : |q j - 1| ≤ 1 / 4 := (dist_le_pi_dist q center j).trans h
  constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]

lemma contDiffAt_flow {q : Fin 2 → ℝ} (h : dist q center ≤ 1 / 4) : ContDiffAt ℝ 1 flow q := by
  have h0 := (pos_of_dist h 0).1
  have h1 := (pos_of_dist h 1).1
  have hpr (j : Fin 2) : ContDiffAt ℝ 1 (fun p : Fin 2 → ℝ ↦ p j) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.contDiffAt
  have c1 : ContDiffAt ℝ 1 (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) q := contDiffAt_const
  refine contDiffAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact ((hpr 0).mul (c1.sub (hpr 1))).div ((c1.add (hpr 0)).mul ((hpr 0).add (hpr 1)))
      (mul_pos (by linarith) (by linarith)).ne'
  · exact ((hpr 1).mul ((hpr 0).sub c1)).div ((c1.add (hpr 1)).mul ((hpr 0).add (hpr 1)))
      (mul_pos (by linarith) (by linarith)).ne'

/-- Through every point near the equilibrium there is a path that follows `flow` as long as it stays
in a given ball. -/
lemma exists_solves {r : ℝ} (hr : 0 < r) (hrε : r < ε₀) (hε₀ : ε₀ ≤ 1 / 4) (q : Fin 2 → ℝ) :
    ∃ (G : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : ℝ → Fin 2 → ℝ), (∀ q, dist q center < r → G q = flow q) ∧
      Solves G p ∧ p 0 = q := by
  let χ : ContDiffBump center := ⟨r, ε₀, hr, hrε⟩
  have hts : tsupport χ = closedBall center ε₀ := χ.tsupport_eq
  have hF : ContDiff ℝ 1 (fun x ↦ χ x • flow x) := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ closedBall center ε₀
    · exact χ.contDiffAt.smul (contDiffAt_flow ((mem_closedBall.1 hx).trans hε₀))
    · refine (contDiffAt_const (c := (0 : Fin 2 → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [← hts] at hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hc : HasCompactSupport (fun x ↦ χ x • flow x) := χ.hasCompactSupport.smul_right
  obtain ⟨p, h0, hp⟩ := exists_solution_of_compactSupport hF hc q
  refine ⟨fun x ↦ χ x • flow x, p, fun x hx ↦ ?_,
    fun t _ j ↦ (hasDerivAt_pi.1 (hp t) j).hasDerivWithinAt, h0⟩
  change χ x • flow x = flow x
  rw [χ.one_of_mem_closedBall (mem_closedBall.2 hx.le), one_smul]

/-- `x²/2 - ln x` is injective on `[1,∞)`. -/
lemma eq_of_half_sq_sub_log {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h : x ^ 2 / 2 - Real.log x = y ^ 2 / 2 - Real.log y) : x = y := by
  have key : ∀ {x y : ℝ}, 1 < x → x < y → x ^ 2 / 2 - Real.log x < y ^ 2 / 2 - Real.log y := by
    intro x y hx hxy
    have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h2 : y / x - 1 ≤ y - x := by
      rw [div_sub_one (by linarith)]
      exact div_le_self (by linarith) hx.le
    nlinarith
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (key hx h1).ne
  · exact h1
  · exact absurd h (key hy h1).ne'

/-- A path of `flow` that stays in the ball of radius `ε ≤ 1/4` and does not start in the
equilibrium is periodic. -/
lemma periodic_of_solves (h : Solves flow p) {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hp : ∀ t, 0 ≤ t → dist (p t) center < ε)
    (h0 : p 0 ≠ center) : ∃ T, 0 < T ∧ ∀ t, 0 ≤ t → p (t + T) = p t := by
  have hb : ∀ t, 0 ≤ t → ∀ j, 3 / 4 ≤ p t j ∧ p t j ≤ 5 / 4 :=
    fun t ht ↦ pos_of_dist ((hp t ht).le.trans hε)
  have hE : ∀ t, 0 ≤ t → energy (p t) = energy (p 0) := fun t ht ↦
    energy_eq (ε₀ := ε) (fun _ _ ↦ rfl) hε h (T := t) (fun s hs ↦ hp s hs.1) t ⟨ht, le_rfl⟩
  have hcoef : ∀ x y : ℝ, 3 / 4 ≤ x ∧ x ≤ 5 / 4 → 3 / 4 ≤ y ∧ y ≤ 5 / 4 →
      1 / 15 ≤ x / ((1 + x) * (x + y)) := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hrot : IsRotation (1 / 15) (fun t ↦ p t 0 - 1) (fun t ↦ p t 1 - 1)
      (fun t ↦ p t 0 / ((1 + p t 0) * (p t 0 + p t 1)))
        (fun t ↦ p t 1 / ((1 + p t 1) * (p t 0 + p t 1))) := by
    refine ⟨fun t ht ↦ ((h t ht 0).sub_const 1).congr_deriv ?_,
      fun t ht ↦ ((h t ht 1).sub_const 1).congr_deriv ?_, fun t ht ↦
        hcoef _ _ (hb t ht 0) (hb t ht 1), fun t ht ↦ ?_⟩
    · change p t 0 * (1 - p t 1) / _ = _; ring
    · change p t 1 * (p t 0 - 1) / _ = _; ring
    · rw [add_comm (p t 0)]; exact hcoef _ _ (hb t ht 1) (hb t ht 0)
  have hne : p 0 0 - 1 ≠ 0 ∨ p 0 1 - 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (funext (Fin.forall_fin_two.2 ⟨sub_eq_zero.1 hcon.1, sub_eq_zero.1 hcon.2⟩))
  obtain ⟨s₁, hs₁, hu₁, hv₁⟩ := hrot.exists_return (by norm_num) le_rfl hne
  obtain ⟨s₂, hs₂, hu₂, hv₂⟩ := hrot.exists_return (by norm_num) hs₁.le (Or.inl hu₁.ne')
  have hs₂0 : 0 < s₂ := hs₁.trans hs₂
  have e1 : p s₁ 1 = 1 := sub_eq_zero.1 hv₁
  have e2 : p s₂ 1 = 1 := sub_eq_zero.1 hv₂
  have e3 : p s₁ 0 = p s₂ 0 := by
    refine eq_of_half_sq_sub_log (sub_pos.1 hu₁) (sub_pos.1 hu₂) ?_
    have := (hE s₁ hs₁.le).trans (hE s₂ hs₂0.le).symm
    unfold energy at this
    rw [e1, e2] at this
    linarith
  have hmeet : p s₁ = p (s₁ + (s₂ - s₁)) := by
    rw [add_sub_cancel]
    exact funext (Fin.forall_fin_two.2 ⟨e3, e1.trans e2.symm⟩)
  have hd : ∀ t, 0 < t → HasDerivAt p (flow (p t)) t := fun t ht ↦
    hasDerivAt_pi.2 fun j ↦ (h t ht.le j).hasDerivAt (Ici_mem_nhds ht)
  obtain ⟨K, hK⟩ := (ContDiffOn.exists_lipschitzOnWith (n := 1)
    (fun q hq ↦ (contDiffAt_flow (mem_closedBall.1 hq)).contDiffWithinAt) one_ne_zero
    (convex_closedBall center (1 / 4)) (isCompact_closedBall center (1 / 4)))
  have hmem : ∀ t, 0 ≤ t → p t ∈ closedBall center (1 / 4) :=
    fun t ht ↦ mem_closedBall.2 ((hp t ht).le.trans hε)
  refine ⟨s₂ - s₁, sub_pos.2 hs₂, fun t ht ↦ ?_⟩
  have hT : 0 < s₂ - s₁ := sub_pos.2 hs₂
  have hmap : MapsTo (fun s ↦ s + (s₂ - s₁)) (Icc 0 (t + s₁ + 1)) (Ici 0) :=
    fun s hs ↦ add_nonneg hs.1 hT.le
  have huniq : EqOn p (fun s ↦ p (s + (s₂ - s₁))) (Icc 0 (t + s₁ + 1)) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ ↦ flow) (s := fun _ ↦
      closedBall center (1 / 4)) (K := K)
      (fun _ _ ↦ hK) (t₀ := s₁) ⟨hs₁, by linarith⟩
      (h.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hd s hs.1) (fun s hs ↦ hmem s hs.1.le)
      (h.continuousOn.comp (by fun_prop) hmap)
      (fun s hs ↦ (hd _ (by linarith [hs.1])).comp_add_const s (s₂ - s₁)) (fun s hs ↦
        hmem _ (by linarith [hs.1])) hmeet
  exact (huniq ⟨ht, by linarith⟩).symm

variable (π) in
/-- **Section 6, cycles.** Under the continuous process `ṗ = Z(p)` in the bounded version of Scarf's
economy, there is a path from every starting point near the equilibrium, and every such path is
periodic, unless it starts in the equilibrium: prices return to their starting point again and
again, never reach the equilibrium and do not converge to it. -/
theorem cycles : ∃ δ, 0 < δ ∧ ∀ q, dist q center < δ → q ≠ center →
    (∃ p, Solves (fun q j ↦ (economy π).Z j q ()) p ∧ p 0 = q) ∧
    ∀ p, Solves (fun q j ↦ (economy π).Z j q ()) p → p 0 = q →
      (∃ T, 0 < T ∧ ∀ t, 0 ≤ t → p (t + T) = p t) ∧ (∀ t, 0 ≤ t → p t ≠ center) ∧ ¬ Tendsto p atTop
        (𝓝 center) := by
  obtain ⟨ε₀, h0, h1, h2⟩ := exists_Z_eq_flow π
  have hr : (3 / 4) * ε₀ ≤ 1 / 4 := by linarith
  obtain ⟨δ, hδ, -, h3⟩ := exists_delta hr (ε := ε₀ / 2) (by linarith) (by linarith)
  have hZ : ∀ q, dist q center < 3 / 4 * ε₀ → (fun j ↦ (economy π).Z j q ()) = flow q :=
    fun q hq ↦ funext (h2 q (hq.trans (by linarith)))
  refine ⟨δ, hδ, fun q hq hne ↦ ⟨?_, fun p hp hp0 ↦ ?_⟩⟩
  · obtain ⟨G, p, hG, hp, hp0⟩ :=
      exists_solves (ε₀ := ε₀) (r := 3 / 4 * ε₀) (by linarith) (by linarith) h1 q
    have hstay := h3 G p hG hp (by rwa [hp0])
    refine ⟨p, fun t ht j ↦ ?_, hp0⟩
    have h4 := hstay t ht
    have h5 := hp t ht j
    rw [hG _ (h4.trans (by linarith)), ← hZ _ (h4.trans (by linarith))] at h5
    exact h5
  · have hstay := h3 _ p hZ hp (by rwa [hp0])
    have hflow : Solves flow p := fun t ht j ↦ by
      have h5 := hp t ht j
      have h6 := congrFun (hZ (p t) ((hstay t ht).trans (by linarith))) j
      exact h5.congr_deriv h6
    have h01 : p 0 ≠ center := by rwa [hp0]
    obtain ⟨T, hT, hper⟩ := periodic_of_solves hflow (ε := ε₀ / 2) (by linarith) hstay h01
    refine ⟨⟨T, hT, hper⟩, fun t ht hcon ↦ ?_, fun hlim ↦ ?_⟩
    · have h7 := energy_eq (ε₀ := 3 / 4 * ε₀) (G := flow) (fun _ _ ↦ rfl) hr hflow (T := t)
        (fun s hs ↦ (hstay s hs.1).trans (by linarith)) t ⟨ht, le_rfl⟩
      rw [hcon] at h7
      have hb := pos_of_dist (q := p 0) ((hstay 0 le_rfl).le.trans (by linarith))
      have h8 := sq_dist_le_energy (p := p 0) (by linarith [(hb 0).1]) (by linarith [(hb 1).1])
      rw [← h7, sub_self, mul_zero] at h8
      refine h01 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm (by nlinarith [sq_nonneg (p 0 1 - 1)]) (sq_nonneg _)))
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm (by nlinarith [sq_nonneg (p 0 0 - 1)]) (sq_nonneg _)))
    · have h9 : ∀ n : ℕ, p (n * T) = p 0 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℝ) * T = n * T + T by push_cast; ring, hper _ (by positivity), ih]
      have h10 : Tendsto (fun n : ℕ ↦ p (n * T)) atTop (𝓝 center) :=
        hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
      simp only [h9] at h10
      exact h01 (tendsto_nhds_unique tendsto_const_nhds h10)

end Scarf

end PostedPrices
