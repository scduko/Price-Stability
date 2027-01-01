/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import CompetitiveEquilibriumStability.Recovery.Rules
public import PostedPrices.Models.MeanMarket

/-!
# Remarks on regular equilibria and on demand shifts

This file formalizes remarks from Sections 2, 3 and 6 of the paper.

* `clearingEconomy`: every choice of clearing prices `γ : 𝒫 → ∏_j [k_j + κ, ā_j]` belongs to an
  economy with the inverse demand `γ_j(P) + b (1 - x)`, and `Economy.D_le`: demand is at most
  `1 + V/b`;
* `KinkedGood.isRegular`, `KinkedGood.W_eq`: with the clearing price `max {1, p}` on `[0,2]`, the
  equilibrium `1` is regular although every `p ∈ [1,2]` is an equilibrium;
* `Economy.fderiv_residual`: the footnote to Definition 2. At an equilibrium, the derivative of
  `c_j(p) - p_j` is that of `Z_j` times the magnitude of the inverse demand slope;
* `DemandCurve.shift`: the horizontal shifts in the footnote after Theorem 2. If `c(p, θ) = p + η`,
  moving the demand curves to the left by `s_j = D_j(p_j; p, θ) - 1` gives an economy that clears at
  `p`, where `0 < s_j ≤ η/b`, and only the margin `κ` has to be replaced by `κ/2`;
* `Economy.move_eq`: for `b = B` and inverse demand slope `-b`, excess demand adjustment moves the
  price of each good by `b Z_j` if demand is positive, and `DemandCurve.excess_and_move`: with
  different slopes, the same excess demand can call for different moves.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Economies with given clearing prices -/

section Clearing

variable {J : Type*} (M : Market J) {Θ : Type*}

/-- The economies with the inverse demand `γ_j(P, θ) + b (1 - x)`. -/
def clearingEconomy (γ : J → M.Posted → Θ → ℝ)
    (hγ : ∀ j P θ, γ j P θ ∈ Icc (M.k j + M.κ) (M.abar j)) : Economy M Θ where
  v j P θ := DemandCurve.linear (γ j P θ) M.b (hγ j P θ) ⟨le_rfl, M.b_le_B⟩

variable {M} {γ : J → M.Posted → Θ → ℝ} {hγ : ∀ j P θ, γ j P θ ∈ Icc (M.k j + M.κ) (M.abar j)}

/-- Any given functions with values in `[k_j + κ, ā_j]` are the clearing prices of an economy. If
they are continuous, so are the clearing prices of the economy. -/
@[simp] theorem c_clearingEconomy (j : J) (P : M.Posted) (θ : Θ) :
    (clearingEconomy M γ hγ).c j P θ = γ j P θ := by
  simp only [Economy.c, DemandCurve.clearing, clearingEconomy]
  exact DemandCurve.linear_one

/-- Demand is at most `1 + V/b`. -/
theorem Economy.D_le [Finite J] (E : Economy M Θ) (j : J) {y : ℝ} (hy : M.k j ≤ y) (P : M.Posted)
    (θ : Θ) : E.D j y P θ ≤ 1 + M.V / M.b := by
  refine ((E.v j P θ).demand_le hy).trans ?_
  have : (M.good j).V / M.b ≤ M.V / M.b := div_le_div_of_nonneg_right (M.V_le j) M.b_pos.le
  exact add_le_add le_rfl this

end Clearing

/-! ### A regular equilibrium that is not isolated -/

namespace KinkedGood

/-- One good with asks in `[0,2]`, `k = 0` and `b = B = κ = 1`. -/
abbrev market : Market Unit := unitMarket Unit 2 one_le_two

/-- The clearing price `max {1, p}`. -/
def clear (p : Unit → ℝ) (_ : Unit) (_ : Unit) : ℝ := max 1 (p ())

lemma feasible : market.Feasible clear := fun p hp _ _ ↦
  ⟨by change 0 + 1 ≤ max 1 (p ()); rw [zero_add]; exact le_max_left _ _,
    max_le one_le_two (hp ()).2⟩

/-- The economy with these clearing prices, where `p` is the mean ask. -/
def economy : Economy market Unit := meanEconomy market clear feasible

/-- Every price in `[1,2]` is an equilibrium. -/
theorem W_eq : economy.W () = {p | 1 ≤ p () ∧ p () ≤ 2} := by
  ext p
  rw [economy, mem_W_meanEconomy]
  constructor
  · rintro ⟨hA, h⟩
    have h1 : max 1 (p ()) = p () := congrFun h ()
    exact ⟨max_eq_right_iff.1 h1, (hA ()).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ ↦ ⟨zero_le_one.trans h1, h2⟩, funext fun _ ↦ max_eq_right h1⟩

/-- **The equilibrium `1` is regular**, with `ψ ≡ 1` in Definition 2. -/
theorem isRegular : economy.IsRegular () fun _ ↦ 1 := by
  set N : Set (Unit → ℝ) := {p | p () ∈ Ioo (0 : ℝ) 2} with hN
  have hNo : IsOpen N := isOpen_Ioo.preimage (continuous_apply ())
  have h1 : (fun _ ↦ 1 : Unit → ℝ) ∈ N := ⟨one_pos, one_lt_two⟩
  have hNA : N ⊆ market.A := fun p hp _ ↦ ⟨hp.1.le, hp.2.le⟩
  refine ⟨by rw [W_eq]; exact ⟨le_rfl, one_le_two⟩, mem_interior.2 ⟨N, hNA, hNo, h1⟩, N,
    hNo, h1, hNA, fun _ _ ↦ 1, contDiffOn_const, rfl, ⟨ContinuousLinearEquiv.neg ℝ, ?_⟩,
      fun p hp hle ↦ ?_⟩
  · ext v j
    simp
  · have h2 : p () ≤ 1 := hle ()
    exact (cu_meanEconomy (hNA hp) ()).trans (funext fun _ ↦ max_eq_left h2)

end KinkedGood

/-! ### The derivative of the residual -/

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ) {θ : Θ}

/-- `c_j(p) - p_j = v_j(1; p) - v_j(1 + Z_j(p); p)` if there is demand at the price `p_j`. -/
lemma residual_eq {p : J → ℝ} (hp : p ∈ M.A) {j : J} (hZ : -1 < E.Z j p θ) :
    E.cu p θ j - p j = E.v j (M.uni p) θ 1 - E.v j (M.uni p) θ (1 + E.Z j p θ) := by
  have h1 : 1 + E.Z j p θ = (E.v j (M.uni p) θ).demand (p j) := by unfold Z D; ring
  rw [h1, DemandCurve.apply_demand _ (hp j).1 (by rw [← h1]; linarith)]
  rfl

/-- **The footnote to Definition 2**. Let `p` be an equilibrium in the interior of `A`, let
`v_j(x; q)` be differentiable in `(x, q)` at `(1, p)`, and let `Z_j` be differentiable at `p`. Then
the derivative of `c_j(q) - q_j` at `p` is that of `Z_j` times `-∂v_j/∂x`, the magnitude of the
inverse demand slope at `x = 1`. -/
theorem fderiv_residual [Finite J] {p : J → ℝ} (hp : p ∈ E.W θ) (hpA : p ∈ interior M.A) {j : J}
    {F : ℝ × (J → ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt (fun z : ℝ × (J → ℝ) ↦ E.v j (M.uni z.2) θ z.1) F (1, p))
    {G : (J → ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt (fun q ↦ E.Z j q θ) G p) :
    HasFDerivAt (fun q ↦ E.cu q θ j - q j) ((-F (1, 0)) • G) p := by
  cases nonempty_fintype J
  have hZ0 : E.Z j p θ = 0 := (E.mem_W_iff_Z hp.1).1 hp j
  -- the two terms of the residual
  have h1 : HasFDerivAt (fun q : J → ℝ ↦ E.v j (M.uni q) θ 1)
      (F.comp ((0 : (J → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (J → ℝ)))) p := by
    have h : HasFDerivAt (fun q : J → ℝ ↦ ((1 : ℝ), q))
        ((0 : (J → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (J → ℝ))) p :=
      (hasFDerivAt_const (1 : ℝ) p).prodMk (hasFDerivAt_id p)
    exact HasFDerivAt.comp p (g := fun z : ℝ × (J → ℝ) ↦ E.v j (M.uni z.2) θ z.1) hF h
  have h2 : HasFDerivAt (fun q : J → ℝ ↦ E.v j (M.uni q) θ (1 + E.Z j q θ))
      (F.comp (G.prod (ContinuousLinearMap.id ℝ (J → ℝ)))) p := by
    have h : HasFDerivAt (fun q : J → ℝ ↦ (1 + E.Z j q θ, q))
        (G.prod (ContinuousLinearMap.id ℝ (J → ℝ))) p :=
      (hG.const_add 1).prodMk (hasFDerivAt_id p)
    have hF' : HasFDerivAt (fun z : ℝ × (J → ℝ) ↦ E.v j (M.uni z.2) θ z.1) F
        ((fun q : J → ℝ ↦ (1 + E.Z j q θ, q)) p) := by
      change HasFDerivAt _ F (1 + E.Z j p θ, p); rwa [hZ0, add_zero]
    exact HasFDerivAt.comp (f := fun q : J → ℝ ↦ (1 + E.Z j q θ, q)) p
      (g := fun z : ℝ × (J → ℝ) ↦ E.v j (M.uni z.2) θ z.1) hF' h
  have h3 := h1.sub h2
  have h4 : F.comp ((0 : (J → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (J → ℝ))) -
      F.comp (G.prod (ContinuousLinearMap.id ℝ (J → ℝ))) = (-F (1, 0)) • G := by
    ext w
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul]
    rw [← map_sub, Prod.mk_sub_mk, zero_sub, sub_self,
      show ((-G w, 0) : ℝ × (J → ℝ)) =
        (-G w) • ((1 : ℝ), (0 : J → ℝ)) by simp, map_smul, smul_eq_mul]
    ring
  rw [h4] at h3
  refine h3.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ q in 𝓝 p, -1 < E.Z j q θ :=
    hG.continuousAt.eventually_const_lt (by change -1 < E.Z j p θ; rw [hZ0]; norm_num)
  filter_upwards [h5, mem_interior_iff_mem_nhds.1 hpA] with q hq hqA
  exact E.residual_eq hqA hq

end Economy

/-! ### Horizontal shifts -/

/-- The good with only half the margin. -/
def Good.halve (g : Good) : Good where
  k := g.k
  abar := g.abar
  κ := g.κ / 2
  b := g.b
  B := g.B
  k_nonneg := g.k_nonneg
  κ_pos := half_pos g.κ_pos
  b_pos := g.b_pos
  b_le_B := g.b_le_B
  le_abar := by linarith [g.le_abar, g.κ_pos]

/-- The demand curve falls by at most `κ/2` over a distance of at most `κ/(2B)` from `x = 1`. -/
lemma DemandCurve.margin_shift {g : Good} (v : DemandCurve g) {s : ℝ} (hs : 0 ≤ s)
    (hs' : g.B * s < g.κ / 2) : g.k + g.κ / 2 ≤ v (1 + s) := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := v.one_mem
  have hκ := g.κ_pos
  -- the curve crosses the level `k + κ/2`
  obtain ⟨x, hx, hvx⟩ : g.k + g.κ / 2 ∈ v '' Icc 1 (1 + s) := by
    refine intermediate_value_Icc' (by linarith)
      (v.cont.mono fun x hx ↦ one_pos.trans_le hx.1) ⟨hcon.le, by linarith [h1.1]⟩
  have h2 := (v.slope one_pos hx.1 v.one_mem_A
    (by rw [hvx]; exact ⟨by linarith, by linarith [g.le_abar]⟩)).2
  have h3 : g.B * (x - 1) ≤ g.B * s := mul_le_mul_of_nonneg_left (by linarith [hx.2]) g.B_pos.le
  rw [hvx] at h2
  linarith [h1.1]

/-- The demand curve `v(x + s)`, for a small shift `s ≥ 0`. It has the properties required in
Assumption 1 with `κ/2` in the place of `κ`. -/
def DemandCurve.shift {g : Good} (v : DemandCurve g) (s : ℝ) (hs : 0 ≤ s)
    (hs' : g.B * s < g.κ / 2) : DemandCurve g.halve :=
  DemandCurve.ofIoi (fun x ↦ v (x + s))
    (v.cont.comp (by fun_prop) fun x (hx : 0 < x) ↦ (by linarith : 0 < x + s))
    (fun x (hx : 0 < x) y _ hxy ↦ v.le_of_le (by linarith) (by linarith))
    ⟨v.margin_shift hs hs', (v.le_of_le one_pos (by linarith)).trans v.one_mem.2⟩
    (fun x x' hx hxx' h1 h2 ↦ by
      have := v.slope (x := x + s) (x' := x' + s) (by linarith) (by linarith) h1 h2
      rwa [show x' + s - (x + s) = x' - x by ring] at this)

lemma DemandCurve.shift_apply {g : Good} (v : DemandCurve g) {s : ℝ} (hs : 0 ≤ s)
    (hs' : g.B * s < g.κ / 2) {x : ℝ} (hx : 0 < x) : v.shift s hs hs' x = v (x + s) :=
  DemandCurve.ofIoi_apply hx

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ) {θ : Θ}

/-- **Horizontal shifts** (after Theorem 2). Let `c(p, θ) = p + η` with `η > 0` and `B η/b < κ/2`,
as for the prices in the proof of Theorem 1(ii), and let `s_j = D_j(p_j; p, θ) - 1`. Then
`0 < s_j ≤ η/b`. For all posted prices `P`, the old curves `v_j(x + s_j; P, θ)` have the properties
in Assumption 1 with the margin `κ/2`, and they clear at `p`. -/
theorem exists_shift {p : J → ℝ} (hp : p ∈ M.A) {η : ℝ} (hη : 0 < η)
    (hη' : M.B * (η / M.b) < M.κ / 2)
    (hgap : ∀ j, E.cu p θ j = p j + η) (j : J) :
    ∃ s : ℝ, s = E.D j (p j) (M.uni p) θ - 1 ∧ 0 < s ∧ s ≤ η / M.b ∧
      ∃ v₀ : M.Posted → DemandCurve (M.good j).halve,
        (∀ P x, 0 < x → v₀ P x = E.v j P θ (x + s)) ∧ (v₀ (M.uni p)).clearing = p j := by
  have hZ : 0 < E.Z j p θ := (E.Z_pos_iff hp).2 (by rw [hgap j]; linarith)
  have hres := E.residual_eq hp (j := j) (θ := θ) (by linarith)
  rw [hgap j, add_sub_cancel_left] at hres
  have hv : E.v j (M.uni p) θ (1 + E.Z j p θ) = p j := by
    have h1 : E.v j (M.uni p) θ 1 = p j + η := hgap j
    linarith
  have hsl := ((E.v j (M.uni p) θ).slope (x := 1) (x' := 1 + E.Z j p θ) one_pos (by linarith)
    (E.v j (M.uni p) θ).one_mem_A (by rw [hv]; exact hp j)).1
  have hs : E.Z j p θ ≤ η / M.b := by
    rw [le_div_iff₀' M.b_pos]
    change M.b * (1 + E.Z j p θ - 1) ≤ _ at hsl
    rw [← hres, add_sub_cancel_left] at hsl
    exact hsl
  have hs' : (M.good j).B * E.Z j p θ < (M.good j).κ / 2 :=
    (mul_le_mul_of_nonneg_left hs M.B_pos.le).trans_lt hη'
  refine ⟨E.Z j p θ, rfl, hZ, hs, fun P ↦ (E.v j P θ).shift _ hZ.le hs',
    fun P x hx ↦ DemandCurve.shift_apply _ hZ.le hs' hx, ?_⟩
  exact (DemandCurve.shift_apply _ hZ.le hs' one_pos).trans hv

/-! ### The size of the moves -/

/-- When `b = B`, inverse demand has slope `-b` over the relevant range. Adjustment to excess
demand moves the price of each good by `b Z_j` whenever demand at its posted price is positive. -/
theorem move_eq (hB : M.b = M.B) {p : J → ℝ} (hp : p ∈ M.A) {j : J} (hZ : -1 < E.Z j p θ) :
    E.cu p θ j - p j = M.b * E.Z j p θ := by
  have hv : E.v j (M.uni p) θ (1 + E.Z j p θ) = p j := by
    have h1 := E.residual_eq hp hZ
    have h2 : E.v j (M.uni p) θ 1 = E.cu p θ j := rfl
    linarith
  have h1 := (E.v j (M.uni p) θ).one_mem_A
  have h2 : E.v j (M.uni p) θ (1 + E.Z j p θ) ∈ (M.good j).A := by rw [hv]; exact hp j
  have hB' : (M.good j).b = (M.good j).B := hB
  rw [E.residual_eq hp hZ]
  rcases le_total 0 (E.Z j p θ) with h | h
  · obtain ⟨h3, h4⟩ := (E.v j (M.uni p) θ).slope one_pos (by linarith) h1 h2
    rw [← hB'] at h4
    have := le_antisymm h4 h3
    rw [this]; change M.b * _ = _; ring
  · obtain ⟨h3, h4⟩ := (E.v j (M.uni p) θ).slope (by linarith) (by linarith) h2 h1
    rw [← hB'] at h4
    have h5 := le_antisymm h4 h3
    have h6 : (M.good j).b = M.b := rfl
    rw [h6] at h5
    linear_combination -h5

/-- **The footnote in Section 6**: with the demand curves `p_j + s (z + 1 - x)`, excess demand at
`p_j` is `z` and the clearing price is `p_j + s z`. So the same excess demand calls for different
moves if slopes differ. -/
theorem _root_.PostedPrices.DemandCurve.excess_and_move {g : Good} {p s z : ℝ} (hz : 0 < z)
    (hs : s ∈ Icc g.b g.B) (hp : p ∈ g.A) (hc : p + s * z ∈ Icc (g.k + g.κ) g.abar) :
    ∃ v : DemandCurve g, (∀ x, 0 < x → v x = p + s * (z + 1 - x)) ∧ v.demand p - 1 = z ∧
      v.clearing - p = s * z := by
  have hs0 : 0 < s := g.b_pos.trans_le hs.1
  refine ⟨DemandCurve.linear (p + s * z) s hc hs, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [DemandCurve.linear_apply hx]; ring
  · have h1 : (DemandCurve.linear (p + s * z) s hc hs : DemandCurve g).demand p =
        1 + (p + s * z - p) / s := by
      -- demand at a price at which some units are demanded
      have hx : 0 < 1 + z := by linarith
      have hval : (DemandCurve.linear (p + s * z) s hc hs : DemandCurve g) (1 + z) = p := by
        rw [DemandCurve.linear_apply hx]; ring
      have e : 1 + (p + s * z - p) / s = 1 + z := by field_simp; ring
      rw [e]
      refine le_antisymm ?_ ((DemandCurve.le_apply_iff _ hp.1 hx).1 hval.ge)
      by_contra hcon
      have h1 := hx.trans (not_le.1 hcon)
      have h2 := DemandCurve.apply_demand _ hp.1 h1
      rw [DemandCurve.linear_apply h1] at h2
      have h3 : s * (1 - (DemandCurve.linear (p + s * z) s hc hs : DemandCurve g).demand p) =
          s * (-z) := by linarith
      have := mul_left_cancel₀ hs0.ne' h3
      linarith [not_le.1 hcon]
    rw [h1]; field_simp; ring
  · change (DemandCurve.linear (p + s * z) s hc hs : DemandCurve g) 1 - p = s * z
    rw [DemandCurve.linear_one]; ring

end Economy

end PostedPrices
