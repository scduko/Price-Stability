/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum.RealSqrt
public import CompetitiveEquilibriumStability.Textbook.Adjustment
public import PostedPrices.Equilibrium.Convergence
public import PostedPrices.Models.MeanMarket
public import CompetitiveEquilibriumStability.Recovery.Rules

/-!
# Corollary 5: Scarf's example

Scarf's cyclic exchange economy has three households, each endowed with one unit of its own
good. Each consumes that good and the next in fixed equal proportions, with indices taken
cyclically. Using good 3 as numeraire and fixing wealth and the other prices gives the demand
function `dem α β a y = α / (y + a) + β / (y + 1)` for an ask `y`.

* `inv`: the inverse of this function, in closed form;
* `Params`, `market`, `economy`: the bounded version of the economy, for all bounds `0 < κ ≤ k` and
  `k + κ < 1 < ā`;
* `demand_eq`: demand is as in Scarf's example if clearing prices lie within the bounds;
* `W_eq`: the only equilibrium is `(1,1)`;
* `not_isStableAt`, `tendsto`: Corollary 5(i);
* `one_step_and_no_recovery`: Corollary 5(ii).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
* Herbert Scarf (1960), *Some Examples of Global Instability of the Competitive Equilibrium*,
  *International Economic Review* **1**(3), 157–172.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace Scarf

/-! ### Demand of two households with fixed proportions -/

/-- Demand `α / (y + a) + β / (y + 1)` at the own price `y`. -/
def dem (α β a y : ℝ) : ℝ := α / (y + a) + β / (y + 1)

/-- The inverse of `dem`, as a function of `u = 1 / x`. -/
def inv (α β a u : ℝ) : ℝ :=
  ((α + β) * u - (1 + a) + √(((1 - a) + (α - β) * u) ^ 2 + 4 * α * β * u ^ 2)) / 2

variable {α β a u : ℝ}

lemma inv_add_pos (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) :
    0 < inv α β a u + a ∧ 0 < inv α β a u + 1 := by
  set R := ((1 - a) + (α - β) * u) ^ 2 + 4 * α * β * u ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : (1 - a) - (α + β) * u < √R := by
    rcases le_or_gt 1 a with h | h
    · have : 0 < (α + β) * u := by positivity
      linarith [Real.sqrt_nonneg R]
    · refine Real.lt_sqrt_of_sq_lt ?_
      have : 0 < 4 * α * (1 - a) * u := by have := sub_pos.2 h; positivity
      rw [hR]; nlinarith
  have h2 : -(1 - a) - (α + β) * u < √R := by
    rcases le_or_gt a 1 with h | h
    · have : 0 < (α + β) * u := by positivity
      linarith [Real.sqrt_nonneg R]
    · refine Real.lt_sqrt_of_sq_lt ?_
      have : 0 < 4 * β * (a - 1) * u := by have := sub_pos.2 h; positivity
      rw [hR]; nlinarith
  unfold inv
  rw [← hR]
  constructor <;> linarith

lemma dem_inv (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) : dem α β a (inv α β a u) = u⁻¹ := by
  obtain ⟨h1, h2⟩ := inv_add_pos (a := a) hα hβ hu
  have hq : (inv α β a u + a) * (inv α β a u + 1) =
      u * (α * (inv α β a u + 1) + β * (inv α β a u + a)) := by
    have hs := Real.sq_sqrt (show 0 ≤ ((1 - a) + (α - β) * u) ^ 2 + 4 * α * β * u ^ 2 by positivity)
    unfold inv
    set r := √(((1 - a) + (α - β) * u) ^ 2 + 4 * α * β * u ^ 2)
    nlinarith
  unfold dem
  rw [div_add_div _ _ h1.ne' h2.ne', div_eq_iff (by positivity), hq]
  field_simp

/-- The difference quotient of demand. -/
lemma dem_sub_dem {y y' : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1) (h1' : 0 < y' + a)
    (h2' : 0 < y' + 1) :
    dem α β a y' - dem α β a y =
      (y - y') * (α / ((y + a) * (y' + a)) + β / ((y + 1) * (y' + 1))) := by
  unfold dem
  field_simp
  ring

lemma dem_lt_dem_iff (hα : 0 < α) (hβ : 0 < β) {y y' : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1)
    (h1' : 0 < y' + a) (h2' : 0 < y' + 1) : dem α β a y < dem α β a y' ↔ y' < y := by
  rw [← sub_pos, dem_sub_dem h1 h2 h1' h2', mul_pos_iff_of_pos_right (by positivity), sub_pos]

lemma dem_le_dem_iff (hα : 0 < α) (hβ : 0 < β) {y y' : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1)
    (h1' : 0 < y' + a) (h2' : 0 < y' + 1) : dem α β a y ≤ dem α β a y' ↔ y' ≤ y := by
  rw [← not_lt, dem_lt_dem_iff hα hβ h1' h2' h1 h2, not_lt]

/-- `inv` is the inverse of demand. -/
lemma le_inv_iff (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) {y : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1) :
    y ≤ inv α β a u ↔ u⁻¹ ≤ dem α β a y := by
  obtain ⟨h3, h4⟩ := inv_add_pos (a := a) hα hβ hu
  rw [← dem_inv (a := a) hα hβ hu, dem_le_dem_iff hα hβ h3 h4 h1 h2]

lemma inv_lt_iff (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) {y : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1) :
    inv α β a u < y ↔ dem α β a y < u⁻¹ := by
  rw [← not_le, le_inv_iff hα hβ hu h1 h2, not_le]

lemma lt_inv_iff (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) {y : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1) :
    y < inv α β a u ↔ u⁻¹ < dem α β a y := by
  obtain ⟨h3, h4⟩ := inv_add_pos (a := a) hα hβ hu
  rw [← dem_inv (a := a) hα hβ hu, dem_lt_dem_iff hα hβ h3 h4 h1 h2]

lemma inv_eq_iff (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) {y : ℝ} (h1 : 0 < y + a) (h2 : 0 < y + 1) :
    inv α β a u = y ↔ dem α β a y = u⁻¹ := by
  constructor
  · rintro rfl; exact dem_inv hα hβ hu
  · intro h
    refine le_antisymm (not_lt.1 fun h' ↦ ?_) ((le_inv_iff hα hβ hu h1 h2).2 h.ge)
    exact absurd ((lt_inv_iff hα hβ hu h1 h2).1 h') (by rw [h]; exact lt_irrefl _)

lemma continuous_inv : Continuous fun z : ℝ × ℝ × ℝ × ℝ ↦ inv z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold inv; fun_prop

/-! ### The bounded economy -/

/-- Bounds `k` and `ā` for the prices of both goods and the margin `κ`. -/
structure Params where
  /-- The value of an unsold unit. -/
  k : ℝ
  /-- The margin. -/
  κ : ℝ
  /-- The highest ask. -/
  abar : ℝ
  κ_pos : 0 < κ
  κ_le : κ ≤ k
  lt_one : k + κ < 1
  one_lt : 1 < abar

variable (π : Params)

namespace Params

lemma k_pos : 0 < π.k := π.κ_pos.trans_le π.κ_le
lemma k_lt_one : π.k < 1 := by linarith [π.lt_one, π.κ_pos]

/-- A positive lower bound on clearing prices in Scarf's example. -/
def low : ℝ := π.k ^ 2 / π.abar

lemma low_pos : 0 < π.low := div_pos (pow_pos π.k_pos 2) (by linarith [π.one_lt])

lemma low_mul : π.low * π.abar = π.k ^ 2 := div_mul_cancel₀ _ (by linarith [π.one_lt])

lemma low_le_sq : π.low ≤ π.k ^ 2 := div_le_self (by positivity) π.one_lt.le

lemma low_le : π.low ≤ π.k := π.low_le_sq.trans (by nlinarith [π.k_pos, π.k_lt_one])

end Params

/-- The market with explicit bounds `b` and `B` on the magnitude of inverse demand slopes. -/
def market : Market (Fin 2) where
  k _ := π.k
  abar _ := π.abar
  κ := π.κ
  b := π.low ^ 2 / (2 * π.abar)
  B := (4 * π.abar) ^ 2 / π.k
  k_nonneg _ := π.k_pos.le
  κ_pos := π.κ_pos
  b_pos := div_pos (pow_pos π.low_pos 2) (by linarith [π.one_lt])
  b_le_B := by
    have h1 := π.k_pos
    have h2 := π.k_lt_one
    have h3 := π.one_lt
    have h4 : π.low ^ 2 ≤ 1 := pow_le_one₀ π.low_pos.le (π.low_le.trans h2.le)
    calc π.low ^ 2 / (2 * π.abar) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      _ ≤ (4 * π.abar) ^ 2 / π.k := (one_le_div h1).2 (by nlinarith)
  le_abar _ := by linarith [π.lt_one, π.one_lt]

/-- Truncation to `[k + κ, ā]`. -/
def trunc (z : ℝ) : ℝ := max (π.k + π.κ) (min z π.abar)

lemma trunc_mem (z : ℝ) : π.k + π.κ ≤ trunc π z ∧ trunc π z ≤ π.abar :=
  ⟨le_max_left _ _, max_le (by linarith [π.lt_one, π.one_lt]) (min_le_right _ _)⟩

lemma trunc_of_mem {z : ℝ} (h1 : π.k + π.κ ≤ z) (h2 : z ≤ π.abar) : trunc π z = z := by
  unfold trunc; rw [min_eq_left h2, max_eq_right h1]

lemma trunc_le_of_ge {z : ℝ} (h : π.k + π.κ ≤ z) : trunc π z ≤ z :=
  max_le h (min_le_left _ _)

lemma trunc_of_le {z : ℝ} (h : z ≤ π.k + π.κ) : trunc π z = π.k + π.κ := by
  unfold trunc; exact max_eq_left ((min_le_left _ _).trans h)

lemma continuous_trunc : Continuous (trunc π) := by unfold trunc; fun_prop

/-- What we need to know about the parameters of a demand function: they lie between the bounds, and
the clearing price is not too low. -/
structure Admissible (α β a : ℝ) : Prop where
  α_mem : π.k ≤ α ∧ α ≤ π.abar
  β_mem : π.k ≤ β ∧ β ≤ π.abar
  a_mem : π.k ≤ a ∧ a ≤ π.abar
  low : 1 ≤ dem α β a π.low

variable {π}

lemma Admissible.clearing_mem (h : Admissible π α β a) :
    π.low ≤ inv α β a 1 ∧ inv α β a 1 ≤ 2 * π.abar := by
  have hk := π.k_pos
  have hα : 0 < α := hk.trans_le h.α_mem.1
  have hβ : 0 < β := hk.trans_le h.β_mem.1
  have ha : 0 < a := hk.trans_le h.a_mem.1
  have hl := π.low_pos
  have hā := π.one_lt
  constructor
  · rw [le_inv_iff hα hβ one_pos (by linarith) (by linarith), inv_one]; exact h.low
  · refine le_of_lt ((inv_lt_iff hα hβ one_pos (by linarith) (by linarith)).2 ?_)
    rw [inv_one]
    have h1 : α / (2 * π.abar + a) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [h.α_mem.2]
    have h2 : β / (2 * π.abar + 1) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [h.β_mem.2]
    unfold dem; linarith

/-- If the shifted demand curve is at an ask in `[k, ā]`, prices are bounded, and bounded away from
the points at which demand is infinite. -/
lemma Admissible.bounds (h : Admissible π α β a)
    (hv : inv α β a u + (trunc π (inv α β a 1) - inv α β a 1) ∈ Icc π.k π.abar) :
    (π.low ≤ inv α β a u + a ∧ inv α β a u + a ≤ 4 * π.abar) ∧
      (π.low ≤ inv α β a u + 1 ∧ inv α β a u + 1 ≤ 4 * π.abar) := by
  have hk := π.k_pos
  have hk1 := π.k_lt_one
  have hl := π.low_pos
  have hlk := π.low_le
  have hā := π.one_lt
  have hκ := π.κ_le
  obtain ⟨hc1, hc2⟩ := h.clearing_mem
  have ha := h.a_mem
  set c := inv α β a 1
  set y := inv α β a u
  obtain ⟨hv1, hv2⟩ := hv
  have htr := trunc_mem π c
  have hupper : y ≤ 3 * π.abar := by linarith [π.κ_pos]
  have hlower : π.low ≤ y + π.k := by
    rcases le_total (π.k + π.κ) c with h1 | h1
    · linarith [trunc_le_of_ge π h1]
    · rw [trunc_of_le π h1] at hv1; linarith
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The demand curve** `v(x) = ṽ(x) + [c̃] - c̃`, where `ṽ` is the inverse of demand and
`c̃ = ṽ(1)`. -/
def curve (h : Admissible π α β a) (j : Fin 2) : DemandCurve ((market π).good j) :=
  have hα : 0 < α := π.k_pos.trans_le h.α_mem.1
  have hβ : 0 < β := π.k_pos.trans_le h.β_mem.1
  have hanti : ∀ {x x' : ℝ}, 0 < x → x ≤ x' → inv α β a x'⁻¹ ≤ inv α β a x⁻¹ := by
    intro x x' hx hxx'
    have hx' := hx.trans_le hxx'
    obtain ⟨h1, h2⟩ := inv_add_pos (a := a) hα hβ (inv_pos.2 hx')
    rw [le_inv_iff hα hβ (inv_pos.2 hx) h1 h2, dem_inv hα hβ (inv_pos.2 hx'), inv_inv, inv_inv]
    exact hxx'
  DemandCurve.ofIoi (fun x ↦ inv α β a x⁻¹ + (trunc π (inv α β a 1) - inv α β a 1))
    (by
      have h1 : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioi 0) :=
        continuousOn_inv₀.mono fun x hx ↦ (ne_of_gt hx)
      have h2 : Continuous fun u : ℝ ↦ inv α β a u := by unfold inv; fun_prop
      exact (h2.comp_continuousOn h1).add continuousOn_const)
    (fun x hx x' _ hxx' ↦ add_le_add_left (hanti hx hxx') _)
    (by
      simp only [inv_one, add_sub_cancel]
      exact trunc_mem π _)
    (by
      intro x x' hx hxx' h1 h2
      have hx' := hx.trans hxx'
      have hb1 := h.bounds h1
      have hb2 := h.bounds h2
      have hl := π.low_pos
      have hk := π.k_pos
      have hā := π.one_lt
      have hmono := hanti hx hxx'.le
      have hdem := dem_sub_dem (α := α) (β := β) (hl.trans_le hb1.1.1) (hl.trans_le hb1.2.1)
        (hl.trans_le hb2.1.1) (hl.trans_le hb2.2.1)
      rw [dem_inv hα hβ (inv_pos.2 hx), dem_inv hα hβ (inv_pos.2 hx'), inv_inv, inv_inv] at hdem
      set y := inv α β a x⁻¹
      set y' := inv α β a x'⁻¹
      set s := α / ((y + a) * (y' + a)) + β / ((y + 1) * (y' + 1)) with hs
      have hd : 0 ≤ y - y' := sub_nonneg.2 hmono
      -- the slope of demand is bounded
      have hs1 : s ≤ 2 * π.abar / π.low ^ 2 := by
        have e1 : α / ((y + a) * (y' + a)) ≤ π.abar / π.low ^ 2 := by
          rw [sq]
          exact div_le_div₀ (by linarith) h.α_mem.2 (by positivity)
            (mul_le_mul hb1.1.1 hb2.1.1 hl.le (hl.le.trans hb1.1.1))
        have e2 : β / ((y + 1) * (y' + 1)) ≤ π.abar / π.low ^ 2 := by
          rw [sq]
          exact div_le_div₀ (by linarith) h.β_mem.2 (by positivity)
            (mul_le_mul hb1.2.1 hb2.2.1 hl.le (hl.le.trans hb1.2.1))
        rw [hs, two_mul, add_div]; exact add_le_add e1 e2
      have hs2 : π.k / (4 * π.abar) ^ 2 ≤ s := by
        have e1 : π.k / (4 * π.abar) ^ 2 ≤ α / ((y + a) * (y' + a)) := by
          rw [sq]
          refine div_le_div₀ hα.le h.α_mem.1 (mul_pos (hl.trans_le hb1.1.1) (hl.trans_le hb2.1.1))
            (mul_le_mul hb1.1.2 hb2.1.2 (hl.trans_le hb2.1.1).le (by linarith))
        have e2 : 0 ≤ β / ((y + 1) * (y' + 1)) :=
          div_nonneg hβ.le (mul_pos (hl.trans_le hb1.2.1) (hl.trans_le hb2.2.1)).le
        rw [hs]; linarith
      have e :
          y + (trunc π (inv α β a 1) - inv α β a 1) - (y' + (trunc π (inv α β a 1) - inv α β a 1)) =
        y - y' := by ring
      rw [e, hdem]
      change π.low ^ 2 / (2 * π.abar) * ((y - y') * s) ≤ y - y' ∧
        y - y' ≤ (4 * π.abar) ^ 2 / π.k * ((y - y') * s)
      constructor
      · calc π.low ^ 2 / (2 * π.abar) * ((y - y') * s) ≤
              π.low ^ 2 / (2 * π.abar) * ((y - y') * (2 * π.abar / π.low ^ 2)) := by gcongr
          _ = y - y' := by field_simp
      · calc y - y' = (4 * π.abar) ^ 2 / π.k * ((y - y') * (π.k / (4 * π.abar) ^ 2)) := by
               field_simp
          _ ≤ _ := by gcongr)

lemma curve_apply (h : Admissible π α β a) (j : Fin 2) {x : ℝ} (hx : 0 < x) :
    curve h j x = inv α β a x⁻¹ + (trunc π (inv α β a 1) - inv α β a 1) := by
  unfold curve; exact DemandCurve.ofIoi_apply hx

lemma clearing_curve (h : Admissible π α β a) (j : Fin 2) :
    (curve h j).clearing = trunc π (inv α β a 1) := by
  change curve h j 1 = _
  rw [curve_apply h j one_pos, inv_one]; ring

/-- Demand is as in Scarf's example if the clearing price lies within the bounds. -/
lemma demand_curve (h : Admissible π α β a) (j : Fin 2) (hc1 : π.k + π.κ ≤ inv α β a 1)
    (hc2 : inv α β a 1 ≤ π.abar) {y : ℝ} (hy : π.k ≤ y) : (curve h j).demand y = dem α β a y := by
  have hα : 0 < α := π.k_pos.trans_le h.α_mem.1
  have hβ : 0 < β := π.k_pos.trans_le h.β_mem.1
  have ha : 0 < a := π.k_pos.trans_le h.a_mem.1
  have hy0 : 0 < y := π.k_pos.trans_le hy
  have hd : 0 < dem α β a y := by unfold dem; positivity
  have key : ∀ x, 0 < x → (x ≤ (curve h j).demand y ↔ x ≤ dem α β a y) := by
    intro x hx
    rw [← (curve h j).le_apply_iff hy hx, curve_apply h j hx, trunc_of_mem π hc1 hc2, sub_self,
      add_zero, le_inv_iff hα hβ (inv_pos.2 hx) (by linarith) (by linarith), inv_inv]
  refine le_antisymm ?_ ((key _ hd).2 le_rfl)
  rcases ((curve h j).demand_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact hd.le
  · exact (key _ h0).1 le_rfl

/-! ### The economy -/

/-- Demand for goods 1 and 2 in Scarf's example if the price of the good alone is changed to `y`.
The two goods have the indices `0` and `1`. -/
def scarfDemand : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ :=
  ![fun y p ↦ p 0 / (y + p 1) + 1 / (1 + y), fun y p ↦ p 0 / (p 0 + y) + p 1 / (y + 1)]

/-- The coefficients `α`, `β` and `a` of the two demand functions. -/
def coefα (_ : Fin 2) (p : Fin 2 → ℝ) : ℝ := p 0
/-- The coefficients `α`, `β` and `a` of the two demand functions. -/
def coefβ (j : Fin 2) (p : Fin 2 → ℝ) : ℝ := (![1, p 1] : Fin 2 → ℝ) j
/-- The coefficients `α`, `β` and `a` of the two demand functions. -/
def coefa (j : Fin 2) (p : Fin 2 → ℝ) : ℝ := (![p 1, p 0] : Fin 2 → ℝ) j

lemma dem_coef (j : Fin 2) (y : ℝ) (p : Fin 2 → ℝ) :
    dem (coefα j p) (coefβ j p) (coefa j p) y = scarfDemand j y p := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change p 0 / (y + p 1) + 1 / (y + 1) = p 0 / (y + p 1) + 1 / (1 + y); rw [add_comm y 1]
  · change p 0 / (y + p 0) + p 1 / (y + 1) = p 0 / (p 0 + y) + p 1 / (y + 1); rw [add_comm y (p 0)]

/-- Excess demand in Scarf's example. -/
theorem excess_demand {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1) :
    scarfDemand 0 (p 0) p - 1 = p 0 * (1 - p 1) / ((1 + p 0) * (p 0 + p 1)) ∧
      scarfDemand 1 (p 1) p - 1 = p 1 * (p 0 - 1) / ((1 + p 1) * (p 0 + p 1)) := by
  constructor
  · change p 0 / (p 0 + p 1) + 1 / (1 + p 0) - 1 = _
    field_simp; ring
  · change p 0 / (p 0 + p 1) + p 1 / (p 1 + 1) - 1 = _
    field_simp; ring

lemma mem_A {p : Fin 2 → ℝ} : p ∈ (market π).A ↔ ∀ j, π.k ≤ p j ∧ p j ≤ π.abar := Iff.rfl

lemma admissible {p : Fin 2 → ℝ} (hp : p ∈ (market π).A) (j : Fin 2) :
    Admissible π (coefα j p) (coefβ j p) (coefa j p) := by
  have h0 := mem_A.1 hp 0
  have h1 := mem_A.1 hp 1
  have hk := π.k_pos
  have hk1 := π.k_lt_one
  have hā := π.one_lt
  have hl := π.low_pos
  have hlk := π.low_le
  have hl2 := π.low_le_sq
  have hla := π.low_mul
  revert j
  refine Fin.forall_fin_two.2 ⟨⟨h0, ⟨hk1.le, hā.le⟩, h1, ?_⟩, ⟨h0, h1, h0, ?_⟩⟩
  · rw [dem_coef]
    change 1 ≤ p 0 / (π.low + p 1) + 1 / (1 + π.low)
    rw [div_add_div _ _ (by linarith) (by linarith),
      le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    have e1 : π.low * p 1 ≤ π.k ^ 2 := by rw [← hla]; exact mul_le_mul_of_nonneg_left h1.2 hl.le
    nlinarith [mul_le_mul_of_nonneg_right h0.1 hl.le, mul_le_mul_of_nonneg_right hlk hl.le]
  · rw [dem_coef]
    change 1 ≤ p 0 / (p 0 + π.low) + p 1 / (π.low + 1)
    rw [div_add_div _ _ (by linarith) (by linarith),
      le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    have e1 : π.k ^ 2 ≤ p 1 * p 0 := by
      rw [sq]; exact mul_le_mul h1.1 h0.1 hk.le (hk.le.trans h1.1)
    nlinarith [mul_le_mul_of_nonneg_right h1.1 hl.le, mul_le_mul_of_nonneg_right hlk hl.le]

variable (π)

/-- **The bounded Scarf economy.** Demand depends on mean asks. There is one state. Firms may still
hold any beliefs about the demand curves and the posted prices that they face. -/
def economy : Economy (market π) Unit where
  v j P _ := curve (admissible ((market π).means_mem P) j) j

/-- The clearing prices `c̃` in Scarf's example. -/
def clear (p : Fin 2 → ℝ) (j : Fin 2) : ℝ := inv (coefα j p) (coefβ j p) (coefa j p) 1

variable {π}

lemma c_eq (j : Fin 2) (P : (market π).Posted) :
    (economy π).c j P () = trunc π (clear ((market π).means P) j) :=
  clearing_curve (admissible ((market π).means_mem P) j) j

lemma cu_eq {p : Fin 2 → ℝ} (hp : p ∈ (market π).A) (j : Fin 2) :
    (economy π).cu p () j = trunc π (clear p j) := by
  unfold Economy.cu; rw [c_eq, Market.means_uni hp]

/-- If the clearing price of a good in Scarf's example lies within the bounds, demand for this good
is as in this example. -/
theorem demand_eq (j : Fin 2) (P : (market π).Posted)
    (hc : clear ((market π).means P) j ∈ Icc (π.k + π.κ) π.abar) {y : ℝ}
    (hy : y ∈ ((market π).good j).A) :
    (economy π).D j y P () = scarfDemand j y ((market π).means P) := by
  rw [← dem_coef]
  exact demand_curve (admissible ((market π).means_mem P) j) j hc.1 hc.2 hy.1

lemma clear_closed_form (p : Fin 2 → ℝ) :
    clear p 0 = ((p 0 - p 1) + √((p 0 - p 1) ^ 2 + 4 * p 0)) / 2 ∧
      clear p 1 = ((p 1 - 1) + √((p 1 - 1) ^ 2 + 4 * p 0 * p 1)) / 2 := by
  constructor
  · change ((p 0 + 1) * 1 - (1 + p 1) +
      √(((1 - p 1) + (p 0 - 1) * 1) ^ 2 + 4 * p 0 * 1 * 1 ^ 2)) / 2 = _
    ring_nf
  · change ((p 0 + p 1) * 1 - (1 + p 0) +
      √(((1 - p 0) + (p 0 - p 1) * 1) ^ 2 + 4 * p 0 * p 1 * 1 ^ 2)) / 2 = _
    ring_nf

lemma continuous_clear (j : Fin 2) : Continuous fun p ↦ clear p j := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [(clear_closed_form _).1]; fun_prop
  · simp only [(clear_closed_form _).2]; fun_prop

/-- Clearing prices are continuous in posted prices. -/
theorem continuousClearing : (economy π).ContinuousClearing () := fun j ↦ by
  simp only [c_eq]
  exact (continuous_trunc π).comp ((continuous_clear j).comp Market.continuous_means)

/-- The clearing price of a good exceeds its price if there is excess demand. -/
lemma clear_sign {p : Fin 2 → ℝ} (hp : p ∈ (market π).A) :
    ((p 0 < clear p 0 ↔ p 1 < 1) ∧ (clear p 0 < p 0 ↔ 1 < p 1)) ∧
      ((p 1 < clear p 1 ↔ 1 < p 0) ∧ (clear p 1 < p 1 ↔ p 0 < 1)) := by
  have hk := π.k_pos
  have h0 : 0 < p 0 := hk.trans_le (mem_A.1 hp 0).1
  have h1 : 0 < p 1 := hk.trans_le (mem_A.1 hp 1).1
  have hpos : ∀ j, 0 < coefα j p ∧ 0 < coefβ j p ∧ 0 < coefa j p := by
    refine Fin.forall_fin_two.2 ⟨⟨h0, one_pos, h1⟩, h0, h1, h0⟩
  have hpj : ∀ j, 0 < p j := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have key : ∀ j, (p j < clear p j ↔ 0 < scarfDemand j (p j) p - 1) ∧
      (clear p j < p j ↔ scarfDemand j (p j) p - 1 < 0) := by
    intro j
    obtain ⟨ha, hb, hc⟩ := hpos j
    have hj := hpj j
    unfold clear
    rw [lt_inv_iff ha hb one_pos (by linarith) (by linarith),
      inv_lt_iff ha hb one_pos (by linarith) (by linarith), dem_coef, inv_one, sub_pos, sub_neg]
    exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨e0, e1⟩ := excess_demand h0 h1
  have hneg : ∀ {x y : ℝ}, 0 < x → (x * y < 0 ↔ y < 0) := fun hx ↦
    ⟨fun h ↦ by_contra fun hy ↦ absurd h (not_lt.2 (mul_nonneg hx.le (not_lt.1 hy))),
      mul_neg_of_pos_of_neg hx⟩
  have hd0 : 0 < (1 + p 0) * (p 0 + p 1) := by positivity
  have hd1 : 0 < (1 + p 1) * (p 0 + p 1) := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(key 0).1, e0, div_pos_iff_of_pos_right hd0, mul_pos_iff_of_pos_left h0, sub_pos]
  · rw [(key 0).2, e0, div_lt_iff₀ hd0, zero_mul, hneg h0, sub_neg]
  · rw [(key 1).1, e1, div_pos_iff_of_pos_right hd1, mul_pos_iff_of_pos_left h1, sub_pos]
  · rw [(key 1).2, e1, div_lt_iff₀ hd1, zero_mul, hneg h1, sub_neg]

/-- A truncated number is below or above the number only at the bounds. -/
lemma trunc_eq_bound {z x : ℝ} (h : trunc π z = x) :
    (x < z → x = π.abar) ∧ (z < x → x = π.k + π.κ) := by
  unfold trunc at h
  constructor
  · intro hlt
    rcases max_choice (π.k + π.κ) (min z π.abar) with h1 | h1 <;>
      rcases min_choice z π.abar with h2 | h2
    · have := le_max_right (π.k + π.κ) (min z π.abar); rw [h, h2] at this; linarith
    · have := le_max_right (π.k + π.κ) (min z π.abar)
      rw [h2] at this h1
      linarith [π.lt_one, π.one_lt]
    · rw [h1, h2] at h; linarith
    · rw [h1, h2] at h; exact h.symm
  · intro hlt
    rcases max_choice (π.k + π.κ) (min z π.abar) with h1 | h1
    · rw [← h, h1]
    · rw [h1] at h; have := min_le_left z π.abar; linarith

lemma one_mem : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ (market π).A := fun _ ↦ ⟨π.k_lt_one.le, π.one_lt.le⟩

lemma clear_one : clear (fun _ ↦ 1) = fun _ ↦ 1 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  funext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [(clear_closed_form _).1]; norm_num [h4]
  · rw [(clear_closed_form _).2]; norm_num [h4]

/-- **The only equilibrium is `(1,1)`.** -/
theorem W_eq : (economy π).W () = {fun _ ↦ 1} := by
  ext p
  rw [Economy.mem_W_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, h⟩
    have h0 := trunc_eq_bound ((cu_eq hp 0).symm.trans (congrFun h 0))
    have h1 := trunc_eq_bound ((cu_eq hp 1).symm.trans (congrFun h 1))
    obtain ⟨⟨s0, s0'⟩, s1, s1'⟩ := clear_sign hp
    have hl := π.lt_one
    have hā := π.one_lt
    have e0 : p 0 = 1 := by
      rcases lt_trichotomy (p 0) 1 with h | h | h
      · have e1 := h1.2 (s1'.2 h)
        have e2 := h0.1 (s0.2 (by linarith))
        linarith
      · exact h
      · have e1 := h1.1 (s1.2 h)
        have e2 := h0.2 (s0'.2 (by linarith))
        linarith
    have e1 : p 1 = 1 := by
      rcases lt_trichotomy (p 1) 1 with h | h | h
      · have := h0.1 (s0.2 h); linarith
      · exact h
      · have := h0.2 (s0'.2 h); linarith
    funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨e0, e1⟩
  · rintro rfl
    refine ⟨one_mem, funext fun j ↦ ?_⟩
    rw [cu_eq one_mem, clear_one]
    exact trunc_of_mem π π.lt_one.le π.one_lt.le

/-! ### Instability of the adjustment process -/

/-- The derivative of clearing prices at the equilibrium, with the matrix
`[[1, -1/2], [1/2, 1]]`. -/
def deriv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
    (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]

lemma hasFDerivAt_clear : HasFDerivAt clear deriv (fun _ ↦ 1) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  set p : Fin 2 → ℝ := fun _ ↦ 1 with hp
  have d0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0) (ContinuousLinearMap.proj (R := ℝ) 0) p :=
    hasFDerivAt_apply 0 p
  have d1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1) (ContinuousLinearMap.proj (R := ℝ) 1) p :=
    hasFDerivAt_apply 1 p
  unfold deriv
  rw [hasFDerivAt_pi]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have e : (fun q ↦ clear q 0) = fun q : Fin 2 → ℝ ↦
        ((q 0 - q 1) + √((q 0 - q 1) * (q 0 - q 1) + 4 * q 0)) * (1 / 2) := by
      funext q; rw [(clear_closed_form q).1, sq]; ring
    rw [e]
    have h1 := (((d0.fun_sub d1).fun_mul (d0.fun_sub d1)).fun_add (d0.const_mul 4)).sqrt
      (by simp [hp])
    have h2 := ((d0.fun_sub d1).fun_add h1).mul_const (1 / 2)
    refine h2.congr_fderiv ?_
    ext v
    simp [hp, h4]
    ring
  · have e : (fun q ↦ clear q 1) = fun q : Fin 2 → ℝ ↦
        ((q 1 - 1) + √((q 1 - 1) * (q 1 - 1) + 4 * (q 0 * q 1))) * (1 / 2) := by
      funext q; rw [(clear_closed_form q).2, sq, mul_assoc]; ring
    rw [e]
    have h1 :=
      (((d1.sub_const 1).fun_mul (d1.sub_const 1)).fun_add ((d0.fun_mul d1).const_mul 4)).sqrt
      (by simp [hp])
    have h2 := ((d1.sub_const 1).fun_add h1).mul_const (1 / 2)
    refine h2.congr_fderiv ?_
    ext v
    simp [hp, h4]
    ring

lemma one_mem_interior : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ interior (market π).A := by
  rw [(market π).A_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
  intro j _
  change (1 : ℝ) ∈ interior (Icc π.k π.abar)
  rw [interior_Icc]; exact ⟨π.k_lt_one, π.one_lt⟩

/-- The derivative `D_p c(p*, θ)` at the equilibrium. -/
theorem hasFDerivAt_cu : HasFDerivAt (fun p ↦ (economy π).cu p ()) deriv (fun _ ↦ 1) := by
  refine hasFDerivAt_clear.congr_of_eventuallyEq ?_
  have h : ∀ j, ∀ᶠ q in 𝓝 (fun _ ↦ 1 : Fin 2 → ℝ), π.k + π.κ < clear q j ∧ clear q j < π.abar := by
    intro j
    have hc := (continuous_clear j).continuousAt (x := fun _ ↦ 1)
    have h1 : clear (fun _ ↦ 1) j = 1 := congrFun clear_one j
    exact (hc.eventually_const_lt (by simp only [h1]; exact π.lt_one)).and
      (hc.eventually_lt_const (by simp only [h1]; exact π.one_lt))
  filter_upwards [h 0, h 1, isOpen_interior.mem_nhds one_mem_interior] with q h0 h1 hq
  funext j
  rw [cu_eq (interior_subset hq)]
  revert j
  exact Fin.forall_fin_two.2 ⟨trunc_of_mem π h0.1.le h0.2.le, trunc_of_mem π h1.1.le h1.2.le⟩

/-- The derivative has the eigenvalue `1 + i/2`. -/
lemma mem_spectrum_deriv : (1 + Complex.I / 2 : ℂ) ∈ spectrum ℂ (cmatrix deriv) := by
  rw [← spectrum_cmap, mem_spectrum_iff]
  have hd : ∀ v : Fin 2 → ℝ, deriv v = ![v 0 - 1 / 2 * v 1, 1 / 2 * v 0 + v 1] := by
    intro v
    funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨cvec ![1, 0] - Complex.I • cvec ![0, 1], fun h ↦ ?_, ?_⟩
  · have := congrFun h 0
    simp [cvec] at this
  · rw [map_sub, map_smul, cmap_cvec, cmap_cvec, hd, hd]
    funext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [cvec]; ring
    · simp [cvec]
      have := Complex.I_mul_I
      linear_combination (1 / 2 : ℂ) * this

lemma one_lt_norm : 1 < ‖(1 + Complex.I / 2 : ℂ)‖ := by
  rw [← one_lt_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp

/-- **Corollary 5(i)**, instability: the unique equilibrium of the bounded Scarf economy is unstable
if firms clear each market at last period's demand. -/
theorem not_isStableAt : ¬ IsStableAt (fun p ↦ (economy π).cu p ()) (fun _ ↦ 1) := by
  refine Economy.not_isStableAt_adjustment _ (by rw [W_eq]; exact mem_singleton _)
    hasFDerivAt_cu.differentiableAt (μ := 1 + Complex.I / 2) ?_ one_lt_norm
  rw [hasFDerivAt_cu.fderiv]
  exact mem_spectrum_deriv

/-- **Corollary 5(i)**, convergence: the turnaway signal in Scarf's economy gives convergence to
the unique
equilibrium under optimal pricing and positive prior mass on each seller's realised market path. -/
theorem tendsto {X : Fin 2 → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)]
    {sig : ∀ j, (market π).Asks → Unit → X j} {β : ℝ} {a : ℕ → (market π).Asks}
    {φ : ∀ j, Firm → PricingRule ((market π).good j) ((market π).Obs (X j) (ℝ × ℝ))}
    {Q : ∀ j, Firm → Measure (ℕ → (market π).Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : (economy π).Follows ownC measurable_ownC sig φ (ae volume) a fun _ ↦ ())
    (hopt : ∀ j, ∀ᵐ i, ((market π).view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {(economy π).truth j (sig j) a fun _ ↦ ()} ≠ 0) :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝 ((market π).uni fun _ ↦ 1)) :=
  Economy.tendsto_unique hβ0 hβ1 hfol hopt htruth (θ' := ()) (Eventually.of_forall fun _ ↦ rfl)
    continuousClearing W_eq

end Scarf

/-! ### Part (ii): one good -/

namespace OneGood

variable {M : Market Unit} {Θ : Set ℝ} {lo hi : ℝ}

lemma feasible (hlo : M.k () + M.κ ≤ lo) (hhi : hi ≤ M.abar ()) (hΘ : Θ ⊆ Ioo lo hi) :
    M.Feasible fun _ (θ : Θ) _ ↦ (θ : ℝ) := fun _ _ θ _ ↦
  ⟨hlo.trans (hΘ θ.2).1.le, (hΘ θ.2).2.le.trans hhi⟩

/-- **Corollary 5(ii).** In a one-good family with clearing prices dense in a feasible interval,
the adjustment rule goes directly to the unique equilibrium. Under prices and sales alone, any
rule allowing settlement at every state's competitive price fails to guarantee recovery. -/
theorem one_step_and_no_recovery (hlo : M.k () + M.κ ≤ lo) (hhi : hi ≤ M.abar ())
    (hΘ : Θ ⊆ Ioo lo hi)
    (hdense : Ioo lo hi ⊆ closure Θ) :
    let E := meanEconomy M _ (feasible hlo hhi hΘ)
    (∀ θ : Θ, E.W θ = {fun _ ↦ (θ : ℝ)}) ∧
      (∀ (θ : Θ) (a : ℕ → M.Asks), E.IsAdjustmentPath (fun _ ↦ θ) a →
        ∀ t, 1 ≤ t → (a t).posted = M.uni fun _ ↦ (θ : ℝ)) ∧
      ∀ Φ : RuleProfile M, (∀ θ₀ : Θ, E.CanSettle Φ θ₀ fun _ ↦ (θ₀ : ℝ)) →
        ∀ θ : Θ, ¬ E.GuaranteesRecovery Φ θ fun _ ↦ (θ : ℝ) := by
  intro E
  have hA : ∀ θ : Θ, (fun _ ↦ (θ : ℝ) : Unit → ℝ) ∈ M.A := fun θ _ ↦
    ⟨by
      have h1 := (hΘ θ.2).1
      have h2 := M.κ_pos
      change M.k () ≤ (θ : ℝ); linarith, (hΘ θ.2).2.le.trans hhi⟩
  have hW : ∀ θ : Θ, E.W θ = {fun _ ↦ (θ : ℝ)} := by
    intro θ
    ext p
    rw [mem_W_meanEconomy, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.symm, by rintro rfl; exact ⟨hA θ, rfl⟩⟩
  refine ⟨hW, fun θ a ha t ht ↦ ?_, fun Φ hΦ θ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [ha.posted_eq s]
    congr 1
    cases s with
    | zero => funext j; exact c_meanEconomy _ _ _
    | succ s => rw [Function.iterate_succ_apply']; funext j; exact c_meanEconomy _ _ _
  · refine Economy.not_guaranteesRecovery (Or.inr ⟨?_, hW θ⟩) ?_
    · have : (fun p ↦ E.cu p θ) = fun _ _ ↦ (θ : ℝ) := by
        funext p j; exact c_meanEconomy _ _ _
      rw [this]; exact continuousOn_const
    · refine ⟨{p | p () ∈ Ioo lo hi}, ?_, ?_⟩
      · exact (isOpen_Ioo.preimage (continuous_apply ())).mem_nhds (hΘ θ.2)
      · intro p hp
        have hcont : Continuous fun z : ℝ ↦ (fun _ ↦ z : Unit → ℝ) := by fun_prop
        have h1 : (fun _ ↦ p () : Unit → ℝ) ∈ closure ((fun z : ℝ ↦ (fun _ ↦ z : Unit → ℝ)) '' Θ) :=
          image_closure_subset_closure_image hcont ⟨p (), hdense hp, rfl⟩
        refine closure_mono ?_ h1
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, hΦ ⟨z, hz⟩⟩

end OneGood

end PostedPrices
