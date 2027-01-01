/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The market for a single good

This file formalizes the single-good model of Section 2. Posted prices and inverse demand
determine total sales and marginal value. A seller's ask then determines its sales and the
volume of turnaways.

## Encoding

* A posted price function `P_j : (0,1] → A_j` is stored as a function on `ℝ`, extended by the lowest
  price `k_j` on `(-∞, 0]` and by `P_j(1)` on `[1, ∞)`. The extension is again nondecreasing and
  left-continuous, and it is determined by the values on `(0,1]`, so `PostedPrice g` is the set
  `𝒫_j` of the paper (`PostedPrice.ext_Ioc`, `PostedPrice.ofIoc`).
* A demand curve `v : (0,∞) → ℝ` is stored as a function on `ℝ` that vanishes on `(-∞, 0]`, so
  `DemandCurve g` is the set `𝒱_j` of the paper (`DemandCurve.ext_Ioi`).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- Bounds on asks, independent of demand restrictions. -/
structure PriceBounds where
  /-- Lowest ask. -/
  k : ℝ
  /-- Upper endpoint of the admissible ask interval. -/
  abar : ℝ
  k_nonneg : 0 ≤ k
  k_lt_abar : k < abar

namespace PriceBounds

variable (g : PriceBounds)

/-- Admissible prices before any further restrictions on entry. -/
def A : Set ℝ := Icc g.k g.abar

/-- Width of the price interval. -/
def V : ℝ := g.abar - g.k

lemma V_pos : 0 < g.V := sub_pos.2 g.k_lt_abar
lemma k_mem : g.k ∈ g.A := ⟨le_rfl, g.k_lt_abar.le⟩
lemma abar_mem : g.abar ∈ g.A := ⟨g.k_lt_abar.le, le_rfl⟩
lemma mem_A {g : PriceBounds} {y : ℝ} : y ∈ g.A ↔ g.k ≤ y ∧ y ≤ g.abar := Iff.rfl

end PriceBounds

/-- The constants that describe the market for one good: the value `k` of an unsold unit, the
highest ask `abar`, and the numbers `κ`, `b`, `B` of Assumption 1. The inequality `k + κ ≤ abar`
follows from Assumption 1(i) as soon as there is a demand curve. -/
structure Good where
  /-- The value of an unsold unit. -/
  k : ℝ
  /-- The highest ask. -/
  abar : ℝ
  /-- Lower bound on the margin at the clearing price. -/
  κ : ℝ
  /-- Lower bound on the rate of decline of inverse demand within the ask interval. -/
  b : ℝ
  /-- Upper bound on the rate of decline of inverse demand within the ask interval. -/
  B : ℝ
  k_nonneg : 0 ≤ k
  κ_pos : 0 < κ
  b_pos : 0 < b
  b_le_B : b ≤ B
  le_abar : k + κ ≤ abar

namespace Good

/-- Forget the margin and slope assumptions when forming posted schedules. -/
@[simps] abbrev bounds (g : Good) : PriceBounds :=
  ⟨g.k, g.abar, g.k_nonneg, by linarith [g.κ_pos, g.le_abar]⟩

instance : Coe Good PriceBounds := ⟨bounds⟩

/-- The interval `A_j = [k_j, ā_j]` of possible asks. -/
abbrev A (g : Good) : Set ℝ := g.bounds.A

/-- The width `ā_j - k_j` of the ask interval bounds a seller's profit per period. -/
def V (g : Good) : ℝ := g.abar - g.k

variable (g : Good)

lemma B_pos : 0 < g.B := g.b_pos.trans_le g.b_le_B
lemma κ_le_V : g.κ ≤ g.V := by have := g.le_abar; unfold V; linarith
lemma V_pos : 0 < g.V := g.κ_pos.trans_le g.κ_le_V
lemma k_lt_abar : g.k < g.abar := by have := g.V_pos; unfold V at this; linarith
lemma k_mem : g.k ∈ g.A := ⟨le_rfl, g.k_lt_abar.le⟩
lemma abar_mem : g.abar ∈ g.A := ⟨g.k_lt_abar.le, le_rfl⟩
lemma one_le_B_div_b : 1 ≤ g.B / g.b := (one_le_div g.b_pos).2 g.b_le_B
lemma margin_mem : g.k + g.κ ∈ g.A := ⟨by linarith [g.κ_pos], g.le_abar⟩

variable {g}
lemma mem_A {y : ℝ} : y ∈ g.A ↔ g.k ≤ y ∧ y ≤ g.abar := Iff.rfl

end Good

/-! ### Posted prices and demand curves -/

/-- The quantile schedule of asks for one good. On positive ranks up to one, it takes feasible
values, is monotone and is continuous from the left. The specified extensions make equality on
these ranks sufficient for equality of schedules. -/
structure PostedPrice (g : PriceBounds) where
  /-- The scheduled price at rank `x`. -/
  toFun : ℝ → ℝ
  mono' : Monotone toFun
  leftCts' : ∀ x, ContinuousWithinAt toFun (Iic x) x
  mem' : ∀ x, toFun x ∈ g.A
  eq_low' : ∀ x ≤ 0, toFun x = g.k
  eq_high' : ∀ x, 1 ≤ x → toFun x = toFun 1

/-- Inverse demand on positive quantities, continuous and nonincreasing. This suffices to define
sales and marginal value. -/
structure ValueCurve where
  /-- Marginal willingness to pay for additional supply once `x` units are sold. -/
  toFun : ℝ → ℝ
  eq_zero' : ∀ x ≤ 0, toFun x = 0
  cont' : ContinuousOn toFun (Ioi 0)
  anti' : AntitoneOn toFun (Ioi 0)

/-- The set `𝒱_j` of functions `v : (0,∞) → ℝ` that have the properties required in Assumption 1. -/
structure DemandCurve (g : Good) extends ValueCurve where
  one_mem' : toFun 1 ∈ Icc (g.k + g.κ) g.abar
  slope' : ∀ x x', 0 < x → x < x' → toFun x ∈ g.A → toFun x' ∈ g.A →
    g.b * (x' - x) ≤ toFun x - toFun x' ∧ toFun x - toFun x' ≤ g.B * (x' - x)

variable {g : Good}

namespace PostedPrice

variable {g : PriceBounds}

instance : CoeFun (PostedPrice g) fun _ ↦ ℝ → ℝ := ⟨toFun⟩

@[ext] lemma ext {P P' : PostedPrice g} (h : ∀ x, P x = P' x) : P = P' := by
  cases P; cases P'; congr; exact funext h

variable (P : PostedPrice g)

lemma mono : Monotone P := P.mono'
lemma leftCts (x : ℝ) : ContinuousWithinAt P (Iic x) x := P.leftCts' x
lemma mem (x : ℝ) : P x ∈ g.A := P.mem' x
lemma k_le (x : ℝ) : g.k ≤ P x := (P.mem x).1
lemma le_abar (x : ℝ) : P x ≤ g.abar := (P.mem x).2
lemma eq_low {x : ℝ} (hx : x ≤ 0) : P x = g.k := P.eq_low' x hx
lemma eq_high {x : ℝ} (hx : 1 ≤ x) : P x = P 1 := P.eq_high' x hx
lemma measurable : Measurable P := P.mono.measurable

/-- Posted prices are determined by the prices of the units in `(0,1]`. -/
lemma ext_Ioc {P P' : PostedPrice g} (h : ∀ x ∈ Ioc (0 : ℝ) 1, P x = P' x) : P = P' := by
  ext x
  rcases le_or_gt x 0 with h0 | h0
  · rw [P.eq_low h0, P'.eq_low h0]
  rcases le_or_gt x 1 with h1 | h1
  · exact h x ⟨h0, h1⟩
  · rw [P.eq_high h1.le, P'.eq_high h1.le, h 1 ⟨one_pos, le_rfl⟩]

/-- Every nondecreasing and left-continuous function from `(0,1]` to `A_j` is a posted price
function. -/
def ofIoc (f : ℝ → ℝ) (hmono : MonotoneOn f (Ioc 0 1))
    (hcts : ∀ x ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt f (Ioc 0 x) x)
    (hmem : ∀ x ∈ Ioc (0 : ℝ) 1, f x ∈ g.A) : PostedPrice g where
  toFun x := if x ≤ 0 then g.k else f (min x 1)
  mono' := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (hmem _ ⟨lt_min (not_le.1 h2) one_pos, min_le_right _ _⟩).1
    · exact absurd (hxy.trans h2) h1
    · exact hmono ⟨lt_min (not_le.1 h1) one_pos, min_le_right _ _⟩
        ⟨lt_min (not_le.1 h2) one_pos, min_le_right _ _⟩ (min_le_min_right 1 hxy)
  leftCts' := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · refine (continuousWithinAt_const (b := g.k)).congr (fun y hy ↦ ?_) ?_
      · exact ite_eq_left (le_trans hy hx)
      · exact ite_eq_left hx
    · have hm : min x 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hx one_pos, min_le_right _ _⟩
      have h1 : ContinuousWithinAt (fun y ↦ f (min y 1)) (Ioc 0 x) x := by
        refine ContinuousWithinAt.comp (t := Ioc 0 (min x 1)) (hcts _ hm) ?_ ?_
        · exact (continuous_id.min continuous_const).continuousWithinAt
        · intro y hy
          exact ⟨lt_min hy.1 one_pos, min_le_min_right 1 hy.2⟩
      have h2 : ContinuousWithinAt (fun y ↦ if y ≤ 0 then g.k else f (min y 1)) (Ioc 0 x) x :=
        h1.congr (fun y hy ↦ ite_eq_right (not_le.2 hy.1)) (ite_eq_right (not_le.2 hx))
      exact h2.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hx)
  mem' := by
    intro x
    split_ifs with h
    · exact g.k_mem
    · exact hmem _ ⟨lt_min (not_le.1 h) one_pos, min_le_right _ _⟩
  eq_low' := fun x hx ↦ ite_eq_left hx
  eq_high' := by
    intro x hx
    rw [ite_eq_right (by linarith : ¬ x ≤ 0), ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0),
      min_eq_right hx, min_self]

lemma ofIoc_apply {f : ℝ → ℝ} {h1 h2 h3} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (ofIoc f h1 h2 h3 : PostedPrice g) x = f x := by
  change (if x ≤ 0 then g.k else f (min x 1)) = f x
  rw [ite_eq_right (not_le.2 hx.1), min_eq_left hx.2]

/-- The uniform price `p`. -/
def uniform (p : ℝ) (hp : p ∈ g.A) : PostedPrice g :=
  ofIoc (fun _ ↦ p) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ hp)

lemma uniform_apply {p : ℝ} (hp : p ∈ g.A) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    uniform p hp x = p := ofIoc_apply hx

/-- Supply `F_j(y)` computed from the ranks at which the posted price is at most `y`. -/
def supply (y : ℝ) : ℝ := volume.real {x ∈ Ioc (0 : ℝ) 1 | P x ≤ y}

/-- The amount on offer at prices below `y`. -/
def supplyBelow (y : ℝ) : ℝ := volume.real {x ∈ Ioc (0 : ℝ) 1 | P x < y}

end PostedPrice

namespace ValueCurve

instance : CoeFun ValueCurve fun _ ↦ ℝ → ℝ := ⟨toFun⟩

@[ext] lemma ext {v v' : ValueCurve} (h : ∀ x, v x = v' x) : v = v' := by
  cases v; cases v'; congr; exact funext h

variable (v : ValueCurve)

lemma eq_zero {x : ℝ} (hx : x ≤ 0) : v x = 0 := v.eq_zero' x hx
lemma cont : ContinuousOn v (Ioi 0) := v.cont'
lemma anti : AntitoneOn v (Ioi 0) := v.anti'
lemma continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt v x :=
  v.cont.continuousAt (Ioi_mem_nhds hx)
lemma le_of_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : v y ≤ v x := v.anti hx (hx.trans_le h) h

/-- Value curves are determined by their values on `(0,∞)`. -/
lemma ext_Ioi {v v' : ValueCurve} (h : ∀ x, 0 < x → v x = v' x) : v = v' := by
  ext x
  rcases le_or_gt x 0 with h0 | h0
  · rw [v.eq_zero h0, v'.eq_zero h0]
  · exact h x h0

/-- Build a value curve from a function on `(0,∞)`. -/
def ofIoi (f : ℝ → ℝ) (hc : ContinuousOn f (Ioi 0)) (ha : AntitoneOn f (Ioi 0)) : ValueCurve where
  toFun x := if 0 < x then f x else 0
  eq_zero' x hx := ite_eq_right (not_lt.2 hx)
  cont' := hc.congr fun x hx ↦ ite_eq_left hx
  anti' := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only [hx, hy, ite_true]
    exact ha hx hy hxy

lemma ofIoi_apply {f : ℝ → ℝ} {h1 h2} {x : ℝ} (hx : 0 < x) : ofIoi f h1 h2 x = f x := ite_eq_left hx

end ValueCurve

namespace DemandCurve

instance : CoeFun (DemandCurve g) fun _ ↦ ℝ → ℝ := ⟨fun v ↦ v.toFun⟩
instance : CoeOut (DemandCurve g) ValueCurve := ⟨toValueCurve⟩

lemma toValueCurve_injective : Function.Injective (toValueCurve : DemandCurve g → ValueCurve) := by
  intro v v' h
  cases v; cases v'; congr

@[ext] lemma ext {v v' : DemandCurve g} (h : ∀ x, v x = v' x) : v = v' :=
  toValueCurve_injective (ValueCurve.ext h)

variable (v : DemandCurve g)

lemma one_mem : v 1 ∈ Icc (g.k + g.κ) g.abar := v.one_mem'
lemma one_mem_A : v 1 ∈ g.A := ⟨by linarith [v.one_mem.1, g.κ_pos], v.one_mem.2⟩

lemma slope {x x' : ℝ} (hx : 0 < x) (h : x ≤ x') (h1 : v x ∈ g.A) (h2 : v x' ∈ g.A) :
    g.b * (x' - x) ≤ v x - v x' ∧ v x - v x' ≤ g.B * (x' - x) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact v.slope' x x' hx h h1 h2

/-- Demand curves are determined by their values on `(0,∞)`. -/
lemma ext_Ioi {v v' : DemandCurve g} (h : ∀ x, 0 < x → v x = v' x) : v = v' :=
  toValueCurve_injective (ValueCurve.ext_Ioi h)

/-- Build a demand curve from a function on `(0,∞)`. -/
def ofIoi (f : ℝ → ℝ) (hc : ContinuousOn f (Ioi 0)) (ha : AntitoneOn f (Ioi 0))
    (h1 : f 1 ∈ Icc (g.k + g.κ) g.abar)
    (hs : ∀ x x', 0 < x → x < x' → f x ∈ g.A → f x' ∈ g.A →
      g.b * (x' - x) ≤ f x - f x' ∧ f x - f x' ≤ g.B * (x' - x)) : DemandCurve g where
  toValueCurve := ValueCurve.ofIoi f hc ha
  one_mem' := by simpa [ValueCurve.ofIoi] using h1
  slope' := by
    intro x x' hx hxx'
    have hx' : 0 < x' := hx.trans hxx'
    rw [ValueCurve.ofIoi_apply hx, ValueCurve.ofIoi_apply hx']
    exact hs x x' hx hxx'

lemma ofIoi_apply {f : ℝ → ℝ} {h1 h2 h3 h4} {x : ℝ} (hx : 0 < x) :
    (ofIoi f h1 h2 h3 h4 : DemandCurve g) x = f x := ite_eq_left hx

/-- Linear inverse demand `x ↦ c + s (1 - x)` on positive quantities, with clearing price `c`
and slope `−s` for `s ∈ [b, B]`. -/
def linear (c s : ℝ) (hc : c ∈ Icc (g.k + g.κ) g.abar) (hs : s ∈ Icc g.b g.B) :
    DemandCurve g :=
  ofIoi (fun x ↦ c + s * (1 - x)) (by fun_prop)
    (fun x _ y _ hxy ↦ by
      have : 0 < s := g.b_pos.trans_le hs.1
      dsimp only; nlinarith)
    (by simpa using hc)
    (fun x x' _ hxx' _ _ ↦ by
      have h1 : 0 < x' - x := sub_pos.2 hxx'
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right hs.1 h1.le]
      · nlinarith [mul_le_mul_of_nonneg_right hs.2 h1.le])

lemma linear_apply {c s : ℝ} {hc hs} {x : ℝ} (hx : 0 < x) :
    (linear c s hc hs : DemandCurve g) x = c + s * (1 - x) := ofIoi_apply hx

lemma linear_one {c s : ℝ} {hc hs} : (linear c s hc hs : DemandCurve g) 1 = c := by
  rw [linear_apply one_pos]; ring

/-- Demand `D_j(y)` is the supremum of positive quantities whose marginal value is at least `y`.
It is zero when the set is empty. -/
def demand (y : ℝ) : ℝ := sSup {x : ℝ | 0 < x ∧ y ≤ v x}

end DemandCurve

section

variable {g : PriceBounds}

/-! ### Sales, marginal value, rationing -/

/-- Sales `x_j` are the supremum of ranks at which value covers the posted price. -/
def sales (P : PostedPrice g) (v : ValueCurve) : ℝ :=
  sSup {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ P x ≤ v x}

/-- Marginal value `m_j` is the right limit of inverse demand at the volume sold. This uses
values at quantities above `x_j`, including when the entire stock sells. -/
def marginalValue (P : PostedPrice g) (v : ValueCurve) : ℝ :=
  Function.rightLim v (sales P v)

/-- At marginal value each tied seller sells the same fraction `ρ_j` of its unit. A positive
mass of tied sellers divides the residual sales proportionally. A tie of zero mass sells in
full by convention. -/
def tieShare (P : PostedPrice g) (v : ValueCurve) : ℝ :=
  if P.supply (marginalValue P v) - P.supplyBelow (marginalValue P v) = 0 then 1
  else (sales P v - P.supplyBelow (marginalValue P v)) /
    (P.supply (marginalValue P v) - P.supplyBelow (marginalValue P v))

/-- The fraction `σ_j(y)` of a unit sold by a seller asking `y`. -/
def share (y : ℝ) (P : PostedPrice g) (v : ValueCurve) : ℝ :=
  if y < marginalValue P v then 1 else if y = marginalValue P v then tieShare P v else 0

end

/-- The volume of turnaways at ask `y` is `q_j(y) = max (D_j(y) - F_j(y)) 0`. This is demand
left after supply at or below `y`. Some of it may be met at higher prices. -/
def turnedAway (y : ℝ) (P : PostedPrice g) (v : DemandCurve g) : ℝ :=
  max (v.demand y - P.supply y) 0

/-- The clearing price `c_j = v_j(1)`. -/
def DemandCurve.clearing (v : DemandCurve g) : ℝ := v 1

lemma DemandCurve.clearing_mem_A (v : DemandCurve g) : v.clearing ∈ g.A := v.one_mem_A

/-! ### Initial segments of `(0,1]` -/

/-- A subset of `(0,1]` that is closed downwards and under increasing limits is an interval
`(0,s]`. -/
lemma eq_Ioc_sSup {T : Set ℝ} (hT : T ⊆ Ioc 0 1)
    (hd : ∀ x ∈ T, ∀ y, 0 < y → y ≤ x → y ∈ T)
    (hc : ∀ z ∈ Ioc (0 : ℝ) 1, (∀ y, 0 < y → y < z → y ∈ T) → z ∈ T) :
    T = Ioc 0 (sSup T) := by
  have hbdd : BddAbove T := ⟨1, fun x hx ↦ (hT hx).2⟩
  ext z
  constructor
  · intro hz; exact ⟨(hT hz).1, le_csSup hbdd hz⟩
  · rintro ⟨h0, hz⟩
    have hne : T.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, Real.sSup_empty] at hz
      linarith
    have h1 : sSup T ≤ 1 := csSup_le hne fun x hx ↦ (hT hx).2
    refine hc z ⟨h0, hz.trans h1⟩ fun y hy hyz ↦ ?_
    obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup hne (hyz.trans_le hz)
    exact hd x hx y hy hyx.le

lemma sSup_mem_Icc_of_subset {T : Set ℝ} (hT : T ⊆ Ioc 0 1) : sSup T ∈ Icc (0 : ℝ) 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨x, hx⟩ := hne
    exact ⟨(hT hx).1.le.trans (le_csSup ⟨1, fun x hx ↦ (hT hx).2⟩ hx),
      csSup_le ⟨x, hx⟩ fun x hx ↦ (hT hx).2⟩

namespace PostedPrice

variable {g : PriceBounds}

variable (P : PostedPrice g)

lemma le_of_forall_lt {z y : ℝ} (hz : 0 < z) (h : ∀ x, 0 < x → x < z → P x ≤ y) : P z ≤ y := by
  have h1 : Tendsto P (𝓝[<] z) (𝓝 (P z)) :=
    (P.leftCts z).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with x hx using h x hx.1 hx.2

lemma setOf_le_eq (y : ℝ) : {x ∈ Ioc (0 : ℝ) 1 | P x ≤ y} = Ioc 0 (P.supply y) := by
  have h := eq_Ioc_sSup (T := {x ∈ Ioc (0 : ℝ) 1 | P x ≤ y}) (fun x hx ↦ hx.1)
    (fun x hx y' hy' hyx ↦ ⟨⟨hy', hyx.trans hx.1.2⟩, (P.mono hyx).trans hx.2⟩)
    (fun z hz hall ↦ ⟨hz, P.le_of_forall_lt hz.1 fun x hx hxz ↦ (hall x hx hxz).2⟩)
  have h2 := sSup_mem_Icc_of_subset (T := {x ∈ Ioc (0 : ℝ) 1 | P x ≤ y}) (fun x hx ↦ hx.1)
  have h3 : P.supply y = sSup {x ∈ Ioc (0 : ℝ) 1 | P x ≤ y} := by
    rw [supply]
    conv_lhs => rw [h]
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2.1]
  rw [h3]; exact h

/-- The second fact of Appendix A: `x ≤ F_j(y)` if and only if `P_j(x) ≤ y`. -/
lemma le_supply_iff {z y : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : z ≤ P.supply y ↔ P z ≤ y := by
  have h := Set.ext_iff.1 (P.setOf_le_eq y) z
  constructor
  · intro h1; exact (h.2 ⟨hz.1, h1⟩).2
  · intro h1; exact (h.1 ⟨hz, h1⟩).2

lemma supply_lt_iff {z y : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : P.supply y < z ↔ y < P z := by
  rw [← not_le, P.le_supply_iff hz, not_le]

lemma supply_nonneg (y : ℝ) : 0 ≤ P.supply y := measureReal_nonneg

lemma supplyBelow_nonneg (y : ℝ) : 0 ≤ P.supplyBelow y := measureReal_nonneg

lemma volume_real_Ioc01 : volume.real (Ioc (0 : ℝ) 1) = 1 := by simp [measureReal_def]

lemma supply_le_one (y : ℝ) : P.supply y ≤ 1 := by
  rw [← volume_real_Ioc01]
  exact measureReal_mono (fun x hx ↦ hx.1) (by simp)

lemma supplyBelow_le_supply (y : ℝ) : P.supplyBelow y ≤ P.supply y :=
  measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    (ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1))

lemma supply_mono : Monotone P.supply := fun _ _ h ↦
  measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩)
    (ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1))

lemma supplyBelow_mono : Monotone P.supplyBelow := fun _ _ h ↦
  measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.trans_le h⟩)
    (ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1))

lemma supply_le_supplyBelow {y y' : ℝ} (h : y < y') : P.supply y ≤ P.supplyBelow y' :=
  measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt h⟩)
    (ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1))

/-- If all prices up to the unit `z` are below `y`, at least `z` units are on offer below `y`. -/
lemma le_supplyBelow {z y : ℝ} (hz : z ≤ 1) (h : ∀ x ∈ Ioo 0 z, P x < y) :
    z ≤ P.supplyBelow y := by
  rcases le_or_gt z 0 with h0 | h0
  · exact h0.trans (P.supplyBelow_nonneg y)
  have : volume.real (Ioo 0 z) = z := by simp [measureReal_def, h0.le]
  rw [← this]
  exact measureReal_mono (fun x hx ↦ ⟨⟨hx.1, hx.2.le.trans hz⟩, h x hx⟩)
    (ne_top_of_le_ne_top (by simp) (measure_mono (t := Ioc (0 : ℝ) 1) fun _ hx ↦ hx.1))

/-- If all prices from the unit `z` on are at least `y`, at most `z` units are on offer
below `y`. -/
lemma supplyBelow_le {z y : ℝ} (hz : 0 ≤ z) (h : ∀ x ∈ Ioc z 1, y ≤ P x) :
    P.supplyBelow y ≤ z := by
  have : volume.real (Ioc 0 z) = z := by simp [measureReal_def, hz]
  rw [← this]
  refine measureReal_mono (fun x hx ↦ ⟨hx.1.1, ?_⟩) (by simp)
  by_contra hxz
  exact absurd (h x ⟨not_le.1 hxz, hx.1.2⟩) (not_le.2 hx.2)

end PostedPrice

namespace DemandCurve

variable (v : DemandCurve g)

/-- Section 2.2: the bound `D_j(y) ≤ 1 + V/b`. -/
lemma le_of_le_apply {x y : ℝ} (hy : g.k ≤ y) (h : y ≤ v x) : x ≤ 1 + g.V / g.b := by
  rcases le_or_gt x 1 with h1 | h1
  · have := div_pos g.V_pos g.b_pos; linarith
  · have h2 : v x ≤ v 1 := v.le_of_le one_pos h1.le
    have h3 := (v.slope one_pos h1.le v.one_mem_A ⟨hy.trans h, h2.trans v.one_mem.2⟩).1
    have h4 : x - 1 ≤ g.V / g.b := by
      rw [le_div_iff₀ g.b_pos]
      have := v.one_mem.2
      unfold Good.V
      nlinarith
    linarith

lemma bddAbove_demand {y : ℝ} (hy : g.k ≤ y) : BddAbove {x : ℝ | 0 < x ∧ y ≤ v x} :=
  ⟨1 + g.V / g.b, fun _ hx ↦ v.le_of_le_apply hy hx.2⟩

lemma demand_nonneg (y : ℝ) : 0 ≤ v.demand y := Real.sSup_nonneg fun _ hx ↦ hx.1.le

lemma demand_le {y : ℝ} (hy : g.k ≤ y) : v.demand y ≤ 1 + g.V / g.b := by
  rcases {x : ℝ | 0 < x ∧ y ≤ v x}.eq_empty_or_nonempty with h | h
  · rw [demand, h, Real.sSup_empty]
    have := div_pos g.V_pos g.b_pos; linarith
  · exact csSup_le h fun _ hx ↦ v.le_of_le_apply hy hx.2

/-- Equation (3): `v_j(x) ≥ y` if and only if `x ≤ D_j(y)`. -/
lemma le_apply_iff {x y : ℝ} (hy : g.k ≤ y) (hx : 0 < x) : y ≤ v x ↔ x ≤ v.demand y := by
  constructor
  · intro h; exact le_csSup (v.bddAbove_demand hy) ⟨hx, h⟩
  · intro h
    have hne : {x : ℝ | 0 < x ∧ y ≤ v x}.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [demand, hne, Real.sSup_empty] at h
      linarith
    have key : ∀ z, 0 < z → z < x → y ≤ v z := by
      intro z hz hzx
      obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup hne (hzx.trans_le h)
      exact hw.2.trans (v.le_of_le hz hzw.le)
    have h1 : Tendsto v (𝓝[<] x) (𝓝 (v x)) := (v.continuousAt hx).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz using key z hz.1 hz.2

lemma apply_lt_iff {x y : ℝ} (hy : g.k ≤ y) (hx : 0 < x) : v x < y ↔ v.demand y < x := by
  rw [← not_le, v.le_apply_iff hy hx, not_le]

/-- At a price at which demand is positive, the demand curve takes this price. -/
lemma apply_demand {y : ℝ} (hy : g.k ≤ y) (h : 0 < v.demand y) : v (v.demand y) = y := by
  refine le_antisymm ?_ ((v.le_apply_iff hy h).2 le_rfl)
  have h1 : Tendsto v (𝓝[>] (v.demand y)) (𝓝 (v (v.demand y))) :=
    (v.continuousAt h).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((v.apply_lt_iff hy (h.trans hz)).2 hz).le

end DemandCurve

/-- If a demand curve takes the price `y` at the quantity `x`, then demand at this price is `x`. -/
lemma DemandCurve.demand_eq_of_apply {g : Good} (v : DemandCurve g) {x y : ℝ} (hx : 0 < x)
    (hy : y ∈ g.A) (h : v x = y) : v.demand y = x := by
  have h1 : x ≤ v.demand y := (v.le_apply_iff hy.1 hx).1 h.ge
  refine le_antisymm (le_of_not_gt fun h2 ↦ ?_) h1
  have h3 := v.apply_demand hy.1 (hx.trans h2)
  have h4 := (v.slope' x (v.demand y) hx h2 (by rw [show v.toFun x = y from h]; exact hy)
    (by rw [show v.toFun (v.demand y) = y from h3]; exact hy)).1
  rw [show v.toFun x = y from h, show v.toFun (v.demand y) = y from h3, sub_self] at h4
  exact absurd h4 (not_le.2 (mul_pos g.b_pos (sub_pos.2 h2)))

/-! ### Basic facts about sales and the marginal value -/

section Static

variable {g : PriceBounds}

variable (P : PostedPrice g) (v : ValueCurve)

lemma salesSet_eq : {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ P x ≤ v x} = Ioc 0 (sales P v) := by
  refine eq_Ioc_sSup (fun x hx ↦ hx.1) (fun x hx y hy hyx ↦ ?_) (fun z hz hall ↦ ⟨hz, ?_⟩)
  · exact ⟨⟨hy, hyx.trans hx.1.2⟩, ((P.mono hyx).trans hx.2).trans (v.le_of_le hy hyx)⟩
  · have h1 : Tendsto P (𝓝[<] z) (𝓝 (P z)) :=
      (P.leftCts z).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
    have h2 : Tendsto v (𝓝[<] z) (𝓝 (v z)) := (v.continuousAt hz.1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hz.1] with x hx using (hall x hx.1 hx.2).2

lemma sales_mem : sales P v ∈ Icc (0 : ℝ) 1 := sSup_mem_Icc_of_subset fun _ hx ↦ hx.1
lemma sales_nonneg : 0 ≤ sales P v := (sales_mem P v).1
lemma sales_le_one : sales P v ≤ 1 := (sales_mem P v).2

variable {P v}

/-- Equation (24): units are sold as long as their price does not exceed their value. -/
lemma le_sales_iff {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : z ≤ sales P v ↔ P z ≤ v z := by
  have h := Set.ext_iff.1 (salesSet_eq P v) z
  exact ⟨fun h1 ↦ (h.2 ⟨hz.1, h1⟩).2, fun h1 ↦ (h.1 ⟨hz, h1⟩).2⟩

lemma sales_lt_iff {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : sales P v < z ↔ v z < P z := by
  rw [← not_le, le_sales_iff hz, not_le]

variable (P v)

lemma bddAbove_image_Ioi : BddAbove (v '' Ioi (sales P v)) := by
  refine ⟨max g.abar (v 1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := (sales_nonneg P v).trans_lt hx
  rcases le_or_gt x 1 with h1 | h1
  · exact (((sales_lt_iff ⟨hx0, h1⟩).1 hx).le.trans (P.le_abar x)).trans (le_max_left _ _)
  · exact (v.le_of_le one_pos h1.le).trans (le_max_right _ _)

/-- The marginal value is the limit of the demand curve at `x_j` from the right. -/
lemma tendsto_marginalValue :
    Tendsto v (𝓝[>] (sales P v)) (𝓝 (marginalValue P v)) := by
  have h := AntitoneOn.tendsto_nhdsGT (f := v) (x := sales P v)
    (v.anti.mono (Ioi_subset_Ioi (sales_nonneg P v))) (bddAbove_image_Ioi P v)
  have h2 : marginalValue P v = sSup (v '' Ioi (sales P v)) :=
    rightLim_eq_of_tendsto h
  rwa [h2]

variable {P v}

lemma apply_le_marginalValue {x : ℝ} (hx : sales P v < x) : v x ≤ marginalValue P v := by
  refine ge_of_tendsto (tendsto_marginalValue P v) ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with z hz
  exact v.le_of_le ((sales_nonneg P v).trans_lt hz.1) hz.2.le

lemma marginalValue_le_of_forall {y : ℝ} {z : ℝ} (hz : sales P v < z)
    (h : ∀ x, sales P v < x → x < z → v x ≤ y) : marginalValue P v ≤ y := by
  refine le_of_tendsto (tendsto_marginalValue P v) ?_
  filter_upwards [Ioo_mem_nhdsGT hz] with x hx using h x hx.1 hx.2

lemma le_marginalValue_of_forall {y : ℝ} {z : ℝ} (hz : sales P v < z)
    (h : ∀ x, sales P v < x → x < z → y ≤ v x) : y ≤ marginalValue P v := by
  refine ge_of_tendsto (tendsto_marginalValue P v) ?_
  filter_upwards [Ioo_mem_nhdsGT hz] with x hx using h x hx.1 hx.2

lemma exists_gt_of_lt_marginalValue {y z : ℝ} (hy : y < marginalValue P v) (hz : sales P v < z) :
    ∃ x, sales P v < x ∧ x < z ∧ y < v x := by
  have h := ((tendsto_marginalValue P v).eventually (lt_mem_nhds hy)).and
    (Ioo_mem_nhdsGT hz)
  obtain ⟨x, hx1, hx2⟩ := h.exists
  exact ⟨x, hx2.1, hx2.2, hx1⟩

/-- If something is sold, the marginal value is the value of the last unit sold. -/
lemma marginalValue_eq_of_pos (h : 0 < sales P v) : marginalValue P v = v (sales P v) :=
  tendsto_nhds_unique (tendsto_marginalValue P v)
    ((v.continuousAt h).mono_left nhdsWithin_le_nhds)

/-- If everything is sold, the marginal value is the value of the last unit. -/
lemma marginalValue_eq_one (h : sales P v = 1) : marginalValue P v = v 1 := by
  rw [marginalValue_eq_of_pos (by rw [h]; exact one_pos), h]

variable (P v)

lemma apply_one_le_marginalValue : v 1 ≤ marginalValue P v := by
  rcases (sales_le_one P v).eq_or_lt with h | h
  · exact (marginalValue_eq_one h).ge
  · exact apply_le_marginalValue h

/-- The marginal value is at most the highest price, if this is so for the value of the last
unit. -/
lemma marginalValue_le_of_apply_one {y : ℝ} (hy : g.abar ≤ y) (h1 : v 1 ≤ y) :
    marginalValue P v ≤ y := by
  rcases (sales_le_one P v).eq_or_lt with h | h
  · rwa [marginalValue_eq_one h]
  · refine marginalValue_le_of_forall h fun x hx hx1 ↦ ?_
    exact (((sales_lt_iff ⟨(sales_nonneg P v).trans_lt hx, hx1.le⟩).1 hx).le.trans
      (P.le_abar x)).trans hy

/-- Lemma 1(i): the sellers that ask less than `m_j` have at most the measure `x_j`. -/
lemma supplyBelow_marginalValue_le : P.supplyBelow (marginalValue P v) ≤ sales P v := by
  refine P.supplyBelow_le (sales_nonneg P v) fun x hx ↦ ?_
  have h1 : sales P v < x := hx.1
  refine marginalValue_le_of_forall h1 fun z hz hzx ↦ ?_
  have hz0 := (sales_nonneg P v).trans_lt hz
  exact ((sales_lt_iff ⟨hz0, hzx.le.trans hx.2⟩).1 hz).le.trans (P.mono hzx.le)

/-- Lemma 1(i): the sellers that ask at most `m_j` have at least the measure `x_j`. -/
lemma sales_le_supply_marginalValue : sales P v ≤ P.supply (marginalValue P v) := by
  rcases (sales_nonneg P v).eq_or_lt with h | h
  · rw [← h]; exact P.supply_nonneg _
  · rw [P.le_supply_iff ⟨h, sales_le_one P v⟩, marginalValue_eq_of_pos h]
    exact (le_sales_iff ⟨h, sales_le_one P v⟩).1 le_rfl

/-- Equation (25). -/
lemma supply_le_sales {y : ℝ} (hy : y < marginalValue P v) : P.supply y ≤ sales P v :=
  (P.supply_le_supplyBelow hy).trans (supplyBelow_marginalValue_le P v)

/-- Lemma 1(i): the share `ρ_j` lies between zero and one. -/
lemma tieShare_mem : tieShare P v ∈ Icc (0 : ℝ) 1 := by
  have h1 := supplyBelow_marginalValue_le P v
  have h2 := sales_le_supply_marginalValue P v
  unfold tieShare
  split_ifs with h
  · simp
  · have h3 : 0 < P.supply (marginalValue P v) - P.supplyBelow (marginalValue P v) :=
      lt_of_le_of_ne (by linarith) (Ne.symm h)
    exact ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩

/-- Lemma 1(i): with the share `ρ_j`, total sales are `x_j`. -/
lemma supplyBelow_add_tieShare_mul :
    P.supplyBelow (marginalValue P v) + tieShare P v *
      (P.supply (marginalValue P v) - P.supplyBelow (marginalValue P v)) = sales P v := by
  have h1 := supplyBelow_marginalValue_le P v
  have h2 := sales_le_supply_marginalValue P v
  unfold tieShare
  split_ifs with h
  · linarith
  · field_simp; ring

lemma share_mem (y : ℝ) : share y P v ∈ Icc (0 : ℝ) 1 := by
  unfold share
  split_ifs
  · simp
  · exact tieShare_mem P v
  · simp

lemma share_nonneg (y : ℝ) : 0 ≤ share y P v := (share_mem P v y).1
lemma share_le_one (y : ℝ) : share y P v ≤ 1 := (share_mem P v y).2

variable {P v}

lemma share_of_lt {y : ℝ} (h : y < marginalValue P v) : share y P v = 1 := ite_eq_left h

lemma share_of_eq {y : ℝ} (h : y = marginalValue P v) : share y P v = tieShare P v := by
  unfold share; rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h]

lemma share_of_gt {y : ℝ} (h : marginalValue P v < y) : share y P v = 0 := by
  unfold share; rw [ite_eq_right h.not_gt, ite_eq_right h.ne']

lemma le_marginalValue_of_share_pos {y : ℝ} (h : 0 < share y P v) : y ≤ marginalValue P v := by
  by_contra h1
  rw [share_of_gt (not_le.1 h1)] at h
  exact lt_irrefl _ h

/-- A seller who sells a strictly positive fraction of its unit but less than the whole unit
asks the marginal value. -/
lemma eq_marginalValue_of_share {y : ℝ} (h0 : 0 < share y P v) (h1 : share y P v < 1) :
    y = marginalValue P v := by
  rcases lt_trichotomy y (marginalValue P v) with h | h | h
  · rw [share_of_lt h] at h1; exact absurd h1 (lt_irrefl _)
  · exact h
  · rw [share_of_gt h] at h0; exact absurd h0 (lt_irrefl _)

variable (P v)

lemma share_antitone : Antitone fun y ↦ share y P v := by
  intro y y' h
  change share y' P v ≤ share y P v
  rcases lt_or_ge y (marginalValue P v) with h1 | h1
  · rw [share_of_lt h1]; exact share_le_one P v y'
  · rcases h.eq_or_lt with rfl | h2
    · exact le_rfl
    · rw [share_of_gt (h1.trans_lt h2)]; exact share_nonneg P v y

/-- When the mass offered exactly at marginal value is zero, the tie share is one. -/
lemma tieShare_eq_one_of_supply_eq (h : P.supply (marginalValue P v) =
    P.supplyBelow (marginalValue P v)) : tieShare P v = 1 := by
  unfold tieShare; rw [ite_eq_left (by rw [h, sub_self])]

/-- When total sales are one, the tie share at marginal value is one. -/
lemma tieShare_eq_one_of_sales (h : sales P v = 1) : tieShare P v = 1 := by
  have h2 := sales_le_supply_marginalValue P v
  have h3 := P.supply_le_one (marginalValue P v)
  have h4 : P.supply (marginalValue P v) = 1 := le_antisymm h3 (h ▸ h2)
  unfold tieShare
  split_ifs with h5
  · rfl
  · rw [h, h4] at *; exact div_self h5

lemma share_eq_one_of_sales {y : ℝ} (h : sales P v = 1) (hy : y ≤ marginalValue P v) :
    share y P v = 1 := by
  rcases hy.lt_or_eq with h1 | h1
  · exact share_of_lt h1
  · rw [share_of_eq h1, tieShare_eq_one_of_sales P v h]

end Static

/-! ### The clearing price and the marginal value -/

section Clearing

variable {P : PostedPrice g} {v : DemandCurve g}

/-- If everything is sold, the marginal value is the clearing price. -/
lemma marginalValue_eq_clearing (h : sales P v = 1) : marginalValue P v = v.clearing := by
  exact marginalValue_eq_one h

variable (P v)

/-- Lemma 1(i), first part. -/
lemma clearing_le_marginalValue : v.clearing ≤ marginalValue P v := by
  exact apply_one_le_marginalValue P v

lemma margin_le_marginalValue : g.k + g.κ ≤ marginalValue P v :=
  v.one_mem.1.trans (clearing_le_marginalValue P v)

lemma marginalValue_le_abar : marginalValue P v ≤ g.abar := by
  exact marginalValue_le_of_apply_one P v le_rfl v.one_mem.2

lemma marginalValue_mem_A : marginalValue P v ∈ g.A :=
  ⟨by linarith [margin_le_marginalValue P v, g.κ_pos], marginalValue_le_abar P v⟩

lemma slope_of_mem_Ioc {z : ℝ} (hz : z ∈ Ioc (sales P v) 1) :
    g.b * (1 - z) ≤ v z - v.clearing ∧ v z - v.clearing ≤ g.B * (1 - z) := by
  have h0 : 0 < z := (sales_nonneg P v).trans_lt hz.1
  have h1 : v 1 ≤ v z := v.le_of_le h0 hz.2
  exact v.slope h0 hz.2 ⟨v.one_mem_A.1.trans h1,
    ((sales_lt_iff ⟨h0, hz.2⟩).1 hz.1).le.trans (P.le_abar z)⟩ v.one_mem_A

/-- Lemma 1(i): `b (1 - x_j) ≤ m_j - c_j`. -/
lemma le_marginalValue_sub_clearing :
    g.b * (1 - sales P v) ≤ marginalValue P v - v.clearing := by
  rcases (sales_le_one P v).eq_or_lt with h | h
  · rw [marginalValue_eq_clearing h, h]; simp
  · have h1 : Tendsto (fun z ↦ v.clearing + g.b * (1 - z)) (𝓝[>] (sales P v))
        (𝓝 (v.clearing + g.b * (1 - sales P v))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h2 := le_of_tendsto_of_tendsto h1 (tendsto_marginalValue P v) (by
      filter_upwards [Ioo_mem_nhdsGT h] with z hz
      have := (slope_of_mem_Ioc P v ⟨hz.1, hz.2.le⟩).1
      linarith)
    linarith

/-- Lemma 1(i): `m_j - c_j ≤ B (1 - x_j)`. -/
lemma marginalValue_sub_clearing_le :
    marginalValue P v - v.clearing ≤ g.B * (1 - sales P v) := by
  rcases (sales_le_one P v).eq_or_lt with h | h
  · rw [marginalValue_eq_clearing h, h]; simp
  · have h1 : Tendsto (fun z ↦ v.clearing + g.B * (1 - z)) (𝓝[>] (sales P v))
        (𝓝 (v.clearing + g.B * (1 - sales P v))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h2 := le_of_tendsto_of_tendsto (tendsto_marginalValue P v) h1 (by
      filter_upwards [Ioo_mem_nhdsGT h] with z hz
      have := (slope_of_mem_Ioc P v ⟨hz.1, hz.2.le⟩).2
      linarith)
    linarith

/-- **Lemma 1(ii)**. Turnaways at an admissible ask `y` are positive exactly when `y < m_j`. -/
theorem turnedAway_pos_iff {y : ℝ} (hy : y ∈ g.A) :
    0 < turnedAway y P v ↔ y < marginalValue P v := by
  unfold turnedAway
  rw [lt_max_iff, or_iff_left (lt_irrefl _), sub_pos]
  constructor
  · intro h
    by_contra hm
    rw [not_lt] at hm
    have h1 : v.demand y ≤ sales P v := by
      by_contra h2
      rw [not_le] at h2
      -- `v` is constant between sales and demand, which contradicts Assumption 1(ii)
      obtain ⟨z, hz1, hz2⟩ := exists_between h2
      have hz0 := (sales_nonneg P v).trans_lt hz1
      have hd0 := hz0.trans hz2
      have e1 : v (v.demand y) = y := v.apply_demand hy.1 hd0
      have e2 : v z = y := le_antisymm ((apply_le_marginalValue hz1).trans hm)
        ((v.le_apply_iff hy.1 hz0).2 hz2.le)
      have h3 := (v.slope hz0 hz2.le (by rwa [e2]) (by rwa [e1])).1
      rw [e1, e2] at h3
      have := mul_pos g.b_pos (sub_pos.2 hz2)
      linarith
    exact absurd h (not_lt.2 ((h1.trans (sales_le_supply_marginalValue P v)).trans
      (P.supply_mono hm)))
  · intro h
    obtain ⟨z, hz1, -, hz2⟩ := exists_gt_of_lt_marginalValue h (lt_add_one (sales P v))
    have hz0 := (sales_nonneg P v).trans_lt hz1
    exact ((supply_le_sales P v h).trans_lt hz1).trans_le ((v.le_apply_iff hy.1 hz0).1 hz2.le)

lemma turnedAway_nonneg (y : ℝ) : 0 ≤ turnedAway y P v := le_max_right _ _

lemma turnedAway_eq_zero_iff {y : ℝ} (hy : y ∈ g.A) :
    turnedAway y P v = 0 ↔ marginalValue P v ≤ y := by
  rw [← not_lt, ← turnedAway_pos_iff P v hy, not_lt, le_antisymm_iff,
    and_iff_left (turnedAway_nonneg P v y)]

lemma share_of_sales_eq_one {y : ℝ} (h : sales P v = 1) :
    share y P v = if y ≤ v.clearing then 1 else 0 := by
  rw [← marginalValue_eq_clearing h]
  split_ifs with h1
  · exact share_eq_one_of_sales P v h h1
  · exact share_of_gt (not_le.1 h1)

/-- An ask below `k_j + κ` is always sold. -/
lemma share_eq_one_of_lt_margin {y : ℝ} (h : y < g.k + g.κ) : share y P v = 1 :=
  share_of_lt (h.trans_le (margin_le_marginalValue P v))

/-! ### Uniform prices -/

variable {P v}

section

variable {g : PriceBounds}

lemma supply_uniform_self {p : ℝ} (hp : p ∈ g.A) : (PostedPrice.uniform p hp).supply p = 1 := by
  refine le_antisymm (PostedPrice.supply_le_one _ _) ?_
  rw [PostedPrice.le_supply_iff _ ⟨one_pos, le_rfl⟩, PostedPrice.uniform_apply hp ⟨one_pos, le_rfl⟩]

lemma supplyBelow_uniform {p y : ℝ} (hp : p ∈ g.A) (hy : y ≤ p) :
    (PostedPrice.uniform p hp).supplyBelow y = 0 := by
  refine le_antisymm ?_ (PostedPrice.supplyBelow_nonneg _ _)
  refine PostedPrice.supplyBelow_le _ le_rfl fun x hx ↦ ?_
  rwa [PostedPrice.uniform_apply hp hx]

lemma supply_uniform_of_lt {p y : ℝ} (hp : p ∈ g.A) (h : y < p) :
    (PostedPrice.uniform p hp).supply y = 0 :=
  le_antisymm ((PostedPrice.supply_le_supplyBelow _ h).trans_eq (supplyBelow_uniform hp le_rfl))
    (PostedPrice.supply_nonneg _ _)

lemma supply_uniform_of_le {p y : ℝ} (hp : p ∈ g.A) (h : p ≤ y) :
    (PostedPrice.uniform p hp).supply y = 1 :=
  le_antisymm (PostedPrice.supply_le_one _ _)
    ((supply_uniform_self hp).symm.trans_le (PostedPrice.supply_mono _ h))

lemma supplyBelow_uniform_of_lt {p y : ℝ} (hp : p ∈ g.A) (hy : p < y) :
    (PostedPrice.uniform p hp).supplyBelow y = 1 := by
  refine le_antisymm ((PostedPrice.supplyBelow_le_supply _ _).trans
    (PostedPrice.supply_le_one _ _)) ?_
  refine PostedPrice.le_supplyBelow _ le_rfl fun x hx ↦ ?_
  rwa [PostedPrice.uniform_apply hp ⟨hx.1, hx.2.le⟩]

end

/-- At uniform prices, sales are the smaller of demand and supply. -/
lemma sales_uniform (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    sales (PostedPrice.uniform p hp) v = min (v.demand p) 1 := by
  have key : ∀ z ∈ Ioc (0 : ℝ) 1, z ≤ sales (PostedPrice.uniform p hp) v ↔ z ≤ v.demand p := by
    intro z hz
    rw [le_sales_iff hz, PostedPrice.uniform_apply hp hz, v.le_apply_iff hp.1 hz.1]
  apply le_antisymm
  · rcases (sales_nonneg (PostedPrice.uniform p hp) v).eq_or_lt with h | h
    · rw [← h]; exact le_min (v.demand_nonneg p) zero_le_one
    · exact le_min ((key _ ⟨h, sales_le_one _ _⟩).1 le_rfl) (sales_le_one _ _)
  · rcases (le_min (v.demand_nonneg p) zero_le_one).eq_or_lt with h | h
    · rw [← h]; exact sales_nonneg _ _
    · exact (key _ ⟨h, min_le_right _ _⟩).2 (min_le_left _ _)

/-- Lemma 1(iii), sales: at uniform prices, a seller that asks the common price sells
`1 + min {Z_j, 0}`, where `Z_j = D_j(p_j) - 1` is excess demand. -/
lemma share_uniform (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    share p (PostedPrice.uniform p hp) v = 1 + min (v.demand p - 1) 0 := by
  have hs := sales_uniform v hp
  have hm : 1 + min (v.demand p - 1) 0 = sales (PostedPrice.uniform p hp) v := by
    rw [hs, ← min_add_add_left]; simp
  rw [hm]
  set P := PostedPrice.uniform p hp with hP
  rcases lt_trichotomy p (marginalValue P v) with h | h | h
  · rw [share_of_lt h]
    have h1 := supply_le_sales P v h
    rw [supply_uniform_self] at h1
    exact le_antisymm h1 (sales_le_one _ _)
  · rw [share_of_eq h]
    have h1 := supplyBelow_add_tieShare_mul P v
    rw [← h, supplyBelow_uniform hp le_rfl, supply_uniform_self] at h1
    linarith
  · rw [share_of_gt h]
    rcases (sales_nonneg P v).eq_or_lt with h1 | h1
    · exact h1
    · exfalso
      have h2 := (le_sales_iff ⟨h1, sales_le_one P v⟩).1 le_rfl
      rw [hP, PostedPrice.uniform_apply hp ⟨h1, sales_le_one P v⟩, ← hP,
        ← marginalValue_eq_of_pos h1] at h2
      exact absurd h (not_lt.2 h2)

/-- **Lemma 1(iii)**. At the uniform price the volume of turnaways is `max {Z_j, 0}`. -/
lemma turnedAway_uniform (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    turnedAway p (PostedPrice.uniform p hp) v = max (v.demand p - 1) 0 := by
  rw [turnedAway, supply_uniform_self]

/-- Excess demand has the sign of the difference between the clearing price and the price. -/
lemma demand_sub_one_nonneg_iff (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    0 ≤ v.demand p - 1 ↔ p ≤ v.clearing := by
  rw [sub_nonneg, ← v.le_apply_iff hp.1 one_pos]; rfl

lemma demand_eq_one_iff (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    v.demand p = 1 ↔ v.clearing = p := by
  constructor
  · intro h
    have := v.apply_demand hp.1 (by rw [h]; exact one_pos)
    rwa [h] at this
  · intro h
    have h1 : 1 ≤ v.demand p := (v.le_apply_iff hp.1 one_pos).1 h.ge
    refine le_antisymm ?_ h1
    by_contra h2
    rw [not_le] at h2
    have h3 := v.apply_demand hp.1 (one_pos.trans h2)
    have h4 := (v.slope one_pos h2.le v.one_mem_A (by rwa [h3])).1
    rw [h3] at h4
    have : v 1 = p := h
    have := mul_pos g.b_pos (sub_pos.2 h2)
    linarith

lemma demand_sub_one_pos_iff (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    0 < v.demand p - 1 ↔ p < v.clearing := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, demand_sub_one_nonneg_iff v hp]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [eq_comm, sub_eq_zero, demand_eq_one_iff v hp, eq_comm]

lemma sales_uniform_eq_one (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) (h : p ≤ v.clearing) :
    sales (PostedPrice.uniform p hp) v = 1 := by
  rw [sales_uniform, min_eq_right]
  exact (v.le_apply_iff hp.1 one_pos).1 h

end Clearing

end PostedPrices
