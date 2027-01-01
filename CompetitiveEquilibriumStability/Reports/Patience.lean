/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Reports.LeadingDigits
public import PostedPrices.Models.Linear
public import CompetitiveEquilibriumStability.Extensions.PermanentShortage
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure

/-!
# The discount factor in Theorem 3 (Online Appendix OA.10)

The bound of Theorem 3 contains the factor `1/(1 - β)`. This file formalizes the example of Online
Appendix OA.10, which shows that this factor has no uniform bound in terms solely of
`V`, `κ`, `b` and `B`.

In the one-good example sellers expect a constant schedule at `1`. The state `U` has a point
mass of `1 - r` at zero and a uniform component on the unit interval of weight
`r = 4 (1 - β) / β`. The initial clearing price is `2`. Later clearing prices are one plus
the successive binary digits following the leading one in `U`, with zero digits for `U = 0`.
At date zero the queue at `1` reveals `U`. Increasing the ask by `w > 0` obscures the
distinction among draws at or below `w`.

* `Patience.isOptimal_rule` proves that for `4/5 < β < 1`, asking `1` initially and charging
  subsequent clearing prices is optimal.
* `Patience.follows`, `Patience.Γ_eq`, `Patience.surprise_eq`: if in truth `U = 0` and all firms do
  this, they always ask `1`, the pricing error is `1` in period `0` and `0` afterwards,
  and the surprise of every firm is `ln (1 / (1 - r))`, which is of the order of `1 - β`;
* `Patience.exists_lt_sum_Γ`: hence no constant can take the place of `K β` in Theorem 3 for all
  `β`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Patience

/-- One good with `k = 0`, `ā = 2`, `κ = b = 1` and `B = 2`. -/
def market : Market Unit where
  k _ := 0
  abar _ := 2
  κ := 1
  b := 1
  B := 2
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := one_pos
  b_le_B := one_le_two
  le_abar _ := by norm_num

/-- The demand curve `3 - x - max {x - 2 + U, 0}` of period `0`. (Only numbers `U` in `[0,1)`
matter; larger ones are replaced by `1`.) -/
def firstCurve (j : Unit) (U : ℝ) : DemandCurve (market.good j) :=
  DemandCurve.ofIoi (fun x ↦ 3 - x - max (x - 2 + min U 1) 0) (by fun_prop)
    (fun x _ y _ hxy ↦ by
      dsimp only
      have := max_le_max_right 0 (show x - 2 + min U 1 ≤ y - 2 + min U 1 by linarith)
      linarith)
    (by
      have : (1 : ℝ) - 2 + min U 1 ≤ 0 := by linarith [min_le_right U 1]
      rw [max_eq_right this]
      change (_ : ℝ) ∈ Icc ((0 : ℝ) + 1) 2; norm_num)
    (fun x x' _ hxx' _ _ ↦ by
      change (1 : ℝ) * _ ≤ _ ∧ _ ≤ (2 : ℝ) * _
      have h1 := max_le_max_right 0 (show x - 2 + min U 1 ≤ x' - 2 + min U 1 by linarith)
      have h2 : max (x' - 2 + min U 1) 0 ≤ max (x - 2 + min U 1) 0 + (x' - x) := by
        refine max_le ?_ ?_
        · linarith [le_max_left (x - 2 + min U 1) 0]
        · linarith [le_max_right (x - 2 + min U 1) 0]
      constructor <;> linarith)

lemma firstCurve_apply (j : Unit) (U : ℝ) {x : ℝ} (hx : 0 < x) :
    firstCurve j U x = 3 - x - max (x - 2 + min U 1) 0 := ite_eq_left hx

lemma later_mem (t : ℕ) (U : ℝ) : (later t U : ℝ) ∈ Icc (0 : ℝ) 1 := by
  rcases later_eq t U with h | h <;> rw [h] <;> norm_num

/-- The demand curve `2 + later t U - x` of period `t ≥ 1`. -/
def laterCurve (j : Unit) (t : ℕ) (U : ℝ) : DemandCurve (market.good j) :=
  DemandCurve.linear (1 + later t U) 1
    ⟨by change (0 : ℝ) + 1 ≤ _; linarith [(later_mem t U).1],
      by change _ ≤ (2 : ℝ); linarith [(later_mem t U).2]⟩
    ⟨le_rfl, one_le_two⟩

/-- The demand curve of period `t` for the number `U`. -/
def curve (j : Unit) : ℕ × ℝ → DemandCurve (market.good j)
  | (0, U) => firstCurve j U
  | (t + 1, U) => laterCurve j (t + 1) U

lemma curve_succ (j : Unit) (t : ℕ) (U : ℝ) : curve j (t + 1, U) = laterCurve j (t + 1) U := rfl

/-- The economy `(t, U)` describes demand in period `t` for the number `U`. Demand does not depend
on prices of other goods. -/
def economy : Economy market (ℕ × ℝ) := ⟨fun j _ θ ↦ curve j θ⟩

/-- The clearing prices. -/
def clear (t : ℕ) (U : ℝ) : ℝ := if t = 0 then 2 else 1 + later t U

lemma clearing_curve (j : Unit) (t : ℕ) (U : ℝ) : (curve j (t, U)).clearing = clear t U := by
  rcases t with _ | t
  · change firstCurve j U 1 = 2
    rw [firstCurve_apply j U one_pos, max_eq_right (by linarith [min_le_right U 1])]
    norm_num
  · rw [clear, ite_eq_right (Nat.succ_ne_zero t)]
    change (laterCurve j (t + 1) U).clearing = _
    unfold laterCurve; rw [DemandCurve.clearing_linear]

lemma one_le_clear (t : ℕ) (U : ℝ) : 1 ≤ clear t U := by
  unfold clear; split_ifs
  · norm_num
  · linarith [(later_mem t U).1]

lemma one_mem : (fun _ ↦ 1 : Unit → ℝ) ∈ market.A := fun _ ↦ ⟨zero_le_one, one_le_two⟩

/-- In period `0`, the demand at a price `y ≥ 1 + U` is `3 - y`: it does not reveal `U`. -/
lemma demand_first_of_le (j : Unit) {U y : ℝ} (hU : U ≤ 1) (h0 : 0 ≤ y) (hy : 1 + U ≤ y)
    (hy2 : y ≤ 2) :
    (firstCurve j U).demand y = 3 - y := by
  have hx : (0 : ℝ) < 3 - y := by linarith
  have h1 : firstCurve j U (3 - y) = y := by
    rw [firstCurve_apply j U hx, min_eq_left hU, max_eq_right (by linarith)]; ring
  have hk : (market.good j).k ≤ y := h0
  refine le_antisymm ?_ (((firstCurve j U).le_apply_iff hk hx).1 h1.ge)
  by_contra h2
  rw [not_le] at h2
  have h3 := (firstCurve j U).apply_demand hk (hx.trans h2)
  rw [firstCurve_apply j U (hx.trans h2)] at h3
  linarith [le_max_right ((firstCurve j U).demand y - 2 + min U 1) 0]

/-- In period `0`, the demand at the price `1` is `2 - U/2`: it reveals `U`. -/
lemma demand_first_one (j : Unit) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 1) :
    (firstCurve j U).demand 1 = 2 - U / 2 := by
  have hx : (0 : ℝ) < 2 - U / 2 := by linarith [hU.2]
  have h1 : firstCurve j U (2 - U / 2) = 1 := by
    rw [firstCurve_apply j U hx, min_eq_left hU.2, max_eq_left (by linarith [hU.1])]; ring
  have hk : (market.good j).k ≤ 1 := zero_le_one (α := ℝ)
  refine le_antisymm ?_ (((firstCurve j U).le_apply_iff hk hx).1 h1.ge)
  by_contra h2
  rw [not_le] at h2
  set z := (firstCurve j U).demand 1 with hz
  have h3 : firstCurve j U z = 1 := (firstCurve j U).apply_demand hk (hx.trans h2)
  rw [firstCurve_apply j U (hx.trans h2), min_eq_left hU.2] at h3
  linarith [le_max_left (z - 2 + U) 0]

/-! ### Beliefs -/

/-- The number `U` is zero with probability `1 - r` and uniform on `(0,1)` with probability `r`. -/
def prior (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - r) • Measure.dirac 0 + ENNReal.ofReal r • volume.restrict (Ioo 0 1)

lemma isProbabilityMeasure_prior {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure
    (prior r) := by
  refine ⟨?_⟩
  simp only [prior, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hr.2) hr.1]; simp

lemma integral_prior {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ U, f U ∂prior r = (1 - r) * f 0 + r * ∫ U in Ioo (0 : ℝ) 1, f U := by
  have h1 : Integrable f (ENNReal.ofReal (1 - r) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal r • volume.restrict (Ioo (0 : ℝ) 1)) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  rw [prior, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.2 hr.2), ENNReal.toReal_ofReal hr.1,
      smul_eq_mul, smul_eq_mul]

/-- What a firm faces if the number is `U` and all posted prices are `1`. -/
def path (j : Unit) (U : ℝ) : ℕ → market.Cond j Unit :=
  economy.truth j (noSignal j) (fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem) fun t ↦ (t, U)

lemma path_apply (j : Unit) (U : ℝ) (t : ℕ) :
    path j U t = (market.uni fun _ ↦ 1, curve j (t, U), ()) := by
  simp only [path, Economy.truth, Market.posted_constAsks]; rfl

lemma measurable_path (j : Unit) : Measurable (path j) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  simp only [path_apply]
  refine measurable_const.prodMk (Measurable.prodMk ?_ measurable_const)
  refine DemandCurve.measurable_iff.2 fun x hx ↦ ?_
  rcases t with _ | t
  · simp only [curve, firstCurve_apply j _ hx]; fun_prop
  · simp only [curve, laterCurve, DemandCurve.linear_apply hx]
    exact ((measurable_const.add ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_later (t + 1))))).add measurable_const

/-- The belief of a firm about market conditions. -/
def belief (j : Unit) (r : ℝ) : Measure (ℕ → market.Cond j Unit) := (prior r).map (path j)

/-- Start with an ask of `1`. The observed queue volume `q = 1 - U/2` determines `U`, hence each
future clearing price `1 + later t U`. -/
def plan : Plan market where
  p0 _ := 1
  p0_mem := one_mem
  F _ t q := 1 + later t (2 * (1 - q))
  F_mem _ t q := ⟨by change (0 : ℝ) ≤ _; linarith [(later_mem t (2 * (1 - q))).1],
    by change _ ≤ (2 : ℝ); linarith [(later_mem t (2 * (1 - q))).2]⟩
  measurable_F _ t := measurable_const.add ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
    ((measurable_later t).comp (by fun_prop)))

/-- The pricing rule of every firm. -/
def rule (j : Unit) : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)) := plan.rule j

/-- The decision problem of a firm in terms of the number `U`. -/
def problem (j : Unit) : View (market.good j) ℝ (market.Obs Unit (ℝ × ℝ)) :=
  (market.view ownC measurable_ownC j).comap (path j) (measurable_path j)

lemma problem_profit (j : Unit) (t : ℕ) (y U : ℝ) :
    (problem j).profit t y U = y * if y ≤ clear t U then 1 else 0 := by
  have h : (problem j).profit t y U = (y - 0) * share y ((path j U t).1 j) (path j U t).2.1 := rfl
  rw [h, path_apply, sub_zero]
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) j ≤ (curve j (t, U)).clearing := by
    rw [clearing_curve]; exact one_le_clear t U
  rw [Economy.share_uni one_mem h1, clearing_curve]

lemma problem_see (j : Unit) (t : ℕ) (y U : ℝ) : (problem j).see t y U = (market.uni fun _ ↦ 1, (),
    (share y (market.uni (fun _ ↦ 1) j) (curve j (t, U)),
      turnedAway y (market.uni (fun _ ↦ 1) j) (curve j (t, U)))) := by
  have h1 : (problem j).see t y U = ((path j U t).1, (path j U t).2.2,
    ownC (share y ((path j U t).1 j) (path j U t).2.1,
    turnedAway y ((path j U t).1 j) (path j U t).2.1)) := rfl
  rw [h1, path_apply]; rfl

lemma problem_see_congr (j : Unit) {t : ℕ} {U U' : ℝ}
    (h : curve j (t, U) = curve j (t, U')) (y : ℝ) :
    (problem j).see t y U = (problem j).see t y U' := by
  rw [problem_see, problem_see, h]

/-- A firm that asks `1 + w` in period `0` does not see `U` if `U ≤ w`. -/
lemma problem_see_zero (j : Unit) {U U' w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (h : U ≤ w) (h' : U' ≤ w) :
    (problem j).see 0 (1 + w) U = (problem j).see 0 (1 + w) U' := by
  have h1 : ∀ U ≤ w, (problem j).see 0 (1 + w) U = (market.uni fun _ ↦ 1, (),
      ((1 : ℝ), max (3 - (1 + w) - (market.uni (fun _ ↦ 1) j).supply (1 + w)) 0)) := by
    intro U hU
    have h3 : (fun _ : Unit ↦ (1 : ℝ)) j ≤ (curve j (0, U)).clearing := by
      rw [clearing_curve]; exact one_le_clear 0 U
    rw [problem_see, Economy.share_uni one_mem h3, clearing_curve, clear, ite_eq_left rfl,
      ite_eq_left (by linarith [hw.2]), turnedAway]
    rw [show (curve j (0, U)).demand (1 + w) = 3 - (1 + w) from
      demand_first_of_le j (hU.trans hw.2) (by linarith [hw.1]) (by linarith) (by linarith [hw.2])]
  rw [h1 U h, h1 U' h']

/-- What a firm has seen before period `t` if it asked `1 + w` in period `0` and `U ≤ w` depends
only on the digits `later s U` for `s < t`. -/
lemma hist_congr (j : Unit) (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (hψ : ψ [] = 1 + w) {U U' : ℝ} (h : U ≤ w) (h' : U' ≤ w) {t : ℕ}
    (hd : ∀ s < t, later s U = later s U') : (problem j).hist ψ U t = (problem j).hist ψ U' t := by
  induction t with
  | zero => rw [View.hist_zero, View.hist_zero]
  | succ t ih =>
    have h1 := ih fun s hs ↦ hd s (hs.trans (Nat.lt_succ_self t))
    rw [View.hist_succ, View.hist_succ, h1]
    have h2 : (problem j).see t (ψ ((problem j).hist ψ U' t)) U =
        (problem j).see t (ψ ((problem j).hist ψ U' t)) U' := by
      rcases t with _ | t
      · rw [View.hist_zero, hψ]; exact problem_see_zero j hw h h'
      · refine problem_see_congr j ?_ _
        have h3 := hd (t + 1) (Nat.lt_succ_self _)
        rw [curve_succ, curve_succ]; unfold laterCurve; congr 3
    rw [h2]
/-! ### Expected profits -/

lemma laterProfit_nil (j : Unit) (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
    (n : ℕ) (U : ℝ) :
    (problem j).laterProfit ψ [] n U =
      ψ ((problem j).hist ψ U n) * if ψ ((problem j).hist ψ U n) ≤ clear n U then 1 else 0 := by
  simp only [View.laterProfit_eq]
  rw [problem_profit, List.length_nil, zero_add]; rfl

/-- The expected value of the digit `later n U` for a uniform `U`. -/
def meanDigit (n : ℕ) : ℝ := ∫ U in Ioo (0 : ℝ) 1, (later n U : ℝ)

lemma integrableOn_later (n : ℕ) : IntegrableOn (fun U ↦ (later n U : ℝ)) (Ioo 0 1) :=
  View.integrable_of_bdd
    ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_later n))
    (fun U ↦ (later_mem n U).1) (fun U ↦ (later_mem n U).2)

lemma integrableOn_laterProfit (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
    (n : ℕ) : IntegrableOn ((problem j).laterProfit ψ [] n) (Ioo 0 1) :=
  View.integrable_laterProfit _ ψ [] n

variable {r : ℝ}

lemma mul_ite_le {a c : ℝ} (hc : 0 ≤ c) : a * (if a ≤ c then 1 else 0) ≤ c := by
  split_ifs with h
  · rwa [mul_one]
  · rwa [mul_zero]

/-- After the first period, a firm earns at most the clearing price. -/
lemma integral_laterProfit_le (hr : r ∈ Icc (0 : ℝ) 1) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) (t : ℕ) :
    ∫ U, (problem j).laterProfit ψ [] (t + 1) U ∂prior r ≤ 1 + r * meanDigit (t + 1) -
      r * max (ψ [] - 1) 0 / 4 := by
  have hle : ∀ U, (problem j).laterProfit ψ [] (t + 1) U ≤ 1 + later (t + 1) U := by
    intro U
    rw [laterProfit_nil]
    refine (mul_ite_le (zero_le_one.trans (one_le_clear _ _))).trans ?_
    rw [clear, ite_eq_right (Nat.succ_ne_zero t)]
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) := integrableOn_const measure_Ioo_lt_top.ne
  have hi : IntegrableOn (fun U : ℝ ↦ 1 + (later (t + 1) U : ℝ)) (Ioo 0 1) :=
    hc.add (integrableOn_later (t + 1))
  have hf := (integrableOn_laterProfit j ψ (t + 1)).sub hi
  have h0 : (problem j).laterProfit ψ [] (t + 1) 0 ≤ 1 := by simpa using hle 0
  have key : ∫ U in Ioo (0 : ℝ) 1,
      ((problem j).laterProfit ψ [] (t + 1) U - (1 + (later (t + 1) U : ℝ))) ≤
      -(max (ψ [] - 1) 0 / 4) := by
    rcases le_or_gt (ψ []) 1 with hψ | hψ
    · rw [max_eq_right (by linarith)]
      refine (setIntegral_nonpos measurableSet_Ioo fun U _ ↦ ?_).trans (by norm_num)
      linarith [hle U]
    · set w := ψ [] - 1 with hw
      have hψ2 : ψ [] ≤ 2 := (ψ.mem []).2
      have hw0 : w ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [max_eq_left hw0.1.le]
      refine integral_le_of_pairs (t := t) hw0 hf (fun U _ ↦ by linarith [hle U]) fun m U hU hUw ↦
        ?_
      obtain ⟨h1, h2⟩ := leadPart_add hU
      set U' := U + (1 / 2 : ℝ) ^ (m + (t + 1)) with hU'
      have hlt : U ≤ U' := by rw [hU']; linarith [pow_pos (one_half_pos (α := ℝ)) (m + (t + 1))]
      have hh : (problem j).hist ψ U (t + 1) = (problem j).hist ψ U' (t + 1) :=
        hist_congr j ψ ⟨hw0.1.le, hw0.2⟩ (by linarith) (hlt.trans hUw) hUw
          fun s hs ↦ (h2 s (Nat.lt_succ_iff.1 hs)).symm
      have e0 : later (t + 1) U = 0 := (later_of_mem hU.1 _).trans hU.2
      have e1 : later (t + 1) U' = 1 := (later_of_mem h1.1 _).trans h1.2
      rw [laterProfit_nil, laterProfit_nil, hh, clear, clear, ite_eq_right (Nat.succ_ne_zero t),
        ite_eq_right (Nat.succ_ne_zero t), e0, e1]
      set y := ψ ((problem j).hist ψ U' (t + 1))
      push_cast
      split_ifs with h3 h4 h4 <;> linarith
  rw [integral_sub (integrableOn_laterProfit j ψ (t + 1)) hi,
    integral_add hc (integrableOn_later (t + 1)), setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one] at key
  rw [integral_prior hr (integrableOn_laterProfit j ψ (t + 1))]
  have h1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hr.2)
  have h2 := mul_le_mul_of_nonneg_left key hr.1
  simp only [sub_zero, smul_eq_mul, mul_one] at h2
  unfold meanDigit
  linarith

lemma integral_firstProfit_le (hr : r ∈ Icc (0 : ℝ) 1) (j : Unit)
    (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) :
    ∫ U, (problem j).laterProfit ψ [] 0 U ∂prior r ≤ 1 + max (ψ [] - 1) 0 := by
  have := isProbabilityMeasure_prior hr
  have h : ∀ U, (problem j).laterProfit ψ [] 0 U ≤ ψ [] := fun U ↦ by
    have := View.profit_le_sub (V := problem j) (ψ.mem []) 0 U
    change _ ≤ ψ [] - 0 at this
    rwa [sub_zero] at this
  calc _ ≤ ∫ _, ψ [] ∂prior r :=
         integral_mono (View.integrable_laterProfit _ ψ [] 0) (integrable_const _) h
    _ = ψ [] := by simp
    _ ≤ _ := by linarith [le_max_left (ψ [] - 1) 0]

/-! ### The rule -/

lemma rule_nil (j : Unit) : rule j [] = 1 := rfl

/-- A firm that follows the rule asks the clearing price from period `1` on. -/
lemma rule_hist (j : Unit) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    rule j ((problem j).hist (rule j) U (t + 1)) = clear (t + 1) U := by
  have h1 : turnedAway 1 (market.uni (fun _ ↦ 1) j) (curve j (0, U)) = 1 - U / 2 := by
    have hk : (1 : ℝ) ∈ (market.good j).A := one_mem j
    rw [Market.uni_apply (one_mem j), turnedAway_uniform _ hk]
    change max ((firstCurve j U).demand 1 - 1) 0 = _
    rw [demand_first_one j hU, max_eq_left (by linarith [hU.2])]; ring
  have h2 := View.getLast?_hist (V := problem j) (rule j) U t
  rw [rule_nil, problem_see] at h2
  have h3 := plan.rule_of_getLast j h2
  refine h3.trans ?_
  rw [View.length_hist]
  change 1 + (later (t + 1) (2 * (1 - turnedAway 1 (market.uni (fun _ ↦ 1) j) (curve j (0, U)))) :
    ℝ) = _
  rw [h1, clear, ite_eq_right (Nat.succ_ne_zero t)]
  ring_nf

lemma integral_rule_zero (hr : r ∈ Icc (0 : ℝ) 1) (j : Unit) :
    ∫ U, (problem j).laterProfit (rule j) [] 0 U ∂prior r = 1 := by
  have := isProbabilityMeasure_prior hr
  have h : ∀ U, (problem j).laterProfit (rule j) [] 0 U = 1 := fun U ↦ by
    rw [laterProfit_nil, View.hist_zero, rule_nil, ite_eq_left (one_le_clear 0 U), mul_one]
  simp only [h]; simp

lemma integral_rule_succ (hr : r ∈ Icc (0 : ℝ) 1) (j : Unit) (t : ℕ) :
    ∫ U, (problem j).laterProfit (rule j) [] (t + 1) U ∂prior r = 1 + r * meanDigit (t + 1) := by
  have h : ∀ U ∈ Icc (0 : ℝ) 1, (problem j).laterProfit (rule j) [] (t + 1) U =
      1 + later (t + 1) U := by
    intro U hU
    rw [laterProfit_nil, rule_hist j hU, ite_eq_left le_rfl, mul_one, clear,
      ite_eq_right (Nat.succ_ne_zero t)]
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) := integrableOn_const measure_Ioo_lt_top.ne
  rw [integral_prior hr (integrableOn_laterProfit j _ (t + 1)), h 0 ⟨le_rfl, zero_le_one⟩,
    setIntegral_congr_fun measurableSet_Ioo fun U hU ↦ h U ⟨hU.1.le, hU.2.le⟩,
    integral_add hc (integrableOn_later (t + 1)), setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one]
  simp only [later_zero, Nat.cast_zero, meanDigit, sub_zero, smul_eq_mul]; ring

/-- The probability `r = 4 (1 - β) / β` that `U` is not zero. -/
def prob (β : ℝ) : ℝ := 4 * (1 - β) / β

variable {β : ℝ}

lemma prob_mem (hβ : β ∈ Ioo (4 / 5 : ℝ) 1) : prob β ∈ Ioo (0 : ℝ) 1 := by
  have h0 : 0 < β := by linarith [hβ.1]
  refine ⟨div_pos (by linarith [hβ.2]) h0, ?_⟩
  rw [prob, div_lt_one h0]; linarith [hβ.1]

/-- **Online Appendix OA.10.** When `4/5 < β < 1`, the information obtained by charging `1`
initially is worth at least the extra current profit from any increase. The rule then charges the
clearing price at each subsequent date. -/
theorem isOptimal_rule (hβ : β ∈ Ioo (4 / 5 : ℝ) 1) (j : Unit) :
    (market.view ownC measurable_ownC j).IsOptimal (belief j (prob β)) β (rule j) := by
  have hβ0 : 0 < β := by linarith [hβ.1]
  have hr := prob_mem hβ
  have hr' : prob β ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have := isProbabilityMeasure_prior hr'
  rw [belief, View.isOptimal_map_iff (hf := measurable_path j) hβ0.le hβ.2]
  change (problem j).IsOptimal _ _ _
  rw [View.isOptimal_iff hβ0 hβ.2]
  intro ψ
  rw [View.integral_payoff hβ0.le hβ.2, View.integral_payoff hβ0.le hβ.2]
  set w := max (ψ [] - 1) 0 with hw
  have hg : HasSum (fun n : ℕ ↦ β ^ n * (if n = 0 then w else -(prob β * w / 4))) 0 := by
    have h1 := (hasSum_geometric_of_lt_one hβ0.le hβ.2).mul_right (-(prob β * w / 4))
    have h2 := h1.add (hasSum_ite_eq (0 : ℕ) (w + prob β * w / 4))
    convert h2 using 1
    · funext n
      split_ifs with hn
      · rw [hn]; ring
      · ring
    · have : 1 - β ≠ 0 := (sub_pos.2 hβ.2).ne'
      rw [prob]; field_simp; ring
  have hs1 := View.summable_integral_laterProfit (V := problem j) hβ0.le hβ.2 (prior (prob β)) ψ []
  have hs2 :=
    View.summable_integral_laterProfit (V := problem j) hβ0.le hβ.2 (prior (prob β)) (rule j) []
  have h := hs1.tsum_le_tsum (fun n ↦ ?_) (hs2.add hg.summable)
  · rw [hs2.tsum_add hg.summable, hg.tsum_eq, add_zero] at h
    exact h
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0.le n)
    rcases n with _ | t
    · rw [ite_eq_left rfl, integral_rule_zero hr' j]
      exact integral_firstProfit_le hr' j ψ
    · rw [ite_eq_right (Nat.succ_ne_zero t), integral_rule_succ hr' j t]
      linarith [integral_laterProfit_le hr' j ψ t]

/-! ### Pricing error and surprise if `U = 0` -/

/-- **Online Appendix OA.10, prices.** If `U = 0`, all firms always ask `1`, as each of them
expects. -/
theorem follows : economy.Follows ownC measurable_ownC noSignal (fun j _ ↦ rule j) ⊤
    (fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem) fun t ↦ (t, 0) := by
  intro t j
  refine Eventually.of_forall fun i ↦ ?_
  change (1 : ℝ) = rule j ((market.view ownC measurable_ownC j).hist (rule j) (path j 0) t)
  have h :=
    View.comap_hist (V := market.view ownC measurable_ownC j) (hf := measurable_path j) (rule j) 0 t
  rw [← h]
  rcases t with _ | t
  · rfl
  · refine Eq.trans ?_ (rule_hist j ⟨le_rfl, zero_le_one⟩ t).symm
    simp [clear]

/-- **Online Appendix OA.10, pricing error.** If `U = 0`, the pricing error is `1` in period
`0` and `0` afterwards. -/
theorem Γ_eq (t : ℕ) : economy.Γ (market.constAsks (fun _ ↦ 1) one_mem).posted (t, 0) = if t =
    0 then 1 else 0 := by
  rw [Market.posted_constAsks, Economy.Γ_uni _ one_mem, Finset.univ_unique, Finset.sum_singleton]
  change |1 - (curve _ (t, 0)).clearing| = _
  rw [clearing_curve, clear]
  split_ifs <;> norm_num

/-- **Online Appendix OA.10, surprise.** From period `1` on, the surprise of every firm is
`ln (1 / (1 - r))`. -/
theorem surprise_eq (hr : r ∈ Ico (0 : ℝ) 1) (j : Unit) {T : ℕ} (hT : 1 ≤ T) :
    (market.view ownC measurable_ownC j).surprise (belief j r) (rule j)
      (economy.truth j (noSignal j) (fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem) fun t ↦
        (t, 0)) T =
      ENNReal.ofReal (Real.log (1 / (1 - r))) := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  change (market.view ownC measurable_ownC j).surprise (belief j r) (rule j) (path j 0) (T + 1) = _
  set V := market.view (X := Unit) ownC measurable_ownC j with hV
  set E := V.event (rule j) (V.hist (rule j) (path j 0) (T + 1)) with hE
  have hm : MeasurableSet E := View.measurableSet_event _ _
  have h1 : ∀ U, path j U ∈ E ↔ (problem j).hist (rule j) U (T + 1) =
      (problem j).hist (rule j) 0 (T + 1) := by
    intro U
    rw [hE, View.event_eq, mem_ofPred_eq, View.length_hist]
    unfold problem
    rw [View.comap_hist, View.comap_hist]
  have h0 : (0 : ℝ) ∈ path j ⁻¹' E := (h1 0).2 rfl
  have h2 : path j ⁻¹' E ∩ Ioo 0 1 = ∅ := by
    refine eq_empty_of_forall_notMem fun U hU ↦ ?_
    have h3 := (h1 U).1 hU.1
    have h4 := View.getLast?_hist (V := problem j) (rule j) U T
    rw [h3, View.getLast?_hist, rule_nil, problem_see, problem_see] at h4
    have h5 := congrArg (fun o ↦ o.map fun e ↦ e.2.2.2.2) h4
    simp only [Option.map_some, Option.some.injEq] at h5
    have h6 : ∀ U ∈ Icc (0 : ℝ) 1, turnedAway 1 (market.uni (fun _ ↦ 1) j) (curve j (0, U)) =
        1 - U / 2 := by
      intro U hU
      have hk : (1 : ℝ) ∈ (market.good j).A := one_mem j
      rw [Market.uni_apply (one_mem j), turnedAway_uniform _ hk]
      change max ((firstCurve j U).demand 1 - 1) 0 = _
      rw [demand_first_one j hU, max_eq_left (by linarith [hU.2])]; ring
    rw [h6 0 ⟨le_rfl, zero_le_one⟩, h6 U ⟨hU.2.1.le, hU.2.2.le⟩] at h5
    linarith [hU.2.1]
  have h3 : belief j r E = ENNReal.ofReal (1 - r) := by
    rw [belief, Measure.map_apply (measurable_path j) hm, prior, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply_of_mem h0,
      Measure.restrict_apply (measurable_path j hm), h2]
    simp
  have h4 : 0 < 1 - r := sub_pos.2 hr.2
  rw [View.surprise_eq, ← hE, ite_eq_right (by rw [h3]; exact (ENNReal.ofReal_pos.2 h4).ne'),
    Measure.real, h3, ENNReal.toReal_ofReal h4.le]

/-- The surprise is of the order of `r = 4 (1 - β) / β`. -/
lemma log_bounds (hr : r ∈ Ico (0 : ℝ) 1) :
    r ≤ Real.log (1 / (1 - r)) ∧ Real.log (1 / (1 - r)) ≤ r / (1 - r) := by
  have h : 0 < 1 - r := sub_pos.2 hr.2
  constructor
  · rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos h]
  · refine (Real.log_le_sub_one_of_pos (one_div_pos.2 h)).trans (le_of_eq ?_)
    field_simp; ring

/-- **Online Appendix OA.10.** The factor `1/(1 - β)` in Theorem 3 cannot be replaced by a constant.
In one and the same economy, with the same `V`, `κ`, `b` and `B`, there are for every number `K` a
discount factor `β < 1`, beliefs and optimal pricing rules for which the total pricing error
is more than `K` times the surprise of firms, although no firm has ruled out the truth.
-/
theorem exists_lt_sum_Γ (K : ℝ) : ∃ β ∈ Ioo (0 : ℝ) 1,
    ∃ (Q : ∀ j, Firm → Measure (ℕ → market.Cond j Unit))
      (φ : ∀ j, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (a : ℕ → market.Asks) (θ : ℕ → ℕ × ℝ),
      (∀ j i, IsProbabilityMeasure (Q j i)) ∧
      economy.Follows ownC measurable_ownC noSignal φ ⊤ a θ ∧
      (∀ j i, (market.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) ∧
      (∀ j i, Q j i {economy.truth j (noSignal j) a θ} ≠ 0) ∧
      ∀ T, 1 ≤ T → ENNReal.ofReal K * ∑ j, ∫⁻ i,
          (market.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
          (economy.truth j (noSignal j) a θ) T <
        ENNReal.ofReal (∑ t ∈ Finset.range T, economy.Γ (a t).posted (θ t)) := by
  have hK : 0 ≤ |K| := abs_nonneg K
  set s : ℝ := 1 / (2 * (|K| + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hs]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have hKs : K * (2 * s) < 1 := by
    have h1 : 2 * s * (|K| + 1) = 1 := by rw [hs]; field_simp
    nlinarith [le_abs_self K]
  have hβ : 4 / (4 + s) ∈ Ioo (4 / 5 : ℝ) 1 := by
    constructor
    · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hp : prob (4 / (4 + s)) = s := by
    have : (4 : ℝ) + s ≠ 0 := by positivity
    rw [prob]; field_simp; ring
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs0.le, by linarith⟩
  have := isProbabilityMeasure_prior (r := s) ⟨hs0.le, by linarith⟩
  refine ⟨4 / (4 + s), ⟨by linarith [hβ.1], hβ.2⟩, fun j _ ↦ belief j s, fun j _ ↦ rule j,
    fun _ ↦ market.constAsks (fun _ ↦ 1) one_mem, fun t ↦ (t, 0),
    fun j _ ↦ (Measure.isProbabilityMeasure_map_iff (measurable_path j).aemeasurable).2
      inferInstance, follows, fun j _ ↦ ?_,
    fun j _ ↦ ?_, fun T hT ↦ ?_⟩
  · have := isOptimal_rule hβ j
    rwa [hp] at this
  · intro h0
    have h2 : belief j s {path j 0} = 0 := h0
    rw [belief, Measure.map_apply (measurable_path j) (measurableSet_singleton _), prior,
      add_apply,
      add_eq_zero, smul_apply, Measure.dirac_apply_of_mem (by exact rfl)] at h2
    have h3 := h2.1
    simp only [smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h3
    linarith
  · have e1 : ∑ t ∈ Finset.range T, economy.Γ (market.constAsks (fun _ ↦ 1) one_mem).posted (t, 0) =
        1 := by
      simp only [Γ_eq]
      rw [Finset.sum_ite_eq' (Finset.range T) 0 fun _ ↦ (1 : ℝ),
        ite_eq_left (Finset.mem_range.2 hT)]
    rw [e1]
    simp only [surprise_eq hsI _ hT, lintegral_const, measure_univ, mul_one, Finset.univ_unique,
      Finset.sum_singleton]
    have hlog := log_bounds hsI
    have h2 : s / (1 - s) ≤ 2 * s := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rcases le_or_gt K 0 with hK0 | hK0
    · rw [ENNReal.ofReal_of_nonpos hK0, zero_mul]; simp
    · rw [← ENNReal.ofReal_mul hK0.le]
      refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (lt_of_le_of_lt ?_ hKs)
      exact mul_le_mul_of_nonneg_left (hlog.2.trans h2) hK0.le

end Patience

end PostedPrices
