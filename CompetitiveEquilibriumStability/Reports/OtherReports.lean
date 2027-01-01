/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Extensions.ContinuumGoods

/-!
# Other reports that suffice (footnote in Section 2.5 and Section 4.3)

* `Economy.sum_Γ_le_ownPrices`, `Economy.tendsto_Γ_ownPrices` (footnote in Section 2.5): the bound
  in Theorem 3(ii) and convergence of the pricing error in Corollary 2 still hold if sellers see
  posted prices only for their own good, along with their own sales and turnaways.
* `Good.viewM`, `View.sum_abs_ask_sub_le_of_seesMarginal`, `Economy.sum_Γ_le_of_marginal` (Section
  4.3): in the place of the volume of turnaways, firms can also be told the marginal value `m`. This
  gives the bounds of Theorem 3 with the factor `1` in the place of `B/b`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs Unit (ℝ × ℝ))} {a : ℕ → M.Asks}
  {θ : ℕ → Θ} {Q : ∀ j, Firm → Measure (ℕ → (M.single j).Cond () Unit)}
  [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Footnote in Section 2.5.** Theorem 3(ii) still holds when sellers observe only their own
good's posted prices, their own sales and their turnaways. -/
theorem sum_Γ_le_ownPrices (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : ∀ j, E.FollowsAt (fun _ _ _ ↦ ()) φ a θ j)
    (hopt : ∀ j, ∀ᵐ i, (M.viewAt j Unit).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) ≤ ENNReal.ofReal (M.K β) *
      ∑ j, ∫⁻ i, (M.viewAt j Unit).surprise (Q j i) (φ j i)
      (E.truthAt (fun _ _ _ ↦ ()) a θ j) T := by
  simp only [Γ_eq_sum_Γat]
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦
    E.Γat_nonneg _ _ _, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ (sum_Γat_le hβ0 hβ1 (hfol j) (hopt j) T).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (K_single_le hβ1 (M.V_le j))) zero_le

/-- **Footnote in Section 2.5.** Sellers observe only their own good's posted prices, their own
sales and their turnaways. Under optimal pricing, the pricing error tends to zero if, for each
good, almost every seller assigns positive probability to the entire realised path of market
conditions for that good. -/
theorem tendsto_Γ_ownPrices (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : ∀ j, E.FollowsAt (fun _ _ _ ↦ ()) φ a θ j)
    (hopt : ∀ j, ∀ᵐ i, (M.viewAt j Unit).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truthAt (fun _ _ _ ↦ ()) a θ j} ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) := by
  simp only [Γ_eq_sum_Γat]
  rw [show (0 : ℝ) = ∑ _j : J, 0 by simp]
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_Γat hβ0 hβ1 (hfol j) (hopt j)
    ((htruth j).mono fun i hi ↦ View.foresees_of_alike (View.measure_alike_ne_zero hi))

omit [Fintype J] in
/-- Under the assumptions of `tendsto_Γ_ownPrices`, suppose the state is eventually constant, with
continuous clearing prices and a unique competitive equilibrium. Posted prices converge to that
equilibrium. -/
theorem tendsto_unique_ownPrices (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : ∀ j, E.FollowsAt (fun _ _ _ ↦ ()) φ a θ j)
    (hopt : ∀ j, ∀ᵐ i, (M.viewAt j Unit).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truthAt (fun _ _ _ ↦ ()) a θ j} ≠ 0) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') {p : J → ℝ} (hW : E.W θ' = {p}) :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) := by
  refine E.tendsto_uni_of_Γat hc (fun j ↦ ?_) hW
  refine (tendsto_Γat hβ0 hβ1 (hfol j) (hopt j)
    ((htruth j).mono fun i hi ↦ View.foresees_of_alike (View.measure_alike_ne_zero hi))).congr' ?_
  filter_upwards [hθ] with t ht
  rw [ht]

end Economy

/-! ### A report of the marginal value -/

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    {V : View g Ω Obs} {β : ℝ}

variable (V) in
/-- Firms learn the marginal value in every period. -/
def SeesMarginal : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' → V.marginal t ω =
    V.marginal t ω'

variable [MeasurableSingletonClass Obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs}

/-- **Section 4.3.** The error of a firm that learns the marginal value, in a single period, plus
the cost `C` for each unsold unit. -/
theorem abs_ask_sub_add_le_of_seesMarginal (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales)
    (hM : V.SeesMarginal) {ω₀ : Ω} {t : ℕ} (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {C : ℝ}
    (hC : 0 ≤ C) :
    |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      max 1 ((g.V + C) / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t) := by
  have :=
    abs_ask_sub_add_le_of_safe hβ0 hβ1 hφ.isNearOptimal hS (ω₀ := ω₀) (t := t) le_rfl hh le_rfl
    (fun _ ω hω ↦ by rw [one_mul, hM t _ (φ.mem _) ω ω₀ hω]) hC
  rwa [add_zero] at this

/-- The same, added up over time. -/
theorem sum_abs_ask_sub_add_le_of_seesMarginal (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) (hM : V.SeesMarginal) (ω₀ : Ω) (T : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, (|φ (V.hist φ ω₀ t) - V.marginal t ω₀| +
        C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀))) ≤
      ENNReal.ofReal (g.V / (1 - β) * max 1 ((g.V + C) / g.κ)) * V.surprise μ φ ω₀ T := by
  have hK : 0 < g.V / (1 - β) * max 1 ((g.V + C) / g.κ) :=
    mul_pos (div_pos g.V_pos (sub_pos.2 hβ1)) (lt_max_of_lt_left one_pos)
  by_cases hh : μ (V.event φ (V.hist φ ω₀ T)) = 0
  · rw [surprise_eq, ite_eq_left hh, ENNReal.mul_top (by simpa using hK)]; exact le_top
  · rw [surprise_eq, ite_eq_right hh, ← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Finset.sum_le_sum fun t ht ↦ abs_ask_sub_add_le_of_seesMarginal hβ0 hβ1 hφ hS hM
      (measure_event_ne_zero_of_le (Finset.mem_range.1 ht).le hh) hC).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left (sum_doubt_le_log μ φ ω₀ T hh) hK.le

/-- **Section 4.3**, a version of Theorem 3(i): the errors of a firm that learns the marginal value
add up to at most a constant times its surprise. -/
theorem sum_abs_ask_sub_le_of_seesMarginal (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) (hM : V.SeesMarginal) (ω₀ : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀|) ≤
      ENNReal.ofReal (g.V / (1 - β) * max 1 (g.V / g.κ)) * V.surprise μ φ ω₀ T := by
  simpa using sum_abs_ask_sub_add_le_of_seesMarginal hβ0 hβ1 hφ hS hM ω₀ T (C := 0) le_rfl

end View

/-- A firm sees the prices of its good, its sales, and the marginal value. -/
def Good.viewM (g : Good) : View g (ℕ → Condition g) (PostedPrice g × ℝ × ℝ) where
  cond t ω := ω t
  see t a ω := ((ω t).1, share a (ω t).1 (ω t).2, marginalValue (ω t).1 (ω t).2)
  measurable_cond t := measurable_pi_apply t
  measurable_see t := by
    have h : Measurable fun p : ℝ × (ℕ → Condition g) ↦ p.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    have h1 := measurable_fst.comp h
    have h2 := measurable_snd.comp h
    exact h1.prodMk
      ((measurable_share measurable_fst h1 h2).prodMk (measurable_marginalValue h1 h2))

lemma Good.viewM_seesSales (g : Good) : g.viewM.SeesSales :=
  fun _ _ _ _ _ h ↦ congrArg (fun o ↦ o.2.1) h

lemma Good.viewM_seesMarginal (g : Good) : g.viewM.SeesMarginal :=
  fun _ _ _ _ _ h ↦ congrArg (fun o ↦ o.2.2) h

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (PostedPrice (M.good j) × ℝ × ℝ)} {a : ℕ → M.Asks}
  {θ : ℕ → Θ} {Q : ∀ j, Firm → Measure (ℕ → Condition (M.good j))}
  [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Section 4.3**, a version of Theorem 3(ii). Suppose that each firm sees the prices of its good
and its sales, and that it is told the marginal value of its good in the place of the volume of
turnaways. If all rules are optimal, the pricing error, added up over time, is at most a
constant times the surprise of firms. -/
theorem sum_Γ_le_of_marginal (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : ∀ t j, ∀ᵐ i : Firm, a t j i =
      φ j i ((M.good j).viewM.hist (φ j i) (fun t ↦ ((a t j).posted, E.v j (a t).posted (θ t))) t))
    (hopt : ∀ j, ∀ᵐ i, (M.good j).viewM.IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.V / (1 - β) * max 1 ((M.V + M.B) / M.κ)) * ∑ j, ∫⁻ i,
        (M.good j).viewM.surprise (Q j i) (φ j i)
        (fun t ↦ ((a t j).posted, E.v j (a t).posted (θ t))) T := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hΓ : ∀ t, E.Γ (a t).posted (θ t) ≤ ∑ j, ∫ i : Firm,
      (|a t j i - E.m j (a t).posted (θ t)| + M.B * (1 - E.σ j (a t j i) (a t).posted (θ t))) :=
    fun t ↦ by
    have := E.Γ_posted (a t) (θ t)
    rw [show E.Γ (a t).posted (θ t) = _ from this]
    exact Finset.sum_le_sum fun j _ ↦ E.integral_abs_sub_c_le (a t) (θ t) j
  have hpos : ∀ t j i, 0 ≤ |a t j i - E.m j (a t).posted (θ t)| +
        M.B * (1 - E.σ j (a t j i) (a t).posted (θ t)) := fun t j i ↦
    add_nonneg (abs_nonneg _) (mul_nonneg M.B_pos.le (sub_nonneg.2 (share_le_one _ _ _)))
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ ↦ hΓ t)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg (hpos t j)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine ofReal_sum_integral_le (fun t i ↦ hpos t j i) (fun t ↦ (integrable_abs_sub (a t) j _).add
    ((E.integrable_σ (a t) (θ t) j).const_mul _)) ?_
  filter_upwards [ae_all_iff.2 fun t ↦ hfol t j, hopt j] with i hi hoi
  have h1 := View.sum_abs_ask_sub_add_le_of_seesMarginal hβ0 hβ1 hoi (M.good j).viewM_seesSales
    (M.good j).viewM_seesMarginal (fun t ↦ ((a t j).posted, E.v j (a t).posted (θ t))) T
      (C := M.B) M.B_pos.le
  refine le_trans (le_of_eq ?_)
    (h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le))
  · refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [hi t]; rfl
  · refine mul_le_mul (div_le_div_of_nonneg_right (M.V_le j) hβ.le) (max_le_max le_rfl ?_)
      (zero_le_one.trans (le_max_left _ _)) (div_nonneg M.V_nonneg hβ.le)
    exact div_le_div_of_nonneg_right (add_le_add_left (M.V_le j) _) M.κ_pos.le

end Economy

end PostedPrices
