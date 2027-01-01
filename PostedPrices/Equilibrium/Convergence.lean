/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Information
public import PostedPrices.Learning.Population

/-!
# Convergence to competitive equilibrium

The pathwise bounds assume that almost every seller in each market follows a rule optimal
for its belief. Observing sales suffices to bound cumulative unsold quantity and the excess
of asks above clearing prices (Theorem 2(i)). Under (C), sellers also observe the volume of
turnaways. They may observe an additional signal. Theorem 3(ii) bounds cumulative pricing
error `Γ` by `K` times aggregate surprise. `Economy.sum_Γ_le_of_nearOptimal` includes the
tolerances of near-optimal rules.

Aggregate surprise is the sum over goods of the lower integrals `∫⁻` over sellers. These
are defined even without measurability in the seller index and can be infinite.

Corollary 2(i) assumes positive belief mass on the realised sequence of market conditions.
The pricing error tends to zero. If the economy is eventually constant and its clearing
prices are continuous in posted prices, posted prices approach the set of competitive
schedules (Corollary 2(ii)). Corollary 2(iii) treats a single draw from a common prior.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

lemma of_ae_of_singleton {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ, p x) {x : α} (hx : μ {x} ≠ 0) : p x := by
  by_contra hp
  exact hx (measure_mono_null (singleton_subset_iff.2 hp) (ae_iff.1 h))

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {a : ℕ → M.Asks} {θ : ℕ → Θ} {β : ℝ}

omit [Fintype J] in
/-- `E.σ` in terms of asks. -/
lemma integral_σ (E : Economy M Θ) (a : M.Asks) (θ : Θ) (j : J) :
    ∫ i : Firm, (1 - E.σ j (a j i) a.posted θ) = 1 - E.x j a.posted θ :=
  (a j).integral_one_sub_share _

omit [Fintype J] in
lemma integrable_σ (E : Economy M Θ) (a : M.Asks) (θ : Θ) (j : J) :
    Integrable (fun i : Firm ↦ 1 - E.σ j (a j i) a.posted θ) volume :=
  (integrable_const _).sub ((a j).integrable_share _ _)

omit [Fintype J] in
lemma integrable_abs_sub (a : M.Asks) (j : J) (y : ℝ) :
    Integrable (fun i : Firm ↦ |a j i - y|) volume := by
  refine Integrable.of_bound ((a j).aemeasurable.sub_const _).abs.aestronglyMeasurable
    (max |(M.good j).k| |(M.good j).abar| + |y|) (Eventually.of_forall fun i ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add_left
    (abs_le_max_abs_abs ((a j).mem i).1 ((a j).mem i).2) _)

omit [Fintype J] in
/-- Equation (15) bounds the integral of absolute deviations of asks from the clearing price by
the integral of absolute deviations from marginal value plus `B` times unsold quantity. -/
lemma integral_abs_sub_c_le (E : Economy M Θ) (a : M.Asks) (θ : Θ) (j : J) :
    ∫ i : Firm, |a j i - E.c j a.posted θ| ≤
      ∫ i : Firm, (|a j i - E.m j a.posted θ| + M.B * (1 - E.σ j (a j i) a.posted θ)) := by
  rw [integral_add (integrable_abs_sub a j _) ((E.integrable_σ a θ j).const_mul _),
    integral_const_mul, E.integral_σ]
  have h1 : E.c j a.posted θ ≤ E.m j a.posted θ :=
    clearing_le_marginalValue (a.posted j) (E.v j a.posted θ)
  have h2 : E.m j a.posted θ - E.c j a.posted θ ≤ M.B * (1 - E.x j a.posted θ) :=
    marginalValue_sub_clearing_le (a.posted j) (E.v j a.posted θ)
  calc ∫ i : Firm, |a j i - E.c j a.posted θ|
      ≤ ∫ i : Firm, (|a j i - E.m j a.posted θ| + (E.m j a.posted θ - E.c j a.posted θ)) := by
        refine integral_mono (integrable_abs_sub a j _)
          ((integrable_abs_sub a j _).add (integrable_const _)) fun i ↦ ?_
        have h3 := abs_sub_le (a j i) (E.m j a.posted θ) (E.c j a.posted θ)
        rwa [abs_of_nonneg (sub_nonneg.2 h1)] at h3
    _ = (∫ i : Firm, |a j i - E.m j a.posted θ|) + (E.m j a.posted θ - E.c j a.posted θ) := by
        rw [integral_add (integrable_abs_sub a j _) (integrable_const _), integral_const]; simp
    _ ≤ _ := by linarith

section Contribution

variable (E) {j : J}

/-- A seller contributes its absolute gap between ask and marginal value plus `B` times its
unsold fraction to the bound on pricing error. -/
def contribution (j : J) (a : M.Asks) (θ : Θ) (i : Firm) : ℝ :=
  |a j i - E.m j a.posted θ| + M.B * (1 - E.σ j (a j i) a.posted θ)

omit [Fintype J] in
lemma contribution_nonneg (a : M.Asks) (θ : Θ) (i : Firm) : 0 ≤ E.contribution j a θ i :=
  add_nonneg (abs_nonneg _) (mul_nonneg M.B_pos.le (sub_nonneg.2 (share_le_one _ _ _)))

omit [Fintype J] in
/-- Whatever a seller does, it adds at most `V_j + B`. -/
lemma contribution_le (a : M.Asks) (θ : Θ) (i : Firm) : E.contribution j a θ i ≤
    (M.good j).V + M.B := by
  refine add_le_add ?_ ?_
  · have h1 := (a j).mem i
    have h2 : E.m j a.posted θ ∈ (M.good j).A := marginalValue_mem_A (a.posted j) (E.v j a.posted θ)
    rw [abs_le]; unfold Good.V
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · have h1 : 0 ≤ E.σ j (a j i) a.posted θ := share_nonneg _ _ _
    calc _ ≤ M.B * 1 := mul_le_mul_of_nonneg_left (by linarith) M.B_pos.le
      _ = M.B := mul_one _

omit [Fintype J] in
lemma integrable_contribution (a : M.Asks) (θ : Θ) : Integrable (E.contribution j a θ) :=
  (integrable_abs_sub a j _).add ((E.integrable_σ a θ j).const_mul _)

omit [Fintype J] in
/-- Equation (15) for a single market. -/
lemma Γat_le_integral_contribution (a : M.Asks) (θ : Θ) : E.Γat j a.posted θ ≤ ∫ i,
    E.contribution j a θ i := by
  have h : E.Γat j a.posted θ = ∫ i : Firm, |a j i - E.c j a.posted θ| :=
    (a j).integral_posted (f := fun y ↦ |y - E.c j a.posted θ|) (by fun_prop)
  rw [h]; exact E.integral_abs_sub_c_le a θ j

/-- Sum the contributions over goods to control aggregate pricing error. -/
lemma Γ_le_sum_integral_contribution (a : M.Asks) (θ : Θ) :
    E.Γ a.posted θ ≤ ∑ j, ∫ i, E.contribution j a θ i :=
  Finset.sum_le_sum fun _ _ ↦ E.Γat_le_integral_contribution a θ

end Contribution

section Bounds

variable {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Theorem 2(i)**. Along a path of optimal play with observed sales, cumulative unsold
quantity across goods is at most `V / ((1 - β) κ)` times aggregate surprise. -/
theorem sum_unsold_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : ∀ j, (M.view (X := X j) own hown j).SeesSales)
    (hfol : E.Follows own hown sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∑ j, (1 - E.x j (a t).posted (θ t))) ≤
      ENNReal.ofReal (M.V / ((1 - β) * M.κ)) *
        ∑ j, ∫⁻ i, (M.view own hown j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hx : ∀ t j, 0 ≤ 1 - E.x j (a t).posted (θ t) := fun t j ↦ sub_nonneg.2 (sales_le_one _ _)
  rw [Finset.sum_comm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun t _ ↦ hx t j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [← E.integral_σ]
  set V := M.view (X := X j) own hown j
  set ω₀ := E.truth j (sig j) a θ
  have hK : 0 < M.V / ((1 - β) * M.κ) := div_pos (M.V_pos j) (mul_pos hβ M.κ_pos)
  refine RepeatedProblem.sum_integral_le (D := V.problem) (μ := Q j) (φ := φ j) (ω₀ := ω₀)
    (r := fun t i ↦ 1 - E.σ j (a t j i) (a t).posted (θ t)) hK
    (fun _ _ ↦ sub_nonneg.2 (share_le_one _ _ _))
    (fun t ↦ E.integrable_σ (a t) (θ t) j) ?_ T
  have hfol' := ae_all_iff.2 fun t ↦ hfol t j
  filter_upwards [hfol', hopt j] with i hi hoi
  intro t ht
  have h1 := View.unsold hβ0 hβ1 hoi.isNearOptimal (hS j) (ω₀ := ω₀) (t := t) le_rfl ht
  rw [← hi t, add_zero] at h1
  have h2 : (M.good j).V / (1 - β) * V.doubt (Q j i) (φ j i) ω₀ t ≤
      M.V / (1 - β) * V.doubt (Q j i) (φ j i) ω₀ t :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (M.V_le j) hβ.le)
      (View.doubt_nonneg _ _ _)
  have h3 : M.κ * (1 - E.σ j (a t j i) (a t).posted (θ t)) ≤
      M.V / (1 - β) * V.doubt (Q j i) (φ j i) ω₀ t := h1.trans h2
  calc 1 - E.σ j (a t j i) (a t).posted (θ t)
      = M.κ * (1 - E.σ j (a t j i) (a t).posted (θ t)) / M.κ := by
        field_simp [M.κ_pos.ne']
    _ ≤ M.V / (1 - β) * V.doubt (Q j i) (φ j i) ω₀ t / M.κ :=
        div_le_div_of_nonneg_right h3 M.κ_pos.le
    _ = _ := by field_simp; rfl

omit [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSingletonClass Y] in
omit [Fintype J] in
/-- The integral of positive deviations of asks above the clearing price is at most `(V + B)`
times unsold quantity. -/
lemma integral_highAsks_le [Finite J] (E : Economy M Θ) (a : M.Asks) (θ : Θ) (j : J) :
    ∫ i : Firm, max (a j i - E.c j a.posted θ) 0 ≤ (M.V + M.B) * (1 - E.x j a.posted θ) := by
  cases nonempty_fintype J
  have h1 : E.c j a.posted θ ≤ E.m j a.posted θ :=
    clearing_le_marginalValue (a.posted j) (E.v j a.posted θ)
  have h2 : E.m j a.posted θ - E.c j a.posted θ ≤ M.B * (1 - E.x j a.posted θ) :=
    marginalValue_sub_clearing_le (a.posted j) (E.v j a.posted θ)
  have hint : Integrable (fun i : Firm ↦ max (a j i - E.c j a.posted θ) 0) volume :=
    (integrable_abs_sub a j (E.c j a.posted θ)).mono'
      (((a j).aemeasurable.sub_const _).max aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun i ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  calc ∫ i : Firm, max (a j i - E.c j a.posted θ) 0
      ≤ ∫ i : Firm, (M.V * (1 - E.σ j (a j i) a.posted θ) +
          (E.m j a.posted θ - E.c j a.posted θ)) := by
        refine integral_mono hint (((E.integrable_σ a θ j).const_mul _).add
          (integrable_const _)) fun i ↦ ?_
        have h3 : 0 ≤ M.V * (1 - E.σ j (a j i) a.posted θ) :=
          mul_nonneg M.V_nonneg (sub_nonneg.2 (share_le_one _ _ _))
        refine max_le ?_ (add_nonneg h3 (sub_nonneg.2 h1))
        rcases le_or_gt (a j i) (E.m j a.posted θ) with h4 | h4
        · linarith
        · have h5 : E.σ j (a j i) a.posted θ = 0 := share_of_gt h4
          have h6 := M.V_le j
          have h7 : M.k j ≤ E.m j a.posted θ :=
            (marginalValue_mem_A (a.posted j) (E.v j a.posted θ)).1
          have h8 : a j i ≤ M.abar j := ((a j).mem i).2
          rw [h5]
          change M.abar j - M.k j ≤ M.V at h6
          linarith
    _ = M.V * (1 - E.x j a.posted θ) + (E.m j a.posted θ - E.c j a.posted θ) := by
        rw [integral_add ((E.integrable_σ a θ j).const_mul _) (integrable_const _),
          integral_const_mul, E.integral_σ, integral_const]; simp
    _ ≤ _ := by linarith

/-- **Theorem 2(i)**, second claim. The amounts by which asks exceed clearing prices, added up
over all sellers, goods and periods, are bounded by `V + B` times the bound for unsold
units. -/
theorem sum_highAsks_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : ∀ j, (M.view (X := X j) own hown j).SeesSales)
    (hfol : E.Follows own hown sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∑ j,
        ∫ i : Firm, max (a t j i - E.c j (a t).posted (θ t)) 0) ≤
      ENNReal.ofReal (M.V + M.B) * (ENNReal.ofReal (M.V / ((1 - β) * M.κ)) *
        ∑ j, ∫⁻ i, (M.view own hown j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T) := by
  have hVB : 0 ≤ M.V + M.B := add_nonneg M.V_nonneg M.B_pos.le
  refine le_trans ?_ (mul_le_mul_right (sum_unsold_le hβ0 hβ1 hS hfol hopt T) _)
  rw [← ENNReal.ofReal_mul hVB]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ E.integral_highAsks_le _ _ j

end Bounds

/-!
### Sellers who observe the volume of turnaways
-/

section Away

variable {sig : ∀ j, M.Asks → Θ → X j}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- The constant `max {B/b, (V+B)/κ}`. -/
def _root_.PostedPrices.Market.C (M : Market J) : ℝ := max (M.B / M.b) ((M.V + M.B) / M.κ)

/-- The constant `K = V / (1-β) · max {B/b, (V+B)/κ}` of Theorem 3. -/
def _root_.PostedPrices.Market.K (M : Market J) (β : ℝ) : ℝ := M.V / (1 - β) * M.C

omit [Fintype J] in
lemma _root_.PostedPrices.Market.C_pos (M : Market J) : 0 < M.C :=
  lt_max_of_lt_left (div_pos M.B_pos M.b_pos)

omit [Fintype J] in
lemma _root_.PostedPrices.Market.K_nonneg (M : Market J) (hβ1 : β < 1) : 0 ≤ M.K β :=
  mul_nonneg (div_nonneg M.V_nonneg (sub_pos.2 hβ1).le) M.C_pos.le

omit [Fintype J] in
/-- Bound a seller's absolute gap between ask and marginal value plus `B` times its unsold
fraction in one period. -/
lemma error_le [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {j : J} {i : Firm}
    (hopt : (M.view (X := X j) ownC measurable_ownC j).IsNearOptimal (Q j i) β δ (φ j i))
    {ω₀ : ℕ → M.Cond j (X j)} {t : ℕ}
    (hh : Q j i ((M.view ownC measurable_ownC j).event (φ j i)
      ((M.view ownC measurable_ownC j).hist (φ j i) ω₀ t)) ≠ 0) :
    |φ j i ((M.view ownC measurable_ownC j).hist (φ j i) ω₀ t) -
        (M.view (X := X j) ownC measurable_ownC j).marginal t ω₀| +
      M.B * (1 - (M.view (X := X j) ownC measurable_ownC j).sold t
        (φ j i ((M.view ownC measurable_ownC j).hist (φ j i) ω₀ t)) ω₀) ≤
      M.C * (M.V / (1 - β) * (M.view (X := X j) ownC measurable_ownC j).doubt (Q j i) (φ j i) ω₀ t
        + δ t) := by
  cases nonempty_fintype J
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  refine (View.abs_ask_sub_add_le hβ0 hβ1 hopt Market.view_ownC_seesSales
    Market.view_seesPrices Market.view_ownC_seesAway (hδ t) hh M.B_pos.le).trans ?_
  have h1 : max ((M.good j).B / (M.good j).b) (((M.good j).V + M.B) / (M.good j).κ) ≤ M.C :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (add_le_add_left (M.V_le j) _) M.κ_pos.le)
  have h2 := View.doubt_nonneg (V := M.view (X := X j) ownC measurable_ownC j) (μ := Q j i)
    (φ j i) ω₀ t
  refine mul_le_mul h1 (add_le_add_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (M.V_le j) hβ.le) h2) _)
    (add_nonneg (mul_nonneg (div_nonneg (M.good j).V_pos.le hβ.le) h2) (hδ t)) M.C_pos.le

omit [Fintype J] in
/-- Along the realised path, the contribution of almost every seller is controlled by its doubt
and its optimality tolerance at every history of positive probability. -/
lemma ae_contribution_le [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {δ : ℕ → ℝ}
    (hδ : ∀ t, 0 ≤ δ t) (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (j : J)
    (hopt : ∀ᵐ i, (M.view ownC measurable_ownC j).IsNearOptimal (Q j i) β δ (φ j i)) :
    let V := M.view (X := X j) ownC measurable_ownC j
    let ω₀ := E.truth j (sig j) a θ
    ∀ᵐ i, ∀ t, Q j i (V.event (φ j i) (V.hist (φ j i) ω₀ t)) ≠ 0 →
      E.contribution j (a t) (θ t) i ≤
        M.C * (M.V / (1 - β)) * V.doubt (Q j i) (φ j i) ω₀ t + M.C * δ t := by
  dsimp only
  filter_upwards [ae_all_iff.2 fun t ↦ hfol t j, hopt] with i hi hoi
  intro t ht
  rw [contribution, hi t, mul_assoc, ← mul_add]
  exact error_le (Q := Q) (φ := φ) hβ0 hβ1 hδ hoi ht

/-- **Theorem 3(ii)** with an additive allowance for the cumulative optimality tolerances `δ t`. -/
theorem sum_Γ_le_of_nearOptimal (hβ0 : 0 ≤ β) (hβ1 : β < 1) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsNearOptimal (Q j i) β δ (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal M.C * ∑ j, ∫⁻ i, (ENNReal.ofReal (M.V / (1 - β)) *
        (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T +
          ENNReal.ofReal (∑ t ∈ Finset.range T, δ t)) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ ↦
    E.Γ_le_sum_integral_contribution (a t) (θ t))).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg (E.contribution_nonneg (j := j) (a t) (θ t))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hV : 0 < M.V / (1 - β) := div_pos (M.V_pos j) hβ
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul M.C_pos.le, ← ENNReal.ofReal_mul M.C_pos.le, Finset.mul_sum]
  exact RepeatedProblem.sum_integral_le_add
    (D := (M.view (X := X j) ownC measurable_ownC j).problem) (μ := Q j) (φ := φ j)
    (ω₀ := E.truth j (sig j) a θ) (r := fun t ↦ E.contribution j (a t) (θ t))
    (η := fun t ↦ M.C * δ t) (mul_pos M.C_pos hV)
    (fun t ↦ E.integrable_contribution (a t) (θ t))
    (fun t ↦ mul_nonneg M.C_pos.le (hδ t))
    (ae_contribution_le (Q := Q) hβ0 hβ1 hδ hfol j (hopt j)) T

/-- **Theorem 3(ii)**. Under (C), if almost every seller of each good follows an optimal rule,
cumulative pricing error through the first `T` periods is at most `K` times aggregate
surprise at `T`. -/
theorem sum_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i,
        (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T := by
  have h := sum_Γ_le_of_nearOptimal hβ0 hβ1 (fun _ ↦ le_rfl) hfol
    (fun j ↦ (hopt j).mono fun i hi ↦ hi.isNearOptimal) T
  refine h.trans (le_of_eq ?_)
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  simp only [Finset.sum_const_zero, ENNReal.ofReal_zero, add_zero]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul M.C_pos.le, mul_comm M.C, Market.K]

/-! ### Corollary 2 -/

/-- **Corollary 2(i)**. Under (C), pricing error tends to zero if almost every seller of each
good follows an optimal rule and assigns positive probability to the realised sequence of
market conditions. -/
theorem tendsto_Γ (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) := by
  refine squeeze_zero (fun t ↦ E.Γ_nonneg _ _)
    (fun t ↦ E.Γ_le_sum_integral_contribution (a t) (θ t)) ?_
  rw [show (0 : ℝ) = ∑ _j : J, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  refine RepeatedProblem.tendsto_integral
    (D := (M.view (X := X j) ownC measurable_ownC j).problem) (μ := Q j) (φ := φ j)
    (ω₀ := E.truth j (sig j) a θ) (r := fun t ↦ E.contribution j (a t) (θ t))
    (K := M.C * (M.V / (1 - β))) (fun t ↦ E.contribution_nonneg (a t) (θ t))
    (fun t ↦ E.integrable_contribution (a t) (θ t))
    (fun t ↦ E.contribution_le (a t) (θ t)) ?_ (htruth j)
  have hb := ae_contribution_le (Q := Q) hβ0 hβ1 (fun _ ↦ le_rfl) hfol j
    ((hopt j).mono fun _ hi ↦ hi.isNearOptimal)
  exact hb.mono fun i hi t ht ↦ by
    have hi' := hi t ht
    rw [mul_zero, add_zero] at hi'
    exact hi'

/-- **Corollary 2(i)**. Under the hypotheses of `tendsto_Γ`, let `ε_i` be the probability that
seller `i` assigns to the realised sequence of market conditions. Cumulative pricing error
is at most `L = K ∑_j ∫⁻ ln (1/ε_i) di`, possibly infinite. -/
theorem tsum_Γ_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0) :
    ∑' t, ENNReal.ofReal (E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i,
        ENNReal.ofReal (Real.log (1 / (Q j i).real {E.truth j (sig j) a θ})) := by
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ E.Γ_nonneg _ _]
  refine (sum_Γ_le hβ0 hβ1 hfol hopt T).trans ?_
  refine mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ lintegral_mono_ae ?_) _
  filter_upwards [htruth j] with i hi
  exact View.surprise_le_log _ (ENNReal.toReal_pos hi (measure_ne_top _ _)) le_rfl T

/-- **Corollary 2(i)**, last claim. If `L = K ∑_j ∫ ln (1/ε_i) di` is finite, then
`∑_t Γ(P^t, θ_t) ≤ L`, and there are at most `L / δ` periods with `Γ(P^t, θ_t) > δ`. -/
theorem card_periods_le (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (hLeq : ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i,
        ENNReal.ofReal (Real.log (1 / (Q j i).real {E.truth j (sig j) a θ})) = ENNReal.ofReal L) :
    Summable (fun t ↦ E.Γ (a t).posted (θ t)) ∧ ∑' t, E.Γ (a t).posted (θ t) ≤ L ∧
      ∀ δ > 0, {t | δ < E.Γ (a t).posted (θ t)}.Finite ∧
        ({t | δ < E.Γ (a t).posted (θ t)}.ncard : ℝ) ≤ L / δ :=
  card_periods_le' (fun _ ↦ E.Γ_nonneg _ _) hL (hLeq ▸ tsum_Γ_le hβ0 hβ1 hfol hopt htruth)

/-- **Corollary 2(ii)**. Under the hypotheses of `tendsto_Γ`, suppose the economy is eventually
`θ′` and clearing prices at `θ′` are continuous in posted prices. Posted prices approach the
set of uniform schedules induced by competitive equilibria of `θ′`, and the distance to this
set tends to zero. -/
theorem tendsto_W (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝ˢ (M.uni '' E.W θ')) ∧
      Tendsto (fun t ↦ Metric.infDist (a t).posted (M.uni '' E.W θ')) atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ E.Γ (a t).posted θ') atTop (𝓝 0) :=
    (tendsto_Γ hβ0 hβ1 hfol hopt htruth).congr' (hθ.mono fun t ht ↦ by simp only [ht])
  exact ⟨tendsto_W_of_tendsto_Γ hc h, tendsto_infDist_W hc h⟩

omit [Fintype J] in
/-- **Corollary 2(ii)**. Under the hypotheses of `tendsto_W`, uniqueness of the competitive
equilibrium implies convergence to its uniform schedule. -/
theorem tendsto_unique [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') {p : J → ℝ}
    (hW : E.W θ' = {p}) : Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) := by
  cases nonempty_fintype J
  have := (tendsto_W hβ0 hβ1 hfol hopt htruth hθ hc).1
  rwa [hW, image_singleton, nhdsSet_singleton] at this

end Away

omit [∀ (j : J), MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y] [Fintype J] in
/-- In a Nash equilibrium, the belief of a seller puts at least as much probability on its
realised history as the prior puts on the
sequence of economies. -/
lemma IsNashAlong.le_belief [MeasurableSpace Θ] {F : Filter Firm} {Λ : Measure (ℕ → Θ)}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {a : (ℕ → Θ) → ℕ → M.Asks}
    (h : E.IsNashAlong F own hown sig Λ β φ a) (θ : ℕ → Θ) (j : J) :
    Λ {θ} ≤ E.belief sig Λ a j {E.truth j (sig j) (a θ) θ} :=
  (measure_mono fun θ' hθ' ↦ by rw [mem_singleton_iff.1 hθ']; rfl).trans
    (Measure.le_map_apply (h.aemeasurable_truth j) _)

/-- **Corollary 2(iii)**. Let the economy be drawn once from a prior `μ` that all sellers know,
and let pricing rules be a Nash equilibrium. Then, in every economy `θ` that has a positive
probability, the pricing error adds up to at most `K J ln (1/μ(θ))` over all periods. -/
theorem tsum_Γ_le_of_prior [MeasurableSpace Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Θ}
    [IsProbabilityMeasure μ] {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    {a : (ℕ → Θ) → ℕ → M.Asks}
    (h : E.IsAENash ownC measurable_ownC sig (μ.map fun θ _ ↦ θ) β φ a) {θ : Θ}
    (hθ : 0 < μ.real {θ}) :
    Summable (fun t ↦ E.Γ (a (fun _ ↦ θ) t).posted θ) ∧
      ∑' t, E.Γ (a (fun _ ↦ θ) t).posted θ ≤
        M.K β * Fintype.card J * Real.log (1 / μ.real {θ}) := by
  have hmeas : Measurable fun (θ : Θ) (_ : ℕ) ↦ θ := measurable_pi_iff.2 fun _ ↦ measurable_id
  have : IsProbabilityMeasure (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have h1 : μ {θ} ≤ (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) {fun _ ↦ θ} :=
    (measure_mono fun θ' hθ' ↦ by rw [mem_singleton_iff.1 hθ']; rfl).trans
      (Measure.le_map_apply hmeas.aemeasurable _)
  have h0 : μ {θ} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hθ
  have hb : ∀ j, μ {θ} ≤ E.belief sig (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) a j
      {E.truth j (sig j) (a fun _ ↦ θ) fun _ ↦ θ} := fun j ↦ h1.trans (h.le_belief _ j)
  have hfol := of_ae_of_singleton h.follows (x := fun _ ↦ θ)
    (fun h2 ↦ h0 (le_antisymm (h1.trans h2.le) zero_le))
  have hlog : 0 ≤ Real.log (1 / μ.real {θ}) := by
    rw [one_div, Real.log_inv, neg_nonneg]
    exact Real.log_nonpos measureReal_nonneg measureReal_le_one
  have key := tsum_Γ_le (Q := fun j _ ↦ E.belief sig (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) a j)
    hβ0 hβ1 hfol h.optimal fun j ↦ Eventually.of_forall fun _ h2 ↦
      h0 (le_antisymm ((hb j).trans h2.le) zero_le)
  have hK := M.K_nonneg hβ1
  have hbound : ENNReal.ofReal (M.K β) * ∑ j : J, ∫⁻ _ : Firm, ENNReal.ofReal (Real.log
      (1 / (E.belief sig (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) a j).real
        {E.truth j (sig j) (a fun _ ↦ θ) fun _ ↦ θ})) ≤
      ENNReal.ofReal (M.K β * Fintype.card J * Real.log (1 / μ.real {θ})) := by
    rw [mul_assoc, ENNReal.ofReal_mul hK]
    gcongr
    rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    rw [lintegral_const, measure_univ, mul_one]
    have h3 : μ.real {θ} ≤ (E.belief sig (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) a j).real
        {E.truth j (sig j) (a fun _ ↦ θ) fun _ ↦ θ} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hb j)
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (one_div_pos.2 (hθ.trans_le h3))
      (one_div_le_one_div_of_le hθ h3))
  have hL : 0 ≤ M.K β * Fintype.card J * Real.log (1 / μ.real {θ}) := by positivity
  have := card_periods_le' (fun _ ↦ E.Γ_nonneg _ _) hL (key.trans hbound)
  exact ⟨this.1, this.2.1⟩

end Economy

end PostedPrices
