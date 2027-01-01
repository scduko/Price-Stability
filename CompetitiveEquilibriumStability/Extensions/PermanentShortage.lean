/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Learning.Path
public import CompetitiveEquilibriumStability.Reports.Bit
public import PostedPrices.Shocks.Chain
public import PostedPrices.Equilibrium.GrainOfTruth

/-!
# When a shortage can persist

The grain-of-truth result in `PostedPrices.Equilibrium.GrainOfTruth` gives convergence of the
average pricing error to zero when surprise grows sublinearly. This extension shows what can
happen with a linear bound, even when sellers observe turnaways.

Fix a sequence of states in which no good is ever in excess supply at the posted prices `p`.
A seller's belief follows the actual market conditions up to a random date `N`. From `N` on,
`p` clears the market. The probability of `N ≥ T` is `r ^ T`, so every finite prefix of the
actual sequence has positive probability. Surprise through `T` periods is at most `T ln (1/r)`.

* `Economy.isOptimal_mix` shows that when the chance of a shortage is sufficiently small,
  a higher ask risks losing the sale and cannot improve expected profit.
* `Economy.exists_permanent_shortage` constructs beliefs under which it is optimal to keep
  asking `p` for every `β ∈ [0,1)`, provided `p j ≥ k j + κ` for every good `j`. If a shortage
  occurs at `p` in every state of the sequence, it persists. The weak excess demand condition
  also allows periods in which `p` clears every market.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Shortages that come and go -/

section Mix

variable {t : ℕ}

lemma measurableSet_true (t : ℕ) : MeasurableSet {b : ℕ → Bool | b t = true} :=
  measurableSet_eq_fun (measurable_pi_apply t) measurable_const

/-- After every positive-probability prefix of the Boolean sequence, the conditional probability
of `b t = true` is at most `r`. -/
def IsRare (μ : Measure (ℕ → Bool)) (r : ℝ) : Prop :=
  ∀ t (z : ℕ → Bool), μ.real (pre t ⁻¹' {pre t z} ∩ {b | b t = true}) ≤
    r * μ.real (pre t ⁻¹' {pre t z})

/-- The sequence that is `true` before period `n` and `false` from then on. -/
def upTo (n : ℕ) : ℕ → Bool := fun t ↦ decide (t < n)

lemma upTo_of_lt {n : ℕ} (h : t < n) : upTo n t = true := decide_eq_true h
lemma upTo_of_le {n : ℕ} (h : n ≤ t) : upTo n t = false := decide_eq_false (not_lt.2 h)

lemma measurable_upTo : Measurable upTo := measurable_of_countable _

/-- For a geometric switching date `N`, the conditional probability of `t < N` given the previous
draws of `upTo N` is at most `r`. -/
lemma isRare_upTo {r : unitInterval} (hr1 : r < 1) : IsRare ((geom r).map upTo) r := by
  intro t z
  have hF : MeasurableSet (pre (Θ := Bool) t ⁻¹' {pre t z}) :=
    measurable_pre t (measurableSet_singleton _)
  have hB := measurableSet_true t
  rw [map_measureReal_apply measurable_upTo (hF.inter hB), map_measureReal_apply measurable_upTo hF]
  by_cases hz : ∀ s < t, z s = true
  · have h1 : upTo ⁻¹' (pre t ⁻¹' {pre t z}) = Ici t := by
      ext n
      simp only [mem_preimage, mem_singleton_iff, mem_Ici, pre_eq_iff]
      refine ⟨fun h ↦ not_lt.1 fun hn ↦ ?_,
        fun h s hs ↦ (upTo_of_lt (hs.trans_le h)).trans (hz s hs).symm⟩
      have := h n hn
      rw [upTo_of_le le_rfl, hz n hn] at this
      exact Bool.false_ne_true this
    have h2 : upTo ⁻¹' (pre t ⁻¹' {pre t z} ∩ {b | b t = true}) = Ici (t + 1) := by
      rw [preimage_inter, h1]
      ext n
      simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_ofPred_eq, upTo, decide_eq_true_eq]
      omega
    rw [h1, h2, geom_Ici hr1, geom_Ici hr1, pow_succ, mul_comm]
  · have h2 : upTo ⁻¹' (pre t ⁻¹' {pre t z} ∩ {b | b t = true}) = ∅ := by
      ext n
      simp only [mem_preimage, mem_inter_iff, mem_singleton_iff, pre_eq_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro h h3
      have h4 : t < n := by simpa [upTo] using h3
      exact hz fun s hs ↦ (h s hs).symm.trans (upTo_of_lt (hs.trans h4))
    rw [h2, measureReal_empty]
    exact mul_nonneg r.2.1 measureReal_nonneg

end Mix

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*}

/-- A demand curve with the clearing price `p j`. -/
def clearingAt (M : Market J) {p : J → ℝ} (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j) (j : J) :
    DemandCurve (M.good j) :=
  DemandCurve.linear (p j) M.b ⟨hpκ j, (hp j).2⟩ ⟨le_rfl, M.b_le_B⟩

variable {X : J → Type*} [∀ j, MeasurableSpace (X j)]

/-- The economy goes on as `ω₀` until period `n`. From then on, the price `p` clears the market. -/
def lastShortage {p : J → ℝ} (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j) (j : J)
    (ω₀ : ℕ → M.Cond j (X j)) (n : ℕ) : ℕ → M.Cond j (X j) :=
  fun t ↦ if t < n then ω₀ t else (M.uni p, clearingAt M hp hpκ j, (ω₀ t).2.2)

variable {p : J → ℝ} {hp : p ∈ M.A} {hpκ : ∀ j, M.k j + M.κ ≤ p j} {j : J} {ω₀ : ℕ → M.Cond j (X j)}

omit [(j : J) → MeasurableSpace (X j)] in
lemma lastShortage_of_lt {n t : ℕ} (h : t < n) : lastShortage hp hpκ j ω₀ n t = ω₀ t :=
  ite_eq_left h

omit [(j : J) → MeasurableSpace (X j)] in
lemma lastShortage_of_le {n t : ℕ} (h : n ≤ t) :
    lastShortage hp hpκ j ω₀ n t = (M.uni p, clearingAt M hp hpκ j, (ω₀ t).2.2) :=
  ite_eq_right (not_lt.2 h)

/-- If a uniform price is at most the clearing price, exactly the asks up to the clearing price
sell. -/
lemma share_uni (hp : p ∈ M.A) {v : DemandCurve (M.good j)} (hv : p j ≤ v.clearing) (y : ℝ) :
    share y (M.uni p j) v = if y ≤ v.clearing then 1 else 0 := by
  rw [Market.uni_apply (hp j)]
  exact share_of_sales_eq_one _ _ (sales_uniform_eq_one v (hp j) hv)

variable [Fintype J] [∀ j, MeasurableSingletonClass (X j)]

omit [Fintype J] in
/-- Suppose posted prices are uniform at `p`. Good `j` clears at `p j` when `b t = false`, and its
clearing price is at least `p j` when `b t = true`. If `IsRare μ r` holds and `r V_j ≤ p j - k j`,
it is optimal to keep asking `p j`. A higher ask loses the sale whenever `b t = false`. -/
lemma isOptimal_mix [Finite J] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ]
    {r : ℝ} (hrV : r * (M.good j).V ≤ p j - M.k j) (hμ : IsRare μ r) (hp : p ∈ M.A)
    {ω₀ ω₁ : ℕ → M.Cond j (X j)} (h₀ : ∀ t, (ω₀ t).1 = M.uni p) (h₁ : ∀ t, (ω₁ t).1 = M.uni p)
    (hc₀ : ∀ t, p j ≤ (ω₀ t).2.1.clearing) (hc₁ : ∀ t, (ω₁ t).2.1.clearing = p j) :
    (M.view ownC measurable_ownC j).IsOptimal (μ.map (mix ω₀ ω₁)) β
      (PricingRule.const (p j) (hp j)) := by
  cases nonempty_fintype J
  have hf : Measurable (mix ω₀ ω₁) := measurable_mix
  rw [View.isOptimal_map_iff (hf := hf) hβ0 hβ1]
  set V := (M.view (X := X j) ownC measurable_ownC j).comap _ hf with hV
  have hkp : M.k j ≤ p j := (hp j).1
  have hint : ∀ t, ∀ y ∈ (M.good j).A, Integrable (V.profit t y) μ := fun t y hy ↦
    View.integrable_profit _ hy t
  -- profits in the two cases
  have hprof : ∀ t b y, V.profit t y b = (y - M.k j) * share y (M.uni p j) (mix ω₀ ω₁ b t).2.1 := by
    intro t b y
    change (y - M.k j) * share y ((mix ω₀ ω₁ b t).1 j) (mix ω₀ ω₁ b t).2.1 = _
    congr 2
    cases h : b t
    · rw [mix_of_false h, h₁]
    · rw [mix_of_true h, h₀]
  have hprof1 : ∀ t b y, b t = false → V.profit t y b = (y - M.k j) * if y ≤ p j then 1 else 0 := by
    intro t b y h
    rw [hprof, mix_of_false h, share_uni hp (hc₁ t).ge, hc₁]
  have hprof2 : ∀ t b, V.profit t (p j) b = p j - M.k j := by
    intro t b
    cases h : b t
    · rw [hprof1 t b _ h, ite_eq_left le_rfl, mul_one]
    · rw [hprof, mix_of_true h, share_uni hp (hc₀ t), ite_eq_left (hc₀ t), mul_one]
  have hfib : ∀ t κ, MeasurableSet (pre (Θ := Bool) t ⁻¹' {κ}) := fun t κ ↦
    measurable_pre t (measurableSet_singleton κ)
  refine View.isOptimal_of_fibers hβ0 hβ1 (fun t ↦ pre t) hfib ?_ ?_
  · -- before period `t`, a firm can at most see in which periods there was a shortage
    intro ψ t b b' h
    rw [hV, View.comap_hist, View.comap_hist]
    refine Market.view_hist_congr ψ fun s hs ↦ ?_
    simp only [mix, pre_eq_iff.1 h s hs]
  · intro t b₀ y hy
    simp only [PricingRule.const_apply]
    have hky : 0 ≤ y - M.k j := sub_nonneg.2 hy.1
    set F := pre (Θ := Bool) t ⁻¹' {pre t b₀} with hF
    have hr : ∫ b in F, V.profit t (p j) b ∂μ = μ.real F * (p j - M.k j) := by
      simp only [hprof2]
      rw [setIntegral_const, smul_eq_mul]
    rw [hr]
    rcases le_or_gt y (p j) with h2 | h2
    · calc ∫ b in F, V.profit t y b ∂μ ≤ ∫ _ in F, (p j - M.k j) ∂μ := by
            refine setIntegral_mono_on (hint t y hy).integrableOn (integrable_const _)
              (hfib t _) fun b _ ↦ (View.profit_le_sub hy t b).trans ?_
            change y - M.k j ≤ _; linarith
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    · have hyV : y - M.k j ≤ (M.good j).V := by
        have := hy.2; unfold Good.V; change y ≤ M.abar j at this
        change y - M.k j ≤ M.abar j - M.k j; linarith
      have hB := measurableSet_true t
      calc ∫ b in F, V.profit t y b ∂μ
          ≤ ∫ b in F, ({b : ℕ → Bool | b t = true}.indicator (fun _ ↦ y - M.k j) b) ∂μ := by
            refine setIntegral_mono_on (hint t y hy).integrableOn
              ((integrable_const _).indicator hB).integrableOn (hfib t _) fun b _ ↦ ?_
            cases h3 : b t
            · rw [hprof1 t b y h3, ite_eq_right (not_le.2 h2), mul_zero]
              exact indicator_nonneg (fun _ _ ↦ hky) _
            · rw [indicator_of_mem (show b ∈ {b : ℕ → Bool | b t = true} from h3)]
              exact View.profit_le_sub hy t b
        _ = μ.real (F ∩ {b | b t = true}) * (y - M.k j) := by
            rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul]
        _ ≤ r * μ.real F * (y - M.k j) := mul_le_mul_of_nonneg_right (hμ t b₀) hky
        _ ≤ μ.real F * (p j - M.k j) := by
            rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := F)) with h0 | h0
            · rw [← h0]; simp
            have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hμ t b₀)) h0
            calc _ = μ.real F * (r * (y - M.k j)) := by ring
              _ ≤ _ :=
              mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hyV hr0).trans hrV) h0.le

omit [Fintype J] in
/-- Suppose uniform posted prices are `p` and the clearing price of good `j` along `ω₀` is at
least `p j`. If the switching date has geometric law `geom r` and `r V_j ≤ κ ≤ p j - k j`, it is
optimal to keep asking `p j`. -/
lemma isOptimal_lastShortage [Finite J] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {r : unitInterval}
    (hr1 : r < 1)
    (hrV : r * (M.good j).V ≤ M.κ) (h₀ : ∀ t, (ω₀ t).1 = M.uni p)
    (hc : ∀ t, p j ≤ (ω₀ t).2.1.clearing) :
    (M.view ownC measurable_ownC j).IsOptimal ((geom r).map (lastShortage hp hpκ j ω₀)) β
      (PricingRule.const (p j) (hp j)) := by
  cases nonempty_fintype J
  let ω₁ : ℕ → M.Cond j (X j) := fun t ↦ (M.uni p, clearingAt M hp hpκ j, (ω₀ t).2.2)
  have h1 : lastShortage hp hpκ j ω₀ = mix ω₀ ω₁ ∘ upTo := by
    funext n t
    rcases lt_or_ge t n with h | h
    · rw [lastShortage_of_lt h]; exact (mix_of_true (upTo_of_lt h)).symm
    · rw [lastShortage_of_le h]; exact (mix_of_false (u := ω₀) (w := ω₁) (upTo_of_le h)).symm
  rw [h1, ← Measure.map_map measurable_mix measurable_upTo]
  have : IsProbabilityMeasure ((geom r).map upTo) :=
    (Measure.isProbabilityMeasure_map_iff measurable_upTo.aemeasurable).2 inferInstance
  have h2 : (clearingAt M hp hpκ j).clearing = p j := DemandCurve.linear_one
  exact isOptimal_mix hβ0 hβ1 (hrV.trans (by linarith [hpκ j])) (isRare_upTo hr1) hp h₀
    (fun _ ↦ rfl) hc
    fun _ ↦ h2

/-- **Optimal fixed asks along a prescribed path.** Sellers observe posted prices, their own sales
and turnaways, as well as the signal `sig`. Fix feasible `p` with `p j ≥ k j + κ` and a sequence
`θ` along which no good is in excess supply at `p`. There are beliefs `Q j` under which every
seller of good `j` optimally asks `p j` in every period for every discount factor `β ∈ [0,1)`.

Under `Q j`, the first `T` actual market conditions have probability at least `(κ / (V + κ)) ^ T`.
Each seller's surprise through `T` periods is at most `T ln (1 + V / κ)`. In period `t` the
pricing error is `∑_j (c_j(p, θ t) - p_j)`, which can vary with `t` and can be zero. -/
theorem exists_permanent_shortage (E : Economy M Θ) (sig : ∀ j, M.Asks → Θ → X j) (hp : p ∈ M.A)
    (hpκ : ∀ j, M.k j + M.κ ≤ p j) {θ : ℕ → Θ} (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) :
    ∃ Q : ∀ j, Measure (ℕ → M.Cond j (X j)), (∀ j, IsProbabilityMeasure (Q j)) ∧
      E.Follows ownC measurable_ownC sig (constRules p hp) ⊤ (fun _ ↦ M.constAsks p hp) θ ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i,
        (M.view ownC measurable_ownC j).IsOptimal (Q j) β (constRules p hp j i)) ∧
      (∀ j T, (M.κ / (M.V + M.κ)) ^ T ≤
        (Q j).real {ω | ∀ t < T, ω t = E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ t}) ∧
      (∀ j i T, (M.view ownC measurable_ownC j).surprise (Q j) (constRules p hp j i)
        (E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ) T ≤
          ENNReal.ofReal (T * Real.log (1 + M.V / M.κ))) ∧
      ∀ t, E.Γ (M.constAsks p hp).posted (θ t) = ∑ j, (E.cu p (θ t) j - p j) := by
  have hVκ : 0 < M.V + M.κ := add_pos_of_nonneg_of_pos M.V_nonneg M.κ_pos
  have hr0 : 0 < M.κ / (M.V + M.κ) := div_pos M.κ_pos hVκ
  set r : unitInterval := ⟨M.κ / (M.V + M.κ), hr0.le,
    (div_le_one hVκ).2 (by linarith [M.V_nonneg])⟩ with hr
  have hrval : (r : ℝ) = M.κ / (M.V + M.κ) := rfl
  let ω₀ : ∀ j, ℕ → M.Cond j (X j) := fun j ↦ E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ
  have hf : ∀ j, Measurable (lastShortage hp hpκ j (ω₀ j)) := fun j ↦ measurable_of_countable _
  have hc : ∀ t j, p j ≤ E.cu p (θ t) j := fun t j ↦ (E.Z_nonneg_iff hp).1 (hZ t j)
  have hprob : ∀ j, IsProbabilityMeasure ((geom r).map (lastShortage hp hpκ j (ω₀ j))) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).2 inferInstance
  have hr1 : ∀ _ : J, r < 1 := fun j ↦ by
    rw [← Subtype.coe_lt_coe, hrval]
    exact (div_lt_one hVκ).2 (by linarith [M.V_pos j])
  have hevent : ∀ j T, (M.κ / (M.V + M.κ)) ^ T ≤
      ((geom r).map (lastShortage hp hpκ j (ω₀ j))).real {ω | ∀ t < T, ω t = ω₀ j t} := fun j T ↦ by
    calc (M.κ / (M.V + M.κ)) ^ T = (geom r).real (Ici T) := (geom_Ici (hr1 j) T).symm
      _ ≤ (geom r).real (lastShortage hp hpκ j (ω₀ j) ⁻¹' {ω | ∀ t < T, ω t = ω₀ j t}) :=
          measureReal_mono fun n hn t ht ↦ lastShortage_of_lt (ht.trans_le hn)
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _)
          (Measure.le_map_apply (hf j).aemeasurable _)
  refine ⟨fun j ↦ (geom r).map (lastShortage hp hpκ j (ω₀ j)), hprob,
    fun t j ↦ Eventually.of_forall fun i ↦ rfl, fun β hβ0 hβ1 j i ↦ ?_, hevent, fun j i T ↦ ?_,
    fun t ↦ ?_⟩
  · refine isOptimal_lastShortage hβ0 hβ1 (hr1 j) ?_ (fun t ↦ Market.posted_constAsks hp) fun t ↦ ?_
    · rw [hrval, div_mul_eq_mul_div, div_le_iff₀ hVκ]
      exact mul_le_mul_of_nonneg_left ((M.V_le j).trans (by linarith [M.κ_pos])) M.κ_pos.le
    · change p j ≤ E.c j (M.constAsks p hp).posted (θ t)
      rw [Market.posted_constAsks]; exact hc t j
  · have h1 : (M.κ / (M.V + M.κ)) ^ T ≤ ((geom r).map (lastShortage hp hpκ j (ω₀ j))).real
        ((M.view ownC measurable_ownC j).event (constRules p hp j i)
          ((M.view ownC measurable_ownC j).hist (constRules p hp j i) (ω₀ j) T)) := by
      refine (hevent j T).trans (measureReal_mono fun ω hω ↦ ?_)
      change (M.view ownC measurable_ownC j).hist _ ω _ = _
      rw [View.length_hist]
      exact Market.view_hist_congr _ hω
    refine (View.surprise_le_log_alike _ (pow_pos hr0 T) T h1).trans (le_of_eq ?_)
    rw [one_div, ← inv_pow, Real.log_pow, inv_div, add_div, div_self M.κ_pos.ne', add_comm (_ / _)]
  · rw [Market.posted_constAsks, E.Γ_uni hp]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hc t j))]

end Economy

end PostedPrices
