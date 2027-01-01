/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.BinaryDigits

/-!
# Proposition 2(i): a uniform prior on a continuum of economies

A permanent parameter is uniform on `(0,1)`. The competitive equilibrium is the same in all
economies, and all firms learn the parameter in the limit. Yet there is a Nash equilibrium in which
the average pricing error converges to `1/4` almost surely.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace TwoGoods

/-- Assemble the number formed by the first `n` digits from prices, where the price `2` stands for
the digit one. -/
def assemble : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 0
  | n + 1, x => 2 * assemble n x + if x (n + 1) = 2 then 1 else 0

lemma measurable_assemble (n : ℕ) : Measurable (assemble n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.const_mul 2).add (Measurable.ite ((measurable_pi_apply (n + 1))
      (measurableSet_singleton 2)) measurable_const measurable_const)

lemma price₂_eq_two_iff {bit : ℕ → ℝ → ℕ} {t : ℕ} {u : ℝ} :
    price₂ bit t u = 2 ↔ u ≠ 0 ∧ bit t u = 1 := by
  unfold price₂
  by_cases h1 : u = 0 <;> by_cases h2 : bit t u = 1 <;>
    simp [h1, h2, show (3 / 2 : ℝ) ≠ 2 by norm_num]

lemma unit01_openUnit : Unit01 (Subtype.val : OpenUnit → ℝ) := fun s ↦ ⟨s.2.1.le, s.2.2⟩

/-- The economies of Proposition 2(i), indexed by `θ ∈ (0,1)`. -/
abbrev diffuseEconomy : Economy market OpenUnit := economy unit01_openUnit

lemma volume_first_report {y : ℝ} (hy : y ∈ Ioc (1 : ℝ) (3 / 2)) :
    y * volume.real {s : OpenUnit | y ≤ 1 + (s : ℝ) / 2} ≤ 1 := by
  have h1 : volume {s : OpenUnit | y ≤ 1 + (s : ℝ) / 2} ≤ ENNReal.ofReal (1 - 2 * (y - 1)) := by
    have e : {s : OpenUnit | y ≤ 1 + (s : ℝ) / 2} = Subtype.val ⁻¹' Ici (2 * (y - 1)) := by
      ext s; simp only [mem_ofPred_eq, mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
    have e' : volume (Subtype.val ⁻¹' Ici (2 * (y - 1)) : Set OpenUnit) =
        volume (Ici (2 * (y - 1)) ∩ Ioo (0 : ℝ) 1) := by
      have :=
        (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comap_preimage
        volume (Ici (2 * (y - 1)))
      rw [Subtype.range_coe] at this; exact this
    rw [e, e', ← Real.volume_Ico]
    exact measure_mono fun x hx ↦ ⟨hx.1, hx.2.2⟩
  have h2 : volume.real {s : OpenUnit | y ≤ 1 + (s : ℝ) / 2} ≤ 1 - 2 * (y - 1) :=
    ENNReal.toReal_le_of_le_ofReal (by linarith [hy.2]) h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hy.1] : 0 ≤ y)
  nlinarith [hy.1, hy.2]

lemma val_ne_zero (θ : OpenUnit) : (θ : ℝ) ≠ 0 := θ.2.1.ne'

/-- The sellers of the second good choose their prices by the binary digits of a parameter that is
uniform on the unit interval. Before period `t`, these prices show the first `t - 1` digits. -/
lemma digitPrior_digit : DigitPrior (Subtype.val : OpenUnit → ℝ) digit volume
    fun t θ ↦ block (t - 1) θ where
  first_report _ hy := volume_first_report hy
  measurable _ := (measurable_block _).comp measurable_subtype_coe
  mono _ _ _ _ htt' h := block_congr (Nat.sub_le_sub_right htt' 1) h
  pos _ := Eventually.of_forall fun θ ↦ volume_block_ne_zero _ θ
  price_congr _ _ _ h _ _ hu := by
    simp only [price₂, val_ne_zero, ite_false, digit_congr (Nat.le_sub_one_of_lt hu) h]
  decode t _ := by
    refine ⟨assemble (t - 1), measurable_assemble _, fun s ↦ ?_⟩
    have key : ∀ n, n ≤ t - 1 → assemble n (fun u ↦ if 1 ≤ u ∧ u < t then
        price₂ digit u (s : ℝ) else 0) = block n (s : ℝ) := by
      intro n
      induction n with
      | zero => intro _; rw [block_zero]; rfl
      | succ n ih =>
        intro hn
        have h1 : 1 ≤ n + 1 ∧ n + 1 < t := ⟨by omega, by omega⟩
        rw [assemble, ih (by omega), block_succ, ite_eq_left h1]
        simp only [price₂_eq_two_iff]
        rcases digit_eq (n + 1) (s : ℝ) with h | h <;> simp [h, val_ne_zero s]
    exact key _ le_rfl
  half t ht s := by
    have h1 := volume_digit_inter (t - 1) {block (t - 1) s}
    rw [Nat.sub_add_cancel ht] at h1
    refine le_of_eq (Eq.trans ?_ h1)
    congr 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, ne_eq, val_ne_zero, not_false_eq_true,
      true_and]

/-- If the sellers of the second good always choose the lower price, their prices show nothing. -/
lemma digitPrior_zero : DigitPrior (Subtype.val : OpenUnit → ℝ) (fun _ _ ↦ 0) volume
    fun _ _ ↦ () where
  first_report _ hy := volume_first_report hy
  measurable _ := measurable_const
  mono _ _ _ _ _ _ := rfl
  pos _ := Eventually.of_forall fun θ ↦ by simp
  price_congr _ _ _ _ _ _ _ := by simp only [price₂, val_ne_zero, ite_false]
  decode _ _ := ⟨fun _ ↦ (), measurable_const, fun _ ↦ rfl⟩
  half _ _ _ := by simp

/-- Numbers with the same first digits are close to each other. -/
lemma eventually_block_mem (s : OpenUnit) (U : Set OpenUnit) (hU : U ∈ 𝓝 s) :
    ∀ᶠ t in atTop, ∀ s' : OpenUnit, block (t - 1) (s' : ℝ) = block (t - 1) (s : ℝ) → s' ∈ U := by
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : Tendsto (fun t : ℕ ↦ ((1 : ℝ) / 2) ^ (t - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_sub_atTop_nat 1)
  filter_upwards [h1.eventually_lt_const hε] with t ht s' hs'
  refine hU' ?_
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact (abs_sub_lt_of_block s'.2.1.le s.2.1.le hs').trans ht

/-- If the pricing error is `1/2` whenever the digit is one, and zero otherwise, its average
converges to `1/4` almost surely. -/
lemma tendsto_average_of_digit {Γ : OpenUnit → ℕ → ℝ}
    (h : ∀ θ t, 1 ≤ t → Γ θ t = if (θ : ℝ) ≠ 0 ∧ digit t (θ : ℝ) = 1 then 1 / 2 else 0) :
    ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Γ θ t) / T) atTop (𝓝 (1 / 4)) := by
  filter_upwards [tendsto_average_digit] with θ hθ
  refine tendsto_average_shift (f := fun t ↦ (digit (t + 1) θ : ℝ) * (1 / 2)) (fun t ↦ ?_) ?_
  · rw [h θ _ (Nat.le_add_left 1 t)]
    rcases digit_eq (t + 1) (θ : ℝ) with h | h <;> simp [h, val_ne_zero θ]
  · have := hθ.mul_const (1 / 2)
    norm_num at this ⊢
    refine this.congr fun T ↦ ?_
    rw [← Finset.sum_mul]; ring

/-- **Proposition 2(i).** Draw the permanent parameter uniformly on the open unit interval. The
two-good economy has a common, unique regular competitive price vector across states. Under (C),
a Nash equilibrium has concentrating posteriors and full sales while average pricing error tends
to `1/4` almost surely. The same initial asks also admit an equilibrium that clears both markets
from the next date onwards. Both constructions verify optimality under regular posteriors. -/
theorem exists_diffuse_prior {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ E : Economy market OpenUnit,
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ j x, Continuous fun z : market.Posted × OpenUnit ↦ E.v j z.1 z.2 x) ∧
      (∃ p, ∀ θ, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ ∧
          Concentrates volume κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ θ) t).posted θ) / T) atTop (𝓝 (1 / 4))) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ θ : OpenUnit, ∀ t, 1 ≤ t → E.Γ (a (fun _ ↦ θ) t).posted θ = 0) := by
  have hne : ∀ θ : OpenUnit, (θ : ℝ) ≠ 0 := fun θ ↦ θ.2.1.ne'
  have hemb : MeasurableEmbedding (Subtype.val : OpenUnit → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  refine ⟨diffuseEconomy, meanEconomy_unitMarket, ?_, ⟨![1, 3 / 2], fun θ ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · -- continuity
    intro j x
    have hc : ∀ (P : market.Posted) (θ : OpenUnit), diffuseEconomy.v j P θ x =
        (meanEconomy market _ (feasible unit01_openUnit)).v j P θ x := fun _ _ ↦ rfl
    simp only [hc]
    refine continuous_v_meanEconomy (fun j ↦ ?_) j x
    have h0 : Continuous fun z : (Fin 2 → ℝ) × OpenUnit ↦ z.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have h1 : Continuous fun z : (Fin 2 → ℝ) × OpenUnit ↦ max 1 (z.1 1) :=
      continuous_const.max ((continuous_apply 1).comp continuous_fst)
    have hv : Continuous fun z : (Fin 2 → ℝ) × OpenUnit ↦ (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have he : Continuous fun z : (Fin 2 → ℝ) × OpenUnit ↦ excess (max 1 (z.1 1)) :=
      continuous_excess.comp h1
    fin_cases j
    · exact continuous_const.add ((he.pow 2).const_mul 2)
    · have : ∀ z : (Fin 2 → ℝ) × OpenUnit, clear z.1 (z.2 : ℝ) 1 = max 1 (z.1 1) +
          (z.2 : ℝ) * (3 / 2 - max 1 (z.1 1)) * (2 - max 1 (z.1 1)) -
            (z.1 0 - 1) ^ 2 * excess (max 1 (z.1 1)) ^ 2 := fun z ↦ ite_eq_right (hne z.2)
      change Continuous fun z : (Fin 2 → ℝ) × OpenUnit ↦ clear z.1 (z.2 : ℝ) 1
      simp only [this]
      exact (h1.add ((hv.mul (continuous_const.sub h1)).mul (continuous_const.sub h1))).sub
        (((h0.sub continuous_const).pow 2).mul (he.pow 2))
  · rw [W_eq, ite_eq_right (hne θ)]
  · have := isRegular (hval := unit01_openUnit) θ
    rwa [ite_eq_right (hne θ)] at this
  · -- the sellers of the second good use binary digits
    have hnash := nash (hval := unit01_openUnit) (hbit := measurable_digit) hβ0 hβ1 hemb
      digitPrior_digit
    refine ⟨_, _, hnash.1, fun j ↦ ?_, fun θ j i ↦ ?_, sells_out, ?_⟩
    · obtain ⟨κ, hκ, hκ'⟩ := hnash.2 j
      exact ⟨κ, ⟨_, hκ⟩, hκ' eventually_block_mem⟩
    · simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, price_zero]
      fin_cases j <;> rfl
    · exact tendsto_average_of_digit fun θ t ht ↦ Γ_eq θ ht
  · -- the sellers of the second good always choose the lower price
    have hnash := nash (hval := unit01_openUnit) (hbit := fun _ ↦ measurable_const) hβ0 hβ1 hemb
      digitPrior_zero
    refine ⟨_, _, hnash.1, fun j ↦ ?_, fun θ j i ↦ ?_, sells_out, fun θ t ht ↦ ?_⟩
    · obtain ⟨κ, hκ, -⟩ := hnash.2 j
      exact ⟨κ, _, hκ⟩
    · simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, price_zero]
      fin_cases j <;> rfl
    · rw [Γ_eq θ ht]; simp

end TwoGoods

end PostedPrices
