/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.Feasible
public import PostedPrices.Equilibrium.Plans

/-!
# Equilibrium prices as a function of past economies

If there are finitely many economies and firms follow pricing rules, posted prices are, with
probability one, a function of the economies of earlier periods. This file describes such a function
(`Market.PricePath`) and the decision problem of a firm that faces it, and it shows that in a Nash
equilibrium no plan that a firm can carry out brings more than its rule (`PricePath.sum_le`). It is
used for the examples without an equilibrium.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ}

/-- Posted prices that depend on the economies of earlier periods. -/
structure Market.PricePath (M : Market J) (Θ : Type*) where
  /-- The posted prices of period `t`. -/
  P : ℕ → (ℕ → Θ) → M.Posted
  past : ∀ t θ θ', (∀ s < t, θ s = θ' s) → P t θ = P t θ'

namespace Market.PricePath

variable (E) (Q : M.PricePath Θ) {X : J → Type*} (sig : ∀ j, M.Posted → Θ → X j) (j : J)

/-- Market conditions at these posted prices, with signals that depend on posted prices and the
economy. -/
def truth (θ : ℕ → Θ) (t : ℕ) : M.Cond j (X j) :=
  (Q.P t θ, E.v j (Q.P t θ) (θ t), sig j (Q.P t θ) (θ t))

variable {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y] {own : ℝ × ℝ → Y}
  {hown : Measurable own} [Finite J] [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  {β : ℝ}

omit [Finite J] [Fintype Θ] in
lemma measurable_truth [Finite Θ] : Measurable (Q.truth E sig j) := by
  cases nonempty_fintype Θ
  refine measurable_pi_iff.2 fun t ↦ ?_
  rcases isEmpty_or_nonempty (ℕ → Θ) with he | he
  · exact measurable_of_empty _
  have : Nonempty (M.Cond j (X j)) := ⟨Q.truth E sig j (Classical.arbitrary _) t⟩
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := pre (Θ := Θ) (t + 1))
    fun θ ↦ Q.truth E sig j θ t).1 fun θ θ' h ↦ by
      have h1 := pre_eq_iff.1 h
      have h2 := Q.past t θ θ' fun s hs ↦ h1 s (by omega)
      simp only [truth, h2, h1 t (Nat.lt_succ_self t)]
  rw [hG]
  exact (measurable_of_countable G).comp (measurable_pre _)

variable (own hown) in
/-- The decision problem of a firm of good `j` at these posted prices. -/
def view : View (M.good j) (ℕ → Θ) (M.Obs (X j) Y) :=
  (M.view own hown j).comap (Q.truth E sig j) (Q.measurable_truth E sig j)

variable {E Q sig j}

omit [Finite J] in
lemma see (t : ℕ) (y : ℝ) (θ : ℕ → Θ) : (Q.view E sig j own hown).see t y θ =
    (Q.P t θ, sig j (Q.P t θ) (θ t), own (E.σ j y (Q.P t θ) (θ t), E.q j y (Q.P t θ) (θ t))) := rfl

omit [Finite J] in
lemma profit (t : ℕ) (y : ℝ) (θ : ℕ → Θ) : (Q.view E sig j own hown).profit t y θ =
    (y - M.k j) * E.σ j y (Q.P t θ) (θ t) := rfl

omit [Finite J] in
/-- What a firm sees depends on its ask, on past economies, and on the present one. -/
lemma see_congr {t : ℕ} {y y' : ℝ} {θ θ' : ℕ → Θ} (hy : y = y') (h : ∀ s < t + 1, θ s = θ' s) :
    (Q.view E sig j own hown).see t y θ = (Q.view E sig j own hown).see t y' θ' := by
  have h1 := Q.past t θ θ' fun s hs ↦ h s (by omega)
  rw [see, see, h1, h t (Nat.lt_succ_self t), hy]

variable (E own hown Q sig j) in
/-- The ask of a firm with the rule `φ` in period `t`. -/
def ask (φ : PricingRule (M.good j) (M.Obs (X j) Y)) (t : ℕ) (θ : ℕ → Θ) : ℝ :=
  φ ((Q.view E sig j own hown).hist φ θ t)

variable {φ : PricingRule (M.good j) (M.Obs (X j) Y)}

omit [Finite J] in
lemma ask_mem (t : ℕ) (θ : ℕ → Θ) : Q.ask E sig j own hown φ t θ ∈ (M.good j).A := φ.mem _

omit [Finite J] in
/-- Two asks of a rule are the same if the firm has done and seen the same before. -/
lemma ask_congr {t : ℕ} {θ θ' : ℕ → Θ}
    (h : ∀ s < t, Q.ask E sig j own hown φ s θ = Q.ask E sig j own hown φ s θ' ∧
      (Q.view E sig j own hown).see s (Q.ask E sig j own hown φ s θ) θ =
        (Q.view E sig j own hown).see s (Q.ask E sig j own hown φ s θ') θ') :
    Q.ask E sig j own hown φ t θ = Q.ask E sig j own hown φ t θ' := by
  refine congrArg φ ?_
  rw [View.hist_eq_record, View.hist_eq_record φ θ']
  exact View.record_eq_iff.2 h

omit [Finite J] in
/-- Asks depend on the economies of earlier periods. -/
lemma ask_past (t : ℕ) (θ θ' : ℕ → Θ) (h : ∀ s < t, θ s = θ' s) :
    Q.ask E sig j own hown φ t θ = Q.ask E sig j own hown φ t θ' := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    refine ask_congr fun s hs ↦ ?_
    have h1 := ih s hs fun r hr ↦ h r (by omega)
    exact ⟨h1, see_congr h1 fun r hr ↦ h r (by omega)⟩

variable (E j) in
/-- The expected profit of period `t` under the asks `y`. -/
def val (Q : M.PricePath Θ) (Λ : Measure (ℕ → Θ)) (y : (ℕ → Θ) → ℝ) (t : ℕ) : ℝ :=
  ∫ θ, (y θ - M.k j) * E.σ j (y θ) (Q.P t θ) (θ t) ∂Λ

variable {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]

omit [Finite J] [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma mul_σ_mem {y : ℝ} (hy : y ∈ (M.good j).A) (P : M.Posted) (θ : Θ) :
    0 ≤ (y - M.k j) * E.σ j y P θ ∧ (y - M.k j) * E.σ j y P θ ≤ (M.good j).V := by
  have h1 : 0 ≤ E.σ j y P θ ∧ E.σ j y P θ ≤ 1 := ⟨share_nonneg _ _ _, share_le_one _ _ _⟩
  have h2 : 0 ≤ y - M.k j := sub_nonneg.2 hy.1
  have h3 : y ≤ M.abar j := hy.2
  refine ⟨mul_nonneg h2 h1.1, ?_⟩
  calc (y - M.k j) * E.σ j y P θ ≤ (y - M.k j) * 1 := mul_le_mul_of_nonneg_left h1.2 h2
    _ ≤ (M.good j).V := by rw [mul_one]; exact sub_le_sub_right h3 _

omit [Finite J] [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma knownAt_profit {y : (ℕ → Θ) → ℝ} {t : ℕ} (hy : ∀ θ θ', (∀ s < t, θ s = θ' s) → y θ = y θ') :
    KnownAt univ (t + 1) fun θ ↦ (y θ - M.k j) * E.σ j (y θ) (Q.P t θ) (θ t) := fun θ _ θ' _ h ↦ by
  have h1 : ∀ s < t, θ s = θ' s := fun s hs ↦ h s (by omega)
  simp only [hy θ θ' h1, Q.past t θ θ' h1, h t (Nat.lt_succ_self t)]

omit [Finite J] [Fintype Θ] in
lemma integrable_profit [Finite Θ] {y : (ℕ → Θ) → ℝ} {t : ℕ}
    (hy : ∀ θ θ', (∀ s < t, θ s = θ' s) → y θ = y θ') :
    Integrable (fun θ ↦ (y θ - M.k j) * E.σ j (y θ) (Q.P t θ) (θ t)) Λ := by
  cases nonempty_fintype Θ
  exact (knownAt_profit hy).integrable (by simp)

omit [IsProbabilityMeasure Λ] [Finite J] [Fintype Θ] [MeasurableSingletonClass Θ] in
lemma val_nonneg {y : (ℕ → Θ) → ℝ} (hy : ∀ θ, y θ ∈ (M.good j).A) (t : ℕ) :
    0 ≤ val E j Q Λ y t := integral_nonneg fun θ ↦ (mul_σ_mem (hy θ) _ _).1

omit [Finite J] [Fintype Θ] in
lemma val_le [Finite Θ] {y : (ℕ → Θ) → ℝ} (hA : ∀ θ, y θ ∈ (M.good j).A) (t : ℕ)
    (hy : ∀ θ θ', (∀ s < t, θ s = θ' s) → y θ = y θ') : val E j Q Λ y t ≤ (M.good j).V := by
  cases nonempty_fintype Θ
  exact (integral_mono (integrable_profit hy) (integrable_const _) fun θ ↦
    (mul_σ_mem (hA θ) _ _).2).trans
      (by simp)

omit [Finite J] [Fintype Θ] in
lemma summable_val [Finite Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → (ℕ → Θ) → ℝ}
    (hA : ∀ t θ, y t θ ∈ (M.good j).A)
    (hy : ∀ t θ θ', (∀ s < t, θ s = θ' s) → y t θ = y t θ') :
    Summable fun t ↦ β ^ t * val E j Q Λ (y t) t := by
  cases nonempty_fintype Θ
  exact Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hβ0 t) (val_nonneg (hA t) t))
      (fun t ↦ mul_le_mul_of_nonneg_left (val_le (hA t) t (hy t)) (pow_nonneg hβ0 t))
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)

omit [Finite J] in
lemma integral_payoff (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ : PricingRule (M.good j) (M.Obs (X j) Y)) :
    ∫ θ, (Q.view E sig j own hown).payoff β φ [] θ ∂Λ =
      ∑' t, β ^ t * val E j Q Λ (Q.ask E sig j own hown φ t) t := by
  rw [View.integral_payoff hβ0 hβ1]
  refine tsum_congr fun t ↦ ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  change (Q.view E sig j own hown).profit (0 + t) (φ ((Q.view E sig j own hown).hist φ θ t)) θ = _
  rw [zero_add, profit]
  rfl

variable [MeasurableSingletonClass Y] [∀ j, MeasurableSingletonClass (X j)]

/-- If `φ` is optimal, a plan that a firm can carry out brings no more. Here, the plan `y` brings no
less than the asks of `φ` in each period from period `N` on. -/
theorem sum_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : (Q.view E sig j own hown).IsOptimal Λ β φ)
    {y : ℕ → (ℕ → Θ) → ℝ} (hA : ∀ t θ, y t θ ∈ (M.good j).A)
    (hy : ∀ t θ θ', (∀ s < t, θ s = θ' s) → y t θ = y t θ')
    (hk : ∀ t θ θ', (∀ s < t, y s θ = y s θ' ∧ (Q.view E sig j own hown).see s (y s θ) θ =
      (Q.view E sig j own hown).see s (y s θ') θ') → y t θ = y t θ') {N : ℕ}
    (hN : ∀ t, N ≤ t → val E j Q Λ (Q.ask E sig j own hown φ t) t ≤ val E j Q Λ (y t) t) :
    ∑ t ∈ Finset.range N, β ^ t * val E j Q Λ (y t) t ≤
      ∑ t ∈ Finset.range N, β ^ t * val E j Q Λ (Q.ask E sig j own hown φ t) t := by
  obtain ⟨ψ, hψ⟩ := View.exists_rule (V := Q.view E sig j own hown) y hA
    (fun t ↦ Economy.countable_range_of_knownAt (t := t) fun θ θ' h ↦ by
      refine View.record_eq_iff.2 fun s hs ↦ ?_
      have h1 := hy s θ θ' fun r hr ↦ h r (by omega)
      exact ⟨h1, see_congr h1 fun r hr ↦ h r (by omega)⟩)
    (fun t θ θ' h ↦ hk t θ θ' (View.record_eq_iff.1 h))
  have h1 := h.integral_payoff_le ψ
  rw [integral_payoff hβ0 hβ1, integral_payoff hβ0 hβ1] at h1
  have h2 : ∀ t, Q.ask E sig j own hown ψ t = y t := fun t ↦ funext fun θ ↦ hψ θ t
  simp only [h2] at h1
  have s1 := summable_val (E := E) (Q := Q) (j := j) (Λ := Λ) hβ0 hβ1 hA hy
  have s2 :=
    summable_val (E := E) (Q := Q) (j := j) (Λ := Λ) (y := Q.ask E sig j own hown φ) hβ0 hβ1
      ask_mem ask_past
  rw [← s1.sum_add_tsum_nat_add N, ← s2.sum_add_tsum_nat_add N] at h1
  have h3 := ((summable_nat_add_iff N).2 s2).tsum_le_tsum (fun t ↦
    mul_le_mul_of_nonneg_left (hN (t + N) (Nat.le_add_left _ _)) (pow_nonneg hβ0 (t + N)))
    ((summable_nat_add_iff N).2 s1)
  linarith

/-- **A better ask in one period.** Suppose that a firm that follows the optimal rule `φ` knows,
before period `T`, the economies of earlier periods, and that its sales and customers at the ask `z`
would tell it the economy of period `T` if the past is `e`. Then it can ask `z` in period `T` and go
on as if it had followed the rule. So `z` brings no more in this period than the ask of the rule,
given the past `e`. -/
theorem one_period (hβ0 : 0 < β) (hβ1 : β < 1) (h : (Q.view E sig j own hown).IsOptimal Λ β φ)
    {T : ℕ} (e : ℕ → Θ) {z : ℝ} (hz : z ∈ (M.good j).A)
    (hknow : ∀ θ θ', (∀ s < T, Q.ask E sig j own hown φ s θ = Q.ask E sig j own hown φ s θ' ∧
      (Q.view E sig j own hown).see s (Q.ask E sig j own hown φ s θ) θ =
        (Q.view E sig j own hown).see s (Q.ask E sig j own hown φ s θ') θ') → ∀ s < T, θ s = θ' s)
    (hreveal : ∀ c c', own (E.σ j z (Q.P T e) c, E.q j z (Q.P T e) c) =
      own (E.σ j z (Q.P T e) c', E.q j z (Q.P T e) c') → c = c') :
    ∑ c, Λ.real ({θ | ∀ s < T, θ s = e s} ∩ {θ | θ T = c}) *
        ((z - M.k j) * E.σ j z (Q.P T e) c) ≤
      ∑ c, Λ.real ({θ | ∀ s < T, θ s = e s} ∩ {θ | θ T = c}) *
        ((Q.ask E sig j own hown φ T e - M.k j) *
          E.σ j (Q.ask E sig j own hown φ T e) (Q.P T e) c) := by
  classical
  set A := Q.ask E sig j own hown φ with hA
  let y : ℕ → (ℕ → Θ) → ℝ := fun t θ ↦ if t = T ∧ ∀ s < T, θ s = e s then z else A t θ
  have hyne : ∀ t, t ≠ T → ∀ θ, y t θ = A t θ := fun t ht θ ↦ ite_eq_right fun h ↦ ht h.1
  have hyT : ∀ θ, (∀ s < T, θ s = e s) → y T θ = z := fun θ hθ ↦ ite_eq_left ⟨rfl, hθ⟩
  have hyT' : ∀ θ, ¬ (∀ s < T, θ s = e s) → y T θ = A T θ := fun θ hθ ↦ ite_eq_right fun h ↦ hθ h.2
  have hApast : ∀ t θ θ', (∀ s < t, θ s = θ' s) → A t θ = A t θ' := ask_past
  have hypast : ∀ t θ θ', (∀ s < t, θ s = θ' s) → y t θ = y t θ' := by
    intro t θ θ' h1
    rcases eq_or_ne t T with rfl | ht
    · by_cases h2 : ∀ s < t, θ s = e s
      · rw [hyT θ h2, hyT θ' fun s hs ↦ (h1 s hs).symm.trans (h2 s hs)]
      · rw [hyT' θ h2, hyT' θ' fun h3 ↦ h2 fun s hs ↦ (h1 s hs).trans (h3 s hs), hApast t θ θ' h1]
    · rw [hyne t ht, hyne t ht, hApast t θ θ' h1]
  have key := sum_le (Λ := Λ) hβ0.le hβ1 h (y := y) (N := T + 1)
    (fun t θ ↦ by
      simp only [y]; split_ifs
      · exact hz
      · exact φ.mem _) hypast
    (fun t θ θ' h1 ↦ by
      rcases lt_or_ge T t with ht | ht
      · -- later, the firm knows what the rule would have shown it
        have h2 : ∀ s < T, θ s = θ' s := hknow θ θ' fun s hs ↦ by
          have := h1 s (by omega)
          rwa [hyne s hs.ne, hyne s hs.ne] at this
        have h3 : ∀ s < T + 1, θ s = θ' s ∨ (s = T ∧ ¬ ∀ s < T, θ s = e s) := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h4 | rfl
          · exact Or.inl (h2 s h4)
          by_cases h5 : ∀ r < s, θ r = e r
          · left
            have h6 := (h1 s ht).2
            have h7 : ∀ r < s, θ' r = e r := fun r hr ↦ (h2 r hr).symm.trans (h5 r hr)
            rw [hyT θ h5, hyT θ' h7, see, see, Q.past s θ e h5, Q.past s θ' e h7] at h6
            exact hreveal _ _ (congrArg (fun o ↦ o.2.2) h6)
          · exact Or.inr ⟨rfl, h5⟩
        rw [hyne t ht.ne', hyne t ht.ne']
        refine ask_congr fun s hs ↦ ?_
        rcases lt_trichotomy s T with hsT | rfl | hsT
        · have := h1 s hs
          rwa [hyne s hsT.ne, hyne s hsT.ne] at this
        · rcases h3 s (Nat.lt_succ_self s) with h4 | ⟨-, h4⟩
          · have h5 := hApast s θ θ' h2
            refine ⟨h5, see_congr h5 fun r hr ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h6 | rfl
            · exact h2 r h6
            · exact h4
          · have h5 : ¬ ∀ r < s, θ' r = e r := fun h6 ↦ h4 fun r hr ↦ (h2 r hr).trans (h6 r hr)
            have := h1 s hs
            rwa [hyT' θ h4, hyT' θ' h5] at this
        · have := h1 s hs
          rwa [hyne s hsT.ne', hyne s hsT.ne'] at this
      · -- before, it follows the rule
        have h2 : A t θ = A t θ' := ask_congr fun s hs ↦ by
          have := h1 s hs
          rwa [hyne s (by omega), hyne s (by omega)] at this
        rcases ht.lt_or_eq with ht' | rfl
        · rw [hyne t ht'.ne, hyne t ht'.ne, h2]
        · have h3 : ∀ s < t, θ s = θ' s := hknow θ θ' fun s hs ↦ by
            have := h1 s hs
            rwa [hyne s hs.ne, hyne s hs.ne] at this
          exact hypast t θ θ' h3)
    (fun t ht ↦ by rw [show y t = A t from funext fun θ ↦ hyne t (by omega) θ])
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl fun t ht ↦ by
    rw [show y t = A t from funext fun θ ↦ hyne t (Finset.mem_range.1 ht).ne θ]] at key
  have key' := le_of_mul_le_mul_left (add_le_add_iff_left _ |>.1 key) (pow_pos hβ0 T)
  -- the profits differ only if the past is `e`
  set S : Set (ℕ → Θ) := {θ | ∀ s < T, θ s = e s} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋂ s ∈ Finset.range T, {θ : ℕ → Θ | θ s = e s} := by ext θ; simp [hS]
    rw [this]
    exact Finset.measurableSet_biInter _ fun s _ ↦
      measurableSet_eq_fun (measurable_pi_apply s) measurable_const
  have hi1 : Integrable (fun θ ↦ (y T θ - M.k j) * E.σ j (y T θ) (Q.P T θ) (θ T)) Λ :=
    integrable_profit (hypast T)
  have hi2 : Integrable (fun θ ↦ (A T θ - M.k j) * E.σ j (A T θ) (Q.P T θ) (θ T)) Λ :=
    integrable_profit (hApast T)
  have hsum : ∀ x : ℝ, ∫ θ in S, (x - M.k j) * E.σ j x (Q.P T e) (θ T) ∂Λ =
      ∑ c, Λ.real (S ∩ {θ | θ T = c}) * ((x - M.k j) * E.σ j x (Q.P T e) c) := by
    intro x
    refine (integral_comp_eq_sum (g := fun θ : ℕ → Θ ↦ θ T) (measurable_pi_apply T)
      (fun c ↦ (x - M.k j) * E.σ j x (Q.P T e) c)).trans ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h2 : MeasurableSet {θ : ℕ → Θ | θ T = c} :=
      measurableSet_eq_fun (measurable_pi_apply T) measurable_const
    rw [measureReal_restrict_apply h2, inter_comm]
  unfold val at key'
  rw [← integral_add_compl hSm hi1, ← integral_add_compl hSm hi2,
    setIntegral_congr_fun (g := fun θ ↦ (A T θ - M.k j) * E.σ j (A T θ) (Q.P T θ) (θ T)) hSm.compl
      fun θ hθ ↦ by simp only [hyT' θ hθ]] at key'
  have key'' := (add_le_add_iff_right _).1 key'
  have e1 : ∫ θ in S, (y T θ - M.k j) * E.σ j (y T θ) (Q.P T θ) (θ T) ∂Λ =
      ∫ θ in S, (z - M.k j) * E.σ j z (Q.P T e) (θ T) ∂Λ :=
    setIntegral_congr_fun hSm fun θ hθ ↦ by simp only [hyT θ hθ, Q.past T θ e hθ]
  have e2 : ∫ θ in S, (A T θ - M.k j) * E.σ j (A T θ) (Q.P T θ) (θ T) ∂Λ =
      ∫ θ in S, (A T e - M.k j) * E.σ j (A T e) (Q.P T e) (θ T) ∂Λ :=
    setIntegral_congr_fun hSm fun θ hθ ↦ by simp only [hApast T θ e hθ, Q.past T θ e hθ]
  rw [e1, hsum] at key''
  exact key''.trans_eq (e2.trans (hsum _))

end Market.PricePath

/-- What holds, with probability one, for almost all firms, holds for almost all firms with
probability one, if it depends on finitely many economies. -/
lemma ae_ae_comm [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {p : ℕ → (ℕ → Θ) → Firm → Prop}
    (hp : ∀ t i θ θ', (∀ s < t, θ s = θ' s) → p t θ i → p t θ' i)
    (h : ∀ᵐ θ ∂Λ, ∀ t, ∀ᵐ i, p t θ i) : ∀ᵐ i, ∀ᵐ θ ∂Λ, ∀ t, p t θ i := by
  cases nonempty_fintype Θ
  have h1 : ∀ t, ∀ z : Fin t → Θ, ∀ᵐ i, ∀ θ, pre t θ = z →
      0 < ShockRates.pathProb Λ t θ → p t θ i := by
    intro t z
    by_cases hz : ∃ θ₀, pre t θ₀ = z ∧ ∀ᵐ i, p t θ₀ i
    · obtain ⟨θ₀, h0, h1⟩ := hz
      exact h1.mono fun i hi θ hθ _ ↦ hp t i θ₀ θ (pre_eq_iff.1 (h0.trans hθ.symm)) hi
    · refine Eventually.of_forall fun i θ hθ hpos ↦ ?_
      exfalso
      have h2 : Λ {ω | ∀ s < t, ω s = θ s} = 0 := by
        refine measure_mono_null (t := {ω | ¬ ∀ t, ∀ᵐ i, p t ω i}) (fun ω hω hω' ↦ ?_) h
        exact hz ⟨ω, (pre_eq_iff.2 hω).trans hθ, hω' t⟩
      rw [ShockRates.pathProb, measureReal_def, h2] at hpos
      exact lt_irrefl _ hpos
  have h2 : ∀ᵐ i, ∀ t, ∀ z : Fin t → Θ, ∀ θ, pre t θ = z →
      0 < ShockRates.pathProb Λ t θ → p t θ i :=
    ae_all_iff.2 fun t ↦ ae_all_iff.2 fun z ↦ h1 t z
  filter_upwards [h2] with i hi
  filter_upwards [ae_all_iff.2 fun t ↦ ShockRates.ae_pathProb_pos Λ t] with θ hθ t
  exact hi t _ θ rfl (hθ t)

namespace Economy

variable {X : J → Type*} {sig : ∀ j, M.Posted → Θ → X j}
  {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y] {own : ℝ × ℝ → Y}
  {hown : Measurable own} [Finite J] [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  {β : ℝ} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {a : (ℕ → Θ) → ℕ → M.Asks}

/-- In a Nash equilibrium, posted prices are a function of past economies, and almost all rules are
optimal at these prices. -/
theorem IsAENash.exists_pricePath [MeasurableSingletonClass Y] [∀ j, MeasurableSingletonClass (X j)]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash own hown (fun j a θ ↦ sig j a.posted θ) Λ β φ a) :
    ∃ Q : M.PricePath Θ, (∀ᵐ θ ∂Λ, ∀ t, (a θ t).posted = Q.P t θ ∧
        ∀ j, ∀ᵐ i, a θ t j i = Q.ask E sig j own hown (φ j i) t θ) ∧
      ∀ j, ∀ᵐ i, (Q.view E sig j own hown).IsOptimal Λ β (φ j i) := by
  set Ω₀ : Set (ℕ → Θ) :=
    {θ | E.Follows own hown (fun j a θ ↦ sig j a.posted θ) φ (ae volume) (a θ) θ} with hΩ
  have hk : ∀ t, KnownAt Ω₀ t fun θ ↦ (a θ t).posted := fun t θ hθ θ' hθ' h ↦
    Economy.Follows.posted_eq (fun _ _ _ _ h ↦ by simp only [h]) hθ hθ' h
  have : Nonempty M.Posted := ⟨M.uni M.k⟩
  choose G hG using fun t ↦ (hk t).exists_eq
  let Q : M.PricePath Θ :=
    { P := fun t θ ↦ G t (pre t θ)
      past := fun t θ θ' h ↦ congrArg (G t) (pre_eq_iff.2 h) }
  have h1 : ∀ θ ∈ Ω₀, ∀ t, (a θ t).posted = Q.P t θ := fun θ hθ t ↦ hG t θ hθ
  have h2 : ∀ θ ∈ Ω₀, ∀ j, E.truth j (fun a θ ↦ sig j a.posted θ) (a θ) θ = Q.truth E sig j θ := by
    intro θ hθ j
    funext t
    simp only [Economy.truth, Market.PricePath.truth, h1 θ hθ t]
  refine ⟨Q, h.follows.mono fun θ hθ t ↦ ⟨h1 θ hθ t, fun j ↦ (hθ t j).mono fun i hi ↦ ?_⟩,
    fun j ↦ (h.optimal j).mono fun i hi ↦ ?_⟩
  · rw [hi, Market.PricePath.ask, Market.PricePath.view, View.comap_hist, ← h2 θ hθ j]
  · have e : E.belief (fun j a θ ↦ sig j a.posted θ) Λ a j = Λ.map (Q.truth E sig j) :=
      Measure.map_congr (h.follows.mono fun θ hθ ↦ h2 θ hθ j)
    rw [e, View.isOptimal_map_iff (hf := Q.measurable_truth E sig j) hβ0 hβ1] at hi
    exact hi

end Economy

end PostedPrices
