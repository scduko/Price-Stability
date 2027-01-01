/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.States
public import PostedPrices.Shocks.Chain

/-!
# From plans to pricing rules

The plans in Online Appendix OA.8 prescribe asks as functions of past economies. The sellers
need not observe those economies directly. For paths in a specified set `Ω₀`,
`Economy.exists_rules` implements a plan when equal personal histories imply equal planned
asks. `Economy.isNash_of_best_given_past` takes `Ω₀` of full measure and also requires each
ask to maximise current expected profit conditional on the entire past of the economy.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {a : (ℕ → Θ) → ℕ → M.Asks} {β : ℝ}

/-- Asks depend on past economies alone. -/
def DependsOnPast (a : (ℕ → Θ) → ℕ → M.Asks) : Prop :=
  ∀ θ θ' t, (∀ s < t, θ s = θ' s) → a θ t = a θ' t

variable (E own hown sig a) in
/-- What seller `i` of good `j` has done and seen before period `t` if it has followed the plan
`a` and the economies are `θ`. -/
def planned (j : J) (i : Firm) (θ : ℕ → Θ) : ℕ → List (ℝ × M.Obs (X j) Y)
  | 0 => []
  | t + 1 => (a θ t j i, (M.view own hown j).see t (a θ t j i) (E.truth j (sig j) (a θ) θ)) ::
      planned j i θ t

omit [Finite J] in
@[simp] lemma length_planned (j : J) (i : Firm) (θ : ℕ → Θ) (t : ℕ) :
    (E.planned own hown sig a j i θ t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [planned, ih]

omit [Finite J] [(j : J) → MeasurableSpace (X j)] in
lemma DependsOnPast.truth_congr (ha : DependsOnPast a) (j : J) {θ θ' : ℕ → Θ} {t : ℕ}
    (h : ∀ s < t + 1, θ s = θ' s) :
    E.truth j (sig j) (a θ) θ t = E.truth j (sig j) (a θ') θ' t := by
  simp only [truth, ha θ θ' t fun s hs ↦ h s (by omega), h t (Nat.lt_succ_self t)]

omit [Finite J] in
lemma DependsOnPast.planned_congr (ha : DependsOnPast a) (j : J) (i : Firm) {θ θ' : ℕ → Θ} {t : ℕ}
    (h : ∀ s < t, θ s = θ' s) :
    E.planned own hown sig a j i θ t = E.planned own hown sig a j i θ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ha.truth_congr (E := E) (sig := sig) j h
    simp only [planned, ih fun s hs ↦ h s (by omega), ha θ θ' t fun s hs ↦ h s (by omega)]
    simp only [Market.view, h1]

lemma countable_range_of_knownAt [Countable Θ] {Z : Type*} [Nonempty Z] {t : ℕ}
    {F : (ℕ → Θ) → Z} (hF : ∀ θ θ', (∀ s < t, θ s = θ' s) → F θ = F θ') : (range F).Countable := by
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := pre (Θ := Θ) t) F).1
    fun θ θ' h ↦ hF θ θ' (pre_eq_iff.1 h)
  rw [hG]
  exact (countable_range G).mono (range_comp_subset_range _ _)

/-- For a countable state space, if the plan depends only on past economies and each seller's
history determines its next ask on `Ω₀`, there are pricing rules implementing the plan on
all paths in `Ω₀`. -/
theorem exists_rules [Countable Θ] [∀ j, MeasurableSingletonClass (X j)]
    [MeasurableSingletonClass Y] {Ω₀ : Set (ℕ → Θ)} (ha : DependsOnPast a)
    (hknow : ∀ j i, ∀ θ ∈ Ω₀, ∀ θ' ∈ Ω₀, ∀ t, E.planned own hown sig a j i θ t =
      E.planned own hown sig a j i θ' t → a θ t j i = a θ' t j i) :
    ∃ φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y), ∀ θ ∈ Ω₀,
      E.Follows own hown sig φ ⊤ (a θ) θ ∧ ∀ j i t,
        (M.view own hown j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t =
          E.planned own hown sig a j i θ t ∧ φ j i (E.planned own hown sig a j i θ t) =
            a θ t j i := by
  classical
  let f : ∀ j, Firm → List (ℝ × M.Obs (X j) Y) → ℝ := fun j i h ↦
    if hex : ∃ θ ∈ Ω₀, E.planned own hown sig a j i θ h.length = h then a hex.choose h.length j i
    else M.k j
  have hf : ∀ j i, ∀ θ ∈ Ω₀, ∀ t, f j i (E.planned own hown sig a j i θ t) = a θ t j i := by
    intro j i θ hθ t
    have hex : ∃ θ' ∈ Ω₀, E.planned own hown sig a j i θ'
        (E.planned own hown sig a j i θ t).length = E.planned own hown sig a j i θ t :=
      ⟨θ, hθ, by rw [length_planned]⟩
    have h1 := hex.choose_spec
    simp only [f, dite_eq_left hex]
    generalize hex.choose = θ₁ at h1 ⊢
    rw [length_planned] at h1 ⊢
    exact hknow j i _ h1.1 θ hθ t h1.2
  let φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y) := fun j i ↦
    { toFun := f j i
      mem' := fun h ↦ by
        simp only [f]
        split_ifs
        · exact (a _ _ j).mem i
        · exact (M.good j).k_mem
      measurable' := fun n ↦ by
        refine Measurable.measurable_of_countable_ne (measurable_const (a := M.k j)) ?_
        have hc : (range fun θ ↦ E.planned own hown sig a j i θ n).Countable :=
          countable_range_of_knownAt fun θ θ' h ↦ ha.planned_congr j i h
        refine (hc.preimage (f := fun l : Fin n → ℝ × M.Obs (X j) Y ↦ List.ofFn l)
          List.ofFn_injective).mono fun l hl ↦ ?_
        simp only [f, List.length_ofFn, mem_ofPred_eq] at hl
        split_ifs at hl with hex
        · obtain ⟨θ, -, h⟩ := hex
          exact ⟨θ, h⟩
        · exact absurd rfl hl }
  have hφ : ∀ j i, ∀ θ ∈ Ω₀, ∀ t, φ j i (E.planned own hown sig a j i θ t) = a θ t j i := hf
  have hhist : ∀ j i, ∀ θ ∈ Ω₀, ∀ t, (M.view own hown j).hist (φ j i)
      (E.truth j (sig j) (a θ) θ) t = E.planned own hown sig a j i θ t := by
    intro j i θ hθ t
    induction t with
    | zero => rfl
    | succ t ih => rw [View.hist_succ, ih, hφ j i θ hθ t]; rfl
  exact ⟨φ, fun θ hθ ↦ ⟨fun t j ↦ eventually_top.2 fun i ↦ by rw [hhist j i θ hθ t, hφ j i θ hθ t],
    fun j i t ↦ ⟨hhist j i θ hθ t, hφ j i θ hθ t⟩⟩⟩

variable [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

omit [Finite J] [Fintype Θ] in
lemma DependsOnPast.measurable_truth [Finite Θ] (ha : DependsOnPast a) (j : J) :
    Measurable fun θ ↦ E.truth j (sig j) (a θ) θ := by
  cases nonempty_fintype Θ
  refine measurable_pi_iff.2 fun t ↦ ?_
  rcases isEmpty_or_nonempty (ℕ → Θ) with h | h
  · exact measurable_of_empty _
  have : Nonempty (M.Cond j (X j)) :=
    ⟨E.truth j (sig j) (a (Classical.arbitrary _)) (Classical.arbitrary _) t⟩
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := pre (Θ := Θ) (t + 1))
    fun θ ↦ E.truth j (sig j) (a θ) θ t).1 fun θ θ' h ↦ ha.truth_congr j (pre_eq_iff.1 h)
  rw [hG]
  exact (measurable_of_countable G).comp (measurable_pre _)

omit [Finite J] in
/-- Integrate current profit over an event on which the ask profile is fixed, grouping paths by
the current economy. -/
lemma setIntegral_profit (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] (j : J) (t : ℕ)
    (θ₀ : ℕ → Θ) (y : ℝ) {S : Set (ℕ → Θ)} (hSm : MeasurableSet S)
    (hS : ∀ θ ∈ S, a θ t = a θ₀ t) :
    ∫ θ in S, (M.view own hown j).profit t y (E.truth j (sig j) (a θ) θ) ∂Λ =
      ∑ c, Λ.real (S ∩ {θ | θ t = c}) * ((y - M.k j) * E.σ j y (a θ₀ t).posted c) := by
  have h1 : ∫ θ in S, (M.view own hown j).profit t y (E.truth j (sig j) (a θ) θ) ∂Λ =
      ∫ θ in S, (y - M.k j) * E.σ j y (a θ₀ t).posted (θ t) ∂Λ := by
    refine setIntegral_congr_fun hSm fun θ hθ ↦ ?_
    simp only [View.profit, Market.view, truth, hS θ hθ]
    rfl
  rw [h1]
  refine (integral_comp_eq_sum (g := fun θ : ℕ → Θ ↦ θ t) (measurable_pi_apply t)
    (fun c ↦ (y - M.k j) * E.σ j y (a θ₀ t).posted c)).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h2 : MeasurableSet {θ : ℕ → Θ | θ t = c} :=
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  rw [measureReal_restrict_apply h2, inter_comm]

/-- Suppose a plan based on past economies is implementable on a set of full measure and each
planned ask maximises current expected profit conditional on every relevant past of positive
probability. The plan can then be implemented in a Nash equilibrium for any `0 ≤ β < 1`. -/
theorem isNash_of_best_given_past [∀ j, MeasurableSingletonClass (X j)]
    [MeasurableSingletonClass Y] {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    (ha : DependsOnPast a) {Ω₀ : Set (ℕ → Θ)} (hΩ : ∀ᵐ θ ∂Λ, θ ∈ Ω₀)
    (hknow : ∀ j i, ∀ θ ∈ Ω₀, ∀ θ' ∈ Ω₀, ∀ t, E.planned own hown sig a j i θ t =
      E.planned own hown sig a j i θ' t → a θ t j i = a θ' t j i)
    (hbest : ∀ j i t, ∀ θ ∈ Ω₀, Λ.real {θ' | ∀ s < t, θ' s = θ s} ≠ 0 → ∀ y ∈ (M.good j).A,
      ∑ c, Λ.real ({θ' | ∀ s < t, θ' s = θ s} ∩ {θ' | θ' t = c}) *
          ((y - M.k j) * E.σ j y (a θ t).posted c) ≤
        ∑ c, Λ.real ({θ' | ∀ s < t, θ' s = θ s} ∩ {θ' | θ' t = c}) *
          ((a θ t j i - M.k j) * E.σ j (a θ t j i) (a θ t).posted c)) :
    ∃ φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y),
      ∀ β, 0 ≤ β → β < 1 → E.IsNash own hown sig Λ β φ a := by
  obtain ⟨φ, hφ⟩ := exists_rules (E := E) (own := own) (hown := hown) (sig := sig) ha hknow
  refine ⟨φ, fun β hβ0 hβ1 ↦ ?_⟩
  have hid : Λ.map id = Λ := Measure.map_id
  have hmeas := fun j ↦ ha.measurable_truth (E := E) (sig := sig) j
  have key := isNash_of_state (E := E) (own := own) (hown := hown) (sig := sig) (ν := Λ) (θ := id)
    (a := a) (φ := φ) hβ0 hβ1 measurable_id (fun j ↦ (hmeas j).aemeasurable) hmeas
    (by rw [hid]; exact hΩ.mono fun θ hθ ↦ (hφ θ hθ).1) ?_
  · rwa [hid] at key
  intro j i
  have hfib : ∀ t (θ₀ : ℕ → Θ), pre t ⁻¹' {pre t θ₀} = {θ' | ∀ s < t, θ' s = θ₀ s} := by
    intro t θ₀; ext θ'; exact pre_eq_iff
  refine View.isOptimal_of_fibers hβ0 hβ1 (fun t ↦ pre t)
    (fun t κ ↦ measurable_pre t (measurableSet_singleton κ)) ?_ ?_
  · intro ψ t θ θ' h
    rw [View.comap_hist, View.comap_hist]
    exact Market.view_hist_congr ψ fun s hs ↦ ha.truth_congr j fun r hr ↦
      pre_eq_iff.1 h r (by omega)
  · intro t θ₀ y hy
    rw [hfib]
    set S := {θ' : ℕ → Θ | ∀ s < t, θ' s = θ₀ s} with hS
    have hSm : MeasurableSet S := by
      rw [hS, ← hfib]; exact measurable_pre t (measurableSet_singleton _)
    by_cases h0 : Λ.real S = 0
    · have h1 : Λ.restrict S = 0 := by
        rw [Measure.restrict_eq_zero]
        exact (measureReal_eq_zero_iff).1 h0
      rw [h1]; simp
    -- the fibre contains a regular path
    obtain ⟨θ₁, hθ₁S, hθ₁⟩ : ∃ θ₁ ∈ S, θ₁ ∈ Ω₀ := by
      by_contra hcon
      push Not at hcon
      refine h0 ((measureReal_eq_zero_iff).2 (measure_mono_null (t := Ω₀ᶜ) (fun θ h ↦ hcon θ h) ?_))
      exact mem_ae_iff.1 hΩ
    have hS1 : S = {θ' : ℕ → Θ | ∀ s < t, θ' s = θ₁ s} := by
      ext θ'
      exact ⟨fun h s hs ↦ (h s hs).trans (hθ₁S s hs).symm, fun h s hs ↦ (h s hs).trans (hθ₁S s hs)⟩
    have hhist : ((M.view own hown j).comap (fun ω ↦ E.truth j (sig j) (a (id ω)) (id ω))
        (hmeas j)).hist (φ j i) θ₀ t = E.planned own hown sig a j i θ₁ t := by
      rw [View.comap_hist, ← ((hφ θ₁ hθ₁).2 j i t).1]
      exact Market.view_hist_congr _ fun s hs ↦ ha.truth_congr j fun r hr ↦
        (hθ₁S r (by omega)).symm
    rw [hhist, ((hφ θ₁ hθ₁).2 j i t).2]
    have hSa : ∀ θ ∈ S, a θ t = a θ₁ t := fun θ hθ ↦ ha θ θ₁ t fun s hs ↦
      (hθ s hs).trans (hθ₁S s hs).symm
    have h2 := fun y ↦ setIntegral_profit (E := E) (own := own) (hown := hown) (sig := sig) Λ j t
      θ₁ y hSm hSa
    refine (h2 y).trans_le (le_trans ?_ (h2 _).ge)
    rw [hS1] at h0 ⊢
    exact hbest j i t θ₁ hθ₁ h0 y hy

end Economy

end PostedPrices
