/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.ExistenceStep
public import CompetitiveEquilibriumStability.Existence.PricePath

/-!
# Prices for all periods

`Existence.exists_path` applies `Existence.exists_prices` period by period: the firms of a good know
the posted prices of earlier periods and what their signals have shown.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Existence

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [Fintype Θ] {E : Economy M Θ}
  {X : J → Type*} (sig : ∀ j, M.Posted → Θ → X j)

/-- Before period `t`, the firms of good `j` have seen the same in `θ` and in `θ'`. -/
def Same (P : ℕ → (ℕ → Θ) → M.Posted) (j : J) (t : ℕ) (θ θ' : ℕ → Θ) : Prop :=
  ∀ s < t, P s θ = P s θ' ∧ sig j (P s θ) (θ s) = sig j (P s θ') (θ' s)

variable {sig}

omit [Finite J] [Fintype Θ] in
lemma Same.refl (P : ℕ → (ℕ → Θ) → M.Posted) (j : J) (t : ℕ) (θ : ℕ → Θ) : Same sig P j t θ θ :=
  fun _ _ ↦ ⟨rfl, rfl⟩

omit [Finite J] [Fintype Θ] in
lemma Same.symm {P : ℕ → (ℕ → Θ) → M.Posted} {j : J} {t : ℕ} {θ θ' : ℕ → Θ}
    (h : Same sig P j t θ θ') : Same sig P j t θ' θ :=
  fun s hs ↦ ⟨(h s hs).1.symm, (h s hs).2.symm⟩

omit [Finite J] [Fintype Θ] in
lemma Same.trans {P : ℕ → (ℕ → Θ) → M.Posted} {j : J} {t : ℕ} {θ θ' θ'' : ℕ → Θ}
    (h : Same sig P j t θ θ') (h' : Same sig P j t θ' θ'') : Same sig P j t θ θ'' :=
  fun s hs ↦ ⟨(h s hs).1.trans (h' s hs).1, (h s hs).2.trans (h' s hs).2⟩

omit [Finite J] [Fintype Θ] in
lemma same_of_eq {P : ℕ → (ℕ → Θ) → M.Posted} {j : J} {t : ℕ}
    (hP : ∀ s < t, ∀ θ θ', (∀ r < s, θ r = θ' r) → P s θ = P s θ') {θ θ' : ℕ → Θ}
    (h : ∀ s < t, θ s = θ' s) : Same sig P j t θ θ' := fun s hs ↦ by
  have h1 := hP s hs θ θ' fun r hr ↦ h r (hr.trans hs)
  exact ⟨h1, by rw [h1, h s hs]⟩

omit [Finite J] [Fintype Θ] in
lemma same_congr {P P' : ℕ → (ℕ → Θ) → M.Posted} {j : J} {t : ℕ} (h : ∀ s < t, P s = P' s)
    {θ θ' : ℕ → Θ} : Same sig P j t θ θ' ↔ Same sig P' j t θ θ' :=
  forall₂_congr fun s hs ↦ by rw [h s hs]

variable [MeasurableSpace Θ]

variable (E sig) in
/-- What the prices `N` of period `t` satisfy, given the prices `P` of earlier periods. -/
structure IsStep (Λ : Measure (ℕ → Θ)) (P : ℕ → (ℕ → Θ) → M.Posted) (t : ℕ)
    (N : (ℕ → Θ) → M.Posted) : Prop where
  /-- Prices depend on past economies. -/
  past : ∀ θ θ', (∀ s < t, θ s = θ' s) → N θ = N θ'
  /-- Prices of good `j` depend on what the firms of good `j` have seen. -/
  known : ∀ j θ θ', Same sig P j t θ θ' → N θ j = N θ' j
  /-- No ask brings more than a posted one. -/
  best : ∀ j θ, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ (M.good j).A,
    ∫ θ' in {θ' | Same sig P j t θ θ'}, (y - M.k j) * E.σ j y (N θ') (θ' t) ∂Λ ≤
      ∫ θ' in {θ' | Same sig P j t θ θ'}, (N θ j x - M.k j) * E.σ j (N θ j x) (N θ') (θ' t) ∂Λ
  /-- Each sale is either zero or one. -/
  whole : ∀ᵐ θ ∂Λ, ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1,
    E.σ j (N θ j x) (N θ) (θ t) = 0 ∨ E.σ j (N θ j x) (N θ) (θ t) = 1

omit [Finite J] [Fintype Θ] in
lemma IsStep.congr {Λ : Measure (ℕ → Θ)} {P P' : ℕ → (ℕ → Θ) → M.Posted} {t : ℕ}
    {N : (ℕ → Θ) → M.Posted} (h : IsStep E sig Λ P t N) (hP : ∀ s < t, P s = P' s) :
    IsStep E sig Λ P' t N where
  past := h.past
  known j θ θ' h' := h.known j θ θ' ((same_congr hP).2 h')
  best j θ x hx y hy := by
    have : {θ' | Same sig P' j t θ θ'} = {θ' | Same sig P j t θ θ'} := by
      ext θ'; exact (same_congr hP).symm
    rw [this]; exact h.best j θ x hx y hy
  whole := h.whole

variable [MeasurableSingletonClass Θ]

omit [Fintype Θ] in
lemma exists_isStep [Finite Θ] (hcont : ∀ j c x, 0 < x → Continuous fun P ↦ E.v j P c x)
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] (P : ℕ → (ℕ → Θ) → M.Posted) (t : ℕ)
    (hP : ∀ s < t, ∀ θ θ', (∀ r < s, θ r = θ' r) → P s θ = P s θ') :
    ∃ N, IsStep E sig Λ P t N := by
  cases nonempty_fintype Θ
  classical
  obtain ⟨θ₀⟩ : Nonempty (ℕ → Θ) := Λ.nonempty_of_neZero
  -- representatives of pasts
  let rep : (Fin t → Θ) → ℕ → Θ := fun z s ↦ if h : s < t then z ⟨s, h⟩ else θ₀ s
  have hrep : ∀ θ, ∀ s < t, rep (pre t θ) s = θ s := fun θ s hs ↦ by
    simp only [rep, dite_eq_left hs, pre]
  have hrep' : ∀ z, pre t (rep z) = z := fun z ↦ by
    funext s; simp only [pre, rep, dite_eq_left s.2]
  have hsame : ∀ j θ, Same sig P j t θ (rep (pre t θ)) := fun j θ ↦
    same_of_eq hP fun s hs ↦ (hrep θ s hs).symm
  let W : (Fin t → Θ) → Θ → ℝ := fun z c ↦ Λ.real {θ | pre t θ = z ∧ θ t = c}
  let Rel : J → (Fin t → Θ) → (Fin t → Θ) → Prop := fun j z z' ↦ Same sig P j t (rep z) (rep z')
  obtain ⟨N, h1, h2, h3⟩ := exists_prices hcont W (fun _ _ ↦ measureReal_nonneg) Rel
    (fun j z ↦ Same.refl _ _ _ _) (fun j z z' h ↦ h.symm) (fun j z z' z'' h h' ↦ h.trans h')
  have hRel : ∀ j θ θ', Same sig P j t θ θ' ↔ Rel j (pre t θ) (pre t θ') := fun j θ θ' ↦
    ⟨fun h ↦ (hsame j θ).symm.trans (h.trans (hsame j θ')),
      fun h ↦ (hsame j θ).trans (h.trans (hsame j θ').symm)⟩
  have hmeas : Measurable fun θ : ℕ → Θ ↦ (pre t θ, θ t) :=
    (measurable_pre t).prodMk (measurable_pi_apply t)
  have hint : ∀ j θ (F : (Fin t → Θ) → Θ → ℝ),
      ∫ θ' in {θ' | Same sig P j t θ θ'}, F (pre t θ') (θ' t) ∂Λ =
        ∑ z, ∑ c, (if z ∈ {z | Rel j (pre t θ) z} then W z c else 0) * F z c := by
    intro j θ F
    refine (integral_comp_eq_sum (g := fun θ : ℕ → Θ ↦ (pre t θ, θ t)) hmeas
      (fun p ↦ F p.1 p.2)).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    refine (measureReal_restrict_apply (hmeas (measurableSet_singleton (z, c)))).trans ?_
    split_ifs with hz
    · change _ = Λ.real {θ | pre t θ = z ∧ θ t = c}
      congr 1
      ext θ'
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq]
      refine and_iff_left_of_imp fun h ↦ (hRel j θ θ').2 ?_
      rw [h.1]; exact hz
    · have : (fun θ : ℕ → Θ ↦ (pre t θ, θ t)) ⁻¹' {(z, c)} ∩ {θ' | Same sig P j t θ θ'} = ∅ := by
        ext θ'
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq,
          mem_empty_iff_false, iff_false, not_and]
        intro h h'
        exact hz (h.1 ▸ (hRel j θ θ').1 h')
      rw [this, measureReal_empty]
  refine ⟨fun θ ↦ N (pre t θ), ⟨fun θ θ' h ↦ by rw [pre_eq_iff.2 h], fun j θ θ' h ↦
    h1 j _ _ ((hRel j θ θ').1 h), fun j θ x hx y hy ↦ ?_, ?_⟩⟩
  · rw [hint j θ fun z c ↦ (y - M.k j) * E.σ j y (N z) c,
      hint j θ fun z c ↦ (N (pre t θ) j x - M.k j) * E.σ j (N (pre t θ) j x) (N z) c]
    exact h2 j _ x hx y hy
  · have h4 : ∀ᵐ θ ∂Λ, 0 < W (pre t θ) (θ t) := by
      filter_upwards [ShockRates.ae_pathProb_pos Λ (t + 1)] with θ hθ
      refine hθ.trans_eq ?_
      change Λ.real _ = Λ.real _
      congr 1
      ext θ'
      simp only [mem_ofPred_eq, pre_eq_iff]
      exact ⟨fun h ↦ ⟨fun s hs ↦ h s (by omega), h t (by omega)⟩, fun h s hs ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h5 | rfl
        · exact h.1 s h5
        · exact h.2⟩
    exact h4.mono fun θ hθ j x hx ↦ h3 j _ _ hθ x hx

variable (E sig) in
open Classical in
/-- Prices for all periods, by recursion. -/
def path (Λ : Measure (ℕ → Θ)) (t : ℕ) : (ℕ → Θ) → M.Posted :=
  let prev : ℕ → (ℕ → Θ) → M.Posted := fun s ↦ if _h : s < t then path Λ s else fun _ ↦ M.uni M.k
  if h : ∃ N, IsStep E sig Λ prev t N then h.choose else fun _ ↦ M.uni M.k
termination_by t

omit [Fintype Θ] in
/-- **Prices for all periods** that satisfy the conditions of `IsStep` in each of them. -/
theorem exists_path [Finite Θ] (hcont : ∀ j c x, 0 < x → Continuous fun P ↦ E.v j P c x)
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ P : ℕ → (ℕ → Θ) → M.Posted, ∀ t, IsStep E sig Λ P t (P t) := by
  cases nonempty_fintype Θ
  refine ⟨path E sig Λ, fun t ↦ ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    classical
    set prev : ℕ → (ℕ → Θ) → M.Posted := fun s ↦ if _h : s < t then path E sig Λ s else
      fun _ ↦ M.uni M.k with hprev
    have hs : ∀ s < t, prev s = path E sig Λ s := fun s hs ↦ by simp only [hprev, dite_eq_left hs]
    have hex : ∃ N, IsStep E sig Λ prev t N :=
      exists_isStep hcont Λ prev t fun s h θ θ' h' ↦ by
        rw [hs s h]; exact (ih s h).past θ θ' h'
    have h1 : path E sig Λ t = hex.choose := by
      rw [path]
      exact dite_eq_left hex
    rw [h1]
    exact hex.choose_spec.congr hs

end Existence

end PostedPrices
