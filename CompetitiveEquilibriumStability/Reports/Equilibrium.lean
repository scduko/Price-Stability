/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Information

/-!
# Nash equilibrium with reports

A report may encode posted prices, the seller's own ask and realised outcomes in arbitrary
measurable messages. It must leave the underlying prices and demand curve unchanged, and
cannot reveal future market conditions. With the usual observation rule this agrees with
`Economy.IsNash`.
-/

open MeasureTheory Filter

@[expose] public noncomputable section

namespace PostedPrices

/-- A report changes the seller's observations while preserving the market condition and
depending only on the current period. -/
structure Market.IsReport {J : Type*} (M : Market J) (j : J) {X O : Type*}
    [MeasurableSpace X] [MeasurableSpace O] (V : View (M.good j) (ℕ → M.Cond j X) O) : Prop where
  /-- Payoffs are determined by actual market conditions. -/
  cond : ∀ t ω, V.cond t ω = ((ω t).1 j, (ω t).2.1)
  /-- The observation is a function of the current condition and the seller's own ask. -/
  current : ∀ t y ω ω', ω t = ω' t → V.see t y ω = V.see t y ω'

lemma Market.view_isReport {J : Type*} {M : Market J} {j : J} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {own : ℝ × ℝ → Y} {hown : Measurable own} :
    M.IsReport j (M.view (X := X) own hown j) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ h ↦ by simp only [Market.view, h]⟩

/-- A Nash equilibrium in which the firms of good `j` see what the problem `V j` says. For
`V j = M.view own hown j`, this is `Economy.IsNash`. -/
structure Economy.IsNashFor {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ]
    (E : Economy M Θ) {X O : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (O j)]
    (V : ∀ j, View (M.good j) (ℕ → M.Cond j (X j)) (O j)) (sig : ∀ j, M.Asks → Θ → X j)
    (Λ : Measure (ℕ → Θ)) (β : ℝ) (φ : ∀ j, Firm → PricingRule (M.good j) (O j))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop where
  /-- Only the observation rule may vary. -/
  reports : ∀ j, M.IsReport j (V j)
  /-- Market conditions are random variables. -/
  aemeasurable : ∀ j t, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ t) Λ
  /-- Asks are those that the pricing rules prescribe. -/
  follows : ∀ᵐ θ ∂Λ, ∀ t j i,
    a θ t j i = φ j i ((V j).hist (φ j i) (E.truth j (sig j) (a θ) θ) t)
  /-- Pricing rules are optimal. -/
  optimal : ∀ j i, (V j).IsOptimal (E.belief sig Λ a j) β (φ j i)

lemma Economy.isNashFor_view_iff {J : Type*} [Finite J] {M : Market J} {Θ : Type*}
    [MeasurableSpace Θ]
    {E : Economy M Θ} {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
    {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
    {Λ : Measure (ℕ → Θ)} {β : ℝ} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    {a : (ℕ → Θ) → ℕ → M.Asks} :
    E.IsNashFor (fun j ↦ M.view own hown j) sig Λ β φ a ↔ E.IsNash own hown sig Λ β φ a :=
  ⟨fun h ↦ ⟨h.aemeasurable, h.follows.mono fun _ h1 t j ↦ eventually_top.2 (h1 t j),
    fun j ↦ eventually_top.2 (h.optimal j)⟩,
    fun h ↦ ⟨fun _ ↦ Market.view_isReport, h.aemeasurable,
      h.follows.mono fun _ h1 t j ↦ eventually_top.1 (h1 t j),
      fun j ↦ eventually_top.1 (h.optimal j)⟩⟩

end PostedPrices
