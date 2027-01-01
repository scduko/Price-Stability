/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Errors
public import PostedPrices.Market.Economy

/-!
# Information, paths and Nash equilibrium

Under Sections 2.4 and 2.5, each seller observes the posted prices of all goods, an extra
signal and a function of the share `σ` of its unit sold and the volume `q` of turnaways.
The own-trade observations are `σ` under (S) and (S⁺), `(σ, q)` under (C) and `(σ, 0 < q)`
under (C⁻). The extra signal is trivial in (S), (C) and (C⁻). In (S⁺) it gives the total
sales of each good.

The general signal can depend on individual asks. `PriceInvariant` requires it to depend
on asks only through posted prices at a fixed economy. `Economy.IsMarketNash` imposes this
condition along with a probability law and `0 ≤ β < 1`. The predicates `Economy.IsNash` and
`Economy.IsAENash` allow these hypotheses to be supplied separately.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {J : Type*} [Finite J] (M : Market J)

/-- A market condition for good `j` records all posted prices, the demand curve for `j` and an
extra signal. -/
abbrev Market.Cond (j : J) (X : Type*) : Type _ := M.Posted × DemandCurve (M.good j) × X

/-- A seller observes posted prices, the extra signal and the specified information about its
own trades. -/
abbrev Market.Obs (X Y : Type*) : Type _ := M.Posted × X × Y

/-- Under (S) and (S⁺), the seller observes its sales. -/
def ownS : ℝ × ℝ → ℝ := Prod.fst

/-- Under (C), the seller observes its sales and the volume of turnaways. -/
def ownC : ℝ × ℝ → ℝ × ℝ := id

/-- Under (C⁻), the seller observes its sales and whether turnaways are positive. -/
def ownCminus : ℝ × ℝ → ℝ × Prop := fun z ↦ (z.1, 0 < z.2)

lemma measurable_ownS : Measurable ownS := measurable_fst
lemma measurable_ownC : Measurable ownC := measurable_id
lemma measurable_ownCminus : Measurable ownCminus :=
  measurable_fst.prodMk (measurableSet_setOfPred.1
    (measurableSet_lt measurable_const measurable_snd))

/-- What a seller of good `j` can face and see. A state of the world is a sequence of market
conditions for good `j`, and a belief is a probability measure on such sequences. -/
def Market.view {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (own : ℝ × ℝ → Y)
    (hown : Measurable own) (j : J) : View (M.good j) (ℕ → M.Cond j X) (M.Obs X Y) where
  cond t ω := ((ω t).1 j, (ω t).2.1)
  see t a ω := ((ω t).1, (ω t).2.2,
    own (share a ((ω t).1 j) (ω t).2.1, turnedAway a ((ω t).1 j) (ω t).2.1))
  measurable_cond t := by
    have h : Measurable fun ω : ℕ → M.Cond j X ↦ ω t := measurable_pi_apply t
    exact ((measurable_pi_apply j).comp (measurable_fst.comp h)).prodMk
      (measurable_fst.comp (measurable_snd.comp h))
  measurable_see t := by
    have h : Measurable fun p : ℝ × (ℕ → M.Cond j X) ↦ p.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    have h1 : Measurable fun p : ℝ × (ℕ → M.Cond j X) ↦ (p.2 t).1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp h)
    have h2 : Measurable fun p : ℝ × (ℕ → M.Cond j X) ↦ (p.2 t).2.1 :=
      measurable_fst.comp (measurable_snd.comp h)
    exact (measurable_fst.comp h).prodMk ((measurable_snd.comp (measurable_snd.comp h)).prodMk
      (hown.comp ((measurable_share measurable_fst h1 h2).prodMk
        (measurable_turnedAway measurable_fst h1 h2))))

variable {M}

section View

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {own : ℝ × ℝ → Y}
  {hown : Measurable own} {j : J}

omit [Finite J] in
lemma Market.view_seesPrices : (M.view (X := X) own hown j).SeesPrices := by
  intro t a _ ω ω' h
  exact congrFun (congrArg Prod.fst h) j

omit [Finite J] in
lemma Market.view_ownS_seesSales : (M.view (X := X) ownS measurable_ownS j).SeesSales := by
  intro t a _ ω ω' h
  exact congrArg (fun o ↦ o.2.2) h

omit [Finite J] in
lemma Market.view_ownC_seesSales : (M.view (X := X) ownC measurable_ownC j).SeesSales := by
  intro t a _ ω ω' h
  exact congrArg (fun o ↦ o.2.2.1) h

omit [Finite J] in
lemma Market.view_ownC_seesAway : (M.view (X := X) ownC measurable_ownC j).SeesAway := by
  intro t a _ ω ω' h
  exact congrArg (fun o ↦ o.2.2.2) h

omit [Finite J] in
lemma Market.view_ownCminus_seesSales :
    (M.view (X := X) ownCminus measurable_ownCminus j).SeesSales := by
  intro t a _ ω ω' h
  exact congrArg (fun o ↦ o.2.2.1) h

omit [Finite J] in
lemma Market.view_ownCminus_seesWhetherAway :
    (M.view (X := X) ownCminus measurable_ownCminus j).SeesWhetherAway := by
  intro t a _ ω ω' h
  exact iff_of_eq (congrArg (fun o ↦ o.2.2.2) h)

omit [Finite J] in
/-- What a seller has seen before period `t` depends only on the market conditions before `t`. -/
lemma Market.view_hist_congr (φ : PricingRule (M.good j) (M.Obs X Y)) {ω ω' : ℕ → M.Cond j X}
    {t : ℕ} (h : ∀ s < t, ω s = ω' s) :
    (M.view own hown j).hist φ ω t = (M.view own hown j).hist φ ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih fun s hs ↦ h s (hs.trans (Nat.lt_succ_self t))
    rw [View.hist_succ, View.hist_succ, h1]
    have h2 := h t (Nat.lt_succ_self t)
    simp only [Market.view, h2]

end View

/-! ### Paths of the economy -/

variable {Θ : Type*} (E : Economy M Θ)

/-- The realised sequence of market conditions for sellers of good `j`, including the extra
signal at each date. -/
def Economy.truth {X : Type*} (j : J) (sig : M.Asks → Θ → X) (a : ℕ → M.Asks) (θ : ℕ → Θ) :
    ℕ → M.Cond j X :=
  fun t ↦ ((a t).posted, E.v j (a t).posted (θ t), sig (a t) (θ t))

variable {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]

/-- The trivial signal. -/
def noSignal (j : J) : M.Asks → Θ → (fun _ : J ↦ Unit) j := fun _ _ ↦ ()

/-- The signal under (S⁺): the total sales of all goods. -/
def Economy.totalSales (j : J) : M.Asks → Θ → (fun _ : J ↦ J → ℝ) j :=
  fun a θ l ↦ E.x l a.posted θ

/-- In equation (8), on a given path, asks in each period and market agree with the rules
evaluated at the corresponding histories. This holds for every seller when `F = ⊤` and
almost every seller when `F = ae volume`. -/
def Economy.Follows (own : ℝ × ℝ → Y) (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (F : Filter Firm)
    (a : ℕ → M.Asks) (θ : ℕ → Θ) : Prop :=
  ∀ t j, ∀ᶠ i in F, a t j i =
    φ j i ((M.view own hown j).hist (φ j i) (E.truth j (sig j) a θ) t)

omit [Finite J] in
variable {E} in
lemma Economy.Follows.mono {own : ℝ × ℝ → Y} {hown : Measurable own}
    {sig : ∀ j, M.Asks → Θ → X j} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    {F F' : Filter Firm} (hF : F' ≤ F) {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (h : E.Follows own hown sig φ F a θ) : E.Follows own hown sig φ F' a θ :=
  fun t j ↦ (h t j).filter_mono hF

/-! ### Nash equilibrium -/

/-- The belief of the sellers of good `j` in a Nash equilibrium: the distribution of market
conditions that the process of economies, with law `Λ`, and the asks of all sellers
generate. The asks `a θ` depend on the sequence `θ` of economies. -/
def Economy.belief [MeasurableSpace Θ] (sig : ∀ j, M.Asks → Θ → X j) (Λ : Measure (ℕ → Θ))
    (a : (ℕ → Θ) → ℕ → M.Asks) (j : J) : Measure (ℕ → M.Cond j (X j)) :=
  Λ.map fun θ ↦ E.truth j (sig j) (a θ) θ

/-- Market conditions are almost everywhere measurable, asks follow the rules on almost every
path and rules are optimal for the induced beliefs. The filter `F` specifies which sellers
must follow their rules and optimise. See `Economy.IsMarketNash` for the assumptions on
laws, signals and discounts. -/
structure Economy.IsNashAlong [MeasurableSpace Θ] (F : Filter Firm) (own : ℝ × ℝ → Y)
    (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j) (Λ : Measure (ℕ → Θ)) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop where
  /-- Market conditions are almost everywhere measurable under the path law `Λ`. See
  `Economy.aemeasurable_truth` for sufficient conditions. -/
  aemeasurable : ∀ j t, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ t) Λ
  /-- Asks are those that the pricing rules prescribe. -/
  follows : ∀ᵐ θ ∂Λ, E.Follows own hown sig φ F (a θ) θ
  /-- Pricing rules are optimal. -/
  optimal : ∀ j, ∀ᶠ i in F, (M.view own hown j).IsOptimal (E.belief sig Λ a j) β (φ j i)

/-- The Nash conditions with compliance and optimality required for every seller. -/
abbrev Economy.IsNash [MeasurableSpace Θ] (own : ℝ × ℝ → Y)
    (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j) (Λ : Measure (ℕ → Θ)) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop := E.IsNashAlong ⊤ own hown sig Λ β φ a

/-- The Nash conditions with compliance and optimality required for almost every seller of each
good. -/
abbrev Economy.IsAENash [MeasurableSpace Θ] (own : ℝ × ℝ → Y)
    (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j) (Λ : Measure (ℕ → Θ)) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop := E.IsNashAlong (ae volume) own hown sig Λ β φ a

/-- At a fixed economy, this signal agrees across all ask profiles with the same posted prices. -/
def PriceInvariant (sig : ∀ j, M.Asks → Θ → X j) : Prop :=
  ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ

omit [Finite J] in
lemma priceInvariant_noSignal : PriceInvariant (noSignal (M := M) (Θ := Θ)) :=
  fun _ _ _ _ _ ↦ rfl

omit [Finite J] in
lemma Economy.priceInvariant_totalSales : PriceInvariant E.totalSales :=
  fun _ _ _ θ h ↦ funext fun l ↦ congrArg (fun P ↦ E.x l P θ) h

/-- Nash conditions together with the probability law, discount range and price invariance
used in the competitive model. The filter distinguishes all sellers from almost every seller. -/
structure Economy.IsMarketNash [MeasurableSpace Θ] (F : Filter Firm) (own : ℝ × ℝ → Y)
    (hown : Measurable own) (sig : ∀ j, M.Asks → Θ → X j) (Λ : Measure (ℕ → Θ)) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop extends E.IsNashAlong F own hown sig Λ β φ a where
  probability : IsProbabilityMeasure Λ
  discount : β ∈ Ico 0 1
  invariant : PriceInvariant sig

variable {E}

omit [Finite J] in
lemma Economy.IsNash.isAENash [MeasurableSpace Θ] {own : ℝ × ℝ → Y}
    {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} {β : ℝ}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.IsNash own hown sig Λ β φ a) :
    E.IsAENash own hown sig Λ β φ a :=
  ⟨h.aemeasurable, h.follows.mono fun _ h ↦ h.mono le_top,
    fun j ↦ (h.optimal j).filter_mono le_top⟩

omit [Finite J] in
lemma Economy.IsNashAlong.aemeasurable_truth [MeasurableSpace Θ] {F : Filter Firm}
    {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
    {Λ : Measure (ℕ → Θ)} {β : ℝ} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.IsNashAlong F own hown sig Λ β φ a) (j : J) :
    AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ :=
  aemeasurable_pi_iff.2 fun t ↦ h.aemeasurable j t

omit [Finite J] in
lemma Economy.IsNashAlong.isProbabilityMeasure_belief [MeasurableSpace Θ] {F : Filter Firm}
    {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
    {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {β : ℝ}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.IsNashAlong F own hown sig Λ β φ a) (j : J) :
    IsProbabilityMeasure (E.belief sig Λ a j) :=
  (Measure.isProbabilityMeasure_map_iff (h.aemeasurable_truth j)).2 inferInstance

omit [Finite J] in
/-- Under price invariance and compliance by almost every seller, paths agreeing on the
economies before period `t` have the same posted prices in period `t`. -/
lemma Economy.Follows.posted_eq {own : ℝ × ℝ → Y} {hown : Measurable own}
    {sig : ∀ j, M.Asks → Θ → X j} (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {a a' : ℕ → M.Asks} {θ θ' : ℕ → Θ}
    (h : E.Follows own hown sig φ (ae volume) a θ) (h' : E.Follows own hown sig φ (ae volume) a' θ')
    {t : ℕ} (hθ : ∀ s < t, θ s = θ' s) : (a t).posted = (a' t).posted := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    funext j
    refine AskProfile.posted_congr ?_
    filter_upwards [h t j, h' t j] with i hi hi'
    rw [hi, hi']
    congr 1
    refine Market.view_hist_congr _ fun s hs ↦ ?_
    have h1 := ih s hs fun r hr ↦ hθ r (hr.trans hs)
    have h2 := hsig j _ _ (θ s) h1
    simp only [Economy.truth]
    rw [h1, h2, hθ s hs]

omit [Finite J] in
/-- For a countable discrete state space and price-invariant signals, market conditions are
almost everywhere measurable if almost every seller follows the rules on almost every path. -/
lemma Economy.aemeasurable_truth [MeasurableSpace Θ] [Countable Θ] [DiscreteMeasurableSpace Θ]
    {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {a : (ℕ → Θ) → ℕ → M.Asks}
    {Λ : Measure (ℕ → Θ)} (h : ∀ᵐ θ ∂Λ, E.Follows own hown sig φ (ae volume) (a θ) θ)
    (j : J) (t : ℕ) : AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ t) Λ := by
  classical
  rcases isEmpty_or_nonempty (ℕ → Θ) with he | ⟨⟨θ₀⟩⟩
  · exact (measurable_of_empty _).aemeasurable
  -- a path with a given beginning along which asks follow pricing rules
  let pre : (ℕ → Θ) → (Fin (t + 1) → Θ) := fun θ s ↦ θ s
  have hpre : Measurable pre := measurable_pi_iff.2 fun s ↦ measurable_pi_apply _
  let G : (Fin (t + 1) → Θ) → M.Cond j (X j) := fun z ↦
    if hz : ∃ θ, pre θ = z ∧ E.Follows own hown sig φ (ae volume) (a θ) θ then
      E.truth j (sig j) (a hz.choose) hz.choose t
    else E.truth j (sig j) (a θ₀) θ₀ t
  refine ⟨G ∘ pre, (measurable_of_countable G).comp hpre, ?_⟩
  filter_upwards [h] with θ hθ
  have hz : ∃ θ', pre θ' = pre θ ∧ E.Follows own hown sig φ (ae volume) (a θ') θ' := ⟨θ, rfl, hθ⟩
  simp only [Function.comp_apply, G, dite_eq_left hz]
  have h1 := hz.choose_spec
  have h2 : ∀ s < t + 1, θ s = hz.choose s := fun s hs ↦ (congrFun h1.1 ⟨s, hs⟩).symm
  have h3 := hθ.posted_eq hsig h1.2 (t := t) fun s hs ↦ h2 s (hs.trans (Nat.lt_succ_self t))
  have h4 := hsig j _ _ (θ t) h3
  simp only [Economy.truth]
  rw [h3, h4, ← h2 t (Nat.lt_succ_self t)]

end PostedPrices
