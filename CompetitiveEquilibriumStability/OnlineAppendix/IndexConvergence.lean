/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.OnlineAppendix.IndexLimits

/-!
# Convergence of the price index in Nash equilibrium (Online Appendix OA.7.3)

There is a price index for a continuum of goods, and the prior on economies is arbitrary, so
that every economy may have the probability zero. This file proves **Proposition OA.5** for Nash
equilibria.

* `Economy.IsNashOver.ae_limitsBetween`: the range bound of the online appendix. Lemma OA.1
  applies to almost every good separately, and Fubini's theorem gives a single event of
  probability one on which the bound holds for almost every good and almost every firm;
* `Economy.IsNashOver.ae_tendsto_of_contraction`: **Proposition OA.5 under condition (i)**;
* `Economy.IsNashOver.ae_tendsto_of_indexRange`: **Proposition OA.5 for a scalar index**, if in
  almost every state condition (i) or condition (ii) holds;
* `Economy.HasIndex.tendsto_iterate_of_monotone` (in
  `CompetitiveEquilibriumStability.OnlineAppendix.IndexLimits`): the sufficient condition for (ii)
  at the end of the proposition.

## Assumptions

* `Economy.MeasurablePlay` lists what the appendix means by joint measurability: asks are jointly
  measurable in the state, the good and the firm; clearing prices are jointly measurable in the
  state and the good; rules are jointly measurable in the firm and the history; and the set of
  states and goods for which firms follow their rules is measurable.
* Demand readings identify demand curves (`Identified`). `Economy.identified_beliefAt` derives this
  from a known measurable rule that computes the demand curve from the posted prices of the good,
  the signal and a positive demand reading.
* If `β = 0`, firms are supposed to be optimal after almost every history. If `β > 0`, this follows
  from optimality.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.7.3.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- For a null measurable set in a product, the points for which almost the whole section lies in
the set form a null measurable set. -/
lemma nullMeasurableSet_ae_section {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [SFinite ν] {S : Set (α × γ)}
    (hS : NullMeasurableSet S (μ.prod ν)) :
    NullMeasurableSet {x | ∀ᵐ y ∂ν, (x, y) ∈ S} μ := by
  obtain ⟨T, hT, hST⟩ := hS
  have h1 : MeasurableSet {x | ν (Prod.mk x ⁻¹' Tᶜ) = 0} :=
    measurable_measure_prodMk_left hT.compl (measurableSet_singleton 0)
  refine ⟨_, h1, eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (eventuallyEqSet_iff.1 hST)] with x hx
  have h2 : ν (Prod.mk x ⁻¹' Tᶜ) = 0 ↔ ∀ᵐ y ∂ν, (x, y) ∈ T := by
    rw [ae_iff]; exact Iff.rfl
  rw [h2]
  exact ⟨fun h ↦ by filter_upwards [h, hx] with y h3 h4 using h4.1 h3,
    fun h ↦ by filter_upwards [h, hx] with y h3 h4 using h4.2 h3⟩

namespace Economy

variable {J : Type*} [MeasurableSpace J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ]
    {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {ν : Measure J} {sg : ∀ j, M.Posted → Θ → X j} {Λ : Measure (ℕ → Θ)} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → Θ) → ℕ → M.Asks}

variable (E ν sg Λ φ a) in
/-- Joint measurability in the state, the good and the firm. -/
structure MeasurablePlay : Prop where
  /-- Asks are jointly measurable in the state, the good and the firm. -/
  asks : ∀ t,
    AEMeasurable (fun x : ((ℕ → Θ) × J) × Firm ↦ a x.1.1 t x.1.2 x.2) ((Λ.prod ν).prod volume)
  /-- Clearing prices are jointly measurable in the state and the good. -/
  clearing : ∀ t, AEMeasurable (fun x : (ℕ → Θ) × J ↦ E.c x.2 (a x.1 t).posted (x.1 t)) (Λ.prod ν)
  /-- The states and goods for which firms follow their rules form a measurable set, up to a null
  set. -/
  follows : NullMeasurableSet {x : (ℕ → Θ) × J | E.FollowsAt sg φ (a x.1) x.1 x.2} (Λ.prod ν)
  /-- Rules are jointly measurable in the firm and the history. -/
  rules : ∀ᵐ j ∂ν, JointlyMeasurable (φ j)

omit [MeasurableSpace J] [∀ j, MeasurableSingletonClass (X j)] in
/-- Demand readings identify the demand curve of good `j` if a known measurable rule `K` computes
the curve from the posted prices of good `j`, the signal, an ask and the demand at this ask. -/
lemma identified_beliefAt {j : J} (hT : AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ)
    {K : PostedPrice (M.good j) × X j × ℝ × ℝ → DemandCurve (M.good j)} (hK : Measurable K)
    (hKv : ∀ P θ, ∀ y ∈ (M.good j).A, 0 < E.D j y P θ → K (P j, sg j P θ, y, E.D j y P θ) =
      E.v j P θ) :
    Identified (E.beliefAt sg Λ a j) β :=
  identified_map (M := M.single j) (j := ()) hT (K := fun x ↦ K (x.1 (), x.2))
    (hK.comp (((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd))
    fun θ t y hy h ↦ hKv (a θ t).posted (θ t) y hy h

variable [IsProbabilityMeasure Λ] [IsFiniteMeasure ν]

/-- In a Nash equilibrium, the firms of almost every good have a common belief, to which Lemma OA.1
applies. -/
theorem IsNashOver.ae_commonBelief (hβ1 : β < 1) (h : E.IsNashOver ν sg Λ β φ a)
    (hP : E.MeasurablePlay ν sg Λ φ a)
    (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg Λ a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg Λ a j) β (φ j i)) :
    ∀ᵐ j ∂ν, CommonBelief (M := M.single j) (j := ()) β (E.beliefAt sg Λ a j) (φ j) ∧
      ∀ᵐ θ ∂Λ, E.FollowsAt sg φ (a θ) θ j := by
  have h1 : ∀ᵐ j ∂ν, ∀ᵐ θ ∂Λ, E.FollowsAt sg φ (a θ) θ j := by
    refine ae_ae_swap ?_ h.follows
    exact hP.follows.preimage Measure.measurePreserving_swap.quasiMeasurePreserving
  have h2 : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg Λ a j) β (φ j i) := by
    rcases hopt with h0 | h0
    · filter_upwards [h.optimal] with j hj
      have : IsProbabilityMeasure (E.beliefAt sg Λ a j) :=
        (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance
      filter_upwards [hj] with i hi using hi.isOptimalAE h0 hβ1
    · exact h0
  filter_upwards [h1, h2, hid, hP.rules] with j h3 h4 h5 h6
  refine ⟨CommonBelief.of_map (M := M.single j) (j := ()) (h.aemeasurable j) h6 h4 h5 ?_, h3⟩
  exact h3.mono fun θ h7 t ↦ ⟨a θ t j, rfl, h7 t⟩

/-- **The range bound of Online Appendix OA.7.3.** In a Nash equilibrium, almost surely, for almost
every good and almost every firm, all limits of the firm's asks lie between the lower and the upper
limit of the clearing price. -/
theorem IsNashOver.ae_limitsBetween (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg Λ β φ a)
    (hP : E.MeasurablePlay ν sg Λ φ a) (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg Λ a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg Λ a j) β (φ j i)) :
    ∀ᵐ θ ∂Λ, ∀ᵐ j ∂ν, ∀ᵐ i : Firm,
      LimitsBetween (fun t ↦ E.c j (a θ t).posted (θ t)) (fun t ↦ a θ t j i) := by
  have h1 : ∀ᵐ j ∂ν, ∀ᵐ θ ∂Λ, ∀ᵐ i : Firm,
      LimitsBetween (fun t ↦ E.c j (a θ t).posted (θ t)) (fun t ↦ a θ t j i) := by
    filter_upwards [h.ae_commonBelief hβ1 hP hid hopt] with j ⟨hb, hf⟩
    have : IsProbabilityMeasure (E.beliefAt sg Λ a j) :=
      (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance
    have h2 := ae_of_ae_map (h.aemeasurable j) (hb.ae_ae_asks hβ0 hβ1)
    filter_upwards [h2, hf] with θ h3 h4
    filter_upwards [h3, ae_all_iff.2 h4] with i h5 h6
    have h7 : askOf (M := M.single j) (j := ()) (φ j) (E.truthAt sg (a θ) θ j) i = fun t ↦
        a θ t j i :=
      funext fun t ↦ (h6 t).symm
    rw [h7] at h5
    exact h5
  refine ae_ae_swap ?_ h1
  -- the set of states and goods is measurable up to a null set
  refine nullMeasurableSet_ae_section (μ := Λ.prod ν) (ν := (volume : Measure Firm))
    (S := {x | LimitsBetween (fun t ↦ E.c x.1.2 (a x.1.1 t).posted (x.1.1 t)) fun t ↦
      a x.1.1 t x.1.2 x.2}) ?_
  have m1 : AEMeasurable (fun x : ((ℕ → Θ) × J) × Firm ↦
      ((fun t ↦ E.c x.1.2 (a x.1.1 t).posted (x.1.1 t), fun t ↦ a x.1.1 t x.1.2 x.2) :
        (ℕ → ℝ) × (ℕ → ℝ)))
      ((Λ.prod ν).prod volume) :=
    (aemeasurable_pi_iff.2 fun t ↦ (hP.clearing t).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk (aemeasurable_pi_iff.2 hP.asks)
  have m2 : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | LimitsBetween z.1 z.2} :=
    measurableSet_limitsBetween (fun t ↦ (measurable_pi_apply t).comp measurable_fst)
      fun t ↦ (measurable_pi_apply t).comp measurable_snd
  exact m1.nullMeasurable m2

/-! ### Proposition OA.5 -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the economy is `θ₀` from some period on, and its clearing prices depend on an index, almost
all asks follow the index, for almost every sequence of economies. -/
theorem IsNashOver.ae_asksFollowIndex (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg Λ β φ a)
    (hP : E.MeasurablePlay ν sg Λ φ a) (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg Λ a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg Λ a j) β (φ j i)) :
    ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) → ∀ (G : J → ℝ → F) (C : J → F → ℝ) (R L : ℝ),
      E.HasIndex θ₀ ν G C R L → AsksFollowIndex ν C (fun t ↦ index ν G (a θ t).posted) (a θ) := by
  filter_upwards [h.ae_limitsBetween hβ0 hβ1 hP hid hopt] with θ h1 θ₀ hθ G C R L hI
  filter_upwards [h1] with j hj
  filter_upwards [hj] with i hi
  refine hi.congr (hθ.mono fun t ht ↦ ?_)
  dsimp only
  rw [ht, hI.clearing]

/-- The conclusion of Proposition OA.5: `s` is the only fixed point of `𝒯`, the index converges to
`s`, almost every firm of almost every good charges a price that converges to the clearing price
`C j s`, and the distance `dist₁` from posted prices to this profile tends to zero. -/
structure IndexConverges (ν : Measure J) (G : J → ℝ → F) (C : J → F → ℝ) (a : ℕ → M.Asks)
    (s : F) : Prop where
  fixed : ∀ s', nextIndex ν G C s' = s' ↔ s' = s
  index : Tendsto (fun t ↦ index ν G (a t).posted) atTop (𝓝 s)
  asks : ∀ᵐ j ∂ν, ∀ᵐ i : Firm, Tendsto (fun t ↦ a t j i) atTop (𝓝 (C j s))
  posted : Tendsto (fun t ↦ dist₁ ν (a t).posted fun j ↦ C j s) atTop (𝓝 0)

/-- **Proposition OA.5, condition (i).** Sample the fixed state once under any common prior.
Suppose almost surely the clearing prices depend on an index and, for almost every good, are
Lipschitz in it with a common constant `q` satisfying `L q ν(J) < 1`. Under the stated
measurability, identification and optimality conditions, the index and prices converge almost
surely to the unique fixed point and the corresponding competitive prices. -/
theorem IsNashOver.ae_tendsto_of_contraction [FiniteDimensional ℝ F] {μ : Measure Θ}
    [IsProbabilityMeasure μ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg (μ.map fun θ _ ↦ θ) β φ a)
    (hP : E.MeasurablePlay ν sg (μ.map fun θ _ ↦ θ) φ a)
    (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i,
      (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β (φ j i))
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {G : Θ → J → ℝ → F} {C : Θ → J → F →
      ℝ} {R L q : Θ → ℝ}
    (hI : ∀ᵐ θ ∂μ, E.HasIndex θ ν (G θ) (C θ) (R θ) (L θ)) (hL : ∀ θ, 0 ≤ L θ)
    (hm : ∀ᵐ θ ∂μ, ∀ t, AEStronglyMeasurable (HasIndex.units (G θ) (a (fun _ ↦ θ) t).posted) ν)
    (hq : ∀ᵐ θ ∂μ, 0 ≤ q θ ∧ (∀ᵐ j ∂ν, ∀ s s', |C θ j s - C θ j s'| ≤ q θ * ‖s - s'‖) ∧
      L θ * q θ * ν.real univ < 1) :
    ∀ᵐ θ ∂μ, ∃ s, IndexConverges ν (G θ) (C θ) (a fun _ ↦ θ) s := by
  have mc : Measurable fun (θ : Θ) (_ : ℕ) ↦ θ := measurable_pi_iff.2 fun _ ↦ measurable_id
  have : IsProbabilityMeasure (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have h1 := ae_of_ae_map mc.aemeasurable (h.ae_asksFollowIndex (F := F) hβ0 hβ1 hP hid hopt)
  filter_upwards [h1, hI, hm, hq] with θ h2 h3 h4 ⟨h5, h6, h7⟩
  obtain ⟨s, h8, h9, h10, h11⟩ := h3.tendsto_of_contraction (hL θ) h4
    (h2 θ (Eventually.of_forall fun _ ↦ rfl) _ _ _ _ h3) h5 h6 h7
  exact ⟨s, h8, h9, h10, h11 hV⟩

/-- **Proposition OA.5, scalar index.** In almost every permanent state, require either a
contraction or an interval containing all attainable indices whose iterates under `Ψ` have
vanishing width. Under the stated information, optimality and integrability hypotheses the index
and prices converge almost surely. See `Economy.HasIndex.tendsto_iterate_of_monotone` for the
monotone case. -/
theorem IsNashOver.ae_tendsto_of_indexRange {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsNashOver ν sg (μ.map fun θ _ ↦ θ) β φ a)
    (hP : E.MeasurablePlay ν sg (μ.map fun θ _ ↦ θ) φ a)
    (hid : ∀ᵐ j ∂ν, Identified (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β)
    (hopt : 0 < β ∨ ∀ᵐ j ∂ν, ∀ᵐ i,
      (M.viewAt j (X j)).IsOptimalAE (E.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β (φ j i))
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) {G : Θ → J → ℝ → ℝ} {C : Θ → J → ℝ →
      ℝ} {R L : Θ → ℝ}
    (hI : ∀ᵐ θ ∂μ, E.HasIndex θ ν (G θ) (C θ) (R θ) (L θ)) (hL : ∀ θ, 0 ≤ L θ)
    (hm : ∀ᵐ θ ∂μ, ∀ t, AEStronglyMeasurable (HasIndex.units (G θ) (a (fun _ ↦ θ) t).posted) ν)
    (hc : ∀ᵐ θ ∂μ,
      (∃ q, 0 ≤ q ∧ (∀ᵐ j ∂ν, ∀ s s', |C θ j s - C θ j s'| ≤ q * |s - s'|) ∧
        L θ * q * ν.real univ < 1) ∨
      ∃ I₀ : ℝ × ℝ, (∀ P : M.Posted, Economy.index ν (G θ) P ∈ Icc I₀.1 I₀.2) ∧
        Tendsto
          (fun n ↦ ((indexRange ν (G θ) (C θ))^[n] I₀).2 - ((indexRange ν (G θ) (C θ))^[n] I₀).1)
          atTop (𝓝 0)) :
    ∀ᵐ θ ∂μ, ∃ s, IndexConverges ν (G θ) (C θ) (a fun _ ↦ θ) s := by
  have mc : Measurable fun (θ : Θ) (_ : ℕ) ↦ θ := measurable_pi_iff.2 fun _ ↦ measurable_id
  have : IsProbabilityMeasure (μ.map fun (θ : Θ) (_ : ℕ) ↦ θ) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have h1 := ae_of_ae_map mc.aemeasurable (h.ae_asksFollowIndex (F := ℝ) hβ0 hβ1 hP hid hopt)
  filter_upwards [h1, hI, hm, hc] with θ h2 h3 h4 h5
  have h6 := h2 θ (Eventually.of_forall fun _ ↦ rfl) _ _ _ _ h3
  rcases h5 with ⟨q, h7, h8, h9⟩ | ⟨I₀, h7, h8⟩
  · obtain ⟨s, h10, h11, h12, h13⟩ := h3.tendsto_of_contraction (hL θ) h4 h6 h7 h8 h9
    exact ⟨s, h10, h11, h12, h13 hV⟩
  · obtain ⟨s, h10, h11, h12, h13⟩ := h3.tendsto_of_indexRange (hL θ) h4 h6 h7 h8
    exact ⟨s, h10, h11, h12, h13 hV⟩

end Economy

end PostedPrices
