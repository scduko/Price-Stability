/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Recurrence

/-!
# Limits of prices under arbitrary beliefs

If prices are uniform within markets, the results of
`CompetitiveEquilibriumStability.DiffusePriors.Recurrence` restrict the prices that can recur,
whatever firms believe. A set of prices is *self-justified* if for every price vector `p` in it and
every good `j`, there is a price vector in the set with the same price of good `j` at which that
price is not too low, and another one at which it is not too high.

* `Economy.UniformPricing`: prices are uniform within markets, and for each good there is an
  optimising firm that asks them. The belief of this firm need not be correct. All that is assumed
  is that the truth is absolutely continuous with respect to the belief: the firm gives positive
  probability to every event that has positive probability. This is weaker than a common prior, and
  no sequence of economies needs to have positive probability (no grain of truth);
* `Economy.IsNash.uniformPricing`: Nash equilibria with uniform prices satisfy these conditions;
* `Economy.UniformPricing.selfJustified`: almost surely, the limit points of prices and economies
  are a nonempty compact self-justified set. Here, economies can change in any way within a compact
  set;
* `Economy.UniformPricing.selfJustifiedAt`: the case of a permanent economy;
* `Economy.elim`: iterated elimination of prices that cannot be justified;
* `Economy.UniformPricing.tendsto`: if only one price vector survives, prices converge to it.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Topology -/

/-- If `f (z t)` is often close to `x` when `h (z t)` is not much above `x`, then some limit point
`q` of `z` has `f q = x` and `h q ≤ x`. -/
lemma exists_mapClusterPt_le {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] {S : Set Z}
    (hS : IsCompact S) {z : ℕ → Z} (hz : ∀ᶠ t in atTop, z t ∈ S) {f h : Z → ℝ}
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) {x : ℝ}
    (H : ∀ ε > 0, ∃ᶠ t in atTop, |f (z t) - x| < ε ∧ h (z t) ≤ x + ε) :
    ∃ q ∈ S, MapClusterPt q atTop z ∧ f q = x ∧ h q ≤ x := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently (P := fun n t ↦
    (|f (z t) - x| < 1 / ((n : ℝ) + 1) ∧ h (z t) ≤ x + 1 / ((n : ℝ) + 1)) ∧ z t ∈ S)
    fun n ↦ (H _ Nat.one_div_pos_of_nat).and_eventually hz
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := hS.isSeqCompact (x := fun n ↦ z (φ n)) fun n ↦ (hP n).2
  have hlimS : Tendsto (fun n ↦ z (φ (ψ n))) atTop (𝓝[S] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ (hP _).2⟩
  have h0 : Tendsto (fun n ↦ 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · exact MapClusterPt.of_comp (φ := fun n ↦ φ (ψ n)) ((hφ.comp hψ).tendsto_atTop) hlim.mapClusterPt
  · have h1 : Tendsto (fun n ↦ f (z (φ (ψ n)))) atTop (𝓝 (f q)) := (hf q hq).tendsto.comp hlimS
    have h2 : Tendsto (fun n ↦ |f (z (φ (ψ n))) - x|) atTop (𝓝 |f q - x|) :=
      (h1.sub_const x).abs
    have h3 := le_of_tendsto_of_tendsto' h2 h0 fun n ↦ (hP (ψ n)).1.1.le
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))
  · have h1 : Tendsto (fun n ↦ h (z (φ (ψ n)))) atTop (𝓝 (h q)) := (hh q hq).tendsto.comp hlimS
    have h2 : Tendsto (fun n ↦ x + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 (x + 0)) := h0.const_add x
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ (hP (ψ n)).1.2

/-- The same with the inequality reversed. -/
lemma exists_mapClusterPt_ge {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] {S : Set Z}
    (hS : IsCompact S) {z : ℕ → Z} (hz : ∀ᶠ t in atTop, z t ∈ S) {f h : Z → ℝ}
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) {x : ℝ}
    (H : ∀ ε > 0, ∃ᶠ t in atTop, |f (z t) - x| < ε ∧ x - ε ≤ h (z t)) :
    ∃ q ∈ S, MapClusterPt q atTop z ∧ f q = x ∧ x ≤ h q := by
  obtain ⟨q, hq, h1, h2, h3⟩ := exists_mapClusterPt_le hS hz hf.neg hh.neg (x := -x) fun ε hε ↦
    (H ε hε).mono fun t ht ↦ ⟨by
      change |-f (z t) - -x| < ε
      rw [show -f (z t) - -x = -(f (z t) - x) by ring, abs_neg]; exact ht.1, by
      change -h (z t) ≤ -x + ε
      linarith [ht.2]⟩
  exact ⟨q, hq, h1, neg_injective h2, neg_le_neg_iff.1 h3⟩

lemma mapClusterPt_mem {Z : Type*} [TopologicalSpace Z] {S : Set Z} (hS : IsClosed S) {z : ℕ → Z}
    (hz : ∀ᶠ t in atTop, z t ∈ S) {q : Z} (hq : MapClusterPt q atTop z) : q ∈ S :=
  hS.mem_of_mapClusterPt hq hz

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-! ### Self-justified sets -/

/-- A set of pairs of a price vector and an economy is self-justified if for every price vector in
it and every good, the price of the good is not too high in some pair, and not too low in another
pair, in which it is the same. -/
def SelfJustified (K : Set ((J → ℝ) × Θ)) : Prop :=
  ∀ z ∈ K, ∀ j, (∃ w ∈ K, w.1 j = z.1 j ∧ E.cu w.1 w.2 j ≤ z.1 j) ∧
    ∃ w ∈ K, w.1 j = z.1 j ∧ z.1 j ≤ E.cu w.1 w.2 j

/-- A set of price vectors is self-justified in the economy `θ`. -/
def SelfJustifiedAt (θ : Θ) (K : Set (J → ℝ)) : Prop :=
  ∀ p ∈ K, ∀ j, (∃ q ∈ K, q j = p j ∧ E.cu q θ j ≤ p j) ∧ ∃ q ∈ K, q j = p j ∧ p j ≤ E.cu q θ j

variable {E}

omit [Fintype J] in
lemma selfJustifiedAt_iff {θ : Θ} {K : Set (J → ℝ)} :
    E.SelfJustifiedAt θ K ↔ E.SelfJustified (K ×ˢ {θ}) := by
  constructor
  · rintro h ⟨p, s⟩ ⟨hp, hs⟩ j
    obtain ⟨⟨q, h1, h2, h3⟩, q', h4, h5, h6⟩ := h p hp j
    exact ⟨⟨(q, θ), ⟨h1, rfl⟩, h2, h3⟩, (q', θ), ⟨h4, rfl⟩, h5, h6⟩
  · intro h p hp j
    obtain ⟨⟨⟨q, s⟩, ⟨h1, h1'⟩, h2, h3⟩, ⟨q', s'⟩, ⟨h4, h4'⟩, h5, h6⟩ := h (p, θ) ⟨hp, rfl⟩ j
    simp only [mem_singleton_iff] at h1' h4'
    subst h1' h4'
    exact ⟨⟨q, h1, h2, h3⟩, q', h4, h5, h6⟩

omit [Fintype J] in
/-- A single price vector is self-justified if and only if it clears markets. -/
lemma selfJustifiedAt_singleton {θ : Θ} {p : J → ℝ} (hp : p ∈ M.A) :
    E.SelfJustifiedAt θ {p} ↔ p ∈ E.W θ := by
  rw [E.mem_W_iff]
  constructor
  · intro h
    refine ⟨hp, funext fun j ↦ ?_⟩
    obtain ⟨⟨q, h1, -, h3⟩, q', h4, -, h6⟩ := h p rfl j
    rw [mem_singleton_iff] at h1 h4
    subst h1 h4
    exact le_antisymm h3 h6
  · rintro ⟨-, h⟩ q hq j
    rw [mem_singleton_iff] at hq
    subst hq
    exact ⟨⟨q, rfl, rfl, by rw [h]⟩, q, rfl, rfl, by rw [h]⟩

variable (E) in
/-- Iterated elimination: starting from all feasible price vectors, remove those with a price that
is too low, or too high, for good `j` in all economies in `T` and at all remaining price vectors
with the same price of good `j`. -/
def elim (T : Set Θ) : ℕ → Set (J → ℝ)
  | 0 => M.A
  | n + 1 => {p | p ∈ elim T n ∧ ∀ j,
      (∃ q ∈ elim T n, ∃ s ∈ T, q j = p j ∧ E.cu q s j ≤ p j) ∧
        ∃ q ∈ elim T n, ∃ s ∈ T, q j = p j ∧ p j ≤ E.cu q s j}

omit [Fintype J] in
/-- Self-justified prices survive the iterated elimination. -/
lemma SelfJustified.subset_elim {K : Set ((J → ℝ) × Θ)} (h : E.SelfJustified K) {T : Set Θ}
    (hK : K ⊆ M.A ×ˢ T) (n : ℕ) : ∀ z ∈ K, z.1 ∈ E.elim T n := by
  induction n with
  | zero => exact fun z hz ↦ (hK hz).1
  | succ n ih =>
    intro z hz
    refine ⟨ih z hz, fun j ↦ ?_⟩
    obtain ⟨⟨w, h1, h2⟩, w', h3, h4⟩ := h z hz j
    exact ⟨⟨w.1, ih w h1, w.2, (hK h1).2, h2⟩, w'.1, ih w' h3, w'.2, (hK h3).2, h4⟩

/-! ### Uniform prices -/

variable {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} {β : ℝ}
  {a : (ℕ → Θ) → ℕ → M.Asks} {p : (ℕ → Θ) → ℕ → J → ℝ}

variable (E sig Λ β a p) in
/-- Schedules are almost surely constant within each market at each date. In each market a
representative rule under (C) generates the common price, satisfies the continuation comparisons
and meets the identification condition when `β > 0`. The induced law of market conditions must be
absolutely continuous with respect to the seller's belief `Q`. -/
structure UniformPricing : Prop where
  posted : ∀ᵐ θ ∂Λ, ∀ t, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t)
  firm : ∀ j, ∃ (Q : Measure (ℕ → M.Cond j (X j)))
    (φ : PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))), IsProbabilityMeasure Q ∧
      (M.viewC j (X j)).IsOptimalAE Q β φ ∧ Identified Q β ∧
      AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ ∧
      Λ.map (fun θ ↦ E.truth j (sig j) (a θ) θ) ≪ Q ∧
      ∀ᵐ θ ∂Λ, ∀ t, φ ((M.viewC j (X j)).hist φ (E.truth j (sig j) (a θ) θ) t) = p θ t j

/-- At known posted prices, a positive demand reading for good `j` identifies its demand curve by a
known measurable rule. For instance, this is so if the slope of linear demand curves is known, see
`Economy.demandIdentified_linear`. -/
def DemandIdentified (E : Economy M Θ) (j : J) : Prop :=
  ∃ K : M.Posted × ℝ × ℝ → DemandCurve (M.good j), Measurable K ∧
    ∀ P θ, ∀ y ∈ (M.good j).A, 0 < E.D j y P θ → K (P, y, E.D j y P θ) = E.v j P θ

omit [Fintype J] [∀ j, MeasurableSingletonClass (X j)] in
lemma measurableSet_curve_eq {α : Type*} [MeasurableSpace α] {j : J}
    {v v' : α → DemandCurve (M.good j)} (hv : Measurable v) (hv' : Measurable v') :
    MeasurableSet {x | v x = v' x} := by
  have : {x | v x = v' x} = ⋂ q : ℚ, {x | v x q = v' x q} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h q ↦ by rw [h], DemandCurve.ext_rat⟩
  rw [this]
  exact MeasurableSet.iInter fun q ↦ measurableSet_eq_fun
    ((DemandCurve.measurable_eval _).comp hv) ((DemandCurve.measurable_eval _).comp hv')

omit [Fintype J] [∀ j, MeasurableSingletonClass (X j)] [MeasurableSpace Θ] in
/-- Demand readings identify demand curves that are linear with a known slope. -/
lemma demandIdentified_linear {j : J} {s : ℝ} (hs : s ∈ Icc (M.good j).b (M.good j).B)
    (hv : ∀ P θ x, 0 < x → E.v j P θ x = E.c j P θ + s * (1 - x)) : E.DemandIdentified j := by
  have h0 : ∀ c : ℝ, max (M.k j + M.κ) (min c (M.abar j)) ∈
      Icc ((M.good j).k + (M.good j).κ) (M.good j).abar := fun c ↦
    ⟨le_max_left _ _, max_le (M.le_abar j) (min_le_right _ _)⟩
  refine ⟨fun x ↦
    DemandCurve.linear (max (M.k j + M.κ) (min (x.2.1 + s * (x.2.2 - 1)) (M.abar j))) s
    (h0 _) hs, ?_, fun P θ y hy hD ↦ ?_⟩
  · refine DemandCurve.measurable_iff.2 fun x hx ↦ ?_
    simp only [DemandCurve.linear_apply (hc := h0 _) (hs := hs) hx]
    fun_prop
  · have h1 : E.v j P θ (E.D j y P θ) = y := (E.v j P θ).apply_demand hy.1 hD
    rw [hv P θ _ hD] at h1
    have h2 : y + s * (E.D j y P θ - 1) = E.c j P θ := by linarith
    have h3 := (E.v j P θ).one_mem
    refine DemandCurve.ext_Ioi fun x hx ↦ ?_
    refine (DemandCurve.linear_apply (hc := h0 _) (hs := hs) hx).trans ?_
    dsimp only
    rw [hv P θ x hx, h2, min_eq_left (show E.c j P θ ≤ M.abar j from h3.2),
      max_eq_right (show M.k j + M.κ ≤ E.c j P θ from h3.1)]

omit [Fintype J] [∀ j, MeasurableSingletonClass (X j)] [MeasurableSpace Θ] in
/-- If a measurable rule `K` computes the demand curve from posted prices, the signal and a positive
demand reading in all market conditions `T x`, then demand readings identify demand curves for the
distribution of these conditions. -/
lemma identified_map {j : J} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] {Λ : Measure Ω}
    {T : Ω → ℕ → M.Cond j Y} (hT : AEMeasurable T Λ)
    {K : M.Posted × Y × ℝ × ℝ → DemandCurve (M.good j)} (hK : Measurable K)
    (hKv : ∀ x t, ∀ y ∈ (M.good j).A, 0 < (T x t).2.1.demand y →
      K ((T x t).1, (T x t).2.2, y, (T x t).2.1.demand y) = (T x t).2.1) :
        Identified (Λ.map T) β := by
  refine Or.inr ⟨K, hK, fun t y hy hyA ↦ ?_⟩
  have m1 : Measurable fun ω : ℕ → M.Cond j Y ↦ (ω t).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))
  have m2 : Measurable fun ω : ℕ → M.Cond j Y ↦ (ω t).1 :=
    measurable_fst.comp (measurable_pi_apply t)
  have m5 : Measurable fun ω : ℕ → M.Cond j Y ↦ (ω t).2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t))
  have m3 := measurable_demand hy m1
  have m4 : MeasurableSet {ω : ℕ → M.Cond j Y | 0 < (ω t).2.1.demand (y ω) →
      K ((ω t).1, (ω t).2.2, y ω, (ω t).2.1.demand (y ω)) = (ω t).2.1} := by
    have : {ω : ℕ → M.Cond j Y | 0 < (ω t).2.1.demand (y ω) →
        K ((ω t).1, (ω t).2.2, y ω, (ω t).2.1.demand (y ω)) = (ω t).2.1} =
        {ω | 0 < (ω t).2.1.demand (y ω)}ᶜ ∪
          {ω | K ((ω t).1, (ω t).2.2, y ω, (ω t).2.1.demand (y ω)) = (ω t).2.1} := by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]
    exact (measurableSet_lt measurable_const m3).compl.union
      (measurableSet_curve_eq (hK.comp (m2.prodMk (m5.prodMk (hy.prodMk m3)))) m1)
  exact (ae_map_iff hT m4).2 (Eventually.of_forall fun x h ↦ hKv x t _ (hyA _) h)

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
lemma identified_belief {j : J} (h : β = 0 ∨ E.DemandIdentified j)
    (hT : AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ) :
    Identified (E.belief sig Λ a j) β := by
  rcases h with h | ⟨K, hK, hKv⟩
  · exact Or.inl h
  · exact identified_map hT (K := fun x ↦ K (x.1, x.2.2.1, x.2.2.2)) (hK.comp (by fun_prop))
      fun θ t y hy h ↦ hKv _ _ y hy h

omit [Fintype J] in
/-- For a Nash equilibrium under (C) with identical asks within each market, the conditions of
Lemma 6 yield `Economy.UniformPricing`. A positive discount factor calls for identification of
demand. At zero the continuation comparisons are imposed explicitly. -/
theorem IsNash.uniformPricing [Finite J] [IsProbabilityMeasure Λ] (hβ1 : β < 1)
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsNash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hp : ∀ᵐ θ ∂Λ, ∀ t j i, a θ t j i = p θ t j) : E.UniformPricing sig Λ β a p where
  posted := by
    filter_upwards [hp] with θ hθ t
    have hA : p θ t ∈ M.A := fun j ↦ by rw [← hθ t j 0]; exact (a θ t j).mem 0
    refine ⟨hA, funext fun j ↦ ?_⟩
    rw [Market.uni_apply (hA j)]
    exact (a θ t j).posted_eq_uniform (hA j) (Eventually.of_forall fun i ↦ hθ t j i)
  firm j := by
    have := h.isProbabilityMeasure_belief j
    have hT := h.aemeasurable_truth j
    refine ⟨E.belief sig Λ a j, φ j 0, inferInstance, ?_, identified_belief (hid j) hT, hT,
      Measure.AbsolutelyContinuous.rfl, ?_⟩
    · rcases hopt with h0 | h0
      · exact (eventually_top.1 (h.optimal j) 0).isOptimalAE h0 hβ1
      · exact h0 j 0
    · filter_upwards [h.follows, hp] with θ h1 h2 t
      rw [← h2 t j 0]
      exact (eventually_top.1 (h1 t j) 0).symm

namespace UniformPricing

variable (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.UniformPricing sig Λ β a p)

include hβ0 hβ1 h

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- Almost surely, for every good `j` and every limit point `x` of its price: infinitely often, the
price is close to `x` and the clearing price is not much above `x`; and infinitely often, the price
is close to `x` and the clearing price is not much below `x`. -/
theorem ae_recurrent [Finite J] : ∀ᵐ θ ∂Λ, ∀ j x, (∀ ε > 0, ∃ᶠ t in atTop, |p θ t j - x| < ε) →
    ∀ ε > 0, (∃ᶠ t in atTop, |p θ t j - x| < ε ∧ E.cu (p θ t) (θ t) j ≤ x + ε) ∧
      ∃ᶠ t in atTop, |p θ t j - x| < ε ∧ x - ε ≤ E.cu (p θ t) (θ t) j := by
  have := Fintype.ofFinite J
  refine ae_all_iff.2 fun j ↦ ?_
  obtain ⟨Q, φ, hQ, hopt, hid, hT, hac, hask⟩ := h.firm j
  have h1 := ae_of_ae_map hT (hac.ae_le (PostedPrices.ae_recurrent hβ0 hβ1 hopt hid))
  filter_upwards [h.posted, h1, hask] with θ hP h1 h2 x hx ε hε
  simp only [h2] at h1
  have hc : ∀ t, ((E.truth j (sig j) (a θ) θ) t).2.1.clearing = E.cu (p θ t) (θ t) j := fun t ↦ by
    change E.c j (a θ t).posted (θ t) = E.c j (M.uni (p θ t)) (θ t)
    rw [(hP t).2]
  obtain ⟨h3, h4⟩ := h1 x hx ε hε
  refine ⟨h3.mono fun t ht ↦ ⟨ht.1, by rw [← hc]; exact ht.2⟩, h4.mono fun t ht ↦ ⟨ht.1, ?_⟩⟩
  have h5 : E.σ j (p θ t j) (M.uni (p θ t)) (θ t) = 1 := by
    rw [← (hP t).2]; exact ht.2
  rw [(E.uniform_outcome (hP t).1 (θ t) j).1] at h5
  have h6 : 0 ≤ E.Z j (p θ t) (θ t) := by
    by_contra hcon
    rw [min_eq_left (not_le.1 hcon).le] at h5
    linarith [not_le.1 hcon]
  have h7 := (E.Z_nonneg_iff (hP t).1).1 h6
  have := (abs_lt.1 ht.1).1
  linarith

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **What can recur.** Whatever the process of economies and whatever firms believe, provided that
the truth is absolutely continuous with respect to their beliefs: almost surely, if economies stay
in a compact set `T` from some period on, and clearing prices are continuous there, then the limit
points of prices and economies form a nonempty compact self-justified set. -/
theorem selfJustified [Finite J] [TopologicalSpace Θ] [FirstCountableTopology Θ] [T2Space Θ]
    {T : Set Θ}
    (hT : IsCompact T) (hc : ContinuousOn (fun z : (J → ℝ) × Θ ↦ E.cu z.1 z.2) (M.A ×ˢ T)) :
    ∀ᵐ θ ∂Λ, (∀ᶠ t in atTop, θ t ∈ T) →
      {z | MapClusterPt z atTop fun t ↦ (p θ t, θ t)}.Nonempty ∧
      IsCompact {z | MapClusterPt z atTop fun t ↦ (p θ t, θ t)} ∧
      {z | MapClusterPt z atTop fun t ↦ (p θ t, θ t)} ⊆ M.A ×ˢ T ∧
      E.SelfJustified {z | MapClusterPt z atTop fun t ↦ (p θ t, θ t)} := by
  cases nonempty_fintype J
  filter_upwards [h.ae_recurrent hβ0 hβ1, h.posted] with θ h1 hP hθ
  have hS : IsCompact (M.A ×ˢ T) := M.isCompact_A.prod hT
  have hz : ∀ᶠ t in atTop, (p θ t, θ t) ∈ M.A ×ˢ T := hθ.mono fun t ht ↦ ⟨(hP t).1, ht⟩
  have hsub : {z | MapClusterPt z atTop fun t ↦ (p θ t, θ t)} ⊆ M.A ×ˢ T :=
    fun q hq ↦ mapClusterPt_mem hS.isClosed hz hq
  refine ⟨?_, ?_, hsub, ?_⟩
  · obtain ⟨q, -, hq⟩ := hS.exists_mapClusterPt_of_frequently (l := atTop)
      (f := fun t ↦ (p θ t, θ t)) hz.frequently
    exact ⟨q, hq⟩
  · exact hS.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  · intro z hz' j
    have hf : ContinuousOn (fun z : (J → ℝ) × Θ ↦ z.1 j) (M.A ×ˢ T) :=
      ((continuous_apply j).comp continuous_fst).continuousOn
    have hh : ContinuousOn (fun z : (J → ℝ) × Θ ↦ E.cu z.1 z.2 j) (M.A ×ˢ T) :=
      (continuous_apply j).comp_continuousOn hc
    have hx : ∀ ε > 0, ∃ᶠ t in atTop, |p θ t j - z.1 j| < ε := by
      intro ε hε
      have hU : {w : (J → ℝ) × Θ | |w.1 j - z.1 j| < ε} ∈ 𝓝 z := by
        refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
        simpa using hε
      exact hz'.frequently hU
    have h2 := h1 j (z.1 j) hx
    obtain ⟨q, hq, h3, h4, h5⟩ := exists_mapClusterPt_le hS hz hf hh fun ε hε ↦ (h2 ε hε).1
    obtain ⟨q', hq', h6, h7, h8⟩ := exists_mapClusterPt_ge hS hz hf hh fun ε hε ↦ (h2 ε hε).2
    exact ⟨⟨q, h3, h4, h5⟩, q', h6, h7, h8⟩

omit [Fintype J] [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **What can recur in a permanent economy.** Almost surely, if the economy is `θ₀` from some
period on and clearing prices are continuous in uniform prices, then the limit points of prices form
a nonempty compact self-justified set, whatever the prior. -/
theorem selfJustifiedAt [Finite J] : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    ContinuousOn (fun p ↦ E.cu p θ₀) M.A →
      {q | MapClusterPt q atTop (p θ)}.Nonempty ∧ IsCompact {q | MapClusterPt q atTop (p θ)} ∧
      {q | MapClusterPt q atTop (p θ)} ⊆ M.A ∧ E.SelfJustifiedAt θ₀
        {q | MapClusterPt q atTop (p θ)} := by
  cases nonempty_fintype J
  filter_upwards [h.ae_recurrent hβ0 hβ1, h.posted] with θ h1 hP θ₀ hθ hc
  have hS := M.isCompact_A
  have hz : ∀ᶠ t in atTop, p θ t ∈ M.A := Eventually.of_forall fun t ↦ (hP t).1
  have hsub : {q | MapClusterPt q atTop (p θ)} ⊆ M.A :=
    fun q hq ↦ mapClusterPt_mem hS.isClosed hz hq
  refine ⟨?_, ?_, hsub, ?_⟩
  · obtain ⟨q, -, hq⟩ := hS.exists_mapClusterPt_of_frequently (l := atTop) (f := p θ)
      hz.frequently
    exact ⟨q, hq⟩
  · exact hS.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  · intro x hx' j
    have hf : ContinuousOn (fun q : J → ℝ ↦ q j) M.A := (continuous_apply j).continuousOn
    have hh : ContinuousOn (fun q ↦ E.cu q θ₀ j) M.A := (continuous_apply j).comp_continuousOn hc
    have hx : ∀ ε > 0, ∃ᶠ t in atTop, |p θ t j - x j| < ε := by
      intro ε hε
      have hU : {w : J → ℝ | |w j - x j| < ε} ∈ 𝓝 x := by
        refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
        simpa using hε
      exact hx'.frequently hU
    have h2 := h1 j (x j) hx
    obtain ⟨q, hq, h3, h4, h5⟩ := exists_mapClusterPt_le hS hz hf hh fun ε hε ↦
      ((h2 ε hε).1.and_eventually hθ).mono fun t ht ↦ ⟨ht.1.1, by rw [← ht.2]; exact ht.1.2⟩
    obtain ⟨q', hq', h6, h7, h8⟩ := exists_mapClusterPt_ge hS hz hf hh fun ε hε ↦
      ((h2 ε hε).2.and_eventually hθ).mono fun t ht ↦ ⟨ht.1.1, by rw [← ht.2]; exact ht.1.2⟩
    exact ⟨⟨q, h3, h4, h5⟩, q', h6, h7, h8⟩

omit hβ0 hβ1 in
omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- If market-clearing prices `p₀` are the only limit point, prices converge to them and errors to
zero. -/
theorem tendsto_of_limit_subset : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ p₀, p₀ ∈ E.W θ₀ →
      {q | MapClusterPt q atTop (p θ)} ⊆ {p₀} →
        Tendsto (p θ) atTop (𝓝 p₀) ∧ Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [h.posted] with θ hP θ₀ hθ hc p₀ hp₀ h2
  have hz : ∀ t, p θ t ∈ M.A := fun t ↦ (hP t).1
  have hlim : Tendsto (p θ) atTop (𝓝 p₀) :=
    M.isCompact_A.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hz) fun q _ hq ↦ h2 hq
  refine ⟨hlim, ?_⟩
  have hp₀' := E.mem_W_iff.1 hp₀
  have h3 : Tendsto (p θ) atTop (𝓝[M.A] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hz⟩
  have h4 : ∀ j, Tendsto (fun t ↦ |p θ t j - E.cu (p θ t) θ₀ j|) atTop (𝓝 0) := by
    intro j
    have h5 := ((continuous_apply j).tendsto p₀).comp hlim
    have h6 := ((continuous_apply j).tendsto _).comp ((hc p₀ hp₀'.1).tendsto.comp h3)
    have h7 := (h5.sub h6).abs
    simp only [hp₀'.2, sub_self, abs_zero] at h7
    exact h7
  have h5 : Tendsto (fun t ↦ ∑ j, |p θ t j - E.cu (p θ t) θ₀ j|) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ ↦ h4 j
    simpa using this
  refine h5.congr' ?_
  filter_upwards [hθ] with t ht
  rw [(hP t).2, E.Γ_uni (hz t), ht]

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **Convergence under arbitrary beliefs.** Almost surely, if the economy is `θ₀` from some period
on, clearing prices are continuous in uniform prices, and all nonempty compact self-justified sets
of prices in this economy contain `p₀` alone, then prices converge to `p₀` and errors to zero. -/
theorem tendsto_of_selfJustifiedAt : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ p₀, p₀ ∈ E.W θ₀ →
      (∀ K ⊆ M.A, IsCompact K → E.SelfJustifiedAt θ₀ K → K ⊆ {p₀}) →
        Tendsto (p θ) atTop (𝓝 p₀) ∧ Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [h.selfJustifiedAt hβ0 hβ1, h.tendsto_of_limit_subset]
    with θ h1 h2 θ₀ hθ hc p₀ hp₀ huniq
  obtain ⟨-, hK, hKA, hKj⟩ := h1 θ₀ hθ hc
  exact h2 θ₀ hθ hc p₀ hp₀ (huniq _ hKA hK hKj)

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **Convergence by iterated elimination.** Almost surely, if the economy is `θ₀` from some period
on, clearing prices are continuous in uniform prices, and `p₀` is the only price vector that
survives the iterated elimination, then prices converge to `p₀` and errors to zero. -/
theorem tendsto : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
    ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ p₀, p₀ ∈ E.W θ₀ → (⋂ n, E.elim {θ₀} n) ⊆ {p₀} →
      Tendsto (p θ) atTop (𝓝 p₀) ∧ Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [h.tendsto_of_selfJustifiedAt hβ0 hβ1] with θ h1 θ₀ hθ hc p₀ hp₀ helim
  refine h1 θ₀ hθ hc p₀ hp₀ fun K hKA _ hK q hq ↦ helim (mem_iInter.2 fun n ↦ ?_)
  exact (selfJustifiedAt_iff.1 hK).subset_elim (T := {θ₀}) (prod_mono hKA Subset.rfl) n (q, θ₀)
    ⟨hq, rfl⟩

end UniformPricing

end Economy

end PostedPrices
