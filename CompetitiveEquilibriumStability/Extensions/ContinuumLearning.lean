/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Prediction.CoarseInformation
public import CompetitiveEquilibriumStability.Extensions.ContinuumGoods
public import CompetitiveEquilibriumStability.Extensions.PermanentShortage

/-!
# A continuum of goods and economies, without a grain of truth

This extension allows an arbitrary space of goods with measure `ν`. Each seller observes the
posted prices of its own good, its own sales and turnaways, and an additional signal. The
aggregate pricing error is the integral of the individual goods' pricing errors over `ν`.

## A given sequence of economies

* `Economy.tsum_lintegral_Γat_le_of_alike` bounds cumulative aggregate pricing error by a constant
  times the integral of `ln (1 / π)` over sellers and goods. Here `π` is the probability a seller
  assigns to all paths it can never distinguish from the realised path.
* `Economy.tendsto_average_lintegral_Γat` gives convergence of the time average of the aggregate
  pricing error to zero when aggregate surprise grows sublinearly.
* `Economy.eventually_Γat_lt` and `Economy.eventually_lintegral_Γat_lt` allow only some sellers
  or only the sellers of some goods to learn.
* `Economy.exists_permanent_shortage_over` gives optimal fixed asks with at most linear growth of
  surprise. It applies to paths with no excess supply, including paths with persistent shortages.

## Economies drawn from an arbitrary distribution

* `Economy.ae_tendsto_lintegral_Γat_of_countable` assumes absolute continuity of the true law of
  market conditions with respect to subjective beliefs. For finite `ν`, aggregate pricing error
  tends to zero almost surely if one countable-valued function determines all sellers' histories.
* `Economy.lintegral_sum_lintegral_Γat_le` assumes that subjective probabilities are at least
  `ε` times the true probabilities. If a statistic with `N` possible values determines all
  sellers' histories before `T`, the expected cumulative aggregate pricing error through `T`
  periods is at most `Kbar ν(J) (ln N + ln (1/ε))`.
* `Economy.tendsto_average_lintegral_lintegral_Γat` gives convergence in time average when `ν`
  is finite and `ln N` grows sublinearly in `T`.
* `Economy.IsNashOver.ae_tendsto_of_countable`, `Economy.IsNashOver.lintegral_sum_le` and
  `Economy.IsNashOver.tendsto_average` give the corresponding results under a common prior.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sg : ∀ j, M.Posted → Θ → X j}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))} {β : ℝ}

/-! ### A given sequence of economies -/

section Path

variable {a : ℕ → M.Asks} {θ : ℕ → Θ}

/-- **Some firms of a good learn, others do anything.** Let the firms in `G` price nearly optimally,
within `δ t → d` of the highest expected profits, and let them end up sure of what they will see.
Nothing is supposed about other firms, of good `j` or any other good. Then the pricing error
of good `j` is in the end below every number greater than
`(V_j + B) · |{firms outside G}| + C_j d`. -/
theorem eventually_Γat_lt (hβ0 : 0 ≤ β) (hβ1 : β < 1) {j : J} {δ : ℕ → ℝ} {d : ℝ}
    (hδ : ∀ t, 0 ≤ δ t)
    (hd : Tendsto δ atTop (𝓝 d)) {G : Set Firm} (hG : MeasurableSet G)
    {Q : Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ i, IsProbabilityMeasure (Q i)]
    (hfol : ∀ t, ∀ᵐ i : Firm, i ∈ G →
      a t j i = φ j i ((M.viewAt j (X j)).hist (φ j i) (E.truthAt sg a θ j) t))
    (hopt : ∀ᵐ i, i ∈ G → (M.viewAt j (X j)).IsNearOptimal (Q i) β δ (φ j i))
    (hfore : ∀ᵐ i, i ∈ G → (M.viewAt j (X j)).Foresees (Q i) (φ j i) (E.truthAt sg a θ j))
    {ε : ℝ} (hε : ((M.good j).V + M.B) * volume.real Gᶜ + (M.single j).C * d < ε) :
    ∀ᶠ t in atTop, E.Γat j (a t).posted (θ t) < ε := by
  have h := eventually_Γ_lt (E := E.single j) (X := fun _ ↦ X j) (sig := fun _ _ s ↦ sg j s.1 s.2)
    (φ := fun _ ↦ φ j) (Q := fun _ ↦ Q) (a := fun t _ ↦ a t j) (θ := fun t ↦ ((a t).posted, θ t))
    hβ0 hβ1 hδ hd (G := fun _ ↦ G) (fun _ ↦ hG) (fun t _ ↦ hfol t) (fun _ ↦ hopt) (fun _ ↦ hfore)
    (ε := ε) (by rw [Finset.univ_unique, Finset.sum_singleton, V_single]; exact hε)
  exact h.mono fun t ht ↦ (E.Γ_single j (a t) (θ t)).symm.trans_lt ht

variable [MeasurableSpace J] {ν : Measure J}
  {Q : ∀ j, Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Corollary 2(i) for a continuum of goods.** Suppose almost every seller of almost every good
assigns positive probability `π` to the set of market condition paths indistinguishable from the
truth at every date. Cumulative aggregate pricing error is at most `Kbar` times the integral of
`ln (1 / π)` over sellers and goods. -/
theorem tsum_lintegral_Γat_le_of_alike (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V)
    (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hgrain : ∀ᵐ j ∂ν, ∀ᵐ i, Q j i ((M.viewAt j (X j)).alike (φ j i) (E.truthAt sg a θ j)) ≠ 0) :
    ∑' t, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν ≤
      ENNReal.ofReal (M.Kbar β V) * ∫⁻ j, (∫⁻ i, ENNReal.ofReal (Real.log (1 / (Q j i).real
        ((M.viewAt j (X j)).alike (φ j i) (E.truthAt sg a θ j))))) ∂ν := by
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  refine (sum_lintegral_Γat_le hβ0 hβ1 hV hfol hopt T).trans (mul_le_mul_right ?_ _)
  refine lintegral_mono_ae ?_
  filter_upwards [hgrain] with j hj
  refine lintegral_mono_ae ?_
  filter_upwards [hj] with i hi
  exact View.surprise_le_log_alike _ (ENNReal.toReal_pos hi (measure_ne_top _ _)) T
    (measureReal_mono (View.alike_subset _ _ T))

/-- **Learning on average with a continuum of goods.** If the surprise of firms, added up over
goods, grows more slowly than time, the average over time of the pricing error goes to
zero. -/
theorem tendsto_average_lintegral_Γat (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V)
    (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hslow : Tendsto (fun T : ℕ ↦ (∫⁻ j, (∫⁻ i, (M.viewAt j (X j)).surprise (Q j i) (φ j i)
        (E.truthAt sg a θ j) T) ∂ν) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν) / T)
      atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul hslow (Or.inr (ENNReal.ofReal_ne_top (r := M.Kbar β V)))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun T ↦
    ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (sum_lintegral_Γat_le hβ0 hβ1 hV hfol hopt T) _

/-- **The firms of some goods learn, others do anything.** If the firms of the goods in `H` price
optimally and end up sure of what they will see, the pricing error, added up over all
goods, is in the end below every number greater than `V` times the measure of all other goods. -/
theorem eventually_lintegral_Γat_lt [IsFiniteMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) {H : Set J} (hH : MeasurableSet H)
    (hfol : ∀ᵐ j ∂ν.restrict H, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν.restrict H, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ᵐ j ∂ν.restrict H, ∀ᵐ i,
      (M.viewAt j (X j)).Foresees (Q j i) (φ j i) (E.truthAt sg a θ j))
    {ε : ℝ≥0∞} (hε : ENNReal.ofReal V * ν Hᶜ < ε) :
    ∀ᶠ t in atTop, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν < ε := by
  have h1 := (tendsto_lintegral_Γat (ν := ν.restrict H) hβ0 hβ1 hV hfol hopt hfore).add
    (tendsto_const_nhds (x := ENNReal.ofReal V * ν Hᶜ))
  rw [zero_add] at h1
  filter_upwards [h1.eventually_lt_const hε] with t ht
  refine lt_of_le_of_lt ?_ ht
  rw [← lintegral_add_compl _ hH]
  gcongr
  rw [← setLIntegral_const]
  exact lintegral_mono fun j ↦ ENNReal.ofReal_le_ofReal ((E.Γat_le j _ _).trans (hV j))

end Path

/-- **Fixed asks for an arbitrary set of goods.** Fix feasible `p` with `p_j ≥ k_j + κ`. Along any
path `θ` on which no good is ever in excess supply at `p`, there are beliefs under which always
asking `p_j` is optimal for every `β ∈ [0,1)`. For good `j`, the first `T` realised market
conditions have probability at least `(κ / (V_j + κ)) ^ T` and surprise grows at most linearly.
Its pricing error at date `t` is `c_j(p, θ t) - p_j`, which can be zero. -/
theorem exists_permanent_shortage_over (E : Economy M Θ) (sg : ∀ j, M.Posted → Θ → X j) {p : J → ℝ}
    (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j) {θ : ℕ → Θ} (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) :
    ∃ Q : ∀ j, Measure (ℕ → (M.single j).Cond () (X j)), (∀ j, IsProbabilityMeasure (Q j)) ∧
      (∀ j,
      E.FollowsAt sg (fun j _ ↦ PricingRule.const (p j) (hp j)) (fun _ ↦ M.constAsks p hp) θ j) ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j,
        (M.viewAt j (X j)).IsOptimal (Q j) β (PricingRule.const (p j) (hp j))) ∧
      (∀ j T, (M.κ / ((M.good j).V + M.κ)) ^ T ≤
        (Q j).real {ω | ∀ t < T, ω t = E.truthAt sg (fun _ ↦ M.constAsks p hp) θ j t}) ∧
      (∀ j T, (M.viewAt j (X j)).surprise (Q j) (PricingRule.const (p j) (hp j))
        (E.truthAt sg (fun _ ↦ M.constAsks p hp) θ j) T ≤
          ENNReal.ofReal (T * Real.log (1 + (M.good j).V / M.κ))) ∧
      ∀ j t, E.Γat j (M.constAsks p hp).posted (θ t) = E.cu p (θ t) j - p j := by
  have key := fun j ↦ exists_permanent_shortage (E := E.single j) (X := fun _ ↦ X j)
    (sig := fun _ _ s ↦ sg j s.1 s.2) (p := fun _ ↦ p j) (hp := fun _ ↦ hp j) (fun _ ↦ hpκ j)
    (θ := fun t ↦ ((M.constAsks p hp).posted, θ t)) (fun t _ ↦ by
      have := hZ t j
      rw [Market.posted_constAsks]
      exact this)
  choose Q h1 h2 h3 h4 h5 h6 using key
  obtain ⟨i₀⟩ : Nonempty Firm := (volume : Measure Firm).nonempty_of_neZero
  refine ⟨fun j ↦ Q j (), fun j ↦ h1 j (), fun j t ↦ ?_, fun β hβ0 hβ1 j ↦ h3 j β hβ0 hβ1 () i₀,
    fun j T ↦ ?_, fun j T ↦ ?_, fun j t ↦ ?_⟩
  · exact Eventually.of_forall fun i ↦ rfl
  · have := h4 j () T
    rw [V_single] at this
    exact this
  · have := h5 j () i₀ T
    rw [V_single] at this
    exact this
  · have := h6 j t
    rw [Finset.univ_unique, Finset.sum_singleton] at this
    rw [← E.Γ_single j (M.constAsks p hp) (θ t)]
    refine this.trans ?_
    rw [Market.posted_constAsks]
    rfl

/-! ### Economies drawn from an arbitrary distribution -/

section Law

variable [MeasurableSpace J] {ν : Measure J} [MeasurableSpace Θ] {Λ : Measure (ℕ → Θ)}
  [IsProbabilityMeasure Λ] {a : (ℕ → Θ) → ℕ → M.Asks}
  {Q : ∀ j, Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

omit [∀ j, MeasurableSingletonClass (X j)] [MeasurableSpace J] [IsProbabilityMeasure Λ] in
/-- The distribution of market conditions for good `j` gives a set at least the probability of all
sequences of economies that lead to it. -/
lemma le_beliefAt_apply {j : J} (hae : AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ)
    {A : Set (ℕ → Θ)} {S : Set (ℕ → (M.single j).Cond () (X j))}
    (hAS : ∀ θ ∈ A, E.truthAt sg (a θ) θ j ∈ S) : Λ A ≤ E.beliefAt sg Λ a j S :=
  (measure_mono fun θ hθ ↦ hAS θ hθ).trans (Measure.le_map_apply hae _)

omit [IsProbabilityMeasure Λ] in
/-- **Countably many joint histories.** Let the measure of goods be finite. For almost every
seller of almost every good, assume optimality and absolute continuity of the true law of market
conditions with respect to the seller's belief. If one countable-valued function determines all
sellers' histories on a set of full measure, aggregate pricing error tends to zero almost surely.
-/
theorem ae_tendsto_lintegral_Γat_of_countable [IsFiniteMeasure ν] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (hae : ∀ j, AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ)
    (hfol : ∀ᵐ θ ∂Λ, ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hac : ∀ᵐ j ∂ν, ∀ᵐ i, E.beliefAt sg Λ a j ≪ Q j i) {ι : Type*} [Countable ι]
    {s : (ℕ → Θ) → ι} {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i t,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) t =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) t) :
    ∀ᵐ θ ∂Λ,
      Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) atTop (𝓝 0) := by
  filter_upwards [hfol, ae_ne_zero_of_countable (μ := Λ) s, hR] with θ hfol h2 hθ
  refine tendsto_lintegral_Γat hβ0 hβ1 hV hfol hopt ?_
  filter_upwards [hac] with j hac
  filter_upwards [hac] with i hac
  refine View.foresees_of_alike fun h0 ↦ h2 ?_
  have h3 := le_beliefAt_apply (E := E) (hae j) (A := s ⁻¹' {s θ} ∩ R)
    (S := (M.viewAt j (X j)).alike (φ j i) (E.truthAt sg (a θ) θ j))
    fun θ' hθ' ↦ View.mem_alike_iff.2 fun t ↦ hsee θ hθ θ' hθ'.2 hθ'.1 j i t
  have h4 : Λ (s ⁻¹' {s θ} ∩ R) = 0 := le_antisymm (h3.trans (hac h0).le) zero_le
  refine measure_mono_null (fun θ' hθ' ↦ ?_) (measure_union_null h4 (mem_ae_iff.1 hR))
  by_cases h : θ' ∈ R
  · exact Or.inl ⟨hθ', h⟩
  · exact Or.inr h

/-- **The logarithm of what firms can see, with a continuum of goods.** Let economies be drawn from
`Λ`, let each firm price optimally, and let the beliefs of firms give every event at least `ε`
times its actual probability. Let `s` be a random variable with `N` values, which determines what
firms see before date `T`. Then the expected pricing error, added up over goods and the
first `T` periods, is at most `Kbar ν(J) (ln N + ln (1/ε))`. -/
theorem lintegral_sum_lintegral_Γat_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ)
    (hfol : ∀ᵐ θ ∂Λ, ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hQ : ∀ᵐ j ∂ν, ∀ᵐ i, ENNReal.ofReal ε • E.beliefAt sg Λ a j ≤ Q j i)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {s : (ℕ → Θ) → ι}
    (hs : Measurable s) (T : ℕ) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) T =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) T) :
    ∫⁻ θ, (∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) ∂Λ ≤
      ENNReal.ofReal (M.Kbar β V) *
        (ENNReal.ofReal (Real.log (Fintype.card ι) + Real.log (1 / ε)) * ν univ) := by
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have key : ∀ᵐ θ ∂Λ, ∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν ≤
      ENNReal.ofReal (M.Kbar β V) * ((ENNReal.ofReal (Real.log (1 / Λ.real (s ⁻¹' {s θ}))) +
        ENNReal.ofReal (Real.log (1 / ε))) * ν univ) := by
    filter_upwards [hfol, ae_ne_zero_of_countable (μ := Λ) s, hR] with θ hfol h2 hθ
    have hp : 0 < Λ.real (s ⁻¹' {s θ}) := ENNReal.toReal_pos h2 (measure_ne_top _ _)
    refine (sum_lintegral_Γat_le hβ0 hβ1 hV hfol hopt T).trans (mul_le_mul_right ?_ _)
    rw [← ENNReal.ofReal_add (Real.log_nonneg ((one_le_div hp).2 measureReal_le_one)) hlogε,
      show Real.log (1 / Λ.real (s ⁻¹' {s θ})) + Real.log (1 / ε) =
        Real.log (1 / (ε * Λ.real (s ⁻¹' {s θ}))) by
          rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
            Real.log_mul hε.ne' hp.ne']; ring, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hQ] with j hQ
    calc _ ≤ ∫⁻ _ : Firm, ENNReal.ofReal (Real.log (1 / (ε * Λ.real (s ⁻¹' {s θ})))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ] with i hi
          refine View.surprise_le_log_alike _ (mul_pos hε hp) T ?_
          have h4 : Λ (s ⁻¹' {s θ}) = Λ (s ⁻¹' {s θ} ∩ R) :=
            measure_congr (by
              filter_upwards [hR] with θ' hθ'
              exact ⟨fun h ↦ ⟨h, hθ'⟩, fun h ↦ h.1⟩)
          have h5 := le_beliefAt_apply (E := E) (hae j) (A := s ⁻¹' {s θ} ∩ R)
            (S := (M.viewAt j (X j)).event (φ j i)
              ((M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) T))
            fun θ' hθ' ↦ by
              change (M.viewAt j (X j)).hist _ _ _ = _
              rw [View.length_hist]
              exact hsee θ hθ θ' hθ'.2 hθ'.1 j i
          rw [← h4] at h5
          have h6 := (mul_le_mul_right h5 (ENNReal.ofReal ε)).trans (hi _)
          have h7 := ENNReal.toReal_mono (measure_ne_top _ _) h6
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h7
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hm : Measurable fun θ ↦ ENNReal.ofReal (Real.log (1 / Λ.real (s ⁻¹' {s θ}))) :=
    (measurable_of_countable fun i ↦ ENNReal.ofReal (Real.log (1 / Λ.real (s ⁻¹' {i})))).comp hs
  rw [lintegral_mul_const _ (hm.add_const _), lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add (Real.log_natCast_nonneg _) hlogε]
  gcongr
  exact lintegral_neg_log_le Λ hs

/-- **Learning on average with a continuum of goods and economies.** If the logarithm of the number
of things that firms can see before date `T` grows more slowly than `T`, the average expected
pricing error goes to zero. -/
theorem tendsto_average_lintegral_lintegral_Γat [IsFiniteMeasure ν] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (hae : ∀ j, AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ)
    (hfol : ∀ᵐ θ ∂Λ, ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hQ : ∀ᵐ j ∂ν, ∀ᵐ i, ENNReal.ofReal ε • E.beliefAt sg Λ a j ≤ Q j i)
    {N : ℕ → ℕ} {s : ∀ T, (ℕ → Θ) → Fin (N T)} (hs : ∀ T, Measurable (s T)) {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) T =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) T)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∫⁻ θ, (∑ t ∈ Finset.range T,
      ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) ∂Λ) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (M.Kbar β V) *
      (ENNReal.ofReal (Real.log (N T) / T + Real.log (1 / ε) / T) * ν univ)) atTop (𝓝 0) := by
    have h2 := tendsto_const_nhds (x := Real.log (1 / ε)).div_atTop tendsto_natCast_atTop_atTop
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (hN.add h2)
    rw [add_zero, ENNReal.ofReal_zero] at h3
    have h4 := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const h3 (Or.inr (measure_ne_top ν univ)))
      (Or.inr (ENNReal.ofReal_ne_top (r := M.Kbar β V)))
    rw [zero_mul, mul_zero] at h4
    exact h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h2 := lintegral_sum_lintegral_Γat_le hβ0 hβ1 hV hae hfol hopt hε hε1 hQ (hs T) T hR (hsee T)
  rw [Fintype.card_fin] at h2
  rw [← add_div, ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_natCast]
  refine (ENNReal.div_le_div_right h2 _).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  ring

/-! ### Nash equilibria -/

omit [∀ j i, IsProbabilityMeasure (Q j i)]

omit [∀ j, MeasurableSingletonClass (X j)] in
lemma IsNashOver.isProbabilityMeasure_beliefAt (h : E.IsNashOver ν sg Λ β φ a) (j : J) :
    IsProbabilityMeasure (E.beliefAt sg Λ a j) :=
  (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance

/-- In a Nash equilibrium with a finite measure of goods and an arbitrary common prior, aggregate
pricing error tends to zero almost surely if one countable-valued function determines all sellers'
histories on a set of full measure. -/
theorem IsNashOver.ae_tendsto_of_countable [IsFiniteMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (h : E.IsNashOver ν sg Λ β φ a) {ι : Type*} [Countable ι]
    {s : (ℕ → Θ) → ι} {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i t,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) t =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) t) :
    ∀ᵐ θ ∂Λ,
      Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_beliefAt
  exact ae_tendsto_lintegral_Γat_of_countable (Q := fun j _ ↦ E.beliefAt sg Λ a j) hβ0 hβ1 hV
    h.aemeasurable h.follows h.optimal
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl) hR
      hsee

/-- In a Nash equilibrium with a measure space of goods and an arbitrary common prior, the expected
pricing error, added up over goods and the first `T` periods, is at most
`Kbar ν(J) ln N` if what firms see before date `T` takes at most `N` values. -/
theorem IsNashOver.lintegral_sum_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ} (hV : ∀ j, (M.good j).V ≤ V)
    (h : E.IsNashOver ν sg Λ β φ a) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {s : (ℕ → Θ) → ι} (hs : Measurable s) (T : ℕ) {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) T =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) T) :
    ∫⁻ θ, (∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) ∂Λ ≤
      ENNReal.ofReal (M.Kbar β V) * (ENNReal.ofReal (Real.log (Fintype.card ι)) * ν univ) := by
  have := h.isProbabilityMeasure_beliefAt
  have := lintegral_sum_lintegral_Γat_le (Q := fun j _ ↦ E.beliefAt sg Λ a j) hβ0 hβ1 hV
    h.aemeasurable h.follows h.optimal one_pos le_rfl
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul])
    hs T hR hsee
  simpa using this

/-- In a Nash equilibrium with a measure space of goods and an arbitrary common prior, the average
expected pricing error goes to zero if the logarithm of the number of things that firms
can see before date `T` grows more slowly than `T`. -/
theorem IsNashOver.tendsto_average [IsFiniteMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (h : E.IsNashOver ν sg Λ β φ a) {N : ℕ → ℕ}
    {s : ∀ T, (ℕ → Θ) → Fin (N T)} (hs : ∀ T, Measurable (s T)) {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ T, ∀ θ ∈ R, ∀ θ' ∈ R, s T θ' = s T θ → ∀ j i,
      (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ') θ' j) T =
        (M.viewAt j (X j)).hist (φ j i) (E.truthAt sg (a θ) θ j) T)
    (hN : Tendsto (fun T : ℕ ↦ Real.log (N T) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∫⁻ θ, (∑ t ∈ Finset.range T,
      ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) ∂Λ) / T) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_beliefAt
  exact tendsto_average_lintegral_lintegral_Γat (Q := fun j _ ↦ E.beliefAt sg Λ a j) hβ0 hβ1 hV
    h.aemeasurable h.follows h.optimal one_pos le_rfl
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul])
    hs hR hsee hN

end Law

end Economy

end PostedPrices
