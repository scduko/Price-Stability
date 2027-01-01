/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Learning.FinitelyMany
public import PostedPrices.Equilibrium.Convergence
public import PostedPrices.Equilibrium.ConstantAsks

/-!
# Markets clear after finitely many periods if the common prior has finite support

Corollary 3 uses finite support on entire paths of the economy. Under either (C) or (C⁻),
each Nash equilibrium has a single finite date after which all markets clear on every
path in that support.

The proof follows the paper. By Theorem 4(i), every firm makes finitely many mistakes on each path.
So, from some date on, a majority of the firms of each good ask the marginal value and sell their
whole units, on every path. Paths that have led to the same posted prices up to some later date lead
to the same posted prices for ever. A firm that has seen these prices knows all future marginal
values, which are the asks of the majority, and it can ask them.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  {V : View g Ω Obs} {β : ℝ}

/-- No ask earns more than the marginal value, less the value of an unsold unit. -/
lemma profit_le_marginal {y : ℝ} (hy : y ∈ g.A) (t : ℕ) (ω : Ω) :
    V.profit t y ω ≤ V.marginal t ω - g.k := by
  rcases le_or_gt y (V.marginal t ω) with h | h
  · exact (profit_le_sub hy t ω).trans (by linarith)
  · rw [profit, share_of_gt h, mul_zero]
    exact sub_nonneg.2 (marginalValue_mem_A _ _).1

/-- Only a firm that sells the full unit at marginal value earns that much. -/
lemma eq_marginal_of_profit {y : ℝ} (hy : y ∈ g.A) {t : ℕ} {ω : Ω}
    (h : V.marginal t ω - g.k ≤ V.profit t y ω) :
    y = V.marginal t ω ∧ V.sold t y ω = 1 := by
  have hm : 0 < V.marginal t ω - g.k := by
    have := margin_le_marginalValue (V.cond t ω).1 (V.cond t ω).2
    have := g.κ_pos
    change 0 < marginalValue _ _ - g.k; linarith
  have h1 : y ≤ V.marginal t ω := by
    by_contra hcon
    rw [profit, share_of_gt (not_le.1 hcon), mul_zero] at h
    linarith
  have h2 : y = V.marginal t ω :=
    le_antisymm h1 (by have := h.trans (profit_le_sub hy t ω); linarith)
  refine ⟨h2, le_antisymm (share_le_one _ _ _) ?_⟩
  rw [profit_eq, ← h2] at h
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) (by rw [h2]; exact hm)

variable [MeasurableSingletonClass Obs]

/-- If a firm that has seen the history `h` knows the marginal values of all later periods, and that
a firm that asks them sells its whole unit, then it sells the full unit at marginal value
in every state that it considers possible. -/
lemma ask_eq_of_known (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) {h : List (ℝ × Obs)} {m : ℕ → ℝ}
    (hbest : ∀ᵐ ω ∂μ, ω ∈ V.event φ h → ∀ n, V.marginal (h.length + n) ω = m (h.length + n) ∧
      V.sold (h.length + n) (m (h.length + n)) ω = 1)
    {ω₀ : Ω} (hω₀ : μ {ω₀} ≠ 0) (hmem : ω₀ ∈ V.event φ h) :
    φ h = V.marginal h.length ω₀ ∧ V.sold h.length (φ h) ω₀ = 1 := by
  have hh : μ (V.event φ h) ≠ 0 := fun h0 ↦
    hω₀ (measure_mono_null (singleton_subset_iff.2 hmem) h0)
  have hE := measurableSet_event (V := V) φ h
  -- the rule that asks these marginal values
  let m' : ℕ → ℝ := fun t ↦ max g.k (min (m t) g.abar)
  have hm' : ∀ t, m' t ∈ g.A := fun t ↦
    ⟨le_max_left _ _, max_le g.k_lt_abar.le (min_le_right _ _)⟩
  set ψ : PricingRule g Obs := PricingRule.timed m' hm' with hψ
  -- it earns the highest possible profit in all periods
  have hψbest : ∀ᵐ ω ∂μ, ω ∈ V.event φ h → ∀ n,
      V.laterProfit ψ h n ω = V.marginal (h.length + n) ω - g.k := by
    filter_upwards [hbest] with ω hω hωE n
    obtain ⟨h1, h2⟩ := hω hωE n
    have h3 : V.marginal (h.length + n) ω ∈ g.A := marginalValue_mem_A _ _
    have h4 : m' (h.length + n) = m (h.length + n) := by
      rw [h1] at h3
      simp only [m']; rw [min_eq_left h3.2, max_eq_right h3.1]
    simp only [laterProfit_eq]
    rw [hψ, PricingRule.timed_apply, length_path, h4, profit_eq, h2, mul_one, h1]
  have hle : ∀ᵐ ω ∂(μ.restrict (V.event φ h)), V.payoff β φ h ω ≤ V.payoff β ψ h ω := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hψbest] with ω hω hωE
    refine (summable_payoff hβ0 hβ1 φ h ω).tsum_le_tsum (fun n ↦ ?_)
      (summable_payoff hβ0 hβ1 ψ h ω)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 n)
    change V.laterProfit φ h n ω ≤ V.laterProfit ψ h n ω
    rw [hω hωE n]
    exact profit_le_marginal (φ.mem _) _ _
  have hint := (isOptimal_iff_setIntegral.1 hφ) h hh ψ
  have heq : ∀ᵐ ω ∂(μ.restrict (V.event φ h)), V.payoff β φ h ω = V.payoff β ψ h ω :=
    (integral_eq_iff_of_ae_le (integrable_payoff hβ0 hβ1 _ φ h) (integrable_payoff hβ0 hβ1 _ ψ h)
      hle).1 (le_antisymm (integral_mono_ae (integrable_payoff hβ0 hβ1 _ φ h)
        (integrable_payoff hβ0 hβ1 _ ψ h) hle) hint)
  rw [ae_restrict_iff' hE] at heq
  have h1 := of_ae_of_singleton heq hω₀ hmem
  have h2 := of_ae_of_singleton hψbest hω₀ hmem
  -- compare the profits of the current period
  have h3 : V.profit h.length (φ h) ω₀ = V.marginal h.length ω₀ - g.k := by
    refine le_antisymm (profit_le_marginal (φ.mem _) _ _) ?_
    have h4 : ∀ n, 0 ≤ β ^ n * V.laterProfit ψ h n ω₀ - β ^ n * V.laterProfit φ h n ω₀ := fun n ↦ by
      rw [← mul_sub]
      refine mul_nonneg (pow_nonneg hβ0 n) (sub_nonneg.2 ?_)
      rw [h2 n]; exact profit_le_marginal (φ.mem _) _ _
    have h5 : ∑' n, (β ^ n * V.laterProfit ψ h n ω₀ - β ^ n * V.laterProfit φ h n ω₀) = 0 := by
      rw [(summable_payoff hβ0 hβ1 ψ h ω₀).tsum_sub (summable_payoff hβ0 hβ1 φ h ω₀)]
      exact sub_eq_zero.2 h1.symm
    have h6 := (((summable_payoff hβ0 hβ1 ψ h ω₀).sub (summable_payoff hβ0 hβ1 φ h ω₀)
      ).hasSum_iff.2 h5)
    have h7 := congrFun ((hasSum_zero_iff_of_nonneg h4).1 h6) 0
    have h8 := h2 0
    simp only [pow_zero, one_mul, Pi.zero_apply] at h7
    rw [h8] at h7
    have h9 : V.laterProfit φ h 0 ω₀ = V.profit h.length (φ h) ω₀ := rfl
    rw [h9, add_zero] at h7
    linarith
  exact eq_marginal_of_profit (φ.mem h) h3.ge

omit [MeasurableSingletonClass Obs] in
/-- If a firm has seen the same in two states, it has seen the same in every past period. -/
lemma see_eq_of_hist_eq {φ : PricingRule g Obs} {ω ω' : Ω} {t : ℕ}
    (h : V.hist φ ω t = V.hist φ ω' t) : ∀ s < t,
      V.see s (φ (V.hist φ ω s)) ω = V.see s (φ (V.hist φ ω s)) ω' := by
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    rw [hist_succ, hist_succ, List.cons.injEq, Prod.mk.injEq] at h
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h1 | rfl
    · exact ih h.2 s h1
    · have := h.1.2
      rwa [← h.2] at this

end View

/-- A price that more than half of the firms ask is determined by posted prices. -/
lemma AskProfile.eq_of_majority {g : Good} {a a' : AskProfile g} (h : a.posted = a'.posted)
    {m m' : ℝ} (hm : 1 / 2 < volume.real {i : Firm | a i = m})
    (hm' : 1 / 2 < volume.real {i : Firm | a' i = m'}) : m = m' := by
  have hlaw : a.law = a'.law := by rw [← a.map_posted, ← a'.map_posted, h]
  have h1 : a.law.real {m} = volume.real {i : Firm | a i = m} :=
    a.law_real (measurableSet_singleton m)
  have h2 : a'.law.real {m'} = volume.real {i : Firm | a' i = m'} :=
    a'.law_real (measurableSet_singleton m')
  by_contra hne
  have h3 : a.law.real ({m} ∪ {m'}) = a.law.real {m} + a.law.real {m'} :=
    measureReal_union (by simpa using hne) (measurableSet_singleton _)
  have h4 : a.law.real ({m} ∪ {m'}) ≤ 1 := by
    rw [a.law_real ((measurableSet_singleton _).union (measurableSet_singleton _))]
    exact measureReal_le_one
  rw [h3, hlaw, ← hlaw, h1, hlaw, h2] at h4
  linarith

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)} {β : ℝ}

omit [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSingletonClass Y] in
omit [Fintype J] in
/-- If almost every firm makes finitely many mistakes, then from some date on, more than half of the
firms of a good make none in any period. -/
lemma eventually_majority {a : ℕ → M.Asks} {θ : ℕ → Θ} {j : J}
    (h : ∀ᵐ i : Firm, {t | ¬ (a t j i = E.m j (a t).posted (θ t) ∧
      E.σ j (a t j i) (a t).posted (θ t) = 1)}.Finite) :
    ∀ᶠ t in atTop, 1 / 2 < volume.real {i : Firm | a t j i = E.m j (a t).posted (θ t) ∧
      E.σ j (a t j i) (a t).posted (θ t) = 1} := by
  set G : ℕ → Set Firm := fun t ↦ {i | a t j i = E.m j (a t).posted (θ t) ∧
      E.σ j (a t j i) (a t).posted (θ t) = 1} with hG
  have hGm : ∀ t, NullMeasurableSet (G t) volume := fun t ↦
    ((a t j).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton _)).inter
      (((a t j).aemeasurable_share _ _).nullMeasurableSet_preimage (measurableSet_singleton 1))
  set U : ℕ → Set Firm := fun n ↦ ⋃ t ≥ n, (G t)ᶜ with hU
  have hUm : ∀ n, NullMeasurableSet (U n) volume := fun n ↦
    NullMeasurableSet.iUnion fun t ↦ NullMeasurableSet.iUnion fun _ ↦ (hGm t).compl
  have hUanti : Antitone U := fun n n' hn ↦
    iUnion_mono fun t ↦ iUnion_mono' fun ht ↦ ⟨hn.trans ht, subset_rfl⟩
  have hnull : volume (⋂ n, U n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro i hi hfin
    obtain ⟨n, hn⟩ := hfin.bddAbove
    obtain ⟨t, ht, hit⟩ := mem_iUnion₂.1 (mem_iInter.1 hi (n + 1))
    have : t ≤ n := hn hit
    omega
  have hlim := tendsto_measure_iInter_atTop hUm hUanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  filter_upwards [hlim.eventually
    (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (1 / 2) by simp))]
    with t ht
  have h1 : volume.real (G t)ᶜ < 1 / 2 := by
    refine (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 (lt_of_le_of_lt ?_ ht)
    exact measure_mono fun i hi ↦ mem_iUnion₂.2 ⟨t, le_rfl, hi⟩
  have h2 : volume.real (G t)ᶜ = 1 - volume.real (G t) := by
    rw [measureReal_compl₀ (hGm t), probReal_univ]
  linarith

omit [Fintype J] in
/-- **Corollary 3.** If the report reveals sales and the sign of the queue, finite support on
complete paths gives a common date of permanent clearing. The same date works across the entire
support in the given Nash equilibrium. -/
theorem exists_date_of_finite [Finite J] [MeasurableSpace Θ]
    (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hsales : ∀ j, (M.view (X := X j) own hown j).SeesSales)
    (haway : ∀ j, (M.view (X := X j) own hown j).SeesWhetherAway) {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ] {S : Finset (ℕ → Θ)} (hS : Λ (↑S : Set (ℕ → Θ))ᶜ = 0)
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.IsAENash own hown sig Λ β φ a) :
    ∃ T, ∀ η, Λ {η} ≠ 0 → ∀ t ≥ T, (a η t).posted ∈ M.uni '' E.W (η t) := by
  cases nonempty_fintype J
  classical
  have := fun j ↦ h.isProbabilityMeasure_belief j
  -- the paths of positive probability
  let S' : Finset (ℕ → Θ) := S.filter fun η ↦ Λ {η} ≠ 0
  have hS'mem : ∀ η, η ∈ S' ↔ Λ {η} ≠ 0 := fun η ↦ by
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro h1
    by_contra h2
    exact h1 (measure_mono_null (singleton_subset_iff.2 (by simpa using h2)) hS)
  have hS' : Λ (↑S' : Set (ℕ → Θ))ᶜ = 0 := by
    have h1 : (↑S' : Set (ℕ → Θ))ᶜ ⊆ (↑S : Set (ℕ → Θ))ᶜ ∪
        ⋃ η ∈ S.filter (fun η ↦ Λ {η} = 0), {η} := by
      intro η hη
      by_cases h2 : η ∈ S
      · refine Or.inr (mem_iUnion₂.2 ⟨η, Finset.mem_filter.2 ⟨h2, ?_⟩, rfl⟩)
        by_contra h3
        exact hη ((hS'mem η).2 h3)
      · exact Or.inl (by simpa using h2)
    refine measure_mono_null h1 (measure_union_null hS ?_)
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2
      fun η hη ↦ (Finset.mem_filter.1 hη).2
  have hfol : ∀ η ∈ S', E.Follows own hown sig φ (ae volume) (a η) η := fun η hη ↦
    of_ae_of_singleton h.follows ((hS'mem η).1 hη)
  -- beliefs
  set tr : ∀ j, (ℕ → Θ) → ℕ → M.Cond j (X j) := fun j η ↦ E.truth j (sig j) (a η) η with htr
  have hQ : ∀ j, ∀ η ∈ S', E.belief sig Λ a j {tr j η} ≠ 0 := fun j η hη h0 ↦
    (hS'mem η).1 hη (le_antisymm ((h.le_belief η j).trans h0.le) zero_le)
  have hQsupp : ∀ j, E.belief sig Λ a j (↑(S'.image (tr j)) : Set (ℕ → M.Cond j (X j)))ᶜ = 0 := by
    intro j
    rw [belief, Measure.map_apply_of_aemeasurable (h.aemeasurable_truth j)
      (Finset.measurableSet _).compl]
    have hsub : tr j ⁻¹' (↑(S'.image (tr j)) : Set (ℕ → M.Cond j (X j)))ᶜ ⊆
        (↑S' : Set (ℕ → Θ))ᶜ := by
      intro η hη
      rw [mem_compl_iff]
      exact fun hmem ↦ hη (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem))
    exact measure_mono_null hsub hS'
  -- from some date on, the majority makes no mistake
  have hmaj : ∀ᶠ t in atTop, ∀ η ∈ S', ∀ j, 1 / 2 < volume.real
      {i : Firm | a η t j i = E.m j (a η t).posted (η t) ∧
        E.σ j (a η t j i) (a η t).posted (η t) = 1} := by
    refine (Finset.eventually_all S').2 fun η hη ↦ eventually_all.2 fun j ↦
      eventually_majority ?_
    filter_upwards [ae_all_iff.2 fun t ↦ hfol η hη t j, h.optimal j] with i hi hoi
    refine (View.bad_periods_le hβ0 hβ1 hoi (hsales j) (haway j) (hQsupp j) (hQ j η hη)).1.subset ?_
    intro t ht h1
    refine ht ?_
    rw [← hi t] at h1
    exact h1
  -- from some date on, public histories do not split any more
  have hsplit : ∀ᶠ t in atTop, ∀ η ∈ S', ∀ η' ∈ S', (∀ s < t, (a η s).posted = (a η' s).posted) →
      ∀ s, (a η s).posted = (a η' s).posted := by
    refine (Finset.eventually_all S').2 fun η _ ↦ (Finset.eventually_all S').2 fun η' _ ↦ ?_
    by_cases h1 : ∀ s, (a η s).posted = (a η' s).posted
    · exact Eventually.of_forall fun _ _ ↦ h1
    · obtain ⟨s, hs⟩ := not_forall.1 h1
      filter_upwards [eventually_gt_atTop s] with t ht h2
      exact absurd (h2 s ht) hs
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hmaj
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hsplit
  refine ⟨max T₀ T₁, fun η hη t ht ↦ ?_⟩
  rw [← hS'mem] at hη
  have ht₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  refine (E.clears_iff (a η t) (η t)).1 fun j ↦ ?_
  have hkey : ∀ᵐ i : Firm, a η t j i = E.m j (a η t).posted (η t) ∧
      E.σ j (a η t j i) (a η t).posted (η t) = 1 := by
    filter_upwards [hfol η hη t j, h.optimal j] with i hi hoi
    set V := M.view (X := X j) own hown j with hV
    set l := V.hist (φ j i) (tr j η) t with hl
    have hlen : l.length = t := View.length_hist _ _ _
    have hmem : tr j η ∈ V.event (φ j i) l := View.mem_event_hist _ _ _
    have hsupp : ∀ᵐ ω ∂(E.belief sig Λ a j), ω ∈ S'.image (tr j) := ae_iff.2 (hQsupp j)
    have h1 := View.ask_eq_of_known hβ0 hβ1 hoi (h := l)
      (m := fun s ↦ E.m j (a η s).posted (η s)) ?_ (hQ j η hη) hmem
    · rw [hlen, ← hi] at h1; exact h1
    · filter_upwards [hsupp] with ω hω hωE n
      obtain ⟨η', hη', rfl⟩ := Finset.mem_image.1 hω
      -- the two paths have led to the same posted prices, and always will
      have hsame : ∀ s, (a η s).posted = (a η' s).posted := by
        refine hT₁ t ht₁ η hη η' hη' fun s hs ↦ ?_
        have h2 : V.hist (φ j i) (tr j η') t = V.hist (φ j i) (tr j η) t := by
          have h3 : V.hist (φ j i) (tr j η') l.length = l := hωE
          rwa [hlen] at h3
        have h3 := View.see_eq_of_hist_eq h2 s hs
        exact (congrArg Prod.fst h3).symm
      rw [hlen]
      have m1 := hT₀ (t + n) (ht₀.trans (Nat.le_add_right _ _)) η hη j
      have m2 := hT₀ (t + n) (ht₀.trans (Nat.le_add_right _ _)) η' hη' j
      have hsub : ∀ η, 1 / 2 < volume.real {i : Firm | a η (t + n) j i =
          E.m j (a η (t + n)).posted (η (t + n)) ∧
            E.σ j (a η (t + n) j i) (a η (t + n)).posted (η (t + n)) = 1} →
          1 / 2 < volume.real {i : Firm | a η (t + n) j i =
            E.m j (a η (t + n)).posted (η (t + n))} := fun η h2 ↦
        h2.trans_le (measureReal_mono fun i hi ↦ hi.1)
      have hm : E.m j (a η (t + n)).posted (η (t + n)) =
          E.m j (a η' (t + n)).posted (η' (t + n)) :=
        AskProfile.eq_of_majority (congrFun (hsame (t + n)) j) (hsub η m1) (hsub η' m2)
      refine ⟨hm.symm, ?_⟩
      change E.σ j (E.m j (a η (t + n)).posted (η (t + n))) (a η' (t + n)).posted (η' (t + n)) = 1
      obtain ⟨i', hi'⟩ : {i : Firm | a η' (t + n) j i = E.m j (a η' (t + n)).posted (η' (t + n)) ∧
          E.σ j (a η' (t + n) j i) (a η' (t + n)).posted (η' (t + n)) = 1}.Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty.1 hcon, measureReal_empty] at m2
        linarith
      rw [hm, ← hi'.1]; exact hi'.2
  filter_upwards [hkey] with i hi
  exact ⟨hi.2, (turnedAway_eq_zero_iff _ _ ((a η t j).mem i)).2 hi.1.ge⟩

omit [Fintype J] in
/-- **Corollary 3** under (C⁻). -/
theorem exists_date_of_finite_ownCminus [Finite J] [MeasurableSpace Θ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {S : Finset (ℕ → Θ)} (hS : Λ (↑S : Set (ℕ → Θ))ᶜ = 0) {a : (ℕ → Θ) → ℕ → M.Asks}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × Prop))}
    (h : E.IsAENash ownCminus measurable_ownCminus sig Λ β φ a) :
    ∃ T, ∀ η, Λ {η} ≠ 0 → ∀ t ≥ T, (a η t).posted ∈ M.uni '' E.W (η t) := by
  cases nonempty_fintype J
  exact exists_date_of_finite hβ0 hβ1 (fun _ ↦ Market.view_ownCminus_seesSales)
      (fun _ ↦ Market.view_ownCminus_seesWhetherAway) hS h

omit [Fintype J] in
/-- **Corollary 3** under (C). -/
theorem exists_date_of_finite_ownC [Finite J] [MeasurableSpace Θ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {S : Finset (ℕ → Θ)} (hS : Λ (↑S : Set (ℕ → Θ))ᶜ = 0) {a : (ℕ → Θ) → ℕ → M.Asks}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) :
    ∃ T, ∀ η, Λ {η} ≠ 0 → ∀ t ≥ T, (a η t).posted ∈ M.uni '' E.W (η t) := by
  cases nonempty_fintype J
  exact exists_date_of_finite hβ0 hβ1 (fun _ ↦ Market.view_ownC_seesSales)
      (fun _ t a ha ω ω' ho ↦ by rw [Market.view_ownC_seesAway t a ha ω ω' ho]) hS h

end Economy

end PostedPrices
