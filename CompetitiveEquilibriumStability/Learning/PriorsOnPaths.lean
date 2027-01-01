/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Convergence
public import PostedPrices.Shocks.Chain
public import PostedPrices.Models.MeanMarket
public import CompetitiveEquilibriumStability.Reports.Bit

/-!
# Priors on paths of the economy (remarks in Sections 4.2 and 4.3)

* `exists_prior_of_countable`: if there are countably many economies, a common prior can give every
  finite sequence of economies followed by a permanent one a positive probability;
* `Economy.IsNashAlong.recovers` and `Economy.exists_prior_recovers` apply (C) to such
  paths. If clearing prices are continuous in the final state and its competitive equilibrium
  is unique, the posted schedules converge to that equilibrium.
* `Economy.isNash_of_competitive`: if firms correctly anticipate a sequence of competitive price
  vectors, it is a Nash equilibrium to ask them, whatever firms see, and markets clear in every
  period;
* `Alternating.exists_nash`: so prices need not settle, although the pricing error is
  zero in every period: two competitive price vectors can alternate for ever;
* `ShockRates.IsChain.path_null`, `ShockRates.IsChain.countable_null`, `exists_two_state_chain`
  (Section 4.3): finitely many states are not finitely many paths. If shocks keep arriving, every
  path of the economy has probability zero.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### A prior on all finite histories -/

/-- A finite sequence of economies followed by a permanent economy. -/
def IsEventuallyConst {Θ : Type*} (θ : ℕ → Θ) : Prop := ∃ θ', ∀ᶠ t in atTop, θ t = θ'

/-- The eventually constant paths form a countable set when the state space is countable. -/
theorem countable_eventuallyConst {Θ : Type*} [Countable Θ] :
    {θ : ℕ → Θ | IsEventuallyConst θ}.Countable := by
  classical
  have h : {θ : ℕ → Θ | IsEventuallyConst θ} ⊆
      ⋃ T : ℕ, range fun z : (Fin T → Θ) × Θ ↦ fun t ↦ if h : t < T then z.1 ⟨t, h⟩ else z.2 := by
    rintro θ ⟨θ', hθ⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1 hθ
    refine mem_iUnion.2 ⟨T, ⟨fun s ↦ θ s, θ'⟩, funext fun t ↦ ?_⟩
    by_cases h : t < T
    · simp [h]
    · simp [h, hT t (not_lt.1 h)]
  exact (countable_iUnion fun T ↦ countable_range _).mono h

/-- **Section 4.2.** If there are countably many economies, a single prior gives every finite
sequence of economies followed by a permanent one a positive probability. -/
theorem exists_prior_of_countable (Θ : Type*) [Countable Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] : ∃ Λ : Measure (ℕ → Θ), IsProbabilityMeasure Λ ∧
      ∀ θ : ℕ → Θ, IsEventuallyConst θ → Λ {θ} ≠ 0 := by
  have hne : {θ : ℕ → Θ | IsEventuallyConst θ}.Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary Θ, Classical.arbitrary Θ, Eventually.of_forall fun _ ↦ rfl⟩
  obtain ⟨u, hu⟩ := countable_eventuallyConst.exists_eq_range hne
  set r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hr
  have hr1 : r < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  have hum : Measurable u := measurable_of_countable u
  refine ⟨(geom r).map u, (Measure.isProbabilityMeasure_map_iff hum.aemeasurable).2 inferInstance,
    fun θ hθ h0 ↦ ?_⟩
  obtain ⟨n, rfl⟩ : θ ∈ range u := hu ▸ hθ
  rw [Measure.map_apply hum (measurableSet_singleton _)] at h0
  have h1 : (geom r).real {n} = 0 :=
    (measureReal_eq_zero_iff).2 (measure_mono_null (singleton_subset_iff.2 rfl) h0)
  rw [geom_singleton hr1] at h1
  norm_num [hr] at h1

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] {sig : ∀ j, M.Asks → Θ → X j} {β : ℝ}

omit [Fintype J] in
/-- **Recovery under (C).** On a path of positive prior mass that eventually stays in `θ'`,
posted prices converge to its unique competitive equilibrium if clearing prices are continuous
there. -/
theorem IsNashAlong.recovers [Finite J] [∀ j, MeasurableSingletonClass (X j)] {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ]
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {θ : ℕ → Θ}
    (hθ : Λ {θ} ≠ 0) {θ' : Θ} (hθ' : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ')
    {p : J → ℝ} (hW : E.W θ' = {p}) :
    Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p)) := by
  cases nonempty_fintype J
  have := h.isProbabilityMeasure_belief
  exact tendsto_unique (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    (of_ae_of_singleton h.follows hθ) h.optimal
    (fun j ↦ Eventually.of_forall fun i h0 ↦
      hθ (le_antisymm ((h.le_belief θ j).trans h0.le) zero_le)) hθ' hc hW

omit [Fintype J] in
/-- **Section 4.2.** For countably many states a single prior gives recovery under (C) on every
eventually constant path whose final state has continuous clearing prices and a unique
competitive equilibrium. -/
theorem exists_prior_recovers [Finite J] [Countable Θ] [Nonempty Θ] [MeasurableSingletonClass Θ]
    [∀ j, MeasurableSingletonClass (X j)] (E : Economy M Θ) (sig : ∀ j, M.Asks → Θ → X j)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ Λ : Measure (ℕ → Θ), IsProbabilityMeasure Λ ∧
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))) (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownC measurable_ownC sig Λ β φ a → ∀ (θ : ℕ → Θ) (θ' : Θ) (p : J → ℝ),
          (∀ᶠ t in atTop, θ t = θ') → E.ContinuousClearing θ' → E.W θ' = {p} →
            Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p)) := by
  cases nonempty_fintype J
  obtain ⟨Λ, hΛ, h⟩ := exists_prior_of_countable Θ
  exact ⟨Λ, hΛ, fun φ a hN θ θ' p hθ hc hW ↦ hN.recovers hβ0 hβ1 (h θ ⟨θ', hθ⟩) hθ hc hW⟩

/-! ### Prices that are correctly anticipated -/

variable {Y : Type*} [MeasurableSpace Y] {own : ℝ × ℝ → Y} {hown : Measurable own}

omit [Fintype J] [MeasurableSpace Θ] in
/-- At competitive prices, no ask earns more than the competitive price. -/
lemma profit_le_of_mem_W {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ) (j : J) (y : ℝ) :
    (y - M.k j) * E.σ j y (M.uni p) θ ≤ (p j - M.k j) * E.σ j (p j) (M.uni p) θ := by
  have hc : (E.v j (M.uni p) θ).clearing = p j := hp.2 j
  have hσ : ∀ y, E.σ j y (M.uni p) θ = if y ≤ p j then 1 else 0 := fun y ↦ by
    unfold σ
    rw [Market.uni_apply (hp.1 j), share_uniform_of_le _ (hp.1 j) hc.ge y, hc]
  rw [hσ, hσ, ite_eq_left le_rfl, mul_one]
  split_ifs with h
  · rw [mul_one]; linarith
  · rw [mul_zero]; exact sub_nonneg.2 (hp.1 j).1

variable (M) in
/-- Ask the price `p t j` in period `t`, whatever has happened. -/
def scheduleRules (p : ℕ → J → ℝ) (hp : ∀ t, p t ∈ M.A) (j : J) (_ : Firm) :
    PricingRule (M.good j) (M.Obs (X j) Y) :=
  PricingRule.timed (fun t ↦ p t j) fun t ↦ hp t j

/-- **Section 4.2.** Let `p t` be competitive prices of the economy `θ t` in every period `t`. If
all firms correctly anticipate these prices, it is a Nash equilibrium to ask them, whatever firms
see and whatever the discount factor is. Markets clear in every period. -/
theorem isNash_of_competitive [MeasurableSingletonClass Θ] [∀ j, MeasurableSingletonClass (X j)]
    [MeasurableSingletonClass Y] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ : ℕ → Θ} {p : ℕ → J → ℝ}
    (hp : ∀ t, p t ∈ E.W (θ t)) :
    E.IsNash own hown sig (Measure.dirac θ) β (scheduleRules M p fun t ↦ (hp t).1)
        (fun _ t ↦ M.constAsks (p t) (hp t).1) ∧
      ∀ t, E.Γ (M.constAsks (p t) (hp t).1).posted (θ t) = 0 := by
  set a : (ℕ → Θ) → ℕ → M.Asks := fun _ t ↦ M.constAsks (p t) (hp t).1 with ha
  refine ⟨⟨fun j t ↦ aemeasurable_dirac, ?_, fun j ↦ Eventually.of_forall fun i ↦ ?_⟩, fun t ↦ ?_⟩
  · refine Eventually.of_forall fun η t j ↦ Eventually.of_forall fun i ↦ ?_
    change p t j = p (((M.view own hown j).hist _ _ t).length) j
    rw [View.length_hist]
  · -- the belief of a firm is certain
    set ω₀ := E.truth j (sig j) (a θ) θ with hω₀
    have hb : E.belief sig (Measure.dirac θ) a j = (Measure.dirac ()).map fun _ ↦ ω₀ := by
      unfold belief
      rw [Measure.map_congr (g := fun _ ↦ ω₀) (ae_eq_dirac _), Measure.map_const, Measure.map_const]
      simp
    rw [hb, View.isOptimal_map_iff (hf := measurable_const) hβ0 hβ1]
    refine View.isOptimal_of_fibers hβ0 hβ1 (K := fun _ ↦ Unit) (fun _ ω ↦ ω) (fun _ _ ↦
      MeasurableSet.of_discrete)
      (fun _ _ _ _ _ ↦ rfl) fun t _ y hy ↦ ?_
    refine setIntegral_mono (View.integrable_profit _ hy t).integrableOn
      (View.integrable_profit _ (PricingRule.mem _ _) t).integrableOn fun _ ↦ ?_
    have h1 : scheduleRules M p (fun t ↦ (hp t).1) j i
        (((M.view own hown j).comap (fun _ : Unit ↦ ω₀) measurable_const).hist
          (scheduleRules M p (fun t ↦ (hp t).1) j i) () t) = p t j := by
      change p (List.length _) j = _
      rw [View.length_hist]
    have h2 := profit_le_of_mem_W (hp t) j y
    rw [← Market.posted_constAsks (hp t).1] at h2
    rw [h1]
    exact h2
  · rw [Market.posted_constAsks]
    exact (E.Γ_eq_zero_iff _ _).2 ⟨p t, hp t, rfl⟩

end Economy

/-! ### Finitely many states, infinitely many paths -/

namespace ShockRates

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {R : ShockRates Θ} [R.IsIrreducible] {α : ℝ}
    [MeasurableSpace Θ]
  [MeasurableSingletonClass Θ] {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- Every transition has a probability below one, if shocks arrive in some, but not all periods. -/
lemma exists_trans_le [Nontrivial Θ] (R : ShockRates Θ) [R.IsIrreducible] (h0 : 0 < α)
    (h1 : α < 1) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ a b, R.trans α a b ≤ r := by
  have hlt : ∀ a b, R.trans α a b < 1 := by
    intro a b
    by_cases h : b = a
    · subst h
      rw [trans_self]
      have : 0 < R.out b := by
        obtain ⟨c, hc⟩ := exists_ne b
        rcases Relation.ReflTransGen.cases_head (IsIrreducible.reach (R := R) b c) with h2 | ⟨d,
          ⟨hd, hd'⟩, -⟩
        · exact absurd h2.symm hc
        · exact hd'.trans_le (R.ℓ_le_out hd.symm)
      linarith [mul_pos h0 this]
    · rw [R.trans_of_ne h]
      have := (R.ℓ_le_out h).trans (R.out_le_one a)
      calc α * R.ℓ a b ≤ α * 1 := mul_le_mul_of_nonneg_left this h0.le
        _ < 1 := by linarith
  have : Nonempty (Θ × Θ) := ⟨(Classical.arbitrary Θ, Classical.arbitrary Θ)⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z : Θ × Θ ↦ R.trans α z.1 z.2
  exact ⟨R.trans α z.1 z.2, R.trans_nonneg h0.le h1.le _ _, hlt _ _, fun a b ↦ hz (a, b)⟩

omit [MeasurableSingletonClass Θ] in
/-- **Section 4.3.** If shocks keep arriving, every single path of the economy has probability zero,
although there are only finitely many economies. -/
theorem IsChain.path_null [Nontrivial Θ] (h : R.IsChain α Λ) (h0 : 0 < α) (h1 : α < 1) (θ : ℕ → Θ) :
    Λ {θ} = 0 := by
  obtain ⟨r, hr0, hr1, hr⟩ := R.exists_trans_le h0 h1
  have h2 : ∀ n, Λ.real {ω | ∀ s < n + 1, ω s = θ s} ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n θ, pow_succ]
      exact mul_le_mul ih (hr _ _) (R.trans_nonneg h0.le h1.le _ _) (pow_nonneg hr0 _)
  have h3 : ∀ n, Λ.real {θ} ≤ r ^ n := fun n ↦
    (measureReal_mono (by rintro _ rfl s _; rfl)).trans (h2 n)
  have h4 : Λ.real {θ} ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) h3
  exact (measureReal_eq_zero_iff).1 (le_antisymm h4 measureReal_nonneg)

omit [MeasurableSingletonClass Θ] in
/-- So no countable set of paths has a positive probability. In particular, Corollary 3 does not
apply. -/
theorem IsChain.countable_null [Nontrivial Θ] (h : R.IsChain α Λ) (h0 : 0 < α) (h1 : α < 1)
    {S : Set (ℕ → Θ)}
    (hS : S.Countable) : Λ S = 0 := by
  rw [← biUnion_of_singleton S]
  exact (measure_biUnion_null_iff hS).2 fun θ _ ↦ h.path_null h0 h1 θ

end ShockRates

/-- Two economies, each of which can be reached from the other. -/
def twoState : ShockRates Bool where
  ℓ _ _ := 1
  nonneg _ _ := zero_le_one
  sum_le_one θ := by cases θ <;> simp

instance : twoState.IsIrreducible where
  reach θ θ' := by
    by_cases h : θ = θ'
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨h, one_pos⟩

/-- **Section 4.3.** A Markov chain with two states generates infinitely many paths: no finite set
of paths contains the path of the economy with positive probability. -/
theorem exists_two_state_chain {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : ∃ Λ : Measure (ℕ → Bool),
    IsProbabilityMeasure Λ ∧
    twoState.IsChain α Λ ∧ ∀ S : Set (ℕ → Bool), S.Finite → Λ S = 0 := by
  obtain ⟨Λ, hΛ, h, -⟩ := twoState.exists_isChain h0.le h1.le (p := fun b ↦ if b then 1 else 0)
    ⟨fun b ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  exact ⟨Λ, hΛ, h, fun S hS ↦ h.countable_null h0 h1 hS.countable⟩

/-! ### Alternating prices -/

namespace Alternating

/-- One good with asks in `[0,2]`. -/
abbrev market : Market Unit := unitMarket Unit 2 (by norm_num)

/-- The clearing price is the average ask, but at least `1`. -/
def clear (p : Unit → ℝ) (_ : Unit) (_ : Unit) : ℝ := max 1 (p ())

lemma feasible : market.Feasible clear := fun p hp _ _ ↦
  ⟨by change (0 : ℝ) + 1 ≤ max 1 (p ()); rw [zero_add]; exact le_max_left _ _,
    max_le one_le_two (hp ()).2⟩

/-- In this economy, every price from `1` to `2` is a competitive equilibrium. -/
def economy : Economy market Unit := meanEconomy market clear feasible

lemma mem_W {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : (fun _ ↦ x) ∈ economy.W () :=
  mem_W_meanEconomy.2 ⟨fun _ ↦ ⟨(zero_le_one.trans h1 : (0 : ℝ) ≤ x), h2⟩,
  funext fun _ ↦ max_eq_right h1⟩

/-- The prices `1` and `3/2` in turn. -/
def price (t : ℕ) (_ : Unit) : ℝ := if Even t then 1 else 3 / 2

lemma price_mem (t : ℕ) : price t ∈ economy.W () := by
  by_cases h : Even t
  · have : price t = fun _ ↦ 1 := funext fun _ ↦ ite_eq_left h
    rw [this]; exact mem_W le_rfl one_le_two
  · have : price t = fun _ ↦ 3 / 2 := funext fun _ ↦ ite_eq_right h
    rw [this]; exact mem_W (by norm_num) (by norm_num)

/-- **Section 4.2.** Under (C), a Nash equilibrium can alternate between two competitive prices.
The pricing error then vanishes at every date despite the failure of price convergence. -/
theorem exists_nash {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    economy.IsNash ownC measurable_ownC noSignal (Measure.dirac fun _ ↦ ()) β
        (Economy.scheduleRules market price fun t ↦ (price_mem t).1)
        (fun _ t ↦ market.constAsks (price t) (price_mem t).1) ∧
      (∀ t, economy.Γ (market.constAsks (price t) (price_mem t).1).posted () = 0) ∧
      ∀ P : market.Posted,
        ¬ Tendsto (fun t ↦ (market.constAsks (price t) (price_mem t).1).posted) atTop (𝓝 P) := by
  obtain ⟨h1, h2⟩ :=
    Economy.isNash_of_competitive (E := economy) (own := ownC) (hown := measurable_ownC)
    (sig := noSignal) hβ0 hβ1 (θ := fun _ ↦ ()) price_mem
  refine ⟨h1, h2, fun P hP ↦ ?_⟩
  have h3 : Tendsto (fun t ↦ price t ()) atTop (𝓝 (market.means P ())) := by
    have := ((continuous_apply ()).tendsto _).comp ((Market.continuous_means.tendsto P).comp hP)
    refine this.congr fun t ↦ ?_
    change market.means (market.constAsks (price t) (price_mem t).1).posted () = _
    rw [Market.posted_constAsks, Market.means_uni (price_mem t).1]
  have h4 : Tendsto (fun n : ℕ ↦ price (2 * n) ()) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (ite_eq_left (even_two_mul n)).symm
  have h5 : Tendsto (fun n : ℕ ↦ price (2 * n + 1) ()) atTop (𝓝 (3 / 2)) :=
    tendsto_const_nhds.congr fun n ↦ (ite_eq_right (by simp)).symm
  have h6 := tendsto_nhds_unique (h3.comp (tendsto_id.const_mul_atTop' two_pos)) h4
  have h7 :=
    tendsto_nhds_unique
      (h3.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n + 1)) tendsto_id)) h5
  rw [h6] at h7
  norm_num at h7

end Alternating

end PostedPrices
