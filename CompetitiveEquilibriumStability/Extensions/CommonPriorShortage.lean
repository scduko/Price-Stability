/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Extensions.PermanentShortage
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# Shortages in Nash equilibria

This extension of `CompetitiveEquilibriumStability.Extensions.PermanentShortage` constructs
common priors under which always asking `p` is a Nash equilibrium. Fix a sequence `θ` in which
no good is in excess supply at `p`. The condition allows equality, so `p` may clear every
market in some or even all periods.

* `Economy.isNash_mix` gives a sufficient bound on the conditional probability of choosing
  `θ t` over a state in which `p` is a competitive equilibrium.
* `Economy.exists_commonPrior_shortage` follows `θ` until a random date and then switches to
  a fixed state `θ'` in which `p` is a competitive equilibrium. Each finite prefix of `θ` has
  positive probability. If `θ t ≠ θ'` infinitely often, the entire path `θ` has probability zero.
* `Economy.exists_commonPrior_shortage_adjoin` adds such a state `θ'` to the family of economies
  when feasible prices `p` satisfy `p j ≥ k j + κ` for every good `j`.
* `Economy.exists_commonPrior_recurring_shortage` draws independently in each period. Almost
  surely the realised state equals `θ t` infinitely often. For instance, a fixed state with
  a strict shortage at `p` gives recurring shortages and constant positive expected pricing error.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Independent draws -/

section Coins

variable {r : unitInterval}

/-- The law of a sequence of independent draws, each of which is `true` with probability `r`. -/
def coins (r : unitInterval) : Measure (ℕ → Bool) := switches fun _ ↦ r

instance (r : unitInterval) : IsProbabilityMeasure (coins r) := by unfold coins; infer_instance

lemma coins_pi (s : Finset ℕ) (z : ℕ → Bool) : (coins r).real {b | ∀ t ∈ s, b t = z t} =
    ∏ t ∈ s, (bernoulliMeasure true false r).real {z t} :=
  switches_pi (r := fun _ ↦ r) s fun t ↦ {z t}

lemma coins_true (t : ℕ) : (coins r).real {b | b t = true} = r := by
  have := coins_pi (r := r) {t} fun _ ↦ true
  simpa [bernoulliMeasure_true] using this

/-- In a sequence of independent draws, the past says nothing about the next draw. -/
lemma isRare_coins : IsRare (coins r) r := by
  intro t z
  have h1 : pre (Θ := Bool) t ⁻¹' {pre t z} = {b | ∀ s ∈ Finset.range t, b s = z s} := by
    ext b; simp [pre_eq_iff]
  let z' : ℕ → Bool := fun s ↦ if s = t then true else z s
  have hz : ∀ s ∈ Finset.range t, z' s = z s := fun s hs ↦ ite_eq_right (Finset.mem_range.1 hs).ne
  have hzt : z' t = true := ite_eq_left rfl
  have h2 : pre (Θ := Bool) t ⁻¹' {pre t z} ∩ {b | b t = true} =
      {b | ∀ s ∈ Finset.range (t + 1), b s = z' s} := by
    rw [h1]
    ext b
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.range_add_one, Finset.forall_mem_insert, hzt]
    rw [and_comm]
    exact and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ by rw [hz s hs]
  rw [h2, h1, coins_pi, coins_pi, Finset.prod_range_succ, hzt, bernoulliMeasure_true, mul_comm]
  refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun s hs ↦ by rw [hz s hs]))

/-- With independent draws and `r > 0`, `true` occurs infinitely often almost surely. -/
lemma coins_frequently (hr0 : 0 < r) : ∀ᵐ b ∂(coins r), ∃ᶠ t in atTop, b t = true := by
  have hind : iIndepSet (fun t ↦ {b : ℕ → Bool | b t = true}) (coins r) := by
    refine (iIndepSet_iff_meas_biInter measurableSet_true).2 fun s ↦ ?_
    have h1 : ⋂ t ∈ s, {b : ℕ → Bool | b t = true} = {b | ∀ t ∈ s, b t = (fun _ ↦ true) t} := by
      ext b; simp
    rw [h1, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_prod]
    change (coins r).real _ = ∏ t ∈ s, (coins r).real _
    rw [coins_pi]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [coins_true, bernoulliMeasure_true]
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr0
  have h2 := measure_limsup_eq_one measurableSet_true hind (by
    have : ∀ t, coins r {b | b t = true} = ENNReal.ofReal r := fun t ↦ by
      rw [← ofReal_measureReal (measure_ne_top _ _), coins_true]
    simp only [this]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 h0).ne')
  have h3 := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup measurableSet_true)).2 h2
  filter_upwards [h3] with b hb
  exact mem_limsup_iff_frequently_mem.1 hb

end Coins

/-! ### The law of a sequence of economies -/

section Law

variable {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace Z']
  {μ : Measure (ℕ → Bool)} {u w : ℕ → Z}

lemma ae_map_mix (t : ℕ) : ∀ᵐ ω ∂(μ.map (mix u w)), ω t = u t ∨ ω t = w t := by
  have h1 : MeasurableSet {ω : ℕ → Z | ω t = u t ∨ ω t = w t} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ Z) t
      ((measurableSet_singleton (u t)).union (measurableSet_singleton (w t)))
  refine (ae_map_iff measurable_mix.aemeasurable h1).2 (Eventually.of_forall fun b ↦ ?_)
  cases h : b t
  · exact Or.inr (mix_of_false h)
  · exact Or.inl (mix_of_true h)

/-- Functions of the state are almost surely equal to measurable ones, since there are at most two
possible states in each period. -/
lemma aemeasurable_map_mix (g : Z → Z') (t : ℕ) : AEMeasurable (fun ω : ℕ → Z ↦ g (ω t))
    (μ.map (mix u w)) := by
  classical
  refine ⟨fun ω ↦ if ω t = u t then g (u t) else g (w t), ?_, ?_⟩
  · exact Measurable.ite (measurable_pi_apply t (measurableSet_singleton _)) measurable_const
      measurable_const
  · filter_upwards [ae_map_mix (μ := μ) (u := u) (w := w) t] with ω hω
    split_ifs with h
    · rw [h]
    · rw [hω.resolve_left h]

end Law

/-! ### Nash equilibria -/

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ]
  [MeasurableSingletonClass Θ] (E : Economy M Θ) {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, MeasurableSingletonClass (X j)] (sig : ∀ j, M.Asks → Θ → X j) {p : J → ℝ}

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype J] in
variable {E} in
/-- Equilibrium prices exceed costs by at least the margin `κ`. -/
lemma margin_le_of_mem_W {θ' : Θ} (h : p ∈ E.W θ') (j : J) : M.k j + M.κ ≤ p j :=
  (E.margin_le_c j (M.uni p) θ').trans (h.2 j).le

omit [Fintype J] in
/-- **Nash equilibrium under a mixture.** In period `t` the Boolean draw selects `θ t` if true and
`θ' t` if false. No good is in excess supply at `p` in `θ t`, and `p` is a competitive equilibrium
in `θ' t`. Suppose the probability of a true draw after each positive-probability prefix of draws
is at most `r`, with `r V_j ≤ κ` for each good `j`. Then always asking `p` is a Nash equilibrium,
even when sellers observe turnaways. -/
theorem isNash_mix [Finite J] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ]
    {r : ℝ} (hrV : ∀ j, r * (M.good j).V ≤ M.κ) (hμ : IsRare μ r) (hp : p ∈ M.A) {θ θ' : ℕ → Θ}
    (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) (hθ' : ∀ t, p ∈ E.W (θ' t)) :
    E.IsNash ownC measurable_ownC sig (μ.map (mix θ θ')) β (constRules p hp)
      fun _ _ ↦ M.constAsks p hp := by
  cases nonempty_fintype J
  have hmeas : ∀ j t, AEMeasurable
      (fun ω ↦ E.truth j (sig j) (fun _ ↦ M.constAsks p hp) ω t) (μ.map (mix θ θ')) := fun j t ↦
    aemeasurable_map_mix (fun s ↦ ((M.constAsks p hp).posted, E.v j (M.constAsks p hp).posted s,
      sig j (M.constAsks p hp) s)) t
  refine ⟨hmeas, Eventually.of_forall fun ω t j ↦ Eventually.of_forall fun i ↦ rfl, fun j ↦
    Eventually.of_forall fun i ↦ ?_⟩
  have h1 : E.belief sig (μ.map (mix θ θ')) (fun _ _ ↦ M.constAsks p hp) j =
      μ.map (mix (E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ)
        (E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ')) := by
    unfold belief
    rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.2 (hmeas j))
      measurable_mix.aemeasurable]
    congr 1
    funext b t
    cases h : b t
    · rw [mix_of_false h]; simp only [Function.comp_apply, truth, mix_of_false h]
    · rw [mix_of_true h]; simp only [Function.comp_apply, truth, mix_of_true h]
  rw [h1]
  refine isOptimal_mix hβ0 hβ1 ((hrV j).trans (by linarith [margin_le_of_mem_W (hθ' 0) j])) hμ hp
    (fun t ↦ Market.posted_constAsks hp) (fun t ↦ Market.posted_constAsks hp) (fun t ↦ ?_) fun t ↦
      ?_
  · change p j ≤ E.c j (M.constAsks p hp).posted (θ t)
    rw [Market.posted_constAsks]; exact (E.Z_nonneg_iff hp).1 (hZ t j)
  · change E.c j (M.constAsks p hp).posted (θ' t) = p j
    rw [Market.posted_constAsks]; exact (hθ' t).2 j

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma Γ_constAsks (hp : p ∈ M.A) {θ : Θ} (hZ : ∀ j, 0 ≤ E.Z j p θ) :
    E.Γ (M.constAsks p hp).posted θ = ∑ j, (E.cu p θ j - p j) := by
  rw [Market.posted_constAsks, E.Γ_uni hp]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((E.Z_nonneg_iff hp).1 (hZ j)))]

/-- **A common prior supporting every finite prefix.** Suppose `p` is a competitive equilibrium in
`θ'` and no good is ever in excess supply at `p` along `θ`. There is a common prior under which
always asking `p` is a Nash equilibrium for every `β ∈ [0,1)`. The first `T` states of `θ` have
probability at least `(κ / (V + κ)) ^ T`. Along `θ` each seller's surprise grows at most linearly
and the period-`t` pricing error is `∑_j (c_j(p, θ t) - p_j)`.

Almost surely the path follows `θ` up to a finite date and is constant at `θ'` thereafter. If
`θ t ≠ θ'` infinitely often, the path `θ` has probability zero. -/
theorem exists_commonPrior_shortage [Nonempty J] {θ' : Θ} (hθ' : p ∈ E.W θ') {θ : ℕ → Θ}
    (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) :
    ∃ Λ : Measure (ℕ → Θ), IsProbabilityMeasure Λ ∧
      (∀ β, 0 ≤ β → β < 1 → E.IsNash ownC measurable_ownC sig Λ β (constRules p hθ'.1)
        fun _ _ ↦ M.constAsks p hθ'.1) ∧
      (∀ T, (M.κ / (M.V + M.κ)) ^ T ≤ Λ.real {ω | ∀ t < T, ω t = θ t}) ∧
      (∀ j i T, (M.view ownC measurable_ownC j).surprise
        (E.belief sig Λ (fun _ _ ↦ M.constAsks p hθ'.1) j) (constRules p hθ'.1 j i)
        (E.truth j (sig j) (fun _ ↦ M.constAsks p hθ'.1) θ) T ≤
          ENNReal.ofReal (T * Real.log (1 + M.V / M.κ))) ∧
      (∀ t, E.Γ (M.constAsks p hθ'.1).posted (θ t) = ∑ j, (E.cu p (θ t) j - p j)) ∧
      ((∃ᶠ t in atTop, θ t ≠ θ') → Λ {θ} = 0) ∧
      ∀ᵐ ω ∂Λ, ∃ N, ∀ t, ω t = if t < N then θ t else θ' := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hVκ : 0 < M.V + M.κ := add_pos_of_nonneg_of_pos M.V_nonneg M.κ_pos
  have hr0 : 0 < M.κ / (M.V + M.κ) := div_pos M.κ_pos hVκ
  set r : unitInterval := ⟨M.κ / (M.V + M.κ), hr0.le,
    (div_le_one hVκ).2 (by linarith [M.V_nonneg])⟩ with hr
  have hrval : (r : ℝ) = M.κ / (M.V + M.κ) := rfl
  have hr1 : r < 1 := by
    rw [← Subtype.coe_lt_coe, hrval]
    exact (div_lt_one hVκ).2 (by linarith [M.V_pos j₀])
  have hrV : ∀ j, (r : ℝ) * (M.good j).V ≤ M.κ := fun j ↦ by
    rw [hrval, div_mul_eq_mul_div, div_le_iff₀ hVκ]
    exact mul_le_mul_of_nonneg_left ((M.V_le j).trans (by linarith [M.κ_pos])) M.κ_pos.le
  have hμ : IsProbabilityMeasure ((geom r).map upTo) :=
    (Measure.isProbabilityMeasure_map_iff measurable_upTo.aemeasurable).2 inferInstance
  have hΛ : IsProbabilityMeasure (((geom r).map upTo).map (mix θ fun _ ↦ θ')) :=
    (Measure.isProbabilityMeasure_map_iff measurable_mix.aemeasurable).2 inferInstance
  have hnash : ∀ β, 0 ≤ β → β < 1 → E.IsNash ownC measurable_ownC sig
      (((geom r).map upTo).map (mix θ fun _ ↦ θ')) β (constRules p hθ'.1)
        fun _ _ ↦ M.constAsks p hθ'.1 := fun β hβ0 hβ1 ↦
    E.isNash_mix sig hβ0 hβ1 hrV (isRare_upTo hr1) hθ'.1 hZ fun _ ↦ hθ'
  -- the sequence of economies if the shortage ends in period `n`
  let f : ℕ → ℕ → Θ := mix θ (fun _ ↦ θ') ∘ upTo
  have hf : Measurable f := measurable_of_countable _
  have hfval : ∀ n t, f n t = if t < n then θ t else θ' := fun n t ↦ by
    split_ifs with h
    · exact mix_of_true (upTo_of_lt h)
    · exact mix_of_false (u := θ) (w := fun _ ↦ θ') (upTo_of_le (not_lt.1 h))
  have hΛf : ((geom r).map upTo).map (mix θ fun _ ↦ θ') = (geom r).map f :=
    Measure.map_map measurable_mix measurable_upTo
  have hprefix : ∀ T, (M.κ / (M.V + M.κ)) ^ T ≤
      (((geom r).map upTo).map (mix θ fun _ ↦ θ')).real {ω | ∀ t < T, ω t = θ t} := fun T ↦ by
    rw [hΛf]
    have := hΛf ▸ hΛ
    calc (M.κ / (M.V + M.κ)) ^ T = (geom r).real (Ici T) := (geom_Ici hr1 T).symm
      _ ≤ (geom r).real (f ⁻¹' {ω | ∀ t < T, ω t = θ t}) :=
          measureReal_mono fun n hn t ht ↦ (hfval n t).trans (ite_eq_left (ht.trans_le hn))
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable _)
  refine ⟨_, hΛ, hnash, hprefix, fun j i T ↦ ?_, fun t ↦ E.Γ_constAsks hθ'.1 (hZ t),
    fun hinf ↦ ?_, ?_⟩
  · have hN := hnash 0 le_rfl one_pos
    have := hN.isProbabilityMeasure_belief j
    have h1 : (M.κ / (M.V + M.κ)) ^ T ≤
        (E.belief sig (((geom r).map upTo).map (mix θ fun _ ↦ θ')) (fun _ _ ↦
          M.constAsks p hθ'.1) j).real
        ((M.view ownC measurable_ownC j).event (constRules p hθ'.1 j i)
          ((M.view ownC measurable_ownC j).hist (constRules p hθ'.1 j i)
            (E.truth j (sig j) (fun _ ↦ M.constAsks p hθ'.1) θ) T)) := by
      refine (hprefix T).trans (ENNReal.toReal_mono (measure_ne_top _ _)
        ((measure_mono fun ω hω ↦ ?_).trans (Measure.le_map_apply (hN.aemeasurable_truth j) _)))
      change (M.view ownC measurable_ownC j).hist _ _ _ = _
      rw [View.length_hist]
      exact Market.view_hist_congr _ fun s hs ↦ by simp only [truth, hω s hs]
    refine (View.surprise_le_log_alike _ (pow_pos hr0 T) T h1).trans (le_of_eq ?_)
    rw [one_div, ← inv_pow, Real.log_pow, inv_div, add_div, div_self M.κ_pos.ne', add_comm (_ / _)]
  · rw [hΛf, Measure.map_apply hf (measurableSet_singleton θ)]
    have h1 : f ⁻¹' {θ} = ∅ := by
      ext n
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨t, ht, h2⟩ := frequently_atTop.1 hinf n
      exact h2 (by rw [← congrFun h t, hfval, ite_eq_right (not_lt.2 ht)])
    rw [h1, measure_empty]
  · rw [hΛf]
    have h1 : (range f).Countable := countable_range f
    filter_upwards [(ae_map_iff hf.aemeasurable h1.measurableSet).2
      (Eventually.of_forall fun n ↦ mem_range_self n)] with ω hω
    obtain ⟨n, rfl⟩ := hω
    exact ⟨n, hfval n⟩

/-- **Independent draws and recurrence.** Let `p` be a competitive equilibrium in `θ'` and suppose
no good is in excess supply at `p` in any `θ t`. The construction independently selects the `θ t`
branch with probability `r = κ / (V + κ)` and the `θ'` branch otherwise. If the states coincide,
the realised state equals `θ t` with probability one.

Always asking `p` is a Nash equilibrium for every `β ∈ [0,1)`. Almost surely the realised state
equals `θ t` infinitely often. The expected pricing error at `t` is `r` times the pricing error
`∑_j (c_j(p, θ t) - p_j)` in `θ t`. This sum need not be strictly positive or constant over time.
-/
theorem exists_commonPrior_recurring_shortage {θ' : Θ} (hθ' : p ∈ E.W θ') {θ : ℕ → Θ}
    (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) :
    ∃ Λ : Measure (ℕ → Θ), IsProbabilityMeasure Λ ∧
      (∀ β, 0 ≤ β → β < 1 → E.IsNash ownC measurable_ownC sig Λ β (constRules p hθ'.1)
        fun _ _ ↦ M.constAsks p hθ'.1) ∧
      (∀ᵐ ω ∂Λ, ∃ᶠ t in atTop, ω t = θ t) ∧
      (∀ t, E.Γ (M.constAsks p hθ'.1).posted (θ t) = ∑ j, (E.cu p (θ t) j - p j)) ∧
      ∀ t, ∫ ω, E.Γ (M.constAsks p hθ'.1).posted (ω t) ∂Λ =
        M.κ / (M.V + M.κ) * ∑ j, (E.cu p (θ t) j - p j) := by
  have hVκ : 0 < M.V + M.κ := add_pos_of_nonneg_of_pos M.V_nonneg M.κ_pos
  have hr0 : 0 < M.κ / (M.V + M.κ) := div_pos M.κ_pos hVκ
  set r : unitInterval := ⟨M.κ / (M.V + M.κ), hr0.le,
    (div_le_one hVκ).2 (by linarith [M.V_nonneg])⟩ with hr
  have hrval : (r : ℝ) = M.κ / (M.V + M.κ) := rfl
  have hrV : ∀ j, (r : ℝ) * (M.good j).V ≤ M.κ := fun j ↦ by
    rw [hrval, div_mul_eq_mul_div, div_le_iff₀ hVκ]
    exact mul_le_mul_of_nonneg_left ((M.V_le j).trans (by linarith [M.κ_pos])) M.κ_pos.le
  have hmix : AEMeasurable (mix θ fun _ ↦ θ') (coins r) := measurable_mix.aemeasurable
  refine ⟨(coins r).map (mix θ fun _ ↦ θ'),
    (Measure.isProbabilityMeasure_map_iff hmix).2 inferInstance, fun β hβ0 hβ1 ↦
      E.isNash_mix sig hβ0 hβ1 hrV isRare_coins hθ'.1 hZ fun _ ↦ hθ', ?_,
    fun t ↦ E.Γ_constAsks hθ'.1 (hZ t), fun t ↦ ?_⟩
  · have h1 : MeasurableSet {ω : ℕ → Θ | ∃ᶠ t in atTop, ω t = θ t} := by
      have : {ω : ℕ → Θ | ∃ᶠ t in atTop, ω t = θ t} =
          limsup (fun t ↦ {ω : ℕ → Θ | ω t = θ t}) atTop := by
        ext ω; rw [mem_limsup_iff_frequently_mem]; rfl
      rw [this]
      exact MeasurableSet.measurableSet_limsup fun t ↦
        measurable_pi_apply (X := fun _ : ℕ ↦ Θ) t (measurableSet_singleton (θ t))
    refine (ae_map_iff hmix h1).2 ?_
    filter_upwards [coins_frequently (r := r) (by rw [← Subtype.coe_lt_coe]; exact hr0)] with b hb
    exact hb.mono fun t ht ↦ mix_of_true ht
  · rw [integral_map hmix (aemeasurable_map_mix (fun s ↦ E.Γ (M.constAsks p hθ'.1).posted s)
      t).aestronglyMeasurable]
    have h2 : ∀ b : ℕ → Bool, E.Γ (M.constAsks p hθ'.1).posted (mix θ (fun _ ↦ θ') b t) =
        {b : ℕ → Bool | b t = true}.indicator (fun _ ↦ ∑ j, (E.cu p (θ t) j - p j)) b := fun b ↦ by
      cases h : b t
      · rw [mix_of_false h, indicator_of_notMem (by simp [h]), Market.posted_constAsks,
          E.Γ_uni hθ'.1]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [show E.cu p θ' j = p j from hθ'.2 j, sub_self, abs_zero]
      · rw [mix_of_true h, indicator_of_mem (show b ∈ {b : ℕ → Bool | b t = true} from h),
          E.Γ_constAsks hθ'.1 (hZ t)]
    simp only [h2]
    rw [integral_indicator (measurableSet_true t), setIntegral_const, coins_true, smul_eq_mul]

/-! ### Adding an economy -/

section Adjoin

omit [Fintype J] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

/-- The family of economies `E`, together with one more economy `none`, in which the price `p`
clears all markets. -/
def adjoin (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j) : Economy M (Option Θ) where
  v j P o := o.elim (clearingAt M hp hpκ j) (E.v j P)

variable {hp : p ∈ M.A} {hpκ : ∀ j, M.k j + M.κ ≤ p j}

@[simp] lemma adjoin_v_some (j : J) (P : M.Posted) (θ : Θ) : (E.adjoin hp hpκ).v j P (some θ) =
    E.v j P θ := rfl

/-- In the economy that has been added, `p` is a competitive equilibrium. -/
lemma mem_W_adjoin_none : p ∈ (E.adjoin hp hpκ).W none := by
  refine ⟨hp, fun j ↦ ?_⟩
  change (clearingAt M hp hpκ j).clearing = p j
  exact DemandCurve.linear_one

end Adjoin

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- **Adding a clearing state.** Given feasible `p` with `p j ≥ k j + κ` for every good `j`, add a
state in which `p` is a competitive equilibrium. Take a sequence of original states in which no
good is ever in excess supply at `p`. There is a common prior under which always asking `p` is a
Nash equilibrium for every `β ∈ [0,1)`. Each finite prefix of the sequence has positive
probability, but the sequence itself has probability zero. Almost surely the economy eventually
switches permanently to the added state. -/
theorem exists_commonPrior_shortage_adjoin [Nonempty J] [MeasurableSpace (Option Θ)]
    [MeasurableSingletonClass (Option Θ)] (sig : ∀ j, M.Asks → Option Θ → X j) (hp : p ∈ M.A)
    (hpκ : ∀ j, M.k j + M.κ ≤ p j) {θ : ℕ → Θ} (hZ : ∀ t j, 0 ≤ E.Z j p (θ t)) :
    ∃ Λ : Measure (ℕ → Option Θ), IsProbabilityMeasure Λ ∧
      (∀ β, 0 ≤ β → β < 1 → (E.adjoin hp hpκ).IsNash ownC measurable_ownC sig Λ β (constRules p hp)
        fun _ _ ↦ M.constAsks p hp) ∧
      (∀ T, (M.κ / (M.V + M.κ)) ^ T ≤ Λ.real {ω | ∀ t < T, ω t = some (θ t)}) ∧
      (∀ t, (E.adjoin hp hpκ).Γ (M.constAsks p hp).posted (some (θ t)) = ∑ j,
        (E.cu p (θ t) j - p j)) ∧
      (Λ {fun t ↦ some (θ t)} = 0) ∧
      ∀ᵐ ω ∂Λ, ∃ N, ∀ t, ω t = if t < N then some (θ t) else none := by
  obtain ⟨Λ, h1, h2, h3, -, h5, h6, h7⟩ := (E.adjoin hp hpκ).exists_commonPrior_shortage sig
    (E.mem_W_adjoin_none (hp := hp) (hpκ := hpκ)) (θ := fun t ↦ some (θ t)) hZ
  exact ⟨Λ, h1, h2, h3, h5, h6 (Eventually.of_forall fun t ↦ Option.some_ne_none _).frequently, h7⟩

end Economy

end PostedPrices
