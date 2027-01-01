/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Prediction.CoarseInformation
public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import PostedPrices.Shocks.Bound

/-!
# Pricing errors and entropy

This file proves equation (18) of the paper (Section 4.4). In a Nash equilibrium, beliefs are
correct. So the expected surprise of a firm before date `T` is the Shannon entropy of what it has
seen by then, and Theorem 3(ii) becomes

  `E ∑_{t<T} Γ(P^t, θ_t) ≤ K ∑_j ∫ H(h_i^T) di`.

The bound `K J ln N` of `CompetitiveEquilibriumStability.Prediction.CoarseInformation` for Nash
equilibria and that of Theorem 6(i) follow, since entropy is at most the logarithm of the number of
values, and since the path of the economy determines what firms see. If the economy is drawn once,
the result is the expected value of the bound in Corollary 2(iii). The corollary itself says more,
since it holds for every economy of positive probability.

## Entropy

* `entropy μ h`: the entropy of the random variable `h`, as the expected value of `ln (1 / p)`,
  where `p` is the probability of the value of `h` that occurs. It is infinite if `h` has a diffuse
  part;
* `entropy_eq_tsum`: the usual formula `∑_c -p_c ln p_c`, if `h` takes countably many values;
* `entropy_le_of_determines`, `entropy_le_log_card`: entropy goes down if information is lost, and
  it is at most the logarithm of the number of values.

## Pricing errors

* `Economy.IsNashAlong.lintegral_surprise`: expected surprise is entropy;
* `Economy.IsNashAlong.lintegral_sum_Γ_le_entropy`: the bound above, for pricing rules that are
  jointly measurable in the firm and the history. There is no assumption on the number of economies
  or histories;
* `Economy.lintegral_sum_Γ_le_entropy`: the same if beliefs give every event at least `ε` times its
  actual probability, with an additional term `K J ln (1/ε)`;
* `Economy.lintegral_sum_Γ_le_entropy_of_determines`: if a random variable `s` determines what firms
  see, the bound `K J (H(s) + ln (1/ε))`, without joint measurability;
* `Economy.lintegral_tsum_Γ_le_entropy`, `Economy.IsNashAlong.lintegral_tsum_Γ_le_of_permanent`:
  bounds for all periods. If the economy is drawn once, the bound is `K J H(θ)`, the average of that
  in Corollary 2(iii);
* `Economy.IsNashAlong.tendsto_average_of_entropy`: if entropy grows more slowly than time, the
  average expected pricing error goes to zero;
* `Economy.IsNashAlong.lintegral_sum_Γ_le_log_card`, `Economy.IsNashAlong.lintegral_sum_Γ_le_chain`:
  the bound `K J ln N` and that of Theorem 6(i) follow.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Entropy -/

/-- The surprise `ln (1 / p)` of an event of probability `p`. It is infinite if `p = 0`. -/
def logInv (p : ℝ≥0∞) : ℝ≥0∞ := if p = 0 then ⊤ else ENNReal.ofReal (Real.log (1 / p.toReal))

@[simp] lemma logInv_zero : logInv 0 = ⊤ := ite_eq_left rfl

lemma logInv_of_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) : logInv p = ENNReal.ofReal
    (Real.log (1 / p.toReal)) :=
  ite_eq_right hp

lemma antitone_logInv : Antitone logInv := by
  intro p q hpq
  rcases eq_or_ne p 0 with rfl | hp
  · rw [logInv_zero]; exact le_top
  have hq : q ≠ 0 := fun h ↦ hp (le_antisymm (h ▸ hpq) zero_le)
  rw [logInv_of_ne_zero hp, logInv_of_ne_zero hq]
  rcases eq_or_ne q ⊤ with rfl | hq'
  · simp
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq' hpq)
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (one_div_pos.2 (ENNReal.toReal_pos hq hq'))
    (one_div_le_one_div_of_le hp' (ENNReal.toReal_mono hq' hpq)))

lemma measurable_logInv : Measurable logInv := antitone_logInv.measurable

/-- If a probability is multiplied by `ε`, surprise goes up by at most `ln (1/ε)`. -/
lemma logInv_mul_le {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    logInv (ENNReal.ofReal ε * p) ≤ logInv p + ENNReal.ofReal (Real.log (1 / ε)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [logInv_of_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' hp0), logInv_of_ne_zero hp0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
  refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
  congr 1
  rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
    Real.log_mul hε.ne' hp'.ne']
  ring

section Entropy

variable {Ω A ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Shannon entropy (in nats) of a random variable `h`: the expected value of `ln (1 / p)`,
where `p` is the probability of the value of `h` that occurs. -/
def entropy (μ : Measure Ω) (h : Ω → A) : ℝ≥0∞ := ∫⁻ ω, logInv (μ (h ⁻¹' {h ω})) ∂μ

/-- **The usual formula.** If `h` takes countably many values, its entropy is `∑_c -p_c ln p_c`,
where `p_c` is the probability of the value `c`. -/
theorem entropy_eq_tsum [IsProbabilityMeasure μ] {h : Ω → A} (hm : ∀ c, MeasurableSet (h ⁻¹' {c}))
    {C : Set A}
    (hC : C.Countable) (hhC : ∀ᵐ ω ∂μ, h ω ∈ C) :
    entropy μ h = ∑' c, ENNReal.ofReal (Real.negMulLog (μ.real (h ⁻¹' {c}))) := by
  have h1 : ∀ᵐ ω ∂μ, ω ∈ ⋃ c ∈ C, h ⁻¹' {c} := hhC.mono fun ω hω ↦ by simpa using hω
  have hdisj : C.PairwiseDisjoint fun c ↦ h ⁻¹' {c} := fun c _ c' _ hcc' ↦
    Disjoint.preimage h (disjoint_singleton.2 hcc')
  have hterm : ∀ c, ∫⁻ ω in h ⁻¹' {c}, logInv (μ (h ⁻¹' {h ω})) ∂μ =
      ENNReal.ofReal (Real.negMulLog (μ.real (h ⁻¹' {c}))) := fun c ↦ by
    have h2 : ∫⁻ ω in h ⁻¹' {c}, logInv (μ (h ⁻¹' {h ω})) ∂μ =
        ∫⁻ _ in h ⁻¹' {c}, logInv (μ (h ⁻¹' {c})) ∂μ :=
      setLIntegral_congr_fun (hm c) fun ω hω ↦ by simp only [show h ω = c from hω]
    rw [h2, setLIntegral_const]
    rcases eq_or_ne (μ (h ⁻¹' {c})) 0 with h0 | h0
    · simp [h0, measureReal_def]
    · rw [logInv_of_ne_zero h0, Real.negMulLog, one_div, Real.log_inv, neg_mul, ← mul_neg,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _), mul_comm]
      rfl
  have h4 : entropy μ h = ∫⁻ ω in ⋃ c ∈ C, h ⁻¹' {c}, logInv (μ (h ⁻¹' {h ω})) ∂μ := by
    rw [Measure.restrict_eq_self_of_ae_mem h1]; rfl
  rw [h4, lintegral_biUnion hC (fun c _ ↦ hm c) hdisj]
  simp only [hterm]
  refine tsum_subtype_eq_of_support_subset (f := fun c ↦
    ENNReal.ofReal (Real.negMulLog (μ.real (h ⁻¹' {c})))) fun c hc ↦ ?_
  by_contra hcC
  refine hc ?_
  have h5 : h ⁻¹' {c} ⊆ {ω | h ω ∉ C} := fun ω hω hωC ↦ hcC ((show h ω = c from hω) ▸ hωC)
  have h3 : μ (h ⁻¹' {c}) = 0 := measure_mono_null h5 (ae_iff.1 hhC)
  simp [measureReal_def, h3]

/-- **Losing information lowers entropy.** If `s` determines `h` almost surely, the entropy of `h`
is at most that of `s`. -/
theorem entropy_le_of_determines {h : Ω → A} {s : Ω → ι} {R : Set Ω} (hR : ∀ᵐ ω ∂μ, ω ∈ R)
    (hsee : ∀ ω ∈ R, ∀ ω' ∈ R, s ω' = s ω → h ω' = h ω) : entropy μ h ≤ entropy μ s := by
  refine lintegral_mono_ae ?_
  filter_upwards [hR] with ω hω
  exact antitone_logInv (measure_mono_ae (hR.mono fun ω' hω' h1 ↦ hsee ω hω ω' hω' h1))

/-- The entropy of a random variable with `N` values is at most `ln N`. -/
theorem entropy_le_log_card [IsProbabilityMeasure μ] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {s : Ω → ι} (hs : Measurable s) :
    entropy μ s ≤ ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  refine le_trans (le_of_eq ?_) (lintegral_neg_log_le μ hs)
  refine lintegral_congr_ae ?_
  filter_upwards [Economy.ae_ne_zero_of_countable (μ := μ) s] with ω hω
  exact logInv_of_ne_zero hω

/-- The entropy of the first `T + 1` economies of the Markov chain of Section 5 is at most
`ln |Θ| + T α (1 + ln ((|Θ| - 1) / α))`. -/
theorem ShockRates.IsChain.entropy_pre_le {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {R : ShockRates Θ} {α : ℝ}
    {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] (h : R.IsChain α Λ) (h0 : 0 < α)
    (h1 : α ≤ 1) (T : ℕ) :
    entropy Λ (pre (Θ := Θ) (T + 1)) ≤
      ENNReal.ofReal (Real.log (Fintype.card Θ) + T * ShockRates.entropyBound Θ α) := by
  have hfib : ∀ θ : ℕ → Θ, pre (T + 1) ⁻¹' {pre (T + 1) θ} = {ω | ∀ s < T + 1, ω s = θ s} :=
    fun θ ↦ by
    ext ω; exact pre_eq_iff
  have h2 : entropy Λ (pre (Θ := Θ) (T + 1)) =
      ∫⁻ θ, ENNReal.ofReal (-Real.log (ShockRates.pathProb Λ (T + 1) θ)) ∂Λ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Economy.ae_ne_zero_of_countable (μ := Λ) (pre (Θ := Θ) (T + 1))] with θ hθ
    rw [logInv_of_ne_zero hθ, hfib, one_div, Real.log_inv]
    rfl
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal (ShockRates.integrable_log_pathProb (T + 1))]
  · exact ENNReal.ofReal_le_ofReal (h.integral_log_path_le h0 h1 T)
  · filter_upwards [ShockRates.ae_pathProb_pos Λ (T + 1)] with θ hθ
    exact neg_nonneg.2 (Real.log_nonpos hθ.le measureReal_le_one)

end Entropy

/-! ### Joint measurability -/

/-- Equality of points of a product is a measurable event if this is so in both factors. -/
instance measurableEq_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableEq A]
    [MeasurableEq B] : MeasurableEq (A × B) := by
  constructor
  have : diagonal (A × B) = {x : (A × B) × (A × B) | x.1.1 = x.2.1} ∩ {x | x.1.2 = x.2.2} := by
    ext x; simp [Prod.ext_iff]
  rw [this]
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd)).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

/-- Equality of points of a countable product is a measurable event if this is so in every
factor. -/
instance measurableEq_pi {I : Type*} [Countable I] {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableEq (A i)] : MeasurableEq (∀ i, A i) := by
  constructor
  have : diagonal (∀ i, A i) = ⋂ i, {x : (∀ i, A i) × (∀ i, A i) | x.1 i = x.2 i} := by
    ext x; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

section Joint

variable {J : Type*} {M : Market J} {j : J} {Y : Type*} [MeasurableSpace Y]
  {φ : Firm → PricingRule (M.good j) (M.Obs Y (ℝ × ℝ))}

/-- With jointly measurable rules, histories are jointly measurable in market conditions and
firms. -/
lemma JointlyMeasurable.histMeas (hφ : JointlyMeasurable φ) (t : ℕ) :
    HistMeas t fun x : (ℕ → M.Cond j Y) × Firm ↦ (M.view ownC measurable_ownC j).hist
      (φ x.2) x.1 t := by
  have h1 : ∀ {n : ℕ} {H : (ℕ → M.Cond j Y) × Firm → List (ℝ × M.Obs Y (ℝ × ℝ))}, HistMeas n H →
      Measurable fun x ↦ φ x.2 (H x) := by
    rintro n H ⟨G, hG, hGH⟩
    simp only [hGH]
    exact (hφ n).comp (measurable_snd.prodMk hG)
  induction t with
  | zero => exact ⟨fun _ ↦ Fin.elim0, measurable_const, fun _ ↦ by simp⟩
  | succ t ih =>
    simp only [View.hist_succ]
    exact ih.cons ((h1 ih).prodMk (((M.view ownC measurable_ownC j).measurable_see t).comp
      ((h1 ih).prodMk measurable_fst)))

/-- The probability of what a firm has seen is jointly measurable in market conditions and firms. -/
lemma JointlyMeasurable.measurable_event [Countable J] [MeasurableEq Y] (hφ : JointlyMeasurable φ)
    (μ : Measure (ℕ → M.Cond j Y)) [SFinite μ] (T : ℕ) :
    Measurable fun x : (ℕ → M.Cond j Y) × Firm ↦ μ ((M.view ownC measurable_ownC j).event (φ x.2)
      ((M.view ownC measurable_ownC j).hist (φ x.2) x.1 T)) := by
  obtain ⟨G, hG, hGH⟩ := hφ.histMeas (M := M) T
  have : ∀ l, MeasurableEq (PostedPrice (M.good l)) := fun l ↦ inferInstance
  have : MeasurableEq M.Posted := measurableEq_pi
  have : MeasurableEq (M.Obs Y (ℝ × ℝ)) := measurableEq_prod
  have : MeasurableEq (Fin T → ℝ × M.Obs Y (ℝ × ℝ)) := measurableEq_pi
  beta_reduce at hGH
  have hS : MeasurableSet {y : ((ℕ → M.Cond j Y) × Firm) × (ℕ → M.Cond j Y) |
      G (y.2, y.1.2) = G y.1} :=
    measurableSet_eq_fun (hG.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      (hG.comp measurable_fst)
  convert measurable_measure_prodMk_left (ν := μ) hS using 3 with x
  ext ω
  change (M.view ownC measurable_ownC j).hist _ _ _ = _ ↔ G (ω, x.2) = G x
  rw [View.length_hist, hGH (ω, x.2), hGH x]
  exact List.ofFn_injective.eq_iff

end Joint

/-! ### Pricing errors -/

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [MeasurableSpace Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {β : ℝ} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

variable (E sig φ a) in
omit [Fintype J] [MeasurableSpace Θ] in
/-- The map from a state path to seller `i`'s history in market `j` before date `T`. -/
def historyOf (j : J) (i : Firm) (T : ℕ) (θ : ℕ → Θ) : List (ℝ × M.Obs (X j) (ℝ × ℝ)) :=
  (M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T

omit [Fintype J] [IsProbabilityMeasure Λ] in
/-- The actual probability of what a firm sees. -/
lemma belief_event [Countable J] [∀ j, MeasurableSingletonClass (X j)] {j : J}
    (hae : AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ) (i : Firm) (T : ℕ) (θ : ℕ → Θ) :
    E.belief sig Λ a j ((M.view ownC measurable_ownC j).event (φ j i)
      ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T)) =
      Λ (E.historyOf sig φ a j i T ⁻¹' {E.historyOf sig φ a j i T θ}) := by
  rw [belief, Measure.map_apply_of_aemeasurable hae (View.measurableSet_event _ _)]
  congr 1
  ext θ'
  change (M.view ownC measurable_ownC j).hist _ _ _ = _ ↔ _
  rw [View.length_hist]
  rfl

/-- **Pricing errors and the entropy of what firms see.** Let economies be drawn from an arbitrary
distribution `Λ`, let firms use optimal, jointly measurable rules, and let the beliefs of
firms give every event at least `ε` times its actual probability. Then the expected pricing error
adds up to at most `K (∑_j ∫ H(h_i^T) di + J ln (1/ε))` over the first `T` periods. -/
theorem lintegral_sum_Γ_le_entropy [∀ j, MeasurableEq (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    (hφ : ∀ j, JointlyMeasurable (φ j)) (T : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * ((∑ j, ∫⁻ i, entropy Λ (E.historyOf sig φ a j i T)) +
        Fintype.card J * ENNReal.ofReal (Real.log (1 / ε))) := by
  have : ∀ j, IsProbabilityMeasure (E.belief sig Λ a j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hae j)).2 inferInstance
  -- the surprise of a firm with correct beliefs
  let F : ∀ j, (ℕ → Θ) → Firm → ℝ≥0∞ := fun j θ i ↦
    logInv (E.belief sig Λ a j ((M.view ownC measurable_ownC j).event (φ j i)
      ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T)))
  have hF : ∀ j, AEMeasurable (Function.uncurry (F j)) (Λ.prod volume) := fun j ↦ by
    have h1 := measurable_logInv.comp ((hφ j).measurable_event (E.belief sig Λ a j) T)
    have h2 : AEMeasurable (fun x : (ℕ → Θ) × Firm ↦ (E.truth j (sig j) (a x.1) x.1, x.2))
        (Λ.prod volume) :=
      ((hae j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable
    exact h1.comp_aemeasurable h2
  have hFH : ∀ j i, ∫⁻ θ, F j θ i ∂Λ = entropy Λ (E.historyOf sig φ a j i T) := fun j i ↦
    lintegral_congr fun θ ↦ by simp only [F, belief_event (hae j) i T θ]
  have key : ∀ᵐ θ ∂Λ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) * ((∑ j, ∫⁻ i, F j θ i) +
        Fintype.card J * ENNReal.ofReal (Real.log (1 / ε))) := by
    filter_upwards [hfol] with θ hfol
    refine (sum_Γ_le hβ0 hβ1 hfol hopt T).trans (mul_le_mul_right ?_ _)
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc _ ≤ ∫⁻ i, (F j θ i + ENNReal.ofReal (Real.log (1 / ε))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ j] with i hi
          exact (antitone_logInv (hi _)).trans (logInv_mul_le hε (measure_ne_top _ _))
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono_ae key).trans (le_of_eq ?_)
  have hsum : ∫⁻ θ, (∑ j, ∫⁻ i, F j θ i) ∂Λ = ∑ j, ∫⁻ θ, (∫⁻ i, F j θ i) ∂Λ :=
    lintegral_finsetSum' _ fun j _ ↦ (hF j).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one, hsum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_lintegral_swap (hF j)]
  exact lintegral_congr fun i ↦ hFH j i

/-- The bound for a single sequence of economies `θ`: if a random variable `s` determines what firms
see before date `T`, and `p` is the probability of its realised value, the pricing error
adds up to at most `K J (ln (1/p) + ln (1/ε))`. -/
lemma sum_Γ_le_logInv [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {ι : Type*} {s : (ℕ → Θ) → ι} (T : ℕ) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) {θ : ℕ → Θ}
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ) (hθ : θ ∈ R) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) *
        (Fintype.card J * (logInv (Λ (s ⁻¹' {s θ})) + ENNReal.ofReal (Real.log (1 / ε)))) := by
  have : ∀ j, IsProbabilityMeasure (E.belief sig Λ a j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hae j)).2 inferInstance
  refine (sum_Γ_le hβ0 hβ1 hfol hopt T).trans (mul_le_mul_right ?_ _)
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  calc _ ≤ ∫⁻ _ : Firm, (logInv (Λ (s ⁻¹' {s θ})) + ENNReal.ofReal (Real.log (1 / ε))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ j] with i hi
        have h1 :
            Λ (s ⁻¹' {s θ}) ≤ E.belief sig Λ a j ((M.view ownC measurable_ownC j).event (φ j i)
            ((M.view ownC measurable_ownC j).hist (φ j i) (E.truth j (sig j) (a θ) θ) T)) := by
          rw [belief_event (hae j) i T θ]
          exact measure_mono_ae (hR.mono fun θ' hθ' h2 ↦ hsee θ hθ θ' hθ' h2 j i)
        exact (antitone_logInv ((mul_le_mul_right h1 _).trans (hi _))).trans
          (logInv_mul_le hε (measure_ne_top _ _))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

omit [Fintype J] [MeasurableSpace Θ] [∀ j, MeasurableSpace (X j)] in
/-- The expected value of the bound of `Economy.sum_Γ_le_logInv`. -/
lemma lintegral_logInv_add {_ : MeasurableSpace (ℕ → Θ)} {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ]
    {ι : Type*} (s : (ℕ → Θ) → ι) {b c d : ℝ≥0∞} (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    ∫⁻ θ, b * (c * (logInv (Λ (s ⁻¹' {s θ})) + d)) ∂Λ = b * (c * (entropy Λ s + d)) := by
  rw [lintegral_const_mul' _ _ hb, lintegral_const_mul' _ _ hc,
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

/-- **Pricing errors and the entropy of anything that determines what firms see.** Let economies be
drawn from `Λ`, let each firm price optimally, and let the beliefs of firms give every event at
least `ε` times its actual probability. Let `s` be a random variable which determines what firms see
before date `T`. Then the expected pricing error adds up to at most
`K J (H(s) + ln (1/ε))` over the first `T` periods. -/
theorem lintegral_sum_Γ_le_entropy_of_determines [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {ι : Type*} {s : (ℕ → Θ) → ι} (T : ℕ) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) *
        (Fintype.card J * (entropy Λ s + ENNReal.ofReal (Real.log (1 / ε)))) := by
  rw [← lintegral_logInv_add s ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hfol, hR] with θ h1 h2
  exact sum_Γ_le_logInv hβ0 hβ1 hae hopt hε hQ T hR hsee h1 h2

/-- **All periods.** If `s` determines everything that firms ever see, the expected pricing error
adds up to at most `K J (H(s) + ln (1/ε))` over all periods. -/
theorem lintegral_tsum_Γ_le_entropy [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hae : ∀ j, AEMeasurable (fun θ ↦ E.truth j (sig j) (a θ) θ) Λ)
    (hfol : ∀ᵐ θ ∂Λ, E.Follows ownC measurable_ownC sig φ (ae volume) (a θ) θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ j, ∀ᵐ i, ENNReal.ofReal ε • E.belief sig Λ a j ≤ Q j i)
    {ι : Type*} {s : (ℕ → Θ) → ι} {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ T j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) :
    ∫⁻ θ, ∑' t, ENNReal.ofReal (E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) *
        (Fintype.card J * (entropy Λ s + ENNReal.ofReal (Real.log (1 / ε)))) := by
  rw [← lintegral_logInv_add s ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hfol, hR] with θ h1 h2
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ E.Γ_nonneg _ _]
  exact sum_Γ_le_logInv hβ0 hβ1 hae hopt hε hQ T hR
    (fun θ hθ θ' hθ' h3 ↦ hsee θ hθ θ' hθ' h3 T) h1 h2

/-! ### Nash equilibria -/

section Nash

omit [∀ j i, IsProbabilityMeasure (Q j i)]

omit [IsProbabilityMeasure Λ] [Fintype J] in
/-- **Expected surprise is entropy.** In a Nash equilibrium, the expected surprise of a firm before
date `T` is the entropy of what it has seen by then. -/
theorem IsNashAlong.lintegral_surprise [Finite J] [∀ j, MeasurableSingletonClass (X j)]
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (j : J) (i : Firm) (T : ℕ) :
    ∫⁻ θ, (M.view ownC measurable_ownC j).surprise (E.belief sig Λ a j) (φ j i)
      (E.truth j (sig j) (a θ) θ) T ∂Λ = entropy Λ (E.historyOf sig φ a j i T) := by
  cases nonempty_fintype J
  exact lintegral_congr fun θ ↦ congrArg logInv (belief_event (h.aemeasurable_truth j) i T θ)

/-- **Pricing errors and entropy in a Nash equilibrium.** For any common prior on sequences of
economies, the expected pricing error, added up over the first `T` periods, is at most
`K ∑_j ∫ H(h_i^T) di`, where `H(h_i^T)` is the entropy of what firm `i` has seen by date `T`. -/
theorem IsNashAlong.lintegral_sum_Γ_le_entropy [∀ j, MeasurableEq (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hφ : ∀ j, JointlyMeasurable (φ j)) (T : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i, entropy Λ (E.historyOf sig φ a j i T) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have := Economy.lintegral_sum_Γ_le_entropy (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal one_pos
    (fun j ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul]) hφ T
  simpa using this

/-- In a Nash equilibrium, the expected pricing error, added up over the first `T`
periods, is at most `K J H(s)` if `s` determines what firms see before date `T`. -/
theorem IsNashAlong.lintegral_sum_Γ_le_entropy_of_determines [∀ j, MeasurableSingletonClass (X j)]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {ι : Type*}
    {s : (ℕ → Θ) → ι} (T : ℕ) {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * (Fintype.card J * entropy Λ s) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have :=
    Economy.lintegral_sum_Γ_le_entropy_of_determines (Q := fun j _ ↦ E.belief sig Λ a j) hβ0 hβ1
    h.aemeasurable_truth h.follows h.optimal one_pos
    (fun j ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul]) T hR hsee
  simpa using this

omit [IsProbabilityMeasure Λ] in
/-- The bound with the entropies of all firms is at least as good as that with a random variable `s`
that determines what all of them see. -/
theorem sum_lintegral_entropy_history_le {ι : Type*} {s : (ℕ → Θ) → ι} (T : ℕ) {R : Set (ℕ → Θ)}
    (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) :
    ∑ j, ∫⁻ i, entropy Λ (E.historyOf sig φ a j i T) ≤ Fintype.card J * entropy Λ s := by
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  calc _ ≤ ∫⁻ _ : Firm, entropy Λ s := lintegral_mono fun i ↦
        entropy_le_of_determines hR fun θ hθ θ' hθ' h1 ↦ hsee θ hθ θ' hθ' h1 j i
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Learning on average.** In a Nash equilibrium, if the entropy of what firms have seen grows
more slowly than time, the average expected pricing error goes to zero. -/
theorem IsNashAlong.tendsto_average_of_entropy [∀ j, MeasurableEq (X j)] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hφ : ∀ j, JointlyMeasurable (φ j))
    (hslow :
      Tendsto (fun T : ℕ ↦ (∑ j, ∫⁻ i, entropy Λ (E.historyOf sig φ a j i T)) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
      (∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ) / T)
      atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul hslow (Or.inr (ENNReal.ofReal_ne_top (r := M.K β)))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun T ↦
    ?_
  dsimp only
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (h.lintegral_sum_Γ_le_entropy hβ0 hβ1 hφ T) _

/-- **The bound `K J ln N`** of `Economy.IsNashAlong.lintegral_sum_Γ_le` follows from the bound with
entropy. -/
theorem IsNashAlong.lintegral_sum_Γ_le_log_card [∀ j, MeasurableSingletonClass (X j)] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {s : (ℕ → Θ) → ι} (hs : Measurable s) (T : ℕ)
    {R : Set (ℕ → Θ)} (hR : ∀ᵐ θ ∂Λ, θ ∈ R)
    (hsee : ∀ θ ∈ R, ∀ θ' ∈ R, s θ' = s θ → ∀ j i,
      E.historyOf sig φ a j i T θ' = E.historyOf sig φ a j i T θ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * (Fintype.card J * ENNReal.ofReal (Real.log (Fintype.card ι))) := by
  refine (h.lintegral_sum_Γ_le_entropy_of_determines hβ0 hβ1 T hR hsee).trans ?_
  gcongr
  exact entropy_le_log_card hs

/-- **An economy that is drawn once.** Let the economy be drawn once and for all from any
distribution. In a Nash equilibrium, the expected pricing error, added up over all
periods, is at most `K J H(θ)`, where `H(θ)` is the entropy of the economy. This is the expected
value of the bound in Corollary 2(iii). -/
theorem IsNashAlong.lintegral_tsum_Γ_le_of_permanent [∀ j, MeasurableSingletonClass (X j)]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hperm : ∀ᵐ θ ∂Λ, ∀ t, θ t = θ 0) :
    ∫⁻ θ, ∑' t, ENNReal.ofReal (E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * (Fintype.card J * entropy Λ fun θ ↦ θ 0) := by
  have := fun j ↦ h.isProbabilityMeasure_belief j
  have hR : ∀ᵐ θ ∂Λ, θ ∈ E.regularPaths ownC measurable_ownC sig φ a ∩ {θ | ∀ t, θ t = θ 0} := by
    filter_upwards [h.follows, hperm] with θ h1 h2
    exact ⟨h1, h2⟩
  have := Economy.lintegral_tsum_Γ_le_entropy (Q := fun j _ ↦ E.belief sig Λ a j) (s := fun θ ↦ θ 0)
    hβ0 hβ1 h.aemeasurable_truth h.follows h.optimal one_pos
    (fun j ↦ Eventually.of_forall fun _ ↦ by rw [ENNReal.ofReal_one, one_smul]) hR
    fun θ hθ θ' hθ' h1 T j i ↦ Market.view_hist_congr _ fun s _ ↦
      knownAt_truth hsig s j θ' hθ'.1 θ hθ.1 fun r _ ↦ by rw [hθ'.2 r, hθ.2 r]; exact h1
  simpa using this

/-- **The bound of Theorem 6(i)** follows from the bound with entropy: if shocks arrive with
frequency `α`, the expected pricing error adds up to at most
`K J (ln |Θ| + T α (1 + ln ((|Θ| - 1) / α)))` over `T + 1` periods. -/
theorem IsNashAlong.lintegral_sum_Γ_le_chain [∀ j, MeasurableSingletonClass (X j)] [Fintype Θ]
    [DecidableEq Θ] [Nontrivial Θ] [MeasurableSingletonClass Θ] {S : ShockRates Θ} {α : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 < α) (h1 : α ≤ 1) (hΛ : S.IsChain α Λ)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (T : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (∑ t ∈ Finset.range (T + 1), E.Γ (a θ t).posted (θ t)) ∂Λ ≤
      ENNReal.ofReal (M.K β) * (Fintype.card J *
        ENNReal.ofReal
          (Real.log (Fintype.card Θ) + T * (α * (1 + Real.log ((Fintype.card Θ - 1) / α))))) := by
  refine (h.lintegral_sum_Γ_le_entropy_of_determines hβ0 hβ1 (s := pre (Θ := Θ) (T + 1)) (T + 1)
    (R := E.regularPaths ownC measurable_ownC sig φ a) h.follows fun θ hθ θ' hθ' h2 j i ↦
      ?_).trans ?_
  · exact Market.view_hist_congr _ fun s hs ↦
      knownAt_truth hsig s j θ' hθ' θ hθ fun r hr ↦ pre_eq_iff.1 h2 r (by omega)
  · gcongr
    exact hΛ.entropy_pre_le h0 h1 T

end Nash

end Economy

end PostedPrices
