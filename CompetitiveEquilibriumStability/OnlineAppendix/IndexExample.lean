/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
public import CompetitiveEquilibriumStability.OnlineAppendix.IndexConvergence
public import PostedPrices.Models.MeanMarket

/-!
# Index convergence for a map that is not a contraction (Online Appendix OA.7.3)

The goods are the points `j` of `[0, 1]`, the index is the average ask, and the clearing price of
good `j` is `γ_j(s) = 1 + j + θ / 4 + h(s)` with `h(s) = min {1/2, 2 (s - 1)₊}`, where `s` is the
index and the state `θ` in `[0, 1]` is drawn once. Inverse demand has slope `-1`.

* `IndexExample.nextIndex_eq`: the map `𝒯` is `s ↦ 3/2 + θ/4 + h(s)`;
* `IndexExample.two_le_of_lipschitz`: `𝒯` has the slope two on `[1, 5/4]`, so that condition (i) of
  Proposition OA.5 fails;
* `IndexExample.indexRange_first`, `IndexExample.indexRange_second`: the intervals in condition
  (ii). After two steps, only the point `2 + θ/4` is left;
* `IndexExample.ae_tendsto`: prices converge in every Nash equilibrium that satisfies the
  information assumptions, for every prior on states;
* `IndexExample.isNashOver`, `IndexExample.measurablePlay`: such an equilibrium, if `θ` is uniform
  on `[0, 1]`, for every discount factor. Firms of good `j` ask `3/2 + j` in period `0`. The unmet
  demand shows them `θ/4`, and they ask `3/2 + j + θ/4` from then on.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.7.3.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices.IndexExample

/-! ### The economy -/

/-- A continuum of goods with `k = 0`, asks in `[0, 3]`, and `κ = b = B = 1`. -/
def market : Market unitInterval where
  k _ := 0
  abar _ := 3
  κ := 1
  b := 1
  B := 1
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar _ := by norm_num

/-- The function `h(s) = min {1/2, 2 (s - 1)₊}`. -/
def bump (s : ℝ) : ℝ := min (1 / 2) (2 * max (s - 1) 0)

lemma bump_nonneg (s : ℝ) : 0 ≤ bump s :=
  le_min (by norm_num) (mul_nonneg two_pos.le (le_max_right _ _))

lemma bump_le (s : ℝ) : bump s ≤ 1 / 2 := min_le_left _ _

lemma bump_of_le {s : ℝ} (h : 5 / 4 ≤ s) : bump s = 1 / 2 :=
  min_eq_left (by linarith [le_max_left (s - 1) 0])

lemma bump_of_mem {s : ℝ} (h : s ∈ Icc (1 : ℝ) (5 / 4)) : bump s = 2 * (s - 1) := by
  unfold bump
  rw [max_eq_left (by linarith [h.1]), min_eq_right (by linarith [h.2])]

lemma continuous_bump : Continuous bump := by unfold bump; fun_prop

lemma monotone_bump : Monotone bump := fun s s' h ↦
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) two_pos.le)

/-- The clearing price of good `j` in the state `θ` if the index is `s`. -/
def clear (θ j : unitInterval) (s : ℝ) : ℝ := 1 + j + θ / 4 + bump s

lemma clear_mem (θ j : unitInterval) (s : ℝ) : clear θ j s ∈ Icc (market.k j + market.κ)
    (market.abar j) := by
  have h1 := j.2.1; have h2 := j.2.2; have h3 := θ.2.1; have h4 := θ.2.2
  have h5 := bump_nonneg s; have h6 := bump_le s
  constructor
  · change (0 : ℝ) + 1 ≤ 1 + j + θ / 4 + bump s; linarith
  · change 1 + (j : ℝ) + θ / 4 + bump s ≤ 3; linarith

/-- The index is the average ask. -/
abbrev meanAsk (P : market.Posted) : ℝ := Economy.index volume (fun _ y ↦ y) P

/-- The economy with the inverse demand `γ_j(ξ(P)) + 1 - x`. -/
def economy : Economy market unitInterval where
  v j P θ := DemandCurve.linear (clear θ j (meanAsk P)) 1 (clear_mem θ j _) ⟨le_rfl, le_rfl⟩

lemma v_apply (j θ : unitInterval) (P : market.Posted) {x : ℝ} (hx : 0 < x) :
    economy.v j P θ x = clear θ j (meanAsk P) + 1 - x := by
  refine (DemandCurve.linear_apply (hc := clear_mem θ j _) (hs := ⟨le_rfl, le_rfl⟩) hx).trans ?_
  change clear θ j (meanAsk P) + 1 * (1 - x) = _
  ring

lemma c_eq (j θ : unitInterval) (P : market.Posted) : economy.c j P θ = clear θ j (meanAsk P) := by
  refine (v_apply j θ P one_pos).trans ?_
  ring

/-- Clearing prices depend on the average ask. -/
lemma hasIndex (θ : unitInterval) : economy.HasIndex θ volume (fun _ y ↦ y) (clear θ) 3 1 where
  clearing j P := c_eq j θ P
  mem j s := by
    have h := clear_mem θ j s
    exact ⟨by linarith [h.1, market.κ_pos, show (market.good j).k = market.k j from rfl], h.2⟩
  continuous j := by unfold clear; exact continuous_const.add continuous_bump
  bound l y hy := by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
  lipschitz l y _ y' _ := by rw [one_mul, Real.norm_eq_abs]
  measurable_C s := by unfold clear; fun_prop
  measurable_G s := by
    refine Measurable.aestronglyMeasurable ?_
    unfold clear; fun_prop

lemma integral_coe : ∫ j : unitInterval, (j : ℝ) = 1 / 2 := by
  rw [show (volume : Measure unitInterval) = Measure.comap Subtype.val volume from rfl,
    integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ x), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

lemma integrable_coe : Integrable (fun j : unitInterval ↦ (j : ℝ)) :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg j.2.1]; exact j.2.2)

lemma integral_add_const (c : ℝ) : ∫ j : unitInterval, ((j : ℝ) + c) = 1 / 2 + c := by
  rw [integral_add integrable_coe (integrable_const _), integral_coe]; simp

/-- **The map `𝒯`.** -/
theorem nextIndex_eq (θ : unitInterval) (s : ℝ) :
    Economy.nextIndex volume (fun _ y ↦ y) (clear θ) s = 3 / 2 + θ / 4 + bump s := by
  unfold Economy.nextIndex clear
  have h1 : ∀ j : unitInterval, 1 + (j : ℝ) + θ / 4 + bump s = j + (1 + θ / 4 + bump s) :=
    fun j ↦ by ring
  simp only [h1]
  rw [integral_add_const]; ring

/-- **The only fixed point** is `2 + θ/4`. -/
theorem nextIndex_eq_self_iff (θ : unitInterval) (s : ℝ) :
    Economy.nextIndex volume (fun _ y ↦ y) (clear θ) s = s ↔ s = 2 + θ / 4 := by
  have h1 := θ.2.1
  rw [nextIndex_eq]
  constructor
  · intro h
    have h2 := bump_nonneg s
    rw [bump_of_le (by linarith)] at h
    linarith
  · rintro rfl
    rw [bump_of_le (by linarith)]; ring

/-- `𝒯` has the slope two on `[1, 5/4]`. -/
theorem nextIndex_sub (θ : unitInterval) {s s' : ℝ} (hs : s ∈ Icc (1 : ℝ) (5 / 4))
    (hs' : s' ∈ Icc (1 : ℝ) (5 / 4)) :
    Economy.nextIndex volume (fun _ y ↦ y) (clear θ) s' - Economy.nextIndex volume (fun _ y ↦ y)
    (clear θ) s =
      2 * (s' - s) := by
  rw [nextIndex_eq, nextIndex_eq, bump_of_mem hs, bump_of_mem hs']; ring

/-- **Condition (i) of Proposition OA.5 fails.** Clearing prices are not Lipschitz in the index with
a constant below two, while `L = ν(J) = 1`. -/
theorem two_le_of_lipschitz (θ j : unitInterval) {q : ℝ}
    (hq : ∀ s s', |clear θ j s - clear θ j s'| ≤ q * |s - s'|) :
    2 ≤ q := by
  have h := hq (5 / 4) 1
  have h1 : clear θ j (5 / 4) - clear θ j 1 = 1 / 2 := by
    unfold clear
    rw [bump_of_mem ⟨by norm_num, le_rfl⟩, bump_of_mem ⟨le_rfl, by norm_num⟩]; ring
  rw [h1, abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h
  linarith

lemma monotone_clear (θ j : unitInterval) : Monotone fun s ↦ clear θ j s := fun _ _ h ↦
  add_le_add_right (monotone_bump h) _

/-- Clearing prices are nondecreasing in the index, so that `Ψ` can be computed from `𝒯`. -/
lemma indexRange_eq (θ : unitInterval) {I : ℝ × ℝ} (hI : I.1 ≤ I.2) :
    Economy.indexRange volume (fun _ y ↦ y) (clear θ) I =
      (Economy.nextIndex volume (fun _ y ↦ y) (clear θ) I.1,
      Economy.nextIndex volume (fun _ y ↦ y) (clear θ) I.2) :=
  Economy.HasIndex.indexRange_of_monotone (G := fun _ y ↦ y) (C := clear θ)
    (Eventually.of_forall (monotone_clear θ)) hI

/-- **The first interval** after `[0, 3]`. -/
theorem indexRange_first (θ : unitInterval) :
    Economy.indexRange volume (fun _ y ↦ y) (clear θ)
    (0, 3) = (3 / 2 + (θ : ℝ) / 4, 2 + (θ : ℝ) / 4) := by
  rw [indexRange_eq θ (by norm_num),
    nextIndex_eq, nextIndex_eq, bump_of_le (by norm_num : (5 : ℝ) / 4 ≤ 3)]
  have h : bump 0 = 0 := by unfold bump; norm_num
  rw [h]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- **The second interval** consists of the fixed point only. -/
theorem indexRange_second (θ : unitInterval) :
    Economy.indexRange volume (fun _ y ↦ y) (clear θ) (3 / 2 + (θ : ℝ) / 4, 2 + (θ : ℝ) / 4) =
      (2 + (θ : ℝ) / 4, 2 + (θ : ℝ) / 4) := by
  have h1 := θ.2.1
  rw [indexRange_eq θ (by dsimp only; linarith), nextIndex_eq, nextIndex_eq,
    bump_of_le (by linarith), bump_of_le (by linarith)]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- Condition (ii) of Proposition OA.5 holds. -/
lemma tendsto_length (θ : unitInterval) :
    Tendsto (fun n ↦ ((Economy.indexRange volume (fun _ y ↦ y) (clear θ))^[n] (0, 3)).2 -
      ((Economy.indexRange volume (fun _ y ↦ y) (clear θ))^[n] (0, 3)).1) atTop (𝓝 0) := by
  have h1 := θ.2.1
  have h2 : ∀ n, (Economy.indexRange volume (fun _ y ↦ y) (clear θ))^[n + 2] (0, 3) =
      (2 + (θ : ℝ) / 4, 2 + (θ : ℝ) / 4) := by
    intro n
    induction n with
    | zero =>
      change Economy.indexRange volume (fun _ y ↦ y) (clear θ)
        (Economy.indexRange volume (fun _ y ↦ y) (clear θ) (0, 3)) = _
      rw [indexRange_first, indexRange_second]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, indexRange_eq θ (by dsimp only; exact le_rfl)]
      dsimp only
      rw [(nextIndex_eq_self_iff θ _).2 rfl]
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  simp only [h2, sub_self]
  exact tendsto_const_nhds

/-! ### Convergence in every Nash equilibrium -/

section Convergence

variable {X : unitInterval → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)]
  {sg : ∀ j, market.Posted → unitInterval → X j} {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (market.good j) ((market.single j).Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → unitInterval) → ℕ → market.Asks} {μ : Measure unitInterval} [IsProbabilityMeasure μ]

omit [∀ (j : unitInterval), MeasurableSingletonClass (X j)] [IsProbabilityMeasure μ] in
/-- A positive demand reading at a known price shows the intercept of inverse demand, since the
slope is known. -/
lemma identified (h : economy.IsNashOver volume sg (μ.map fun θ _ ↦ θ) β φ a) (j : unitInterval) :
    Identified (economy.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β := by
  obtain ⟨K, hK, hKv⟩ := Economy.demandIdentified_linear (E := economy.single j) (j := ()) (s := 1)
    ⟨le_rfl, le_rfl⟩ fun P s x hx ↦ by
      change economy.v j s.1 s.2 x = economy.c j s.1 s.2 + 1 * (1 - x)
      rw [v_apply _ _ _ hx, c_eq]; ring
  exact Economy.identified_map (M := market.single j) (j := ()) (h.aemeasurable j)
    (K := fun x ↦ K (x.1, x.2.2.1, x.2.2.2)) (hK.comp (by fun_prop))
    fun θ t y hy h1 ↦ hKv (fun _ ↦ (a θ t).posted j) ((a θ t).posted, θ t) y hy h1

/-- **Convergence in the index example.** Given the information and optimality conditions, any
common prior yields almost-sure convergence of the index to `2 + θ/4` and of almost every ask in
almost every market `j` to `3/2 + j + θ/4`. The report includes local prices, sales, turnaway
volume and a signal. -/
theorem ae_tendsto (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : economy.IsNashOver volume sg (μ.map fun θ _ ↦ θ) β φ a)
    (hP : economy.MeasurablePlay volume sg (μ.map fun θ _ ↦ θ) φ a)
    (hopt : 0 < β ∨ ∀ᵐ j ∂(volume : Measure unitInterval), ∀ᵐ i,
      (market.viewAt j (X j)).IsOptimalAE (economy.beliefAt sg (μ.map fun θ _ ↦ θ) a j) β (φ j i)) :
    ∀ᵐ θ : unitInterval ∂μ,
      Economy.IndexConverges volume (fun _ y ↦ y) (clear θ) (a fun _ ↦ θ) (2 + (θ : ℝ) / 4) ∧
        ∀ᵐ j : unitInterval, ∀ᵐ i : Firm,
          Tendsto (fun t ↦ a (fun _ ↦ θ) t j i) atTop (𝓝 (3 / 2 + (j : ℝ) + (θ : ℝ) / 4)) := by
  have mc : Measurable fun (θ : unitInterval) (_ : ℕ) ↦ θ :=
    measurable_pi_iff.2 fun _ ↦ measurable_id
  have : IsProbabilityMeasure (μ.map fun (θ : unitInterval) (_ : ℕ) ↦ θ) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  -- average asks are measurable functions of the good
  have hm : ∀ᵐ θ ∂μ, ∀ t, AEStronglyMeasurable
      (Economy.HasIndex.units (M := market) (fun _ y ↦ y) (a (fun _ ↦ θ) t).posted) volume := by
    refine ae_all_iff.2 fun t ↦ ?_
    have h1 := (hP.asks t).aestronglyMeasurable.integral_prod_right'
    have h2 := ae_of_ae_map mc.aemeasurable h1.prodMk_left
    filter_upwards [h2] with θ h3
    refine h3.congr (Eventually.of_forall fun j ↦ ?_)
    exact ((a (fun _ ↦ θ) t j).integral_posted measurable_id).symm
  have hV : ∫⁻ j : unitInterval, ENNReal.ofReal (market.good j).V ≠ ⊤ :=
    Economy.lintegral_V_ne_top (V := 3) fun j ↦ by
      change (3 : ℝ) - 0 ≤ 3; norm_num
  have h1 := h.ae_tendsto_of_indexRange hβ0 hβ1 hP (Eventually.of_forall (identified h)) hopt hV
    (G := fun _ _ y ↦ y) (C := clear) (R := fun _ ↦ 3) (L := fun _ ↦ 1)
      (Eventually.of_forall hasIndex)
    (fun _ ↦ zero_le_one) hm (Eventually.of_forall fun θ ↦ Or.inr ⟨(0, 3), fun P ↦ ?_,
    tendsto_length θ⟩)
  · filter_upwards [h1] with θ ⟨s, hs⟩
    obtain rfl : s = 2 + (θ : ℝ) / 4 := ((hs.fixed _).1 ((nextIndex_eq_self_iff θ _).2 rfl)).symm
    refine ⟨hs, ?_⟩
    filter_upwards [hs.asks] with j hj
    filter_upwards [hj] with i hi
    have h2 : clear θ j (2 + (θ : ℝ) / 4) = 3 / 2 + j + θ / 4 := by
      unfold clear; rw [bump_of_le (by linarith [θ.2.1])]; ring
    rwa [h2] at hi
  · -- the average ask lies in `[0, 3]`
    have h2 : ∀ l, ∫ x in Ioc (0 : ℝ) 1, P l x ∈ Icc (0 : ℝ) 3 := fun l ↦ (P l).mean_mem
    refine ⟨integral_nonneg fun l ↦ (h2 l).1, ?_⟩
    refine (integral_mono_of_nonneg (Eventually.of_forall fun l ↦ (h2 l).1)
      (integrable_const (3 : ℝ))
      (Eventually.of_forall fun l ↦ (h2 l).2)).trans ?_
    simp

end Convergence

/-! ### A Nash equilibrium -/

/-- Along the equilibrium path, the market of good `j` clears at the price `3/2 + j + θ/4`, whatever
its firms ask. -/
lemma feasible (j : unitInterval) :
    (market.single j).Feasible fun _ (θ : unitInterval) _ ↦ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 :=
  fun p _ θ _ ↦ by
  have h1 := j.2.1; have h2 := j.2.2; have h3 := θ.2.1; have h4 := θ.2.2
  change (0 : ℝ) + 1 ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 ∧ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 ≤ 3
  constructor <;> linarith

/-- The market of good `j` along the equilibrium path. -/
def oneGood (j : unitInterval) : Economy (market.single j) unitInterval :=
  meanEconomy (market.single j) _ (feasible j)

lemma price_mem {j : unitInterval} {y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 3) :
    (fun _ : Unit ↦ y) ∈ (market.single j).A :=
  fun _ ↦ ⟨h0, h3⟩

/-- Firms of good `j` ask `3/2 + j` in period `0`. The unmet demand shows them `θ/4`, and they raise
the price by this amount. -/
def plan (j : unitInterval) : Plan (market.single j) where
  p0 _ := 3 / 2 + j
  p0_mem := price_mem (by linarith [j.2.1]) (by linarith [j.2.2])
  F _ _ q := 3 / 2 + j + max 0 (min (1 / 4) q)
  F_mem _ _ q := by
    have h1 : 0 ≤ max 0 (min (1 / 4) q) := le_max_left _ _
    have h2 : max 0 (min (1 / 4) q) ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
    exact ⟨show (0 : ℝ) ≤ _ by linarith [j.2.1], show _ ≤ (3 : ℝ) by linarith [j.2.2]⟩
  measurable_F _ _ := by fun_prop

lemma report (j θ : unitInterval) : (plan j).report (oneGood j) () θ = θ / 4 := by
  refine (q_meanEconomy (hC := feasible j) (plan j).p0_mem (θ := θ) (j := ()) ?_).trans ?_
  · change 3 / 2 + (j : ℝ) ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4; linarith [θ.2.1]
  · change (3 / 2 + (j : ℝ) + (θ : ℝ) / 4 - (3 / 2 + (j : ℝ))) / 1 = _; ring

/-- The price of good `j` in period `t`. -/
def price (j θ : unitInterval) (t : ℕ) : ℝ := if t = 0 then 3 / 2 + j else 3 / 2 + j + θ / 4

lemma plan_price (j θ : unitInterval) (t : ℕ) : (plan j).price (oneGood j) θ t = fun _ ↦
    price j θ t := by
  funext u
  unfold price Plan.price
  split_ifs with ht
  · rfl
  · rw [report]
    change 3 / 2 + (j : ℝ) + max 0 (min (1 / 4) ((θ : ℝ) / 4)) = _
    rw [min_eq_right (by linarith [θ.2.2]), max_eq_right (by linarith [θ.2.1])]

/-- The asks in the equilibrium. -/
def asks (θ : ℕ → unitInterval) (t : ℕ) : market.Asks := fun j ↦ (plan j).asks (oneGood j) θ t ()

lemma asks_apply (θ : ℕ → unitInterval) (t : ℕ) (j : unitInterval) (i : Firm) :
    asks θ t j i = price j (θ 0) t := congrFun (plan_price j (θ 0) t) ()

/-- The average ask is `2`, and then `2 + θ/4`. -/
lemma meanAsk_asks (θ : ℕ → unitInterval) (t : ℕ) :
    meanAsk (asks θ t).posted = if t = 0 then 2 else 2 + (θ 0 : ℝ) / 4 := by
  have h1 : meanAsk (asks θ t).posted = ∫ j : unitInterval, price j (θ 0) t := by
    refine integral_congr_ae (Eventually.of_forall fun j ↦ ?_)
    refine ((asks θ t j).integral_posted measurable_id).trans ?_
    simp only [id, asks_apply]
    simp
  rw [h1]
  unfold price
  split_ifs
  · have h2 : ∀ j : unitInterval, 3 / 2 + (j : ℝ) = j + 3 / 2 := fun j ↦ by ring
    simp only [h2, integral_add_const]; norm_num
  · have h2 : ∀ j : unitInterval, 3 / 2 + (j : ℝ) + (θ 0 : ℝ) / 4 = j + (3 / 2 + (θ 0 : ℝ) / 4) :=
      fun j ↦ by ring
    simp only [h2, integral_add_const]; ring

lemma clear_asks (θ : ℕ → unitInterval) (θ' : unitInterval) (t : ℕ) (j : unitInterval) :
    clear θ' j (meanAsk (asks θ t).posted) = 3 / 2 + j + θ' / 4 := by
  have h1 := (θ 0).2.1
  have h2 : bump (meanAsk (asks θ t).posted) = 1 / 2 := by
    refine bump_of_le ?_
    rw [meanAsk_asks]
    split_ifs <;> linarith
  unfold clear
  rw [h2]; ring

/-- Along the equilibrium path, the firms of good `j` face the same conditions as in the market with
one good. -/
lemma truthAt_eq (θ : ℕ → unitInterval) (j : unitInterval) :
    economy.truthAt (X := fun _ ↦ Unit) (fun _ _ _ ↦ ()) (asks θ) θ j =
      (oneGood j).truth () (noSignal ()) ((plan j).asks (oneGood j) θ) θ := by
  funext t
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  refine DemandCurve.ext_Ioi fun x hx ↦ ?_
  refine (v_apply j (θ t) _ hx).trans ?_
  rw [clear_asks]
  refine Eq.trans ?_ (v_meanEconomy_apply (hC := feasible j) ()
    ((plan j).asks (oneGood j) θ t).posted (θ t) hx).symm
  change _ = 3 / 2 + (j : ℝ) + (θ t : ℝ) / 4 + 1 * (1 - x)
  ring

lemma measurableDemand (j : unitInterval) : (oneGood j).MeasurableDemand := fun _ ↦
  measurable_v_meanEconomy (by fun_prop) (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2)
    measurable_snd

/-- A firm sells its unit if and only if it asks at most the clearing price, provided that others do
not ask more. -/
lemma share_eq (j θ : unitInterval) (t : ℕ) (y : ℝ) :
    (oneGood j).σ () y ((market.single j).uni fun _ ↦ price j θ t) θ =
      if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then 1 else 0 := by
  have h1 := j.2.1; have h2 := j.2.2; have h3 := θ.2.1; have h4 := θ.2.2
  have hp : (fun _ : Unit ↦ price j θ t) ∈ (market.single j).A := by
    unfold price; split_ifs
    · exact price_mem (by linarith) (by linarith)
    · exact price_mem (by linarith) (by linarith)
  have hc : (oneGood j).cu (fun _ ↦ price j θ t) θ = fun _ ↦ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 :=
    cu_meanEconomy hp θ
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  dsimp only
  unfold price; split_ifs <;> linarith

/-- **No price brings more than `3/2 + j` in period `0`.** A price increase by `w ≤ 1/4` loses the
sale with the probability `4 w`. -/
theorem expected_profit_le (j : unitInterval) {y : ℝ} (hy : 0 ≤ y) :
    ∫ θ : unitInterval, y * (if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then 1 else 0) ≤ 3 / 2 + j := by
  have hj := j.2.1
  have hle : ∀ θ : unitInterval, y * (if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then (1 : ℝ) else 0) ≤
      y := fun θ ↦ by
    split_ifs <;> simp [hy]
  have hnn : ∀ θ : unitInterval,
      0 ≤ y * (if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then (1 : ℝ) else 0) := fun θ ↦
    mul_nonneg hy (by split_ifs <;> norm_num)
  rcases le_or_gt y (3 / 2 + j) with h | h
  · refine (integral_mono_of_nonneg (Eventually.of_forall hnn) (integrable_const y)
      (Eventually.of_forall hle)).trans ?_
    simpa using h
  by_cases h' : y ≤ 3 / 2 + j + 1 / 4
  swap
  · have h1 : ∀ θ : unitInterval, y * (if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then (1 : ℝ) else 0) =
        0 := fun θ ↦ by
      rw [ite_eq_right (by linarith [θ.2.2]), mul_zero]
    simp only [h1, integral_zero]; linarith
  set w := y - (3 / 2 + (j : ℝ)) with hw
  have h0 : 0 ≤ 4 * w := by linarith
  have h1 : 4 * w ≤ 1 := by linarith
  have h2 : ∀ θ : unitInterval, y * (if y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then (1 : ℝ) else 0) =
      (Ici (⟨4 * w, h0, h1⟩ : unitInterval)).indicator (fun _ ↦ y) θ := fun θ ↦ by
    have h3 : y ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 ↔ θ ∈ Ici (⟨4 * w, h0, h1⟩ : unitInterval) := by
      rw [mem_Ici, ← Subtype.coe_le_coe]
      change _ ↔ 4 * w ≤ (θ : ℝ)
      constructor <;> intro h4 <;> linarith
    simp only [indicator, h3]
    split_ifs <;> simp
  simp only [h2]
  rw [integral_indicator_const _ measurableSet_Ici, measureReal_def, unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  nlinarith

/-- The rule of the plan is optimal. -/
lemma isOptimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : unitInterval) :
    ((plan j).problem (measurableDemand j) ()).IsOptimal volume β ((plan j).rule ()) := by
  have hj := j.2.1
  refine View.isOptimal_of_first_period hβ0 hβ1 (fun y hy ↦ ?_)
    (Eventually.of_forall fun θ t ht y hy ↦ ?_)
  · have h1 : ∀ z : ℝ, ∀ θ : unitInterval, ((plan j).problem (measurableDemand j) ()).profit 0 z θ =
        z * (if z ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then 1 else 0) := fun z θ ↦ by
      rw [Plan.problem_profit, plan_price, share_eq]
      change (z - 0) * _ = _
      rw [sub_zero]
    simp only [h1]
    refine (expected_profit_le j hy.1).trans_eq ?_
    change 3 / 2 + (j : ℝ) = ∫ θ : unitInterval, (3 / 2 + (j : ℝ)) *
      (if 3 / 2 + (j : ℝ) ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then 1 else 0)
    have h2 : ∀ θ : unitInterval, (3 / 2 + (j : ℝ)) *
        (if 3 / 2 + (j : ℝ) ≤ 3 / 2 + (j : ℝ) + (θ : ℝ) / 4 then (1 : ℝ) else 0) = 3 / 2 + j :=
      fun θ ↦ by
      rw [ite_eq_left (by linarith [θ.2.1]), mul_one]
    simp only [h2]; simp
  · have hθ := θ.2.1
    have hy0 : 0 ≤ y := hy.1
    rw [Plan.rule_hist, Plan.problem_profit, Plan.problem_profit, plan_price, share_eq, share_eq,
      show (market.single j).k () = 0 from rfl]
    have h1 : price j θ t = 3 / 2 + j + θ / 4 := by unfold price; rw [ite_eq_right (by omega)]
    dsimp only
    rw [h1, ite_eq_left le_rfl]
    split_ifs <;> linarith

/-- With the uniform prior on `[0,1]`, the local price schedule, own sales and turnaway volume
suffice for this Nash equilibrium at every discount factor. -/
theorem isNashOver {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    economy.IsNashOver (X := fun _ ↦ Unit) volume (fun _ _ _ ↦ ())
      ((volume : Measure unitInterval).map fun θ _ ↦ θ) β (fun j _ ↦ (plan j).rule ()) asks where
  aemeasurable j := by
    simp only [truthAt_eq]
    exact ((plan j).measurable_truth_asks (measurableDemand j) ()).aemeasurable
  follows :=
    Eventually.of_forall fun θ ↦ Eventually.of_forall fun j t ↦ Eventually.of_forall fun i ↦ by
    rw [truthAt_eq]
    exact ((plan j).rule_hist_truth (oneGood j) () θ t).symm
  optimal := Eventually.of_forall fun j ↦ by
    have h1 := ((plan j).isNash (hE := measurableDemand j) hβ0 hβ1 (ν := volume)
      fun _ ↦ isOptimal hβ0 hβ1 j).isAENash.optimal ()
    have h2 : economy.beliefAt (X := fun _ ↦ Unit) (fun _ _ _ ↦ ())
        ((volume : Measure unitInterval).map fun θ _ ↦ θ) asks j =
        (oneGood j).belief noSignal ((volume : Measure unitInterval).map fun θ _ ↦ θ)
          ((plan j).asks (oneGood j)) () := by
      unfold Economy.beliefAt Economy.belief
      simp only [truthAt_eq]
    rw [h2]
    exact h1

/-- The equilibrium satisfies the measurability assumptions of Proposition OA.5. -/
theorem measurablePlay : economy.MeasurablePlay (X := fun _ ↦ Unit) volume (fun _ _ _ ↦ ())
    ((volume : Measure unitInterval).map fun θ _ ↦ θ) (fun j _ ↦ (plan j).rule ()) asks where
  asks t := by
    refine Measurable.aemeasurable ?_
    simp only [asks_apply]
    unfold price
    split_ifs
    · exact measurable_const.add (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
    · exact (measurable_const.add
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).add
        ((measurable_subtype_coe.comp ((measurable_pi_apply 0).comp
          (measurable_fst.comp measurable_fst))).div_const 4)
  clearing t := by
    refine Measurable.aemeasurable ?_
    simp only [c_eq, clear_asks]
    exact (measurable_const.add (measurable_subtype_coe.comp measurable_snd)).add
      ((measurable_subtype_coe.comp ((measurable_pi_apply t).comp measurable_fst)).div_const 4)
  follows := by
    have :
        {x : (ℕ → unitInterval) × unitInterval | economy.FollowsAt (X := fun _ ↦ Unit)
          (fun _ _ _ ↦ ())
        (fun j _ ↦ (plan j).rule ()) (asks x.1) x.1 x.2} = univ := by
      refine eq_univ_of_forall fun x t ↦ Eventually.of_forall fun i ↦ ?_
      rw [truthAt_eq]
      exact ((plan x.2).rule_hist_truth (oneGood x.2) () x.1 t).symm
    rw [this]
    exact nullMeasurableSet_univ
  rules := Eventually.of_forall fun j n ↦ (((plan j).rule ()).measurable' n).comp measurable_snd

end PostedPrices.IndexExample
