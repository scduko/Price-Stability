/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.ConstantAsks

/-!
# Linear demand that depends on mean asks

In many examples, demand curves are linear, and clearing prices are
given functions of the mean ask for each good and of the parameter.

* `PostedPrice.mean`, `Market.means`: mean asks, a continuous function of posted prices;
* `meanEconomy M C`: the economies with `v_j(x; P, θ) = C_j(P̄, θ) + b (1 - x)`, where `P̄` are mean
  asks;
* `share_uniform_of_le`, `share_uniform_of_no_demand`: sales against a uniform schedule;
* `unitMarket`: the market with `k_j = 0` and `b = B = κ = 1`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace PostedPrice

variable {g : Good}

/-- The mean ask. -/
def mean (P : PostedPrice g) : ℝ := ∫ x in Ioc (0 : ℝ) 1, P x

lemma mean_mem (P : PostedPrice g) : P.mean ∈ g.A := by
  have h1 : ∫ _ in Ioc (0 : ℝ) 1, g.k ≤ P.mean :=
    integral_mono (integrable_const _) P.integrableOn fun x ↦ P.k_le x
  have h2 : P.mean ≤ ∫ _ in Ioc (0 : ℝ) 1, g.abar :=
    integral_mono P.integrableOn (integrable_const _) fun x ↦ P.le_abar x
  simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    volume_real_Ioc01, one_smul] at h1 h2
  exact ⟨h1, h2⟩

lemma mean_uniform {p : ℝ} (hp : p ∈ g.A) : (uniform p hp).mean = p := by
  unfold mean
  rw [setIntegral_congr_fun (g := fun _ ↦ p) measurableSet_Ioc fun x hx ↦ uniform_apply hp hx]
  simp

lemma abs_mean_sub_le (P P' : PostedPrice g) : |P.mean - P'.mean| ≤ dist P P' := by
  unfold mean
  rw [← integral_sub P.integrableOn P'.integrableOn, dist_def]
  exact abs_integral_le_integral_abs

lemma continuous_mean : Continuous (mean : PostedPrice g → ℝ) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun P P' ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_mean_sub_le P P')

end PostedPrice

variable {J : Type*} {M : Market J} {Θ : Type*}

/-- Mean asks for all goods. -/
def Market.means (P : M.Posted) : J → ℝ := fun j ↦ (P j).mean

lemma Market.means_mem (P : M.Posted) : M.means P ∈ M.A := fun j ↦ (P j).mean_mem

lemma Market.means_uni {p : J → ℝ} (hp : p ∈ M.A) : M.means (M.uni p) = p := funext fun j ↦ by
  unfold means; rw [M.uni_apply (hp j), PostedPrice.mean_uniform]

lemma Market.continuous_means [Finite J] : Continuous (M.means : M.Posted → J → ℝ) := by
  cases nonempty_fintype J
  exact continuous_pi fun j ↦ PostedPrice.continuous_mean.comp (continuous_apply j)

/-- `C` gives feasible clearing prices. -/
def Market.Feasible (M : Market J) (C : (J → ℝ) → Θ → J → ℝ) : Prop :=
  ∀ p ∈ M.A, ∀ θ j, M.k j + M.κ ≤ C p θ j ∧ C p θ j ≤ M.abar j

/-- The economies with the inverse demand `v_j(x; P, θ) = C_j(P̄, θ) + b (1 - x)`, where `P̄` are
mean asks. -/
def meanEconomy (M : Market J) (C : (J → ℝ) → Θ → J → ℝ) (hC : M.Feasible C) : Economy M Θ where
  v j P θ :=
    DemandCurve.linear (C (M.means P) θ j) M.b (hC _ (M.means_mem P) θ j) ⟨le_rfl, M.b_le_B⟩

section

variable {C : (J → ℝ) → Θ → J → ℝ} {hC : M.Feasible C}

@[simp] lemma c_meanEconomy (j : J) (P : M.Posted) (θ : Θ) :
    (meanEconomy M C hC).c j P θ = C (M.means P) θ j := by
  simp only [Economy.c, DemandCurve.clearing, meanEconomy]
  exact DemandCurve.linear_one

lemma cu_meanEconomy {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) : (meanEconomy M C hC).cu p θ = C p θ :=
  funext fun j ↦ by simp only [Economy.cu, c_meanEconomy, Market.means_uni hp]

lemma v_meanEconomy_apply (j : J) (P : M.Posted) (θ : Θ) {x : ℝ} (hx : 0 < x) :
    (meanEconomy M C hC).v j P θ x = C (M.means P) θ j + M.b * (1 - x) :=
  DemandCurve.linear_apply (hc := hC _ (M.means_mem P) θ j) (hs := ⟨le_rfl, M.b_le_B⟩) hx

lemma tendsto_v_meanEconomy (j : J) (P : M.Posted) (θ : Θ) :
    Tendsto ((meanEconomy M C hC).v j P θ) (𝓝[>] 0) (𝓝 (C (M.means P) θ j + M.b)) := by
  have h1 : Continuous fun x : ℝ ↦ C (M.means P) θ j + M.b * (1 - x) := by fun_prop
  have h2 := h1.tendsto 0
  simp only [sub_zero, mul_one] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (v_meanEconomy_apply _ _ _ hx).symm

/-- At uniform prices `p` with excess demand, turnaways at `p_j` have volume `(c_j - p_j) / b`. -/
lemma q_meanEconomy {j : J} {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} (h : p j ≤ C p θ j) :
    (meanEconomy M C hC).q j (p j) (M.uni p) θ = (C p θ j - p j) / M.b := by
  set E := meanEconomy M C hC with hE
  have hcu : E.cu p θ = C p θ := cu_meanEconomy hp θ
  have hb := M.b_pos
  have hZ : 0 ≤ E.Z j p θ := (E.Z_nonneg_iff hp).2 (by rw [hcu]; exact h)
  rw [(E.uniform_outcome hp θ j).2, max_eq_left hZ]
  -- demand at the price `p j`
  set x := 1 + (C p θ j - p j) / M.b with hx
  have hx0 : 0 < x := by
    have : 0 ≤ (C p θ j - p j) / M.b := div_nonneg (sub_nonneg.2 h) hb.le
    linarith
  have hv : ∀ z, 0 < z → E.v j (M.uni p) θ z = C p θ j + M.b * (1 - z) := fun z hz ↦ by
    rw [hE, v_meanEconomy_apply _ _ _ hz, Market.means_uni hp]
  have hvx : E.v j (M.uni p) θ x = p j := by
    rw [hv x hx0, hx]; field_simp; ring
  have hdem : (E.v j (M.uni p) θ).demand (p j) = x := by
    refine le_antisymm ?_ ((DemandCurve.le_apply_iff _ (hp j).1 hx0).1 hvx.ge)
    by_contra hcon
    have h1 := (hx0.trans (not_le.1 hcon))
    have h2 := DemandCurve.apply_demand _ (hp j).1 h1
    rw [hv _ h1] at h2
    rw [hv x hx0] at hvx
    have h3 : M.b * (1 - (E.v j (M.uni p) θ).demand (p j)) = M.b * (1 - x) := by linarith
    have h4 := mul_left_cancel₀ hb.ne' h3
    linarith [not_le.1 hcon]
  unfold Economy.Z Economy.D
  rw [hdem, hx]; ring

lemma v_meanEconomy_congr {j : J} {P P' : M.Posted} {θ θ' : Θ}
    (h : C (M.means P) θ j = C (M.means P') θ' j) :
    (meanEconomy M C hC).v j P θ = (meanEconomy M C hC).v j P' θ' :=
  DemandCurve.ext_Ioi fun x hx ↦ by
    rw [v_meanEconomy_apply _ _ _ hx, v_meanEconomy_apply _ _ _ hx, h]

lemma mem_W_meanEconomy {p : J → ℝ} {θ : Θ} :
    p ∈ (meanEconomy M C hC).W θ ↔ p ∈ M.A ∧ C p θ = p := by
  rw [Economy.mem_W_iff]
  exact and_congr_right fun hp ↦ by rw [cu_meanEconomy hp]

/-- Demand is jointly continuous in posted prices and the parameter if `C` is continuous. -/
lemma continuous_v_meanEconomy [Finite J] [TopologicalSpace Θ]
    (h : ∀ j, Continuous fun z : (J → ℝ) × Θ ↦ C z.1 z.2 j) (j : J) (x : ℝ) :
    Continuous fun z : M.Posted × Θ ↦ (meanEconomy M C hC).v j z.1 z.2 x := by
  cases nonempty_fintype J
  rcases le_or_gt x 0 with hx | hx
  · simp only [ValueCurve.eq_zero _ hx]; exact continuous_const
  · simp only [v_meanEconomy_apply _ _ _ hx]
    have h1 : Continuous fun z : M.Posted × Θ ↦ (M.means z.1, z.2) :=
      (Market.continuous_means.comp continuous_fst).prodMk continuous_snd
    exact ((h j).comp h1).add continuous_const

lemma continuousClearing_meanEconomy [Finite J] {θ : Θ} (h : Continuous fun p ↦ C p θ) :
    (meanEconomy M C hC).ContinuousClearing θ := by
  cases nonempty_fintype J
  exact fun j ↦ by
    simp only [c_meanEconomy]
    exact ((continuous_apply j).comp h).comp Market.continuous_means

lemma measurable_v_meanEconomy [MeasurableSpace Θ] {j : J}
    (h : Measurable fun z : (J → ℝ) × Θ ↦ C z.1 z.2 j) {α : Type*} [MeasurableSpace α]
    {p : α → J → ℝ} (hp : Measurable p) (hpA : ∀ a, p a ∈ M.A) {θ : α → Θ} (hθ : Measurable θ) :
    Measurable fun a ↦ (meanEconomy M C hC).v j (M.uni (p a)) (θ a) := by
  refine DemandCurve.measurable_iff.2 fun x hx ↦ ?_
  have : (fun a ↦ (meanEconomy M C hC).v j (M.uni (p a)) (θ a) x) =
      fun a ↦ C (p a) (θ a) j + M.b * (1 - x) := funext fun a ↦ by
    rw [v_meanEconomy_apply _ _ _ hx, Market.means_uni (hpA a)]
  rw [this]
  exact (h.comp (hp.prodMk hθ)).add_const _

end

/-! ### What a single seller sells at uniform prices -/

/-- If all other sellers ask `p` and `p ≤ c`, a seller sells its unit if and only if it asks at
most the clearing price `c`. -/
lemma share_uniform_of_le {g : Good} (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) (h : p ≤ v.clearing)
    (y : ℝ) : share y (PostedPrice.uniform p hp) v = if y ≤ v.clearing then 1 else 0 :=
  share_of_sales_eq_one _ _ (sales_uniform_eq_one v hp h)

/-- When the uniform price exceeds the right limit `w` of inverse demand at zero, a seller sells
in full for asks at most `w` and sells nothing above `w`. -/
lemma share_uniform_of_no_demand {g : Good} (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) {w : ℝ}
    (hw : Tendsto v (𝓝[>] 0) (𝓝 w)) (hwp : w < p) (y : ℝ) :
    share y (PostedPrice.uniform p hp) v = if y ≤ w then 1 else 0 := by
  have hvw : ∀ x, 0 < x → v x ≤ w := fun x hx ↦ by
    refine ge_of_tendsto hw ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with z hz using v.le_of_le hz.1 hz.2.le
  have hd : v.demand p = 0 := by
    have : {x : ℝ | 0 < x ∧ p ≤ v x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (hx.2.trans (hvw x hx.1)).not_gt hwp
    unfold DemandCurve.demand; rw [this, Real.sSup_empty]
  have hs : sales (PostedPrice.uniform p hp) v = 0 := by
    rw [sales_uniform v hp, hd]; simp
  have hm : marginalValue (PostedPrice.uniform p hp) v = w := by
    have := tendsto_marginalValue (PostedPrice.uniform p hp) v
    rw [hs] at this
    exact tendsto_nhds_unique this hw
  have ht : tieShare (PostedPrice.uniform p hp) v = 1 := by
    refine tieShare_eq_one_of_supply_eq _ _ ?_
    rw [hm, supplyBelow_uniform hp hwp.le]
    have h2 := (PostedPrice.uniform p hp).supply_le_supplyBelow hwp
    rw [supplyBelow_uniform hp le_rfl] at h2
    exact le_antisymm h2 (PostedPrice.supply_nonneg _ _)
  unfold share
  rw [hm, ht]
  rcases lt_trichotomy y w with h | h | h
  · simp [h, h.le]
  · simp [h]
  · simp [not_lt.2 h.le, h.ne', not_le.2 h]

/-- The market with goods that have no value if unsold, asks between `0` and `ā`, and
`b = B = κ = 1`. -/
def unitMarket (J : Type*) (abar : ℝ) (h : 1 ≤ abar) : Market J where
  k _ := 0
  abar _ := abar
  κ := 1
  b := 1
  B := 1
  k_nonneg _ := le_rfl
  κ_pos := one_pos
  b_pos := one_pos
  b_le_B := le_rfl
  le_abar _ := by simpa using h

/-- On these markets, clearing prices lie between `1` and `abar`, and the inverse demand is
`c_j(P, θ) + 1 - x`. -/
lemma meanEconomy_unitMarket {abar : ℝ} {h : 1 ≤ abar}
    {C : (J → ℝ) → Θ → J → ℝ} {hC : (unitMarket J abar h).Feasible C} (j : J)
    (P : (unitMarket J abar h).Posted) (θ : Θ) :
    (meanEconomy _ C hC).c j P θ ∈ Icc 1 abar ∧ ∀ x, 0 < x →
      (meanEconomy _ C hC).v j P θ x = (meanEconomy _ C hC).c j P θ + 1 - x := by
  have h1 := (meanEconomy _ C hC).margin_le_c j P θ
  have h2 := ((meanEconomy _ C hC).c_mem_A j P θ).2
  refine ⟨⟨by simpa [unitMarket] using h1, h2⟩, fun x hx ↦ ?_⟩
  rw [v_meanEconomy_apply _ _ _ hx, c_meanEconomy]
  change _ + 1 * (1 - x) = _
  ring

end PostedPrices
