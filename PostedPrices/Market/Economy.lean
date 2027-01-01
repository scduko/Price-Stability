/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.ForMathlib.Convergence
public import PostedPrices.Market.PriceSpace
public import MathEconLib.ForMathlib.Schauder

/-!
# Economies with linked goods

An `Economy` assigns inverse demand curves satisfying Assumption 1 to each posted schedule
and economy parameter. The clearing price `c_j(P, θ)` values one unit. A competitive equilibrium
is a vector `p` of admissible prices equal to the clearing prices at the uniform schedule
`M.uni p`. Continuity of the clearing price map on admissible uniform prices suffices for
existence by the Schauder fixed-point theorem.

For each good, `Γat` integrates the absolute gap between posted prices and the current clearing
price. With finitely many goods, `Γ` sums these pricing errors. Its zero set is precisely the
set of uniform competitive schedules. For fixed `θ` and continuous clearing prices, vanishing
`Γ` implies that distance to this set tends to zero.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- The constant `C_j = max {B/b, (V_j + B)/κ}` of a market. -/
def Good.C (g : Good) : ℝ := max (g.B / g.b) ((g.V + g.B) / g.κ)

lemma Good.C_pos (g : Good) : 0 < g.C := lt_max_of_lt_left (div_pos g.B_pos g.b_pos)

/-- The constant `K_j = C_j V_j / (1 - β)` of a market. -/
def Good.K (g : Good) (β : ℝ) : ℝ := g.C * g.V / (1 - β)

/-- The bounds that describe the markets for the goods `j ∈ J`. The numbers `κ`, `b` and `B` of
Assumption 1 are the same for all goods. -/
structure Market (J : Type*) where
  /-- The value of an unsold unit of each good. -/
  k : J → ℝ
  /-- The highest ask for each good. -/
  abar : J → ℝ
  /-- Common lower bound on the margin at the clearing price. -/
  κ : ℝ
  /-- Common lower bound on the rate of decline of inverse demand within each ask interval. -/
  b : ℝ
  /-- Common upper bound on the rate of decline of inverse demand within each ask interval. -/
  B : ℝ
  k_nonneg : ∀ j, 0 ≤ k j
  κ_pos : 0 < κ
  b_pos : 0 < b
  b_le_B : b ≤ B
  le_abar : ∀ j, k j + κ ≤ abar j

namespace Market

variable {J : Type*} (M : Market J)

/-- A single good of the market. -/
@[simps] def good (j : J) : Good where
  k := M.k j
  abar := M.abar j
  κ := M.κ
  b := M.b
  B := M.B
  k_nonneg := M.k_nonneg j
  κ_pos := M.κ_pos
  b_pos := M.b_pos
  b_le_B := M.b_le_B
  le_abar := M.le_abar j

/-- The set `A = A_1 × … × A_J` of price vectors. -/
def A : Set (J → ℝ) := {p | ∀ j, p j ∈ (M.good j).A}

/-- The supremum of the ask interval widths. For finitely many goods this bounds every seller's
profit per period. -/
def V : ℝ := ⨆ j, (M.good j).V

/-- The product space of posted prices. For finitely many goods the metric is the maximum of the
component distances, equivalent to their sum. -/
abbrev Posted : Type _ := ∀ j, PostedPrice (M.good j)

lemma mem_A {p : J → ℝ} : p ∈ M.A ↔ ∀ j, M.k j ≤ p j ∧ p j ≤ M.abar j := Iff.rfl

lemma mem_A_j {j : J} {y : ℝ} : y ∈ (M.good j).A ↔ M.k j ≤ y ∧ y ≤ M.abar j := Iff.rfl

lemma A_eq : M.A = Icc M.k M.abar := by
  ext p; simp only [mem_A, mem_Icc, Pi.le_def, forall_and]

lemma isCompact_A : IsCompact M.A := by rw [A_eq]; exact isCompact_Icc
lemma convex_A : Convex ℝ M.A := by rw [A_eq]; exact convex_Icc _ _
lemma k_mem_A : M.k ∈ M.A := fun j ↦ (M.good j).k_mem

lemma V_le [Finite J] (j : J) : (M.good j).V ≤ M.V :=
  le_ciSup (f := fun j ↦ (M.good j).V) (Finite.bddAbove_range _) j
lemma κ_le_V [Finite J] (j : J) : M.κ ≤ M.V := (M.good j).κ_le_V.trans (M.V_le j)
lemma V_pos [Finite J] (j : J) : 0 < M.V := (M.good j).V_pos.trans_le (M.V_le j)
lemma V_nonneg : 0 ≤ M.V := Real.iSup_nonneg fun j ↦ (M.good j).V_pos.le
lemma B_pos : 0 < M.B := M.b_pos.trans_le M.b_le_B

/-- The price in `A_j` that is closest to `y`. -/
def clamp (j : J) (y : ℝ) : ℝ := max (M.k j) (min y (M.abar j))

lemma clamp_mem (j : J) (y : ℝ) : M.clamp j y ∈ (M.good j).A :=
  ⟨le_max_left _ _, max_le (M.good j).k_lt_abar.le (min_le_right _ _)⟩

lemma clamp_of_mem {j : J} {y : ℝ} (hy : y ∈ (M.good j).A) : M.clamp j y = y := by
  obtain ⟨h1, h2⟩ := M.mem_A_j.1 hy
  unfold clamp; rw [min_eq_left h2, max_eq_right h1]

lemma continuous_clamp (j : J) : Continuous (M.clamp j) := by unfold clamp; fun_prop

/-- Uniform prices `p`, as an element of `𝒫`. To have a function on all price vectors, prices
outside `A_j` are replaced by the closest one in `A_j`. -/
def uni (p : J → ℝ) : M.Posted := fun j ↦ PostedPrice.uniform (M.clamp j (p j)) (M.clamp_mem j _)

lemma uniform_congr {g : Good} {p p' : ℝ} (hp : p ∈ g.A) (h : p' = p) :
    PostedPrice.uniform p' (h ▸ hp) = PostedPrice.uniform p hp := by subst h; rfl

variable {M}

lemma uni_apply {p : J → ℝ} {j : J} (hp : p j ∈ (M.good j).A) :
    M.uni p j = PostedPrice.uniform (p j) hp := uniform_congr hp (M.clamp_of_mem hp)

lemma uni_apply_apply {p : J → ℝ} {j : J} (hp : p j ∈ (M.good j).A) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : M.uni p j x = p j := by
  rw [uni_apply hp, PostedPrice.uniform_apply hp hx]

lemma continuous_uni [Finite J] : Continuous M.uni := by
  cases nonempty_fintype J
  refine continuous_pi fun j ↦ ?_
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [uni, PostedPrice.dist_uniform]
  have : Continuous fun q : J → ℝ ↦ |M.clamp j (q j) - M.clamp j (p j)| :=
    (((M.continuous_clamp j).comp (continuous_apply j)).sub continuous_const).abs
  simpa using this.tendsto p

lemma uni_injOn : InjOn M.uni M.A := by
  intro p hp q hq h
  ext j
  have := congrArg (fun P ↦ P 1) (congrFun h j)
  simpa [uni_apply_apply (hp j) ⟨one_pos, le_rfl⟩, uni_apply_apply (hq j) ⟨one_pos, le_rfl⟩]
    using this

/-- The metric of the paper, the sum of the distances over goods, is equivalent to the one we
use. -/
lemma dist_le_sum [Fintype J] (P P' : M.Posted) :
    dist P P' ≤ ∑ j, dist (P j) (P' j) ∧ ∑ j, dist (P j) (P' j) ≤ Fintype.card J * dist P P' := by
  constructor
  · refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).2 fun j ↦ ?_
    exact Finset.single_le_sum (f := fun j ↦ dist (P j) (P' j)) (fun _ _ ↦ dist_nonneg)
      (Finset.mem_univ j)
  · calc ∑ j, dist (P j) (P' j) ≤ ∑ _j : J, dist P P' :=
          Finset.sum_le_sum fun j _ ↦ dist_le_pi_dist P P' j
      _ = _ := by simp

end Market

/-- One individual ask for each seller of each good. -/
abbrev Market.Asks {J : Type*} (M : Market J) : Type _ := ∀ j, AskProfile (M.good j)

/-- Posted price schedules induced by the individual asks. -/
def Market.Asks.posted {J : Type*} {M : Market J} (a : M.Asks) : M.Posted := fun j ↦ (a j).posted

/-- A family of economies `θ ∈ Θ` that satisfies Assumption 1: for each good, a demand curve that
depends on the posted prices of all goods and on the economy. The requirements of Assumption 1 on
single demand curves are part of the type `DemandCurve`. -/
structure Economy {J : Type*} (M : Market J) (Θ : Type*) where
  /-- `v_j(x; P, θ)`: marginal willingness to pay for additional units of good `j`
  once `x` units of it have been sold. -/
  v : ∀ j, M.Posted → Θ → DemandCurve (M.good j)

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-- The clearing price `c_j(P, θ) = v_j(1; P, θ)`. -/
def c (j : J) (P : M.Posted) (θ : Θ) : ℝ := (E.v j P θ).clearing

/-- The clearing prices at uniform prices `p`, as a function from price vectors to price vectors. -/
def cu (p : J → ℝ) (θ : Θ) : J → ℝ := fun j ↦ E.c j (M.uni p) θ

/-- Demand `D_j(y; P, θ)`. -/
def D (j : J) (y : ℝ) (P : M.Posted) (θ : Θ) : ℝ := (E.v j P θ).demand y

/-- Sales `x_j(P, θ)`. -/
def x (j : J) (P : M.Posted) (θ : Θ) : ℝ := sales (P j) (E.v j P θ)

/-- The marginal value `m_j(P, θ)`. -/
def m (j : J) (P : M.Posted) (θ : Θ) : ℝ := marginalValue (P j) (E.v j P θ)

/-- The fraction `σ_j(y; P, θ)` sold by a seller of good `j` asking `y`. -/
def σ (j : J) (y : ℝ) (P : M.Posted) (θ : Θ) : ℝ := share y (P j) (E.v j P θ)

/-- The volume of turnaways `q_j(y; P, θ)` at ask `y` for good `j`. -/
def q (j : J) (y : ℝ) (P : M.Posted) (θ : Θ) : ℝ := turnedAway y (P j) (E.v j P θ)

/-- Excess demand `Z_j(p, θ) = D_j(p_j; p, θ) - 1` at uniform prices `p`. -/
def Z (j : J) (p : J → ℝ) (θ : Θ) : ℝ := E.D j (p j) (M.uni p) θ - 1

/-- **Definition 1.** Competitive prices are feasible fixed points of the clearing map evaluated
at constant schedules. The elements of `W` are vectors, and `M.uni` embeds them as schedules. -/
def W (θ : Θ) : Set (J → ℝ) := {p | p ∈ M.A ∧ ∀ j, E.c j (M.uni p) θ = p j}

lemma c_mem_A (j : J) (P : M.Posted) (θ : Θ) : E.c j P θ ∈ (M.good j).A := (E.v j P θ).one_mem_A

lemma cu_mem_A (p : J → ℝ) (θ : Θ) : E.cu p θ ∈ M.A := fun j ↦ E.c_mem_A j _ θ

lemma margin_le_c (j : J) (P : M.Posted) (θ : Θ) : M.k j + M.κ ≤ E.c j P θ :=
  (E.v j P θ).one_mem.1

lemma mem_W_iff {p : J → ℝ} {θ : Θ} : p ∈ E.W θ ↔ p ∈ M.A ∧ E.cu p θ = p := by
  unfold W cu; simp [funext_iff]

/-- Excess demand is zero for all goods at a competitive equilibrium and only there. -/
theorem mem_W_iff_Z {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} : p ∈ E.W θ ↔ ∀ j, E.Z j p θ = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ⟨hp, fun j ↦ ?_⟩⟩
  · exact sub_eq_zero.2 ((demand_eq_one_iff _ (hp j)).2 (h.2 j))
  · exact (demand_eq_one_iff _ (hp j)).1 (sub_eq_zero.1 (h j))

/-- Excess demand is positive if and only if the clearing price exceeds the price. -/
lemma Z_pos_iff {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} : 0 < E.Z j p θ ↔ p j < E.cu p θ j :=
  demand_sub_one_pos_iff _ (hp j)

lemma Z_nonneg_iff {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} :
    0 ≤ E.Z j p θ ↔ p j ≤ E.cu p θ j := demand_sub_one_nonneg_iff _ (hp j)

lemma Z_eq_zero_iff {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} :
    E.Z j p θ = 0 ↔ E.cu p θ j = p j := by
  rw [Z, sub_eq_zero]; exact demand_eq_one_iff _ (hp j)

lemma Z_neg_iff {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} : E.Z j p θ < 0 ↔ E.cu p θ j < p j := by
  rw [← not_le, E.Z_nonneg_iff hp, not_le]

/-- **Lemma 1(iii)**. At uniform prices `p`, a seller asking `p_j` sells `1 + min {Z_j(p, θ),
0}` and has turnaways of volume `max {Z_j(p, θ), 0}`. -/
theorem uniform_outcome {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) (j : J) :
    E.σ j (p j) (M.uni p) θ = 1 + min (E.Z j p θ) 0 ∧
      E.q j (p j) (M.uni p) θ = max (E.Z j p θ) 0 := by
  unfold σ q Z D
  rw [Market.uni_apply (hp j)]
  exact ⟨share_uniform _ (hp j), turnedAway_uniform _ (hp j)⟩

/-- At uniform prices at which there is no excess supply of good `j`, all of it is sold, and the
marginal value is the clearing price. -/
lemma uniform_sold {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} (h : 0 ≤ E.Z j p θ) :
    E.x j (M.uni p) θ = 1 ∧ E.m j (M.uni p) θ = E.cu p θ j ∧ E.σ j (p j) (M.uni p) θ = 1 := by
  have h1 : E.x j (M.uni p) θ = 1 := by
    unfold x; rw [Market.uni_apply (hp j)]
    exact sales_uniform_eq_one _ (hp j) ((E.Z_nonneg_iff hp).1 h)
  refine ⟨h1, marginalValue_eq_clearing h1, ?_⟩
  rw [(E.uniform_outcome hp θ j).1, min_eq_right h, add_zero]

/-! ### Pricing errors -/

/-- Pricing error for one good, measured as the mean absolute deviation from its clearing price. -/
def Γat (j : J) (P : M.Posted) (θ : Θ) : ℝ := ∫ x in Ioc (0 : ℝ) 1, |P j x - E.c j P θ|

lemma Γat_eq_dist (j : J) (P : M.Posted) (θ : Θ) :
    E.Γat j P θ = dist (P j) (PostedPrice.uniform (E.c j P θ) (E.c_mem_A j P θ)) := by
  rw [PostedPrice.dist_def]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    simp only [PostedPrice.uniform_apply (E.c_mem_A j P θ) hx]

lemma Γat_nonneg (j : J) (P : M.Posted) (θ : Θ) : 0 ≤ E.Γat j P θ := by
  rw [Γat_eq_dist]; exact dist_nonneg

lemma Γat_le (j : J) (P : M.Posted) (θ : Θ) : E.Γat j P θ ≤ (M.good j).V := by
  rw [Γat_eq_dist, PostedPrice.dist_def]
  calc _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (M.good j).V :=
        setIntegral_mono (PostedPrice.integrableOn_sub _ _) (integrableOn_const (by simp))
          fun x ↦ PostedPrice.abs_sub_le_V _ _ x
    _ = _ := by simp

/-- The competitive schedules are exactly those for which the pricing error is zero for every
good. -/
theorem Γat_eq_zero_iff (P : M.Posted) (θ : Θ) :
    (∀ j, E.Γat j P θ = 0) ↔ P ∈ M.uni '' E.W θ := by
  simp only [Γat_eq_dist, dist_eq_zero]
  constructor
  · intro h
    have hA : (fun j ↦ E.c j P θ) ∈ M.A := fun j ↦ E.c_mem_A j P θ
    have hP : M.uni (fun j ↦ E.c j P θ) = P := by
      funext j; rw [Market.uni_apply (hA j)]; exact (h j).symm
    exact ⟨_, ⟨hA, fun j ↦ by rw [hP]⟩, hP⟩
  · rintro ⟨p, ⟨hp, hc⟩, rfl⟩ j
    rw [Market.uni_apply (hp j)]
    exact (Market.uniform_congr (hp j) (hc j)).symm

variable [Fintype J]

/-- Aggregate pricing error in equation (7), summed over goods. -/
def Γ (P : M.Posted) (θ : Θ) : ℝ := ∑ j, E.Γat j P θ

lemma Γ_eq_sum_Γat (P : M.Posted) (θ : Θ) : E.Γ P θ = ∑ j, E.Γat j P θ := rfl

lemma Γ_eq_sum_dist (P : M.Posted) (θ : Θ) :
    E.Γ P θ = ∑ j, dist (P j) (PostedPrice.uniform (E.c j P θ) (E.c_mem_A j P θ)) :=
  Finset.sum_congr rfl fun j _ ↦ E.Γat_eq_dist j P θ

/-- Equation (7) expressed in terms of individual asks. -/
theorem Γ_posted (a : ∀ j, AskProfile (M.good j)) (θ : Θ) :
    E.Γ (fun j ↦ (a j).posted) θ =
      ∑ j, ∫ i : Firm, |a j i - E.c j (fun j ↦ (a j).posted) θ| := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (a j).integral_posted (f := fun y ↦ |y - E.c j (fun j ↦ (a j).posted) θ|)
    (by fun_prop)

lemma Γ_nonneg (P : M.Posted) (θ : Θ) : 0 ≤ E.Γ P θ := by
  exact Finset.sum_nonneg fun j _ ↦ E.Γat_nonneg j P θ

lemma Γ_uni {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) : E.Γ (M.uni p) θ = ∑ j, |p j - E.cu p θ j| := by
  rw [Γ_eq_sum_dist]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Market.uni_apply (hp j), PostedPrice.dist_uniform]; rfl

lemma Γ_le (P : M.Posted) (θ : Θ) : E.Γ P θ ≤ Fintype.card J * M.V := by
  rw [Γ_eq_sum_Γat, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ (E.Γat_le j P θ).trans (M.V_le j)

/-- `Γ(P, θ)` is zero if and only if `P` is a competitive equilibrium of `θ`. -/
theorem Γ_eq_zero_iff (P : M.Posted) (θ : Θ) : E.Γ P θ = 0 ↔ P ∈ M.uni '' E.W θ := by
  rw [Γ_eq_sum_Γat, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ E.Γat_nonneg j P θ]
  simpa only [Finset.mem_univ, true_implies] using E.Γat_eq_zero_iff P θ

omit [Fintype J] in
/-- **Lemma 1(iv)**. The posted schedule is induced by a competitive equilibrium exactly when
almost every seller of each good sells its whole unit and has zero turnaways. -/
theorem clears_iff (a : ∀ j, AskProfile (M.good j)) (θ : Θ) :
    (∀ j, ∀ᵐ i : Firm, E.σ j (a j i) (fun j ↦ (a j).posted) θ = 1 ∧
      E.q j (a j i) (fun j ↦ (a j).posted) θ = 0) ↔
      (fun j ↦ (a j).posted) ∈ M.uni '' E.W θ := by
  set P : M.Posted := fun j ↦ (a j).posted with hP
  constructor
  · intro h
    have hx : ∀ j, sales (P j) (E.v j P θ) = 1 := by
      intro j
      have h1 : ∫ i : Firm, share (a j i) (a j).posted (E.v j P θ) = 1 := by
        have h2 : (fun i ↦ share (a j i) (a j).posted (E.v j P θ)) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
          (h j).mono fun i hi ↦ hi.1
        rw [integral_congr_ae h2]; simp
      rwa [AskProfile.integral_share] at h1
    have hc : ∀ j, ∀ᵐ i : Firm, a j i = E.c j P θ := by
      intro j
      filter_upwards [h j] with i hi
      rw [c, ← marginalValue_eq_clearing (hx j)]
      refine le_antisymm (le_marginalValue_of_share_pos ?_) ?_
      · have := hi.1; unfold σ at this; rw [this]; exact one_pos
      · exact (turnedAway_eq_zero_iff _ _ ((a j).mem i)).1 hi.2
    have hA : (fun j ↦ E.c j P θ) ∈ M.A := fun j ↦ E.c_mem_A j P θ
    have hu : M.uni (fun j ↦ E.c j P θ) = P := by
      funext j; rw [Market.uni_apply (hA j)]
      exact ((a j).posted_eq_uniform (hA j) (hc j)).symm
    exact ⟨_, ⟨hA, fun j ↦ by rw [hu]⟩, hu⟩
  · rintro ⟨p, hpW, hpP⟩ j
    have hp := hpW.1
    have hZ := (E.mem_W_iff_Z hp).1 hpW j
    have hout := E.uniform_outcome hp θ j
    rw [hZ, min_self, max_self, add_zero, hpP] at hout
    -- almost all sellers of good `j` ask `p j`
    have hae : ∀ᵐ i : Firm, a j i = p j := by
      have h1 : (a j).posted = PostedPrice.uniform (p j) (hp j) := by
        rw [← Market.uni_apply (hp j), hpP]
      have h2 := (a j).integral_posted (f := fun y ↦ |y - p j|) (by fun_prop)
      have h3 : ∫ x in Ioc (0 : ℝ) 1, |(a j).posted x - p j| = 0 := by
        rw [setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc fun x hx ↦ by
          simp [h1, PostedPrice.uniform_apply (hp j) hx]]
        simp
      rw [h3] at h2
      have hint : Integrable (fun i : Firm ↦ |a j i - p j|) volume :=
        Integrable.of_bound ((a j).aemeasurable.sub_const _).abs.aestronglyMeasurable
          (|(M.good j).abar| + |(M.good j).k| + |p j|) (Eventually.of_forall fun i ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            have h4 := (a j).mem i
            refine (abs_sub _ _).trans (add_le_add_left ?_ _)
            rw [abs_le]
            constructor
            · linarith [h4.1, neg_abs_le (M.good j).k, abs_nonneg (M.good j).abar]
            · linarith [h4.2, le_abs_self (M.good j).abar, abs_nonneg (M.good j).k])
      have h5 := (integral_eq_zero_iff_of_nonneg (fun i ↦ abs_nonneg _) hint).1 h2.symm
      filter_upwards [h5] with i hi
      exact sub_eq_zero.1 (abs_eq_zero.1 hi)
    filter_upwards [hae] with i hi
    rw [hi]; exact hout

/-! ### Continuity, existence and convergence -/

omit [Fintype J] in
/-- If clearing prices are continuous on `A`, a competitive equilibrium exists. -/
theorem nonempty_W_of_continuousOn [Finite J] (θ : Θ) (hc : ContinuousOn (fun p ↦ E.cu p θ) M.A) :
    (E.W θ).Nonempty := by
  obtain ⟨p, hp, hfix⟩ := hc.exists_fixedPt_of_isConvex_isCompact M.isCompact_A M.convex_A
    ⟨_, M.k_mem_A⟩ fun p _ ↦ E.cu_mem_A p θ
  exact ⟨p, E.mem_W_iff.2 ⟨hp, hfix⟩⟩

/-- Clearing prices are continuous functions of the posted prices of all goods. -/
def ContinuousClearing (θ : Θ) : Prop := ∀ j, Continuous fun P ↦ E.c j P θ

variable {E}

omit [Fintype J] in
lemma ContinuousClearing.continuous_cu [Finite J] {θ : Θ} (h : E.ContinuousClearing θ) :
    Continuous fun p ↦ E.cu p θ := by
  cases nonempty_fintype J
  exact continuous_pi fun j ↦ (h j).comp Market.continuous_uni

omit [Fintype J] in
lemma ContinuousClearing.nonempty_W [Finite J] {θ : Θ} (h : E.ContinuousClearing θ) :
    (E.W θ).Nonempty := by
  cases nonempty_fintype J
  exact E.nonempty_W_of_continuousOn θ h.continuous_cu.continuousOn

variable (E) in
omit [Fintype J] in
lemma continuous_Γat {θ : Θ} (h : E.ContinuousClearing θ) (j : J) :
    Continuous fun P ↦ E.Γat j P θ := by
  simp only [Γat_eq_dist]
  refine (continuous_apply j).dist ?_
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [PostedPrice.dist_uniform]
  have : Continuous fun P' ↦ |E.c j P' θ - E.c j P θ| := ((h j).sub continuous_const).abs
  simpa using this.tendsto P

lemma ContinuousClearing.continuous_Γ {θ : Θ} (h : E.ContinuousClearing θ) :
    Continuous fun P ↦ E.Γ P θ :=
  continuous_finsetSum _ fun j _ ↦ E.continuous_Γat h j

/-- If clearing prices are continuous and `Γ(P^t, θ)` goes to zero, posted prices converge to the
set of competitive equilibria of `θ`: they are eventually in each of its neighbourhoods. -/
theorem tendsto_W_of_tendsto_Γ {θ : Θ} (h : E.ContinuousClearing θ) {P : ℕ → M.Posted}
    (hP : Tendsto (fun t ↦ E.Γ (P t) θ) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝ˢ (M.uni '' E.W θ)) := by
  have hz : {p | E.Γ p θ = 0} = M.uni '' E.W θ :=
    Set.ext fun p ↦ E.Γ_eq_zero_iff p θ
  rw [← hz]
  exact h.continuous_Γ.lowerSemicontinuous.tendsto_nhdsSet (fun p ↦ E.Γ_nonneg p θ) hP

/-- At fixed `θ`, if clearing prices are continuous in posted prices and pricing error tends to
zero, distance to the set of competitive schedules tends to zero. -/
theorem tendsto_infDist_W {θ : Θ} (h : E.ContinuousClearing θ) {P : ℕ → M.Posted}
    (hP : Tendsto (fun t ↦ E.Γ (P t) θ) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (P t) (M.uni '' E.W θ)) atTop (𝓝 0) := by
  have hne : (M.uni '' E.W θ).Nonempty := h.nonempty_W.image _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Metric.thickening ε (M.uni '' E.W θ) ∈ 𝓝ˢ (M.uni '' E.W θ) :=
    Metric.isOpen_thickening.mem_nhdsSet.2 (Metric.self_subset_thickening hε _)
  filter_upwards [tendsto_W_of_tendsto_Γ h hP h1] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.mem_thickening_iff_infDist_lt hne).1 ht

/-- If the economy has a single equilibrium `p`, posted prices converge to it. -/
theorem tendsto_of_unique {θ : Θ} (h : E.ContinuousClearing θ) {p : J → ℝ} (hW : E.W θ = {p})
    {P : ℕ → M.Posted} (hP : Tendsto (fun t ↦ E.Γ (P t) θ) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (M.uni p)) := by
  have := tendsto_W_of_tendsto_Γ h hP
  rwa [hW, image_singleton, nhdsSet_singleton] at this

end Economy

end PostedPrices
