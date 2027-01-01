/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.SelfJustified

/-!
# When the range of clearing prices narrows

This file proves the positive results of Section 4.5 for uniform prices. The common
prior on a permanent economy is arbitrary.

* `Economy.IsRoot`: `r` gives the conditional clearing price of each good, that is, the unique price
  of the good that clears its market given the uniform prices of the other goods;
* `Economy.boxes`: the boxes `R⁰ = A`, `Rⁿ⁺¹ = Φ(Rⁿ)` of equation (21);
* `Economy.UniformPricing.tendsto_of_boxes`: **Theorem 5** for uniform prices: if the boxes shrink
  to a point, prices converge to it;
* `boxes_of_monotone`, `boxes_of_contraction`, `boxes_of_rank`: three ways to check that they do,
  namely substitutes (**Corollary 4**), small cross effects, and one-way dependence;
* `Economy.UniformPricing.tendsto_two_goods`: **Proposition 3**: with two goods, if all stock is
  eventually sold and the clearing prices are unique, prices converge to them;
* `Economy.UniformPricing.ae_le_clearing`: everything is sold if the first buyers would pay the
  highest ask.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {θ₀ : Θ}
  {r : (J → ℝ) → J → ℝ}

section Roots

variable [DecidableEq J]

variable (E) in
/-- For each good, `r p j` is the unique price of good `j` that clears its market if the other goods
have the prices `p`. -/
def IsRoot (θ₀ : Θ) (r : (J → ℝ) → J → ℝ) : Prop :=
  ∀ p ∈ M.A, ∀ j, r p j ∈ (M.good j).A ∧
    ∀ y ∈ (M.good j).A, E.cu (Function.update p j y) θ₀ j = y ↔ y = r p j

lemma update_mem_A {p : J → ℝ} (hp : p ∈ M.A) {j : J} {y : ℝ} (hy : y ∈ (M.good j).A) :
    Function.update p j y ∈ M.A := fun l ↦ by
  rcases eq_or_ne l j with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hp l

namespace IsRoot

variable (hr : E.IsRoot θ₀ r)

include hr

lemma mem {p : J → ℝ} (hp : p ∈ M.A) : r p ∈ M.A := fun j ↦ (hr p hp j).1

/-- The conditional clearing price does not depend on the price of the good itself. -/
lemma congr {p q : J → ℝ} (hp : p ∈ M.A) (hq : q ∈ M.A) {j : J} (h : ∀ l, l ≠ j → p l = q l) :
    r p j = r q j := by
  have h1 := ((hr p hp j).2 (r p j) (hr p hp j).1).2 rfl
  have h2 : Function.update p j (r p j) = Function.update q j (r p j) := by
    funext l
    rcases eq_or_ne l j with rfl | hl
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hl, h l hl]
  rw [h2] at h1
  exact ((hr q hq j).2 _ (hr p hp j).1).1 h1

/-- The joint clearing prices are the fixed points of the conditional ones. -/
lemma mem_W_iff {p : J → ℝ} (hp : p ∈ M.A) : p ∈ E.W θ₀ ↔ r p = p := by
  rw [E.mem_W_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ⟨hp, funext fun j ↦ ?_⟩⟩
  · refine (((hr p hp j).2 (p j) (hp j)).1 ?_).symm
    rw [Function.update_eq_self, h.2]
  · have := ((hr p hp j).2 (p j) (hp j)).2 (congrFun h j).symm
    rwa [Function.update_eq_self] at this

variable (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A)

include hc

omit hr in
lemma continuousOn_update {p : J → ℝ} (hp : p ∈ M.A) (j : J) :
    ContinuousOn (fun y ↦ E.cu (Function.update p j y) θ₀ j) (M.good j).A := by
  have h1 : Continuous fun y : ℝ ↦ Function.update p j y := continuous_const.update j continuous_id
  exact ((continuous_apply j).comp_continuousOn hc).comp h1.continuousOn
    fun _ hy ↦ update_mem_A hp hy

/-- If the price of good `j` is not below its clearing price, it is not below the conditional
one. -/
lemma le_of_cu_le {p : J → ℝ} (hp : p ∈ M.A) {j : J} (h : E.cu p θ₀ j ≤ p j) : r p j ≤ p j := by
  have hk := (M.good j).k_mem
  have h1 : ContinuousOn (fun y ↦ E.cu (Function.update p j y) θ₀ j - y) (Icc (M.good j).k (p j)) :=
    ((continuousOn_update hc hp j).sub continuousOn_id).mono fun y hy ↦ ⟨hy.1, hy.2.trans (hp j).2⟩
  have h2 : 0 ∈ Icc (E.cu (Function.update p j (p j)) θ₀ j - p j)
      (E.cu (Function.update p j (M.good j).k) θ₀ j - (M.good j).k) := by
    rw [Function.update_eq_self]
    have h3 := E.margin_le_c j (M.uni (Function.update p j (M.good j).k)) θ₀
    have := M.κ_pos
    exact ⟨by linarith, by change 0 ≤ E.c j _ θ₀ - M.k j; linarith⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (hp j).1 h1 h2
  have h3 := ((hr p hp j).2 y ⟨hy.1, hy.2.trans (hp j).2⟩).1 (by linarith [show _ - y = 0 from hy0])
  rw [← h3]; exact hy.2

/-- If the price of good `j` is not above its clearing price, it is not above the conditional
one. -/
lemma ge_of_le_cu {p : J → ℝ} (hp : p ∈ M.A) {j : J} (h : p j ≤ E.cu p θ₀ j) : p j ≤ r p j := by
  have hā := (M.good j).k_mem.2
  have h1 : ContinuousOn (fun y ↦ E.cu (Function.update p j y) θ₀ j - y)
      (Icc (p j) (M.good j).abar) :=
    ((continuousOn_update hc hp j).sub continuousOn_id).mono fun y hy ↦ ⟨(hp j).1.trans hy.1, hy.2⟩
  have h2 : 0 ∈ Icc (E.cu (Function.update p j (M.good j).abar) θ₀ j - (M.good j).abar)
      (E.cu (Function.update p j (p j)) θ₀ j - p j) := by
    rw [Function.update_eq_self]
    exact ⟨by linarith [(E.cu_mem_A (Function.update p j (M.good j).abar) θ₀ j).2,
      show (M.good j).abar = M.abar j from rfl], by linarith⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (hp j).2 h1 h2
  have h3 := ((hr p hp j).2 y ⟨(hp j).1.trans hy.1, hy.2⟩).1
    (by linarith [show _ - y = 0 from hy0])
  rw [← h3]; exact hy.1

/-- Conditional clearing prices are continuous. -/
lemma continuousOn [Finite J] : ContinuousOn r M.A := by
  have := Fintype.ofFinite J
  intro p hp
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  have hA : IsCompact (M.good j).A := isCompact_Icc
  refine hA.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall fun q hq ↦
    (hr q hq j).1) fun y hy hcl ↦ ?_
  -- along a subfilter, `r q j` converges to `y`, which is then a root at `p`
  obtain ⟨u, hu, hlim⟩ := (mapClusterPt_iff_ultrafilter).1 hcl
  refine ((hr p hp j).2 y hy).1 ?_
  have h1 : Tendsto (fun q ↦ Function.update q j (r q j)) u (𝓝[M.A] Function.update p j y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)).update j hlim
    · exact (eventually_nhdsWithin_of_forall fun q hq ↦ update_mem_A hq (hr q hq j).1).filter_mono
        hu
  have h2 := ((continuous_apply j).tendsto _).comp
    ((hc _ (update_mem_A hp hy)).tendsto.comp h1)
  refine tendsto_nhds_unique (h2.congr' ?_) hlim
  exact (eventually_nhdsWithin_of_forall fun q hq ↦
    ((hr q hq j).2 _ (hr q hq j).1).2 rfl).filter_mono hu

end IsRoot

variable (M) in
/-- The boxes of equation (21): `R⁰ = A` are all feasible price vectors, and `Rⁿ⁺¹ = Φ(Rⁿ)` consists
of those with each price between two conditional clearing prices of the good at price vectors in
`Rⁿ`. -/
def boxes (r : (J → ℝ) → J → ℝ) : ℕ → Set (J → ℝ)
  | 0 => M.A
  | n + 1 => {p | ∀ j, ∃ q ∈ boxes r n, ∃ q' ∈ boxes r n, r q j ≤ p j ∧ p j ≤ r q' j}

omit [DecidableEq J] in
lemma boxes_succ_subset (r : (J → ℝ) → J → ℝ) (h : ∀ p ∈ M.A, r p ∈ M.A) (n : ℕ) :
    boxes M r (n + 1) ⊆ boxes M r n := by
  induction n with
  | zero =>
    intro p hp j
    obtain ⟨q, hq, q', hq', h1, h2⟩ := hp j
    exact ⟨(h q hq j).1.trans h1, h2.trans (h q' hq' j).2⟩
  | succ n ih =>
    intro p hp j
    obtain ⟨q, hq, q', hq', h1⟩ := hp j
    exact ⟨q, ih hq, q', ih hq', h1⟩

omit [DecidableEq J] in
lemma boxes_subset_A (r : (J → ℝ) → J → ℝ) (h : ∀ p ∈ M.A, r p ∈ M.A) (n : ℕ) :
    boxes M r n ⊆ M.A := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact (boxes_succ_subset r h n).trans ih

/-- Self-justified sets are in all boxes. -/
lemma SelfJustifiedAt.subset_boxes {K : Set (J → ℝ)} (hK : E.SelfJustifiedAt θ₀ K) (hKA : K ⊆ M.A)
    (hr : E.IsRoot θ₀ r) (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A) (n : ℕ) : K ⊆ boxes M r n := by
  induction n with
  | zero => exact hKA
  | succ n ih =>
    intro p hp j
    obtain ⟨⟨q, h1, h2, h3⟩, q', h4, h5, h6⟩ := hK p hp j
    refine ⟨q, ih h1, q', ih h4, ?_, ?_⟩
    · rw [← h2]; exact hr.le_of_cu_le hc (hKA h1) (by rw [h2]; exact h3)
    · rw [← h5]; exact hr.ge_of_le_cu hc (hKA h4) (by rw [h5]; exact h6)

/-! ### Three ways to check the condition -/

omit [DecidableEq J] in
/-- **Substitutes**: if conditional clearing prices are nondecreasing in prices and have one fixed
point, the boxes shrink to it. -/
theorem boxes_of_monotone [Finite J] (hA : ∀ p ∈ M.A, r p ∈ M.A) (hcont : ContinuousOn r M.A)
    (hmono : ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → r p ≤ r q) {p₀ : J → ℝ}
    (huniq : ∀ p ∈ M.A, r p = p → p = p₀) : (⋂ n, boxes M r n) ⊆ {p₀} := by
  have := Fintype.ofFinite J
  have hk : M.k ∈ M.A := M.k_mem_A
  have hā : M.abar ∈ M.A := fun j ↦ ⟨(M.good j).k_mem.2, le_rfl⟩
  have hit : ∀ p ∈ M.A, ∀ n, r^[n] p ∈ M.A := fun p hp n ↦ by
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
  -- limits of the iterates are fixed points
  have hlim : ∀ p ∈ M.A, ∀ q, Tendsto (fun n ↦ r^[n] p) atTop (𝓝 q) → q = p₀ := by
    intro p hp q hq
    have hqA : q ∈ M.A := M.isCompact_A.isClosed.mem_of_tendsto hq (Eventually.of_forall (hit p hp))
    refine huniq q hqA ?_
    have h1 : Tendsto (fun n ↦ r^[n] p) atTop (𝓝[M.A] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall (hit p hp)⟩
    have h2 := (hcont q hqA).tendsto.comp h1
    refine tendsto_nhds_unique (h2.congr fun n ↦ ?_) (hq.comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp, Function.iterate_succ_apply']
  have hlow : ∀ n, r^[n] M.k ≤ r^[n + 1] M.k := fun n ↦ by
    induction n with
    | zero => exact fun j ↦ (hA _ hk j).1
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := n + 1)]
      exact hmono _ (hit _ hk n) _ (hit _ hk (n + 1)) ih
  have hhigh : ∀ n, r^[n + 1] M.abar ≤ r^[n] M.abar := fun n ↦ by
    induction n with
    | zero => exact fun j ↦ (hA _ hā j).2
    | succ n ih =>
      have h1 := hmono _ (hit _ hā (n + 1)) _ (hit _ hā n) ih
      rwa [← Function.iterate_succ_apply' r, ← Function.iterate_succ_apply' r] at h1
  have h1 : Tendsto (fun n ↦ r^[n] M.k) atTop (𝓝 p₀) := by
    have : Tendsto (fun n ↦ r^[n] M.k) atTop (𝓝 (⨆ n, r^[n] M.k)) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ hlow)
        ⟨M.abar, by rintro _ ⟨n, rfl⟩ j; exact (hit _ hk n j).2⟩
    rwa [hlim _ hk _ this] at this
  have h2 : Tendsto (fun n ↦ r^[n] M.abar) atTop (𝓝 p₀) := by
    have : Tendsto (fun n ↦ r^[n] M.abar) atTop (𝓝 (⨅ n, r^[n] M.abar)) :=
      tendsto_atTop_ciInf (antitone_nat_of_succ_le hhigh)
        ⟨M.k, by rintro _ ⟨n, rfl⟩ j; exact (hit _ hā n j).1⟩
    rwa [hlim _ hā _ this] at this
  have hbox : ∀ n, ∀ p ∈ boxes M r n, r^[n] M.k ≤ p ∧ p ≤ r^[n] M.abar := by
    intro n
    induction n with
    | zero => exact fun p hp ↦ ⟨fun j ↦ (hp j).1, fun j ↦ (hp j).2⟩
    | succ n ih =>
      intro p hp
      simp only [Function.iterate_succ_apply']
      constructor
      · intro j
        obtain ⟨q, hq, -, -, h3, -⟩ := hp j
        exact (hmono _ (hit _ hk n) q (boxes_subset_A r hA n hq) (ih q hq).1 j).trans h3
      · intro j
        obtain ⟨-, -, q, hq, -, h3⟩ := hp j
        exact h3.trans (hmono q (boxes_subset_A r hA n hq) _ (hit _ hā n) (ih q hq).2 j)
  intro p hp
  have h3 := fun n ↦ hbox n p (mem_iInter.1 hp n)
  exact le_antisymm (ge_of_tendsto' h2 fun n ↦ (h3 n).2) (le_of_tendsto' h1 fun n ↦ (h3 n).1)

omit [DecidableEq J] in
/-- **Small cross effects**: if conditional clearing prices are a contraction in a weighted maximum
norm, the boxes shrink to its fixed point. The signs of the cross effects do not matter. -/
theorem boxes_of_contraction [Finite J] (hA : ∀ p ∈ M.A, r p ∈ M.A) {w : J → ℝ} (hw : ∀ j, 0 < w j)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ p ∈ M.A, ∀ q ∈ M.A, ∀ d, (∀ l, w l * |p l - q l| ≤ d) →
      ∀ j, w j * |r p j - r q j| ≤ ρ * d) {p₀ : J → ℝ} (hp₀ : p₀ ∈ M.A) (hfix : r p₀ = p₀) :
    (⋂ n, boxes M r n) ⊆ {p₀} := by
  have := Fintype.ofFinite J
  set D : ℝ := ∑ l, w l * M.V with hD
  have hbox : ∀ n, ∀ p ∈ boxes M r n, ∀ j, w j * |p j - p₀ j| ≤ ρ ^ n * D := by
    intro n
    induction n with
    | zero =>
      intro p hp j
      rw [pow_zero, one_mul]
      have h1 : |p j - p₀ j| ≤ M.V := by
        refine le_trans ?_ (M.V_le j)
        have h2 := hp j; have h3 := hp₀ j
        unfold Good.V
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      refine (mul_le_mul_of_nonneg_left h1 (hw j).le).trans ?_
      exact Finset.single_le_sum (f := fun l ↦ w l * M.V)
        (fun l _ ↦ mul_nonneg (hw l).le M.V_nonneg) (Finset.mem_univ j)
    | succ n ih =>
      intro p hp j
      obtain ⟨q, hq, q', hq', h1, h2⟩ := hp j
      have h3 := hcontr q (boxes_subset_A r hA n hq) p₀ hp₀ _ (ih q hq) j
      have h4 := hcontr q' (boxes_subset_A r hA n hq') p₀ hp₀ _ (ih q' hq') j
      rw [hfix, ← mul_assoc, ← pow_succ'] at h3 h4
      rcases abs_cases (p j - p₀ j) with h5 | h5
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ (hw j).le) h4
        rw [h5.1]; exact (sub_le_sub_right h2 _).trans (le_abs_self _)
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ (hw j).le) h3
        rw [h5.1]; exact (neg_le_neg (sub_le_sub_right h1 _)).trans (neg_le_abs _)
  intro p hp
  refine funext fun j ↦ ?_
  have h1 : Tendsto (fun n ↦ ρ ^ n * D) atTop (𝓝 (0 * D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const D
  rw [zero_mul] at h1
  have h2 : w j * |p j - p₀ j| ≤ 0 := ge_of_tendsto' h1 fun n ↦ hbox n p (mem_iInter.1 hp n) j
  have h3 : |p j - p₀ j| ≤ 0 := by
    by_contra hcon
    linarith [mul_pos (hw j) (not_le.1 hcon)]
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

omit [DecidableEq J] in
/-- **One-way dependence**: if goods can be ranked such that each conditional clearing price depends
on the prices of lower goods alone, each step fixes the prices of one more rank. -/
theorem boxes_of_rank (hA : ∀ p ∈ M.A, r p ∈ M.A) (rank : J → ℕ)
    (hdep : ∀ p ∈ M.A, ∀ q ∈ M.A, ∀ j, (∀ l, rank l < rank j → p l = q l) → r p j = r q j)
    {p₀ : J → ℝ} (hp₀ : p₀ ∈ M.A) (hfix : r p₀ = p₀) : (⋂ n, boxes M r n) ⊆ {p₀} := by
  have hbox : ∀ n, ∀ p ∈ boxes M r n, ∀ j, rank j < n → p j = p₀ j := by
    intro n
    induction n with
    | zero => exact fun p _ j hj ↦ absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp j hj
      obtain ⟨q, hq, q', hq', h1, h2⟩ := hp j
      have h3 := fun q (hq : q ∈ boxes M r n) ↦ hdep q (boxes_subset_A r hA n hq) p₀ hp₀ j
        fun l hl ↦ ih q hq l (by omega)
      rw [h3 q hq, hfix] at h1
      rw [h3 q' hq', hfix] at h2
      exact le_antisymm h2 h1
  exact fun p hp ↦ funext fun j ↦ hbox (rank j + 1) p (mem_iInter.1 hp _) j (Nat.lt_succ_self _)

/-! ### The interval proposition -/

variable [Fintype J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j}
  {Λ : Measure (ℕ → Θ)} {β : ℝ} {a : (ℕ → Θ) → ℕ → M.Asks} {p : (ℕ → Θ) → ℕ → J → ℝ}

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- **Theorem 5** for uniform prices. The prior is arbitrary. Almost surely, if the economy is `θ₀`
from some period on, clearing prices are continuous, conditional clearing prices are unique, and the
boxes shrink to the point `p₀`, then prices converge to `p₀` and errors to zero. -/
theorem UniformPricing.tendsto_of_boxes (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.UniformPricing sig Λ β a p) : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
      ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ r, E.IsRoot θ₀ r → ∀ p₀, (⋂ n, boxes M r n) = {p₀} →
        Tendsto (p θ) atTop (𝓝 p₀) ∧ Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [h.tendsto_of_selfJustifiedAt hβ0 hβ1] with θ h1 θ₀ hθ hc r hr p₀ hbox
  -- `p₀` clears markets, since some price vector does and is in all boxes
  have hp₀ : p₀ ∈ E.W θ₀ := by
    obtain ⟨q, hq⟩ := E.nonempty_W_of_continuousOn θ₀ hc
    have hqA := (E.mem_W_iff.1 hq).1
    have h2 :=
      ((selfJustifiedAt_singleton hqA).2 hq).subset_boxes (singleton_subset_iff.2 hqA) hr hc
    have h3 : q ∈ ⋂ n, boxes M r n := mem_iInter.2 fun n ↦ h2 n rfl
    rw [hbox, mem_singleton_iff] at h3
    rwa [← h3]
  refine h1 θ₀ hθ hc p₀ hp₀ fun K hKA _ hK q hq ↦ ?_
  rw [← hbox]
  exact mem_iInter.2 fun n ↦ hK.subset_boxes hKA hr hc n hq

end Roots

/-! ### Two goods -/

/-- A continuous map of an interval into itself with one fixed point is above the diagonal below
it. -/
lemma lt_map_of_lt_fixed {l u : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc l u))
    (hmap : ∀ x ∈ Icc l u, h x ∈ Icc l u) {x₀ : ℝ} (huniq : ∀ x ∈ Icc l u, h x = x → x = x₀) {x : ℝ}
    (hx : x ∈ Icc l u) (hlt : x < x₀) : x < h x := by
  by_contra hcon
  have hl : l ∈ Icc l u := ⟨le_rfl, hx.1.trans hx.2⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1
    ((hh.sub continuousOn_id).mono (Icc_subset_Icc_right hx.2))
    (show (0 : ℝ) ∈ Icc (h x - x) (h l - l) from
      ⟨by linarith [not_lt.1 hcon], by linarith [(hmap l hl).1]⟩)
  have h1 := huniq y ⟨hy.1, hy.2.trans hx.2⟩ (by linarith [show h y - y = 0 from hy0])
  linarith [hy.2]

/-- A continuous map of an interval into itself with one fixed point is below the diagonal above
it. -/
lemma map_lt_of_fixed_lt {l u : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc l u))
    (hmap : ∀ x ∈ Icc l u, h x ∈ Icc l u) {x₀ : ℝ} (huniq : ∀ x ∈ Icc l u, h x = x → x = x₀) {x : ℝ}
    (hx : x ∈ Icc l u) (hlt : x₀ < x) : h x < x := by
  by_contra hcon
  have hu : u ∈ Icc l u := ⟨hx.1.trans hx.2, le_rfl⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.2
    ((hh.sub continuousOn_id).mono (Icc_subset_Icc_left hx.1))
    (show (0 : ℝ) ∈ Icc (h u - u) (h x - x) from
      ⟨by linarith [(hmap u hu).2], by linarith [not_lt.1 hcon]⟩)
  have h1 := huniq y ⟨hx.1.trans hy.1, hy.2⟩ (by linarith [show h y - y = 0 from hy0])
  linarith [hy.1]

/-- The geometric step of the two-good proposition. Let `f` and `g` be continuous maps between two
intervals, and let `x = f y`, `y = g x` have the unique solution `(x₀, y₀)`. Let `K` be a nonempty
compact set of points with `x ≤ f y` and `y ≤ g x`, such that for each point of `K` there is a point
of `K` with the same `x` and `x = f y`, and one with the same `y` and `y = g x`. Then `K` contains
`(x₀, y₀)` alone. -/
lemma eq_of_full_sales {l₀ u₀ l₁ u₁ : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l₁ u₁))
    (hg : ContinuousOn g (Icc l₀ u₀)) (hfm : ∀ y ∈ Icc l₁ u₁, f y ∈ Icc l₀ u₀)
    (hgm : ∀ x ∈ Icc l₀ u₀, g x ∈ Icc l₁ u₁) {x₀ y₀ : ℝ}
    (huniq : ∀ x ∈ Icc l₀ u₀, ∀ y ∈ Icc l₁ u₁, x = f y → y = g x → x = x₀ ∧ y = y₀)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKA : K ⊆ Icc l₀ u₀ ×ˢ Icc l₁ u₁)
    (h1 : ∀ z ∈ K, z.1 ≤ f z.2 ∧ z.2 ≤ g z.1)
    (h2 : ∀ z ∈ K, (∃ w ∈ K, w.1 = z.1 ∧ w.1 = f w.2) ∧ ∃ w ∈ K, w.2 = z.2 ∧ w.2 = g w.1) :
    K ⊆ {(x₀, y₀)} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  have cfg : ContinuousOn (fun x ↦ f (g x)) (Icc l₀ u₀) := hf.comp hg hgm
  have cgf : ContinuousOn (fun y ↦ g (f y)) (Icc l₁ u₁) := hg.comp hf hfm
  have ufg : ∀ x ∈ Icc l₀ u₀, f (g x) = x → x = x₀ := fun x hx h ↦
    (huniq x hx (g x) (hgm x hx) h.symm rfl).1
  have ugf : ∀ y ∈ Icc l₁ u₁, g (f y) = y → y = y₀ := fun y hy h ↦
    (huniq (f y) (hfm y hy) y hy rfl h.symm).2
  -- the lowest prices
  obtain ⟨za, hza, hamin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨zb, hzb, hbmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨⟨a, u⟩, hau, hau1, hau2⟩ := (h2 za hza).1
  obtain ⟨⟨v, b⟩, hvb, hvb1, hvb2⟩ := (h2 zb hzb).2
  simp only at hau1 hau2 hvb1 hvb2
  have hmina : ∀ z ∈ K, a ≤ z.1 := fun z hz ↦ by rw [hau1]; exact hamin hz
  have hminb : ∀ z ∈ K, b ≤ z.2 := fun z hz ↦ by rw [hvb1]; exact hbmin hz
  have hav : a ≤ v := hmina _ hvb
  have hbu : b ≤ u := hminb _ hau
  have hvA := (hKA hvb).1
  have haA := (hKA hau).1
  have hvx : v ≤ x₀ := by
    by_contra hcon
    have h3 := map_lt_of_fixed_lt cfg (fun x hx ↦ hfm _ (hgm x hx)) ufg hvA (not_le.1 hcon)
    have h4 := (h1 _ hvb).1
    simp only at h3 h4
    rw [← hvb2] at h3
    linarith
  obtain ⟨w, hw, hwu⟩ := intermediate_value_Icc' hav (hg.mono (Icc_subset_Icc haA.1 hvA.2))
    (show u ∈ Icc (g v) (g a) from ⟨by rw [← hvb2]; exact hbu, (h1 _ hau).2⟩)
  have hwA : w ∈ Icc l₀ u₀ := ⟨haA.1.trans hw.1, hw.2.trans hvA.2⟩
  have hwx : w = x₀ := by
    by_contra hcon
    have h3 := lt_map_of_lt_fixed cfg (fun x hx ↦ hfm _ (hgm x hx)) ufg hwA
      (lt_of_le_of_ne (hw.2.trans hvx) hcon)
    simp only [hwu, ← hau2] at h3
    linarith [hw.1]
  have hvx' : v = x₀ := le_antisymm hvx (hwx ▸ hw.2)
  have hx₀A : x₀ ∈ Icc l₀ u₀ := hvx' ▸ hvA
  have hu : u = g x₀ := by rw [← hwu, hwx]
  have hb : b = g x₀ := by rw [hvb2, hvx']
  have ha : a = f (g x₀) := by rw [hau2, hu]
  -- `x₀` and `g x₀` solve the equations
  have hfix : f (g x₀) = x₀ := by
    obtain ⟨x', hx', hx'0⟩ : ∃ x ∈ Icc l₀ u₀, f (g x) = x := by
      have hlu : l₀ ≤ u₀ := haA.1.trans haA.2
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hlu (cfg.sub continuousOn_id)
        (show (0 : ℝ) ∈ Icc (f (g u₀) - u₀) (f (g l₀) - l₀) from
          ⟨by linarith [(hfm _ (hgm u₀ ⟨hlu, le_rfl⟩)).2],
            by linarith [(hfm _ (hgm l₀ ⟨le_rfl, hlu⟩)).1]⟩)
      exact ⟨y, hy, by linarith [show f (g y) - y = 0 from hy0]⟩
    rw [← ufg x' hx' hx'0, hx'0]
  have hy₀ : g x₀ = y₀ := (huniq x₀ hx₀A _ (hgm _ hx₀A) hfix.symm rfl).2
  -- nothing in `K` is higher
  have key1 : ∀ z ∈ K, z.1 = x₀ := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, h3, h4⟩ := (h2 z hz).1
    simp only at h3 h4
    have hyA := (hKA hxy).2
    have h5 : y ≤ y₀ := by
      by_contra hcon
      have h6 := map_lt_of_fixed_lt cgf (fun y hy ↦ hgm _ (hfm y hy)) ugf hyA (not_le.1 hcon)
      have h7 := (h1 _ hxy).2
      simp only at h6 h7
      rw [← h4] at h6
      linarith
    have h6 : y = y₀ := le_antisymm h5 (by rw [← hy₀, ← hb]; exact hminb _ hxy)
    rw [← h3, h4, h6, ← hy₀, hfix]
  intro z hz
  obtain ⟨w, hw, h3, h4⟩ := (h2 z hz).2
  refine Prod.ext (key1 z hz) ?_
  rw [← h3, h4, key1 w hw, hy₀]

variable {M₂ : Market (Fin 2)} {E₂ : Economy M₂ Θ} {X₂ : Fin 2 → Type*}
  [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)] [MeasurableSpace Θ]
  {sig₂ : ∀ j, M₂.Asks → Θ → X₂ j} {Λ : Measure (ℕ → Θ)} {β : ℝ} {a₂ : (ℕ → Θ) → ℕ → M₂.Asks}
  {p₂ : (ℕ → Θ) → ℕ → Fin 2 → ℝ}

omit [∀ (j : Fin 2), MeasurableSingletonClass (X₂ j)] in
/-- **Proposition 3.** There are two goods and the prior is arbitrary. Almost surely, if the economy
is `θ₀` from some period on, clearing prices are continuous, conditional and joint clearing prices
are unique, and all stock is sold from some period on, then prices converge to the joint clearing
prices and errors to zero. No restriction on the range of clearing prices is needed. -/
theorem UniformPricing.tendsto_two_goods (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E₂.UniformPricing sig₂ Λ β a₂ p₂) : ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
      ContinuousOn (fun p ↦ E₂.cu p θ₀) M₂.A → ∀ r, E₂.IsRoot θ₀ r → ∀ p₀, E₂.W θ₀ = {p₀} →
        (∀ᶠ t in atTop, ∀ j, E₂.x j (a₂ θ t).posted (θ t) = 1) →
          Tendsto (p₂ θ) atTop (𝓝 p₀) ∧
            Tendsto (fun t ↦ E₂.Γ (a₂ θ t).posted (θ t)) atTop (𝓝 0) := by
  filter_upwards [h.selfJustifiedAt hβ0 hβ1, h.tendsto_of_limit_subset, h.posted]
    with θ h1 h2 hP θ₀ hθ hc r hr p₀ hW hfull
  -- limit points `q` satisfy `q j ≤ c q j`
  set K := {q | MapClusterPt q atTop (p₂ θ)} with hKd
  obtain ⟨-, hK, hKA, hKj⟩ := h1 θ₀ hθ hc
  have hp₀ : p₀ ∈ E₂.W θ₀ := by rw [hW]; rfl
  have hp₀' := E₂.mem_W_iff.1 hp₀
  have hsold : ∀ᶠ t in atTop, p₂ θ t ∈ {q | q ∈ M₂.A ∧ ∀ j, q j ≤ E₂.cu q θ₀ j} := by
    filter_upwards [hfull, hθ] with t ht hθt
    refine ⟨(hP t).1, fun j ↦ ?_⟩
    have h3 := ht j
    rw [(hP t).2, hθt] at h3
    have h4 := E₂.uniform_outcome (hP t).1 θ₀ j
    have hu : M₂.uni (p₂ θ t) j = PostedPrice.uniform (p₂ θ t j) ((hP t).1 j) := Market.uni_apply _
    have h5 : sales (PostedPrice.uniform (p₂ θ t j) ((hP t).1 j)) (E₂.v j (M₂.uni (p₂ θ t)) θ₀) =
        1 := by
      rw [← hu]; exact h3
    rw [sales_uniform] at h5
    refine (demand_sub_one_nonneg_iff _ ((hP t).1 j)).1 ?_
    linarith [min_le_left ((E₂.v j (M₂.uni (p₂ θ t)) θ₀).demand (p₂ θ t j)) 1]
  have hcl : IsClosed {q | q ∈ M₂.A ∧ ∀ j, q j ≤ E₂.cu q θ₀ j} := by
    have : {q | q ∈ M₂.A ∧ ∀ j, q j ≤ E₂.cu q θ₀ j} =
        ⋂ j, {q | q ∈ M₂.A ∧ q j ≤ E₂.cu q θ₀ j} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j ↦ ⟨h.1, h.2 j⟩, fun h ↦ ⟨(h 0).1, fun j ↦ (h j).2⟩⟩
    rw [this]
    refine isClosed_iInter fun j ↦ ?_
    have h3 := ContinuousOn.preimage_isClosed_of_isClosed
      (((continuous_apply j).comp_continuousOn hc).sub (continuous_apply j).continuousOn)
      M₂.isCompact_A.isClosed (isClosed_Ici (a := (0 : ℝ)))
    convert h3 using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, Function.comp, Pi.sub_apply,
      sub_nonneg]
  have hKs : ∀ q ∈ K, ∀ j, q j ≤ r q j := fun q hq j ↦
    hr.ge_of_le_cu hc (hKA hq) ((mapClusterPt_mem hcl hsold hq).2 j)
  -- the conditional clearing prices as functions of one price
  let f : ℝ → ℝ := fun y ↦ r ![p₀ 0, y] 0
  let g : ℝ → ℝ := fun x ↦ r ![x, p₀ 1] 1
  have hmem : ∀ {x y : ℝ}, x ∈ (M₂.good 0).A → y ∈ (M₂.good 1).A → (![x, y] : Fin 2 → ℝ) ∈ M₂.A :=
    fun hx hy ↦ Fin.forall_fin_two.2 ⟨hx, hy⟩
  have hrf : ∀ q ∈ M₂.A, r q 0 = f (q 1) :=
    fun q hq ↦ hr.congr hq (hmem (hp₀'.1 0) (hq 1)) fun l hl ↦ by
    have : l = 1 := by omega
    subst this; rfl
  have hrg : ∀ q ∈ M₂.A, r q 1 = g (q 0) :=
    fun q hq ↦ hr.congr hq (hmem (hq 0) (hp₀'.1 1)) fun l hl ↦ by
    have : l = 0 := by omega
    subst this; rfl
  have hrc := hr.continuousOn hc
  have cf : ContinuousOn f (M₂.good 1).A := by
    refine ((continuous_apply 0).comp_continuousOn hrc).comp (f := fun y : ℝ ↦
      (![p₀ 0, y] : Fin 2 → ℝ))
      (Continuous.continuousOn ?_) fun y hy ↦ hmem (hp₀'.1 0) hy
    exact continuous_pi (Fin.forall_fin_two.2 ⟨continuous_const, continuous_id⟩)
  have cg : ContinuousOn g (M₂.good 0).A := by
    refine ((continuous_apply 1).comp_continuousOn hrc).comp (f := fun x : ℝ ↦
      (![x, p₀ 1] : Fin 2 → ℝ))
      (Continuous.continuousOn ?_) fun x hx ↦ hmem hx (hp₀'.1 1)
    exact continuous_pi (Fin.forall_fin_two.2 ⟨continuous_id, continuous_const⟩)
  refine h2 θ₀ hθ hc p₀ hp₀ fun q hq ↦ ?_
  have hpair : Continuous fun q : Fin 2 → ℝ ↦ (q 0, q 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have key := eq_of_full_sales (K := (fun q : Fin 2 → ℝ ↦ (q 0, q 1)) '' K) cf cg
    (fun y hy ↦ (hr _ (hmem (hp₀'.1 0) hy) 0).1) (fun x hx ↦ (hr _ (hmem hx (hp₀'.1 1)) 1).1)
    (x₀ := p₀ 0) (y₀ := p₀ 1) ?_ (hK.image hpair) ?_ ?_ ?_
  · have h3 := key ⟨q, hq, rfl⟩
    rw [mem_singleton_iff, Prod.mk.injEq] at h3
    exact funext (Fin.forall_fin_two.2 h3)
  · -- joint clearing prices are unique
    intro x hx y hy h3 h4
    have hq := hmem hx hy
    have h5 : (![x, y] : Fin 2 → ℝ) ∈ E₂.W θ₀ := by
      rw [hr.mem_W_iff hq]
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [hrf _ hq]; exact h3.symm
      · rw [hrg _ hq]; exact h4.symm
    rw [hW, mem_singleton_iff] at h5
    exact ⟨congrFun h5 0, congrFun h5 1⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hKA hq 0, hKA hq 1⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · have := hKs q hq 0; rwa [hrf q (hKA hq)] at this
    · have := hKs q hq 1; rwa [hrg q (hKA hq)] at this
  · -- in some limit point with the same price, the price is the conditional clearing price
    have h3 : ∀ q ∈ K, ∀ j, ∃ w ∈ K, w j = q j ∧ w j = r w j := by
      intro q hq j
      obtain ⟨w, hw, h4, h5⟩ := (hKj q hq j).1
      refine ⟨w, hw, h4, le_antisymm (hKs w hw j) (hr.le_of_cu_le hc (hKA hw) ?_)⟩
      rw [h4]; exact h5
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, h4, h5⟩ := h3 q hq 0
    obtain ⟨w', hw', h6, h7⟩ := h3 q hq 1
    refine ⟨⟨_, ⟨w, hw, rfl⟩, h4, ?_⟩, _, ⟨w', hw', rfl⟩, h6, ?_⟩
    · rw [hrf w (hKA hw)] at h5; exact h5
    · rw [hrg w' (hKA hw')] at h7; exact h7

/-! ### When everything is sold -/

/-- **Full sales from primitives.** If the first buyers of good `j` would pay the highest ask, then
almost surely the price of good `j` never exceeds its clearing price, and so everything is sold:
otherwise a firm would undercut the others by any small amount. -/
theorem UniformPricing.ae_le_clearing {J : Type*} {M : Market J} {E : Economy M Θ}
    {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    {sig : ∀ j, M.Asks → Θ → X j} {a : (ℕ → Θ) → ℕ → M.Asks} {p : (ℕ → Θ) → ℕ → J → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.UniformPricing sig Λ β a p) {j : J}
    (hfirst : ∀ P θ, ∀ y ∈ (M.good j).A, y < M.abar j → 0 < E.D j y P θ) :
    ∀ᵐ θ ∂Λ, ∀ t, p θ t j ≤ E.cu (p θ t) (θ t) j ∧ E.x j (a θ t).posted (θ t) = 1 := by
  obtain ⟨Q, φ, hQ, hopt, hid, hT, hac, hask⟩ := h.firm j
  have h1 := ae_of_ae_map hT (hac.ae_le
    (ae_all_iff.2 fun n ↦ ae_sold_of_le_marginal hβ0 hβ1 hopt hid n))
  filter_upwards [h.posted, h1, hask] with θ hP h1 h2 t
  have h1 := h1 t
  rw [h2 t] at h1
  have hA := (hP t).1
  have hsold : E.σ j (p θ t j) (M.uni (p θ t)) (θ t) = 1 := by
    rw [← (hP t).2]
    refine h1 ?_
    -- the ask does not exceed the marginal value
    change p θ t j ≤ marginalValue ((a θ t).posted j) (E.v j (a θ t).posted (θ t))
    rw [(hP t).2]
    refine le_of_forall_lt fun y hy ↦ ?_
    by_contra hcon
    -- a lower ask that finds no buyers: demand at it does not exceed supply below it, which is zero
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have hzk : M.k j ≤ z := by
      by_contra hz3
      have h3 := margin_le_marginalValue (M.uni (p θ t) j) (E.v j (M.uni (p θ t)) (θ t))
      have h4 : (M.good j).k = M.k j := rfl
      have := (M.good j).κ_pos
      linarith [not_le.1 hz3, not_lt.1 hcon]
    have hzA : z ∈ (M.good j).A := ⟨hzk, hz2.le.trans (hA j).2⟩
    have h3 : marginalValue (M.uni (p θ t) j) (E.v j (M.uni (p θ t)) (θ t)) ≤ z :=
      (not_lt.1 hcon).trans hz1.le
    have h4 := (turnedAway_eq_zero_iff (M.uni (p θ t) j) (E.v j (M.uni (p θ t)) (θ t)) hzA).2 h3
    have h5 : (M.uni (p θ t) j).supply z = 0 := by
      rw [Market.uni_apply (hA j)]
      refine le_antisymm ?_ (PostedPrice.supply_nonneg _ _)
      calc _ ≤ (PostedPrice.uniform (p θ t j) (hA j)).supplyBelow (p θ t j) :=
            PostedPrice.supply_le_supplyBelow _ hz2
        _ = 0 := supplyBelow_uniform (hA j) le_rfl
    unfold turnedAway at h4
    rw [h5, sub_zero] at h4
    have h6 := hfirst (M.uni (p θ t)) (θ t) z hzA (hz2.trans_le (hA j).2)
    have h7 := le_max_left ((E.v j (M.uni (p θ t)) (θ t)).demand z) 0
    rw [h4] at h7
    exact absurd h6 (not_lt.2 h7)
  rw [(E.uniform_outcome hA (θ t) j).1] at hsold
  have h6 : 0 ≤ E.Z j (p θ t) (θ t) := by
    by_contra hcon
    rw [min_eq_left (not_le.1 hcon).le] at hsold
    linarith [not_le.1 hcon]
  refine ⟨(E.Z_nonneg_iff hA).1 h6, ?_⟩
  rw [(hP t).2]
  exact (E.uniform_sold hA h6).1

omit [MeasurableSpace Θ] in
/-- The first buyers would pay the highest ask if the range of asks is narrow:
`abar j ≤ k j + κ + b`. -/
lemma demand_pos_of_narrow {J : Type*} {M : Market J} {E : Economy M Θ} {j : J}
    (h : M.abar j ≤ M.k j + M.κ + M.b) (P : M.Posted) (θ : Θ) {y : ℝ} (hyA : y ∈ (M.good j).A)
    (hy : y < M.abar j) : 0 < E.D j y P θ := by
  set v := E.v j P θ
  -- otherwise all values are below `y`, but then the slope bound contradicts `k + κ ≤ v 1`
  by_contra hcon
  have h0 : v.demand y = 0 := le_antisymm (not_lt.1 hcon) (v.demand_nonneg y)
  have hb := M.b_pos
  have h1 : M.k j + M.κ ≤ v 1 := v.one_mem.1
  have h2 : ∀ x ∈ Ioc (0 : ℝ) 1, M.b * (1 - x) < y - M.k j - M.κ := by
    intro x hx
    have h3 : v x < y := (v.apply_lt_iff hyA.1 hx.1).2 (by rw [h0]; exact hx.1)
    have h4 : v 1 ≤ v x := v.le_of_le hx.1 hx.2
    have h5 := (v.slope hx.1 hx.2 ⟨v.one_mem_A.1.trans h4, h3.le.trans hyA.2⟩ v.one_mem_A).1
    have h6 : (M.good j).b = M.b := rfl
    rw [h6] at h5
    linarith
  set e := M.b - (y - M.k j - M.κ) with he
  have he0 : 0 < e := by linarith
  have hx : min 1 (e / (2 * M.b)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have h7 := h2 _ hx
  have h8 : M.b * min 1 (e / (2 * M.b)) ≤ e / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans_eq ?_
    field_simp
  nlinarith

end Economy


end PostedPrices
