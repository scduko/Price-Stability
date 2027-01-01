/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.IntervalResult
public import CompetitiveEquilibriumStability.DiffusePriors.WideRange

/-!
# Conditional clearing prices and their boxes: equation (20) and remarks (Section 4.5)

Theorem 5 iterates the range of conditional clearing prices, starting from all feasible prices. This
file proves the statements around it.

* `Economy.UniformPricing.contacts`: equation (20), about the limit points of uniform prices;
* `Economy.IsRoot.mono_of_demand`: if higher prices of the other goods raise the demand for a good,
  they raise its conditional clearing price;
* `Economy.W_subset_boxes`: the boxes contain every joint equilibrium;
* `Economy.IsRoot.exists_fixed`: conditional clearing prices have a fixed point;
* `Economy.IsRoot.W_eq_of_boxes`: joint equilibrium is unique if and only if the fixed point is;
* `WideRange.boxes_succ`: in the example of Online Appendix OA.5.2, all boxes after the first are
  equal to `[3/2, 6]²`. So Theorem 5 does not apply, even though the equilibrium is unique.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

namespace Economy

variable {J : Type*} [DecidableEq J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {θ₀ : Θ}
  {r : (J → ℝ) → J → ℝ}

/-- The boxes contain every competitive equilibrium. -/
theorem W_subset_boxes (hr : E.IsRoot θ₀ r) (n : ℕ) : E.W θ₀ ⊆ boxes M r n := by
  intro p hp
  have hpA : p ∈ M.A := (E.mem_W_iff.1 hp).1
  have hfix := (hr.mem_W_iff hpA).1 hp
  induction n with
  | zero => exact hpA
  | succ n ih => exact fun j ↦ ⟨p, ih, p, ih, (congrFun hfix j).le, (congrFun hfix j).ge⟩

/-- **Corollary 4**. Monotone conditional clearing prices and a unique equilibrium force
the intersection of the boxes to be exactly that equilibrium. -/
theorem IsRoot.boxes_eq_of_monotone [Finite J] {p : J → ℝ}
    (hr : E.IsRoot θ₀ r) (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A)
    (hm : ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → r p ≤ r q)
    (hu : E.W θ₀ = {p}) : (⋂ n, boxes M r n) = {p} := by
  have huniq : ∀ q ∈ M.A, r q = q → q = p := by
    intro q hq he
    have hw := (hr.mem_W_iff hq).2 he
    rwa [hu, mem_singleton_iff] at hw
  refine (boxes_of_monotone (fun _ hp ↦ hr.mem hp)
    (hr.continuousOn hc) hm huniq).antisymm ?_
  rw [← hu]
  exact subset_iInter (W_subset_boxes hr)

/-- Conditional clearing prices have a fixed point if demand is continuous. (The fixed point is
a competitive equilibrium, which exists by `Economy.ContinuousClearing.nonempty_W`.) -/
theorem IsRoot.exists_fixed [Finite J] (hr : E.IsRoot θ₀ r) (hc : E.ContinuousClearing θ₀) :
    ∃ p ∈ M.A, r p = p := by
  cases nonempty_fintype J
  obtain ⟨p, hp⟩ := hc.nonempty_W
  have hpA : p ∈ M.A := (E.mem_W_iff.1 hp).1
  exact ⟨p, hpA, (hr.mem_W_iff hpA).1 hp⟩

/-- If the boxes shrink to a point and demand is continuous, this point is the only equilibrium. -/
theorem IsRoot.W_eq_of_boxes [Finite J] (hr : E.IsRoot θ₀ r) (hc : E.ContinuousClearing θ₀)
    {p₀ : J → ℝ} (h : ⋂ n, boxes M r n = {p₀}) : E.W θ₀ = {p₀} := by
  cases nonempty_fintype J
  have hsub : E.W θ₀ ⊆ {p₀} := h ▸ subset_iInter (W_subset_boxes hr)
  obtain ⟨p, hp⟩ := hc.nonempty_W
  have : p = p₀ := hsub hp
  exact hsub.antisymm (singleton_subset_iff.2 (this ▸ hp))

/-- The two inequalities of equation (20) for a self-justified set. -/
theorem SelfJustifiedAt.contacts {K : Set (J → ℝ)} (hK : E.SelfJustifiedAt θ₀ K) (hKA : K ⊆ M.A)
    (hr : E.IsRoot θ₀ r) (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A) :
    ∀ p ∈ K, ∀ j, (∃ q ∈ K, q j = p j ∧ r q j ≤ p j) ∧ ∃ q ∈ K, q j = p j ∧ p j ≤ r q j := by
  intro p hp j
  obtain ⟨⟨q, hq, h1, h2⟩, q', hq', h3, h4⟩ := hK p hp j
  exact ⟨⟨q, hq, h1, h1 ▸ hr.le_of_cu_le hc (hKA hq) (h1.symm ▸ h2)⟩,
    q', hq', h3, h3 ▸ hr.ge_of_le_cu hc (hKA hq') (h3.symm ▸ h4)⟩

/-- **Equation (20).** Suppose that prices are uniform within markets. Almost surely, if the economy
is `θ₀` from some period on, clearing prices are continuous and conditional clearing prices are
unique, then for every limit point `p` of the price vectors and every good `j`, there are limit
points `q` and `q'` with the same price of good `j` and `r_j(q) ≤ p_j ≤ r_j(q')`. The prior is
arbitrary. -/
theorem UniformPricing.contacts [Finite J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j}
    {Λ : Measure (ℕ → Θ)} {β : ℝ} {a : (ℕ → Θ) → ℕ → M.Asks} {p : (ℕ → Θ) → ℕ → J → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.UniformPricing sig Λ β a p) :
    ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) → ContinuousOn (fun p ↦ E.cu p θ₀) M.A →
      ∀ r, E.IsRoot θ₀ r → ∀ x, MapClusterPt x atTop (p θ) → ∀ j,
        (∃ q, MapClusterPt q atTop (p θ) ∧ q j = x j ∧ r q j ≤ x j) ∧
          ∃ q, MapClusterPt q atTop (p θ) ∧ q j = x j ∧ x j ≤ r q j := by
  cases nonempty_fintype J
  filter_upwards [h.selfJustifiedAt hβ0 hβ1] with θ hθ θ₀ h0 hc r hr x hx j
  obtain ⟨-, -, hKA, hK⟩ := hθ θ₀ h0 hc
  exact hK.contacts hKA hr hc x hx j

/-- **Substitutes.** If raising the prices of the other goods weakly raises the demand for good `j`
at every price, then it weakly raises the conditional clearing price of good `j`. If this is so for
all goods, then Corollary 4, `Economy.boxes_of_monotone`, applies. -/
theorem IsRoot.mono_of_demand (hr : E.IsRoot θ₀ r) (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A)
    {j : J}
    (hmono : ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → p j = q j →
      E.D j (p j) (M.uni p) θ₀ ≤ E.D j (p j) (M.uni q) θ₀) :
    ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → r p j ≤ r q j := by
  intro p hp q hq hpq
  obtain ⟨hy, h1⟩ := hr p hp j
  set y := r p j with hydef
  have hp' := update_mem_A hp hy
  have hq' := update_mem_A hq hy
  have hD := hmono _ hp' _ hq' (update_le_update_iff.2 ⟨le_rfl, fun l _ ↦ hpq l⟩) (by
    rw [Function.update_self, Function.update_self])
  rw [Function.update_self] at hD
  have h2 : 0 ≤ E.D j y (M.uni (Function.update p j y)) θ₀ - 1 :=
    (demand_sub_one_nonneg_iff (E.v j (M.uni (Function.update p j y)) θ₀) hy).2 ((h1 y hy).2 rfl).ge
  have h3 : y ≤ E.cu (Function.update q j y) θ₀ j :=
    (demand_sub_one_nonneg_iff (E.v j (M.uni (Function.update q j y)) θ₀) hy).1 (by
      change 0 ≤ E.D j y (M.uni (Function.update q j y)) θ₀ - 1; linarith)
  have h4 := hr.ge_of_le_cu hc hq' (j := j) (by rwa [Function.update_self])
  rw [Function.update_self] at h4
  exact h4.trans_eq (hr.congr hq' hq fun l hl ↦ Function.update_of_ne hl _ _)

end Economy

namespace WideRange

/-- The conditional clearing price of good `j` as a function of both prices. -/
def root (p : Fin 2 → ℝ) (j : Fin 2) : ℝ := react j (p (1 - j))

/-- `root` gives the conditional clearing prices, in every state. -/
theorem isRoot (s : State) : economy.IsRoot s root := by
  intro p hp j
  have hr := react_mem j (p (1 - j))
  refine ⟨⟨by change (0 : ℝ) ≤ _; exact le_trans (by norm_num) hr.1,
    by change _ ≤ (7 : ℝ); exact hr.2.trans (by norm_num)⟩, fun y hy ↦ ?_⟩
  rw [cu_eq (Economy.update_mem_A hp hy)]
  unfold clear
  rw [Function.update_self, Function.update_of_ne (one_sub_ne j)]
  exact min_react_eq_iff hy.2

lemma react_ends : (react 0 (3 / 2) = 3 / 2 ∧ react 0 6 = 6) ∧ react 1 (3 / 2) = 6 ∧ react 1 6 =
    3 / 2 := by
  have h1 : f (3 / 2) = 3 / 2 := by
    unfold f; rw [clamp_of_mem le_rfl (by norm_num)]; norm_num
  have h2 : f 6 = 6 := by
    unfold f; rw [clamp_of_mem (by norm_num) le_rfl]; norm_num
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · change 15 / 2 - f (3 / 2) = 6; rw [h1]; norm_num
  · change 15 / 2 - f 6 = 3 / 2; rw [h2]; norm_num

/-- Every price in `[3/2, 6]` lies between two conditional clearing prices at corners of
`[3/2, 6]²`. -/
lemma exists_corners (j : Fin 2) : ∃ x ∈ ({3 / 2, 6} : Set ℝ), ∃ y ∈ ({3 / 2, 6} : Set ℝ),
    react j x = 3 / 2 ∧ react j y = 6 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := react_ends
  revert j
  refine Fin.forall_fin_two.2 ⟨⟨3 / 2, by simp, 6, by simp, h1, h2⟩, 6, by simp,
    3 / 2, by simp, h4, h3⟩

/-- **The whole box `[3/2, 6]²` survives every further round** in the example with two goods. -/
theorem boxes_succ (n : ℕ) :
    Economy.boxes market root (n + 1) = {p | ∀ j, 3 / 2 ≤ p j ∧ p j ≤ 6} := by
  -- a set of prices that contains the corners is mapped to the box
  have key : ∀ m, {p : Fin 2 → ℝ | ∀ j, 3 / 2 ≤ p j ∧ p j ≤ 6} ⊆ Economy.boxes market root m →
      Economy.boxes market root (m + 1) = {p | ∀ j, 3 / 2 ≤ p j ∧ p j ≤ 6} := by
    intro m hm
    ext p
    constructor
    · intro hp j
      obtain ⟨q, -, q', -, h1, h2⟩ := hp j
      exact ⟨(react_mem j _).1.trans h1, h2.trans (react_mem j _).2⟩
    · intro hp j
      obtain ⟨x, hx, y, hy, h1, h2⟩ := exists_corners j
      have hmem : ∀ z ∈ ({3 / 2, 6} : Set ℝ),
          (fun _ : Fin 2 ↦ z) ∈ Economy.boxes market root m := by
        intro z hz
        refine hm fun _ ↦ ?_
        rcases hz with rfl | rfl <;> norm_num
      refine ⟨_, hmem x hx, _, hmem y hy, ?_, ?_⟩
      · change react j x ≤ _; rw [h1]; exact (hp j).1
      · change _ ≤ react j y; rw [h2]; exact (hp j).2
  induction n with
  | zero =>
    refine key 0 fun p hp ↦ ?_
    exact mem_A.2 fun j ↦ ⟨le_trans (by norm_num) (hp j).1, (hp j).2.trans (by norm_num)⟩
  | succ n ih => exact key (n + 1) ih.ge

/-- So the condition of the interval result fails in this example, although the equilibrium is
unique. -/
theorem boxes_ne_singleton (s : State) :
    (∃ p₀, economy.W s = {p₀}) ∧ ∀ p₀, ⋂ n, Economy.boxes market root n ≠ {p₀} := by
  refine ⟨⟨_, W_eq s⟩, fun p₀ h ↦ ?_⟩
  have hmem : ∀ z ∈ ({3 / 2, 6} : Set ℝ),
      (fun _ : Fin 2 ↦ z) ∈ ⋂ n, Economy.boxes market root n := by
    intro z hz
    refine mem_iInter.2 fun n ↦ ?_
    have hz' : (fun _ : Fin 2 ↦ z) ∈ Economy.boxes market root (n + 1) := by
      rw [boxes_succ]; intro _
      rcases hz with rfl | rfl <;> norm_num
    exact Economy.boxes_succ_subset root (fun p hp ↦ (isRoot s).mem hp) n hz'
  rw [h] at hmem
  have h1 := congrFun ((hmem (3 / 2) (by simp)).trans (hmem 6 (by simp)).symm) 0
  norm_num at h1

end WideRange

end PostedPrices
