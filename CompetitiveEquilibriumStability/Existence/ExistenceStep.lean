/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.OneMarket
public import CompetitiveEquilibriumStability.Existence.PostedFixedPoint
public import PostedPrices.Equilibrium.Plans

/-!
# Posted prices for all goods in one period

Step 3 of the proof of Lemma OA.2 uses Schauder's fixed point theorem. For each good a partition
of pasts describes the information available to its sellers. `Existence.exists_prices` finds
posted prices that depend only on that information and maximise expected current profit in each
cell. `Existence.exists_path` in `ExistencePath` applies this result period by period.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Existence

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [Fintype Θ] {E : Economy M Θ}

section step

variable {Z : Type*} [Fintype Z]

open Classical in
/-- The pairs of a past in `C` and a present economy that have positive probability. -/
abbrev Cases (W : Z → Θ → ℝ) (C : Set Z) : Type _ := {p : Z × Θ // p.1 ∈ C ∧ 0 < W p.1 p.2}

open Classical in
lemma sum_cases (W : Z → Θ → ℝ) (hW : ∀ z c, 0 ≤ W z c) (C : Set Z) (F : Z → Θ → ℝ) :
    ∑ p : Cases W C, W p.1.1 p.1.2 * F p.1.1 p.1.2 =
      ∑ z, ∑ c, (if z ∈ C then W z c else 0) * F z c := by
  rw [← Fintype.sum_prod_type' (f := fun z c ↦ (if z ∈ C then W z c else 0) * F z c),
    ← Finset.sum_subtype (p := fun p : Z × Θ ↦ p.1 ∈ C ∧ 0 < W p.1 p.2)
      (Finset.univ.filter fun p : Z × Θ ↦ p.1 ∈ C ∧ 0 < W p.1 p.2)
      (fun p ↦ by simp) (fun p ↦ W p.1 p.2 * F p.1 p.2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : p.1 ∈ C
  · rcases (hW p.1 p.2).eq_or_lt with h2 | h2
    · simp [h1, ← h2]
    · simp [h1, h2]
  · simp [h1]

variable (E) in
/-- The demand curves that the firms of good `j` consider possible if they know that the past is in
`C`, and all firms post the prices `P z` after the past `z`. -/
def curves (W : Z → Θ → ℝ) (C : Set Z) (j : J) (P : Z → M.Posted) (p : Cases W C) :
    DemandCurve (M.good j) := E.v j (P p.1.1) p.1.2

open Classical in
/-- The probability of `C`. -/
def total (W : Z → Θ → ℝ) (C : Set Z) : ℝ := ∑ p : Cases W C, W p.1.1 p.1.2

lemma total_pos (W : Z → Θ → ℝ) (C : Set Z) [Nonempty (Cases W C)] : 0 < total W C := by
  classical
  exact Finset.sum_pos (fun p _ ↦ p.2.2) Finset.univ_nonempty

/-- The probabilities given `C`. -/
def weights (W : Z → Θ → ℝ) (C : Set Z) (p : Cases W C) : ℝ := W p.1.1 p.1.2 / total W C

lemma weights_pos (W : Z → Θ → ℝ) (C : Set Z) [Nonempty (Cases W C)] (p : Cases W C) :
    0 < weights W C p := div_pos p.2.2 (total_pos W C)

lemma sum_weights (W : Z → Θ → ℝ) (C : Set Z) [Nonempty (Cases W C)] [Fintype (Cases W C)] :
    ∑ p, weights W C p = 1 := by
  classical
  simp only [weights]
  rw [← Finset.sum_div]
  convert div_self (total_pos W C).ne'
  unfold total
  congr!

open Classical in
variable (E) in
/-- The prices that the firms of good `j` post in answer to `P` if they know that the past is in
`C`. -/
def answer (W : Z → Θ → ℝ) (C : Set Z) (j : J) (P : Z → M.Posted) : PostedPrice (M.good j) :=
  if h : Nonempty (Cases W C) then
    haveI := h
    OneMarket.sched (curves E W C j P) (weights_pos W C) (sum_weights W C)
  else PostedPrice.uniform (M.k j) (M.good j).k_mem

open Classical in
/-- **Prices in one period.** Sellers of good `j` cannot distinguish pasts `z` and `z'` when
`Rel j z z'` holds. Give each past `z` and current state `c` nonnegative weight `W z c`. There are
posted price schedules constant on the corresponding information cells such that every price on a
schedule maximises weighted current profit within its cell. In each case of positive weight, each
such ask sells either a whole unit or none. -/
theorem exists_prices (hcont : ∀ j c x, 0 < x → Continuous fun P ↦ E.v j P c x)
    (W : Z → Θ → ℝ) (hW : ∀ z c, 0 ≤ W z c) (Rel : J → Z → Z → Prop)
    (hrefl : ∀ j z, Rel j z z) (hsymm : ∀ j z z', Rel j z z' → Rel j z' z)
    (htrans : ∀ j z z' z'', Rel j z z' → Rel j z' z'' → Rel j z z'') :
    ∃ N : Z → M.Posted, (∀ j z z', Rel j z z' → N z j = N z' j) ∧
      (∀ j z, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ (M.good j).A,
        ∑ z', ∑ c, (if z' ∈ {z' | Rel j z z'} then W z' c else 0) *
            ((y - M.k j) * E.σ j y (N z') c) ≤
          ∑ z', ∑ c, (if z' ∈ {z' | Rel j z z'} then W z' c else 0) *
            ((N z j x - M.k j) * E.σ j (N z j x) (N z') c)) ∧
      ∀ j z c, 0 < W z c → ∀ x ∈ Ioc (0 : ℝ) 1,
        E.σ j (N z j x) (N z) c = 0 ∨ E.σ j (N z j x) (N z) c = 1 := by
  have := Fintype.ofFinite J
  let cell : J → Z → Set Z := fun j z ↦ {z' | Rel j z z'}
  let F : (∀ c : Z × J, PostedPrice (M.good c.2)) → ∀ c : Z × J, PostedPrice (M.good c.2) :=
    fun P c ↦ answer E W (cell c.2 c.1) c.2 fun z l ↦ P (z, l)
  have hF : Continuous F := by
    refine continuous_pi fun c ↦ ?_
    simp only [F, answer]
    by_cases h : Nonempty (Cases W (cell c.2 c.1))
    · simp only [dite_eq_left h]
      refine OneMarket.continuous_sched (fun p x hx ↦ ?_) _ _
      exact (hcont c.2 p.1.2 x hx).comp (continuous_pi fun l ↦ continuous_apply _)
    · simp only [dite_eq_right h]; exact continuous_const
  obtain ⟨P, hP⟩ := PostedPrice.exists_fixedPoint F hF
  let N : Z → M.Posted := fun z l ↦ P (z, l)
  have hN : ∀ z j, N z j = answer E W (cell j z) j N := fun z j ↦ (congrFun hP (z, j)).symm
  refine ⟨N, fun j z z' h ↦ ?_, fun j z x hx y hy ↦ ?_, fun j z c hc x hx ↦ ?_⟩
  · have : cell j z = cell j z' := by
      ext z''
      exact ⟨fun h1 ↦ htrans _ _ _ _ (hsymm _ _ _ h) h1, fun h1 ↦ htrans _ _ _ _ h h1⟩
    rw [hN, hN, this]
  · rw [← sum_cases W hW (cell j z) fun z' c ↦ (y - M.k j) * E.σ j y (N z') c,
      ← sum_cases W hW (cell j z) fun z' c ↦ (N z j x - M.k j) * E.σ j (N z j x) (N z') c]
    rcases isEmpty_or_nonempty (Cases W (cell j z)) with h | h
    · simp
    have hsch : ∀ z' ∈ cell j z, N z' j = OneMarket.sched (curves E W (cell j z) j N)
        (weights_pos W _) (sum_weights W _) := by
      intro z' hz'
      have : cell j z' = cell j z := by
        ext z''
        exact ⟨fun h1 ↦ htrans _ _ _ _ hz' h1, fun h1 ↦ htrans _ _ _ _ (hsymm _ _ _ hz') h1⟩
      rw [hN, this, answer, dite_eq_left h]
    have key : ∀ u : ℝ, ∑ p : Cases W (cell j z), W p.1.1 p.1.2 *
        ((u - M.k j) * E.σ j u (N p.1.1) p.1.2) = total W (cell j z) * ((u - (M.good j).k) *
          ∑ p, weights W (cell j z) p * share u (OneMarket.sched (curves E W (cell j z) j N)
            (weights_pos W _) (sum_weights W _)) (curves E W (cell j z) j N p)) := by
      intro u
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hsch p.1.1 p.2.1, weights]
      have := (total_pos W (cell j z)).ne'
      change W p.1.1 p.1.2 * ((u - M.k j) * share u (N p.1.1 j) (E.v j (N p.1.1) p.1.2)) =
        total W (cell j z) * ((u - M.k j) * (W p.1.1 p.1.2 / total W (cell j z) *
          share u (N p.1.1 j) (E.v j (N p.1.1) p.1.2)))
      field_simp
    rw [key, key]
    refine mul_le_mul_of_nonneg_left ?_ (total_pos W _).le
    refine (OneMarket.profit_le (weights_pos W _) (sum_weights W _) hy.1).trans_eq ?_
    rw [hsch z (hrefl j z)]
    exact (OneMarket.profit_sched (weights_pos W _) (sum_weights W _) hx).symm
  · let p : Cases W (cell j z) := ⟨(z, c), hrefl j z, hc⟩
    have : Nonempty (Cases W (cell j z)) := ⟨p⟩
    have h1 : N z j = OneMarket.sched (curves E W (cell j z) j N) (weights_pos W _)
        (sum_weights W _) := by rw [hN, answer, dite_eq_left ⟨p⟩]
    have h2 := OneMarket.share_sched (v := curves E W (cell j z) j N) (weights_pos W _)
      (sum_weights W _) hx p
    rw [← h1] at h2
    change E.σ j (N z j x) (N z) c = _ at h2
    rw [h2]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

end step

end Existence

end PostedPrices
