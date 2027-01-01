/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.NoPrivateEquilibrium
public import PostedPrices.Equilibrium.Plans

/-!
# The footnote to Proposition OA.8: only a small group of firms may be able to gain

Under (S) or (C⁻), Proposition OA.8(i) gives a positive volume of sellers who can each gain
at least `3/1000` when `9/10 ≤ β < 1`. Their volume can be arbitrarily small. Any measurable
group `G` of positive volume can test demand by asking `4/3` in period `0`. Others ask `1` in
periods `0` and `1` and use the posted prices from period `1` to decide what to ask in period `2`.
For every `β ∈ [0,1)`, no seller outside `G` can gain more than `1/1000` in expected discounted
profit from the initial date.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace PrivateSales

open Eco

variable {G : Set Firm}

open Classical in
/-- What a firm of the group asks: `4/3` in period `0`, from period `3` on, and whenever its sale in
period `0` has shown it that `H` was drawn. Otherwise `1`. -/
def testerAsk (θ : ℕ → Eco) (t : ℕ) : ℝ := if t = 0 ∨ 3 ≤ t ∨ θ 0 = H then 4 / 3 else 1

open Classical in
/-- What all other firms ask: `4/3` from period `3` on, and in period `2` if the prices of period
`1` have shown that the economy was `H` in period `0`. Otherwise `1`. -/
def otherAsk (θ : ℕ → Eco) (t : ℕ) : ℝ := if 3 ≤ t ∨ (t = 2 ∧ θ 0 = H) then 4 / 3 else 1

open Classical in
/-- The asks of all firms. -/
def groupAsks (hG : MeasurableSet G) (θ : ℕ → Eco) (t : ℕ) : market.Asks := fun _ ↦
  { toFun := fun i ↦ if i ∈ G then testerAsk θ t else otherAsk θ t
    aemeasurable' := (Measurable.ite hG measurable_const measurable_const).aemeasurable
    mem' := fun i ↦ by
      change 0 ≤ (if i ∈ G then testerAsk θ t else otherAsk θ t) ∧
        (if i ∈ G then testerAsk θ t else otherAsk θ t) ≤ 4 / 3
      unfold testerAsk otherAsk
      split_ifs <;> norm_num }

variable {hG : MeasurableSet G}

lemma groupAsks_of_mem {i : Firm} (hi : i ∈ G) (θ : ℕ → Eco) (t : ℕ) (j : Unit) :
    groupAsks hG θ t j i = testerAsk θ t := ite_eq_left hi

lemma groupAsks_of_notMem {i : Firm} (hi : i ∉ G) (θ : ℕ → Eco) (t : ℕ) (j : Unit) :
    groupAsks hG θ t j i = otherAsk θ t := ite_eq_right hi

lemma dependsOnPast_groupAsks : Economy.DependsOnPast (groupAsks hG) := by
  intro θ θ' t h
  have h1 : testerAsk θ t = testerAsk θ' t ∧ otherAsk θ t = otherAsk θ' t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [testerAsk, otherAsk]
    · simp only [testerAsk, otherAsk, h 0 ht, and_self]
  funext j
  refine AskProfile.ext fun i ↦ ?_
  by_cases hi : i ∈ G
  · rw [groupAsks_of_mem hi, groupAsks_of_mem hi, h1.1]
  · rw [groupAsks_of_notMem hi, groupAsks_of_notMem hi, h1.2]

/-- If the economy was not `H` in period `0`, all firms ask `1` in the periods `1` and `2`. -/
lemma posted_of_ne {θ : ℕ → Eco} (hθ : θ 0 ≠ H) {t : ℕ} (ht : t = 1 ∨ t = 2) :
    (groupAsks hG θ t).posted = market.uni fun _ ↦ 1 := by
  have h : ∀ i, groupAsks hG θ t () i = 1 := by
    intro i
    by_cases hi : i ∈ G
    · rw [groupAsks_of_mem hi, testerAsk, ite_eq_right]
      rintro (h | h | h) <;> [omega; omega; exact hθ h]
    · rw [groupAsks_of_notMem hi, otherAsk, ite_eq_right]; rintro (h | h) <;> [omega; exact hθ h.2]
  funext j
  rw [Market.uni_apply (one_mem j)]
  exact AskProfile.posted_eq_uniform _ _ (Eventually.of_forall h)

/-- Posted prices show how many firms ask at most `y`. -/
lemma supply_congr {g : Good} {a a' : AskProfile g} (h : a.posted = a'.posted) (y : ℝ) :
    a.supply y = a'.supply y := by
  rw [← AskProfile.supply_posted, h, AskProfile.supply_posted]

/-- The prices of period `1` show whether the economy was `H` in period `0`. -/
lemma posted_one_ne (hG0 : volume G ≠ 0) {θ θ' : ℕ → Eco} (hθ : θ 0 = H) (hθ' : θ' 0 ≠ H) :
    (groupAsks hG θ 1).posted ≠ (groupAsks hG θ' 1).posted := by
  intro h
  have h1 : (groupAsks hG θ' 1 ()).supply 1 = 1 := by
    refine supply_eq_one_iff.2 (Eventually.of_forall fun i ↦ ?_)
    by_cases hi : i ∈ G
    · rw [groupAsks_of_mem hi, testerAsk, ite_eq_right (by simp [hθ'])]
    · rw [groupAsks_of_notMem hi, otherAsk, ite_eq_right (by simp)]
  have h2 : (groupAsks hG θ 1 ()).supply 1 = 1 :=
    (supply_congr (congrFun h ()) 1).trans h1
  refine hG0 (measure_mono_null (fun i hi ↦ ?_) (supply_eq_one_iff.1 h2))
  change ¬ groupAsks hG θ 1 () i ≤ 1
  rw [groupAsks_of_mem hi, testerAsk, ite_eq_left (Or.inr (Or.inr hθ))]
  norm_num

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y}
  {hown : Measurable own} {β : ℝ}

/-- Firms can follow these rules if they see posted prices and what they sell. -/
lemma exists_group_rules (hG0 : volume G ≠ 0) (hown : Measurable own)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1) :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y), ∀ θ,
      economy.Follows own hown noSignal φ ⊤ (groupAsks hG θ) θ ∧ ∀ j i t,
        φ j i ((market.view own hown j).hist (φ j i)
          (economy.truth j (noSignal j) (groupAsks hG θ) θ) t) = groupAsks hG θ t j i := by
  obtain ⟨φ, hφ⟩ := Economy.exists_rules (E := economy) (own := own) (hown := hown)
    (sig := noSignal) (a := groupAsks hG) (Ω₀ := univ) dependsOnPast_groupAsks (by
      intro j i θ _ θ' _ t hpl
      by_cases hi : i ∈ G
      · rw [groupAsks_of_mem hi, groupAsks_of_mem hi]
        by_cases ht : t = 0 ∨ 3 ≤ t
        · rw [testerAsk, testerAsk, ite_eq_left (by tauto), ite_eq_left (by tauto)]
        -- the sale in period `0` shows whether the economy was `H`
        have h0 : θ 0 = H ↔ θ' 0 = H := by
          have h1 : economy.planned own hown noSignal (groupAsks hG) j i θ 1 =
              economy.planned own hown noSignal (groupAsks hG) j i θ' 1 := by
            have : t = 1 ∨ t = 2 := by omega
            rcases this with rfl | rfl
            · exact hpl
            · exact (List.cons.inj hpl).2
          have h2 := (List.cons.inj h1).1
          have h3 := hsale _ _ (congrArg (fun e ↦ e.2.2.2) h2)
          have h4 : ∀ θ, groupAsks hG θ 0 j i = 4 / 3 := fun θ ↦ by
            rw [groupAsks_of_mem hi, testerAsk, ite_eq_left (Or.inl rfl)]
          change economy.σ j (groupAsks hG θ 0 j i) (groupAsks hG θ 0).posted (θ 0) =
            economy.σ j (groupAsks hG θ' 0 j i) (groupAsks hG θ' 0).posted (θ' 0) at h3
          rw [h4, h4] at h3
          have h5 : ∀ (P : market.Posted) c, economy.σ j (4 / 3) P c = if c = H then 1 else 0 := by
            intro P c
            cases c
            · rw [σ_eq_zero (by norm_num [clear])]; simp
            · rw [σ_eq_zero (by norm_num [clear])]; simp
            · rw [σ_eq_one (by norm_num [clear])]; simp
          rw [h5, h5] at h3
          by_cases e1 : θ 0 = H <;> by_cases e2 : θ' 0 = H <;> simp [e1, e2] at h3 ⊢
        simp only [testerAsk, h0]
      · rw [groupAsks_of_notMem hi, groupAsks_of_notMem hi]
        by_cases ht : t = 2
        · subst ht
          -- the prices of period `1` show whether the economy was `H`
          have h2 : (groupAsks hG θ 1).posted = (groupAsks hG θ' 1).posted :=
            congrArg (fun e ↦ e.2.1) (List.cons.inj hpl).1
          have h0 : θ 0 = H ↔ θ' 0 = H :=
            ⟨fun h ↦ by_contra fun h' ↦ posted_one_ne hG0 h h' h2,
              fun h ↦ by_contra fun h' ↦ posted_one_ne hG0 h h' h2.symm⟩
          simp only [otherAsk, h0]
        · simp only [otherAsk, ht, false_and, or_false])
  refine ⟨φ, fun θ ↦ ⟨(hφ θ (mem_univ _)).1, fun j i t ↦ ?_⟩⟩
  rw [((hφ θ (mem_univ _)).2 j i t).1]
  exact ((hφ θ (mem_univ _)).2 j i t).2

/-! ### What the other firms can gain -/

/-- Expected revenue if all others ask `1`. -/
lemma R_uni_N_or (D : Eco) (y : ℝ) : R D (market.uni fun _ ↦ 1) y =
    1 / 6 * (y * if y ≤ 1 then 1 else 0) + 5 / 6 * (y * if y ≤ clear D then 1 else 0) := by
  unfold R; rw [σ_one_N, σ_one]

lemma R_uni_L_le (y : ℝ) : R L (market.uni fun _ ↦ 1) y ≤ 1 := by
  have h0 : clear L = 21 / 20 := rfl
  rw [R_uni_N_or]
  split_ifs <;> linarith

/-- Against other asks of `1` after draw `L`, the largest attainable profit is bounded by `1`. -/
lemma mix_le_one {P : market.Posted} {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 4 / 3) :
    4 / 5 * R H P y + 1 / 5 * R L (market.uni fun _ ↦ 1) y ≤ 1 := by
  have h1 := R_le_self (D := H) (P := P) hy
  rcases le_or_gt y 1 with h | h
  · have h2 := R_le_self (D := L) (P := market.uni fun _ ↦ 1) hy
    linarith
  rcases le_or_gt y (1 + 1 / 1000) with h' | h'
  · have h2 : R L (market.uni fun _ ↦ 1) y ≤ 5 / 6 * y := by
      rw [R_uni_N_or, ite_eq_right (not_le.2 h)]
      split_ifs <;> nlinarith
    linarith
  · have h2 := high_le (p := 4 / 5) (q := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (P := P)
      (P' := market.uni fun _ ↦ 1) h' hy'
    linarith

/-- If all others ask `1`, asks above `1` bring at most `8/9`. -/
lemma mix_high {y : ℝ} (hy : 1 < y) (hy' : y ≤ 4 / 3) :
    4 / 5 * R H (market.uni fun _ ↦ 1) y + 1 / 5 * R L (market.uni fun _ ↦ 1) y ≤ 8 / 9 := by
  have h0 : clear L = 21 / 20 := rfl
  rw [R_uni_N_or, R_uni_N_or, ite_eq_right (not_le.2 hy), ite_eq_left (show y ≤ clear H from hy')]
  split_ifs <;> linarith

omit [MeasurableSingletonClass Y] in
/-- What the other firms expect from following their rules in the periods `0` to `2`, and at most
`1/1000` less than what any other rule brings. -/
lemma plan_le {Q : Posts} {ψ : PricingRule (market.good ()) (market.Obs Unit Y)}
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z')
    (hP1 : ∀ θ : ℕ → Eco, θ 0 ≠ H → Q.P 1 θ = market.uni fun _ ↦ 1)
    (hP2 : ∀ θ : ℕ → Eco, θ 0 ≠ H → Q.P 2 θ = market.uni fun _ ↦ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let z := Q.planOf (own := own) (hown := hown) ψ
    Q.val z 0 + β * Q.val z 1 + β ^ 2 * Q.val z 2 ≤ 1 + β + β ^ 2 * (29 / 27) + 1 / 1000 := by
  intro z
  have hN : (N : Eco) ≠ H := by decide
  have hL : (L : Eco) ≠ H := by decide
  have m1 := fun a ↦ ask₁_mem (hown := hown) (Q := Q) (φ := ψ) a
  have m2 := fun a b ↦ ask₂_mem (hown := hown) (Q := Q) (φ := ψ) a b
  have cH1 := fun a ↦ R_H_le (P := Q.P 1 (lift a a)) (m1 a).1 (m1 a).2
  have cL1 := fun a ↦ R_L_le (P := Q.P 1 (lift a a)) (m1 a).1
  have cH := fun a b ↦ R_H_le (P := Q.P 2 (lift a b)) (m2 a b).1 (m2 a b).2
  have cL := fun a b ↦ R_L_le (P := Q.P 2 (lift a b)) (m2 a b).1
  have hβ20 : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ2 : β ^ 2 ≤ β := by nlinarith
  have v0 : Q.val z 0 = 4 / 5 * R H (Q.P 0 (lift N N)) (ask₀ hown Q ψ) +
      1 / 5 * R L (Q.P 0 (lift N N)) (ask₀ hown Q ψ) := Q.val_zero z
  have v1 : Q.val z 1 = 4 / 5 * (1 / 6 * R H (Q.P 1 (lift N N)) (ask₁ hown Q ψ N) +
        5 / 6 * R H (Q.P 1 (lift H H)) (ask₁ hown Q ψ H)) +
      1 / 5 * (1 / 6 * R L (Q.P 1 (lift N N)) (ask₁ hown Q ψ N) +
        5 / 6 * R L (Q.P 1 (lift L L)) (ask₁ hown Q ψ L)) := Q.val_one z
  have v2 : Q.val z 2 = 4 / 5 * (1 / 6 * (1 / 6 * R H (Q.P 2 (lift N N)) (ask₂ hown Q ψ N N) +
          5 / 6 * R H (Q.P 2 (lift N H)) (ask₂ hown Q ψ N H)) +
        5 / 6 * (1 / 6 * R H (Q.P 2 (lift H N)) (ask₂ hown Q ψ H N) +
          5 / 6 * R H (Q.P 2 (lift H H)) (ask₂ hown Q ψ H H))) +
      1 / 5 * (1 / 6 * (1 / 6 * R L (Q.P 2 (lift N N)) (ask₂ hown Q ψ N N) +
          5 / 6 * R L (Q.P 2 (lift N L)) (ask₂ hown Q ψ N L)) +
        5 / 6 * (1 / 6 * R L (Q.P 2 (lift L N)) (ask₂ hown Q ψ L N) +
          5 / 6 * R L (Q.P 2 (lift L L)) (ask₂ hown Q ψ L L))) := Q.val_two z
  rcases le_or_gt (ask₀ hown Q ψ) (1 + 1 / 1000) with h0 | h0
  · -- a low ask in period `0` does not tell `L` and `H` apart
    have hLH : ask₁ hown Q ψ L = ask₁ hown Q ψ H := ask₁_congr (ownSee_low hcoarse ask₀_mem.1 h0)
    have b0 : Q.val z 0 ≤ 1 + 1 / 1000 := v0.trans_le (pair_le ask₀_mem.1 ask₀_mem.2)
    have p1N : Q.P 1 (lift N N) = market.uni fun _ ↦ 1 := hP1 _ hN
    have p1L : Q.P 1 (lift L L) = market.uni fun _ ↦ 1 := hP1 _ hL
    have p2N : ∀ b, Q.P 2 (lift N b) = market.uni fun _ ↦ 1 := fun b ↦ hP2 _ hN
    have p2L : ∀ b, Q.P 2 (lift L b) = market.uni fun _ ↦ 1 := fun b ↦ hP2 _ hL
    rw [p1N, p1L, hLH] at v1
    rw [p2N, p2N, p2N, p2L, p2L] at v2
    have a1 := mix_le_one (P := Q.P 1 (lift H H)) (m1 H).1 (m1 H).2
    have a2 := mix_le_one (P := market.uni fun _ ↦ 1) (m2 N N).1 (m2 N N).2
    have a3 := R_uni_L_le (ask₂ hown Q ψ L N)
    have a4 := R_uni_L_le (ask₂ hown Q ψ L L)
    have a5 := cH H N
    have a6 := cH H H
    rcases le_or_gt (ask₁ hown Q ψ N) 1 with hn | hn
    · -- nothing learned in period `1` after `N`
      have hs : ask₂ hown Q ψ N H = ask₂ hown Q ψ N L := (ask₂_congr rfl rfl
        (ownSee_low hcoarse (m1 N).1 (by linarith))).symm
      have b1 : Q.val z 1 ≤ 1 := by
        have := mix_le_one (P := market.uni fun _ ↦ 1) (m1 N).1 (m1 N).2
        rw [v1]; linarith
      have b2 : Q.val z 2 ≤ 29 / 27 := by
        have := mix_le_one (P := market.uni fun _ ↦ 1) (m2 N L).1 (m2 N L).2
        rw [v2, hs]; linarith
      have := mul_le_mul_of_nonneg_left b1 hβ0
      have := mul_le_mul_of_nonneg_left b2 hβ20
      linarith
    · -- testing after `N` costs more than it brings
      have b1 : Q.val z 1 ≤ 1 - 1 / 54 := by
        have := mix_high hn (m1 N).2
        rw [v1]; linarith
      have b2 : Q.val z 2 ≤ 29 / 27 + 1 / 81 := by
        have h1 := R_H_le (P := market.uni fun _ ↦ 1) (m2 N H).1 (m2 N H).2
        have h2 := R_uni_L_le (ask₂ hown Q ψ N L)
        rw [v2]; linarith
      have := mul_le_mul_of_nonneg_left b1 hβ0
      have := mul_le_mul_of_nonneg_left b2 hβ20
      linarith
  · -- testing in period `0` costs more than it brings
    have b0 : Q.val z 0 ≤ 8 / 9 := by
      have := high_le (p := 4 / 5) (q := 1 / 5) (P := Q.P 0 (lift N N)) (P' := Q.P 0 (lift N N))
        (by norm_num) (by norm_num) (by norm_num) h0 ask₀_mem.2
      rw [v0]; linarith
    have b1 : Q.val z 1 ≤ 8 / 9 + 1001 / 5000 := by
      have := cH1 N; have := cH1 H; have := cL1 N; have := cL1 L
      rw [v1]; linarith
    have b2 : Q.val z 2 ≤ 8 / 9 + 1001 / 5000 := by
      have := cH N N; have := cH N H; have := cH H N; have := cH H H
      have := cL N N; have := cL N L; have := cL L N; have := cL L L
      rw [v2]; linarith
    have := mul_le_mul_of_nonneg_left b1 hβ0
    have := mul_le_mul_of_nonneg_left b2 hβ20
    linarith

/-- **Footnote to Proposition OA.8.** Given any measurable set `G` of positive volume, there are
rules generating `groupAsks` under the stated observation restrictions. For every `β ∈ [0,1)`, no
seller outside `G` can gain more than `1/1000` in expected discounted profit from the initial
date. -/
theorem others_gain_le (hG : MeasurableSet G) (hG0 : volume G ≠ 0) (hown : Measurable own)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z') :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      (∀ θ, economy.Follows own hown noSignal φ ⊤ (groupAsks hG θ) θ) ∧
      ∀ β, 0 ≤ β → β < 1 → ∀ i ∉ G, ∀ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
        ∫ ω, (market.view own hown ()).payoff β ψ [] ω
            ∂(economy.belief noSignal law (groupAsks hG) ()) ≤
          ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω
            ∂(economy.belief noSignal law (groupAsks hG) ()) + 1 / 1000 := by
  obtain ⟨φ, hφ⟩ := exists_group_rules (hG := hG) hG0 hown hsale
  refine ⟨φ, fun θ ↦ (hφ θ).1, fun β hβ0 hβ1 i hi ψ ↦ ?_⟩
  let Q : Posts :=
    { P := fun t θ ↦ (groupAsks hG θ t).posted
      past := fun t θ θ' h ↦ by rw [dependsOnPast_groupAsks θ θ' t h] }
  have hbelief : economy.belief noSignal law (groupAsks hG) () = law.map Q.truth := rfl
  have e : ∀ χ : PricingRule (market.good ()) (market.Obs Unit Y),
      ∫ ω,
        (market.view own hown ()).payoff β χ [] ω ∂(economy.belief noSignal law (groupAsks hG) ()) =
        ∫ θ, (Q.view own hown).payoff β χ [] θ ∂law := fun χ ↦ by
    rw [hbelief, integral_map Q.measurable_truth.aemeasurable
      (View.measurable_payoff hβ0 hβ1 χ []).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦
      (View.comap_payoff (hf := Q.measurable_truth) χ [] θ).symm)
  have hy : ∀ t θ, (Q.planOf (own := own) (hown := hown) (φ () i)).y t θ = otherAsk θ t := by
    intro t θ
    rw [← groupAsks_of_notMem (hG := hG) hi θ t (), ← (hφ θ).2 () i t]
    rfl
  rw [e, e, integral_payoff_eq Q hβ0 hβ1, integral_payoff_eq Q hβ0 hβ1]
  refine (sum_val_le Q hβ0 hβ1 _).trans ?_
  rw [sum_val_eq Q hβ0 hβ1 _ fun t ht θ ↦ by rw [hy, otherAsk, ite_eq_left (Or.inl ht)]]
  have h1 := plan_le (own := own) (hown := hown) (Q := Q) (ψ := ψ) hcoarse
    (fun θ h ↦ posted_of_ne h (Or.inl rfl)) (fun θ h ↦ posted_of_ne h (Or.inr rfl)) hβ0 hβ1
  have o0 : ∀ θ, otherAsk θ 0 = 1 := fun θ ↦ by simp [otherAsk]
  have o1 : ∀ θ, otherAsk θ 1 = 1 := fun θ ↦ by simp [otherAsk]
  have oN : ∀ b, otherAsk (lift N b) 2 = 1 := fun b ↦ by simp [otherAsk, lift]
  have oL : ∀ b, otherAsk (lift L b) 2 = 1 := fun b ↦ by simp [otherAsk, lift]
  have oH : ∀ b, otherAsk (lift H b) 2 = 4 / 3 := fun b ↦ by simp [otherAsk, lift]
  have w0 : Q.val (Q.planOf (own := own) (hown := hown) (φ () i)) 0 = 1 := by
    rw [Q.val_zero]; simp only [hy, o0, R_one]; norm_num
  have w1 : Q.val (Q.planOf (own := own) (hown := hown) (φ () i)) 1 = 1 := by
    rw [Q.val_one]; simp only [hy, o1, R_one, I]; norm_num
  have w2 : Q.val (Q.planOf (own := own) (hown := hown) (φ () i)) 2 = 29 / 27 := by
    rw [Q.val_two]; simp only [I, hy, oN, oL, oH, R_one, R_H_top]; norm_num
  rw [w0, w1, w2]
  linarith

/-- For `9/10 ≤ β < 1`, sellers whose date-zero deviation gain reaches `3/1000` form a subset of
`G` of positive outer measure. -/
theorem gainers_subset (hG : MeasurableSet G) (hG0 : volume G ≠ 0) (hown : Measurable own)
    (hsale : ∀ z z', own z = own z' → z.1 = z'.1)
    (hcoarse : ∀ z z', z.1 = z'.1 → 0 < z.2 → 0 < z'.2 → own z = own z') :
    ∃ φ : ∀ j : Unit, Firm → PricingRule (market.good j) (market.Obs Unit Y),
      (∀ θ, economy.Follows own hown noSignal φ ⊤ (groupAsks hG θ) θ) ∧
      ∀ β, 9 / 10 ≤ β → β < 1 →
        let gainers := {i : Firm | ∃ ψ : PricingRule (market.good ()) (market.Obs Unit Y),
          ∫ ω, (market.view own hown ()).payoff β (φ () i) [] ω
              ∂(economy.belief noSignal law (groupAsks hG) ()) + 3 / 1000 ≤
            ∫ ω, (market.view own hown ()).payoff β ψ [] ω
              ∂(economy.belief noSignal law (groupAsks hG) ())}
        volume gainers ≠ 0 ∧ gainers ⊆ G := by
  obtain ⟨φ, hf, hle⟩ := others_gain_le hG hG0 hown hsale hcoarse
  refine ⟨φ, hf, fun β hβ0 hβ1 ↦ ⟨fun h0 ↦ ?_, fun i hi ↦ ?_⟩⟩
  · refine exists_gain (φ := φ) (a := groupAsks hG) hβ0 hβ1 hsale hcoarse
      (Eventually.of_forall fun θ ↦ (hf θ).mono le_top) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with i hi ψ
    by_contra hc
    exact hi ⟨ψ, not_lt.1 hc⟩
  · by_contra hn
    obtain ⟨ψ, hψ⟩ := hi
    have := hle β (by linarith) hβ1 i hn ψ
    linarith

end PrivateSales

end PostedPrices
