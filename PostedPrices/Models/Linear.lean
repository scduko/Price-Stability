/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Plans
public import PostedPrices.Models.MeanMarket

/-!
# One good with linear demand

The examples of Online Appendix OA.8 have one good with inverse demand `c(θ) + s(θ) (1 - x)`.
This file computes sales and turnaways against a uniform schedule and the probabilities of
the next economy conditional on past economies.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace DemandCurve

variable {g : Good} {c s : ℝ} {hc : c ∈ Icc (g.k + g.κ) g.abar} {hs : s ∈ Icc g.b g.B}

lemma tendsto_linear : Tendsto (linear c s hc hs : DemandCurve g) (𝓝[>] 0) (𝓝 (c + s)) := by
  have h1 : Tendsto (fun x : ℝ ↦ c + s * (1 - x)) (𝓝[>] 0) (𝓝 (c + s * (1 - 0))) :=
    ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).tendsto
      0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, mul_one] at h1
  exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (linear_apply hx).symm)

@[simp] lemma clearing_linear : (linear c s hc hs : DemandCurve g).clearing = c := linear_one

/-- Demand equals `1 + (c - y) / s` for `k ≤ y < c + s`. -/
lemma demand_linear {y : ℝ} (hy : g.k ≤ y) (h : y < c + s) :
    (linear c s hc hs : DemandCurve g).demand y = 1 + (c - y) / s := by
  have hs0 : 0 < s := g.b_pos.trans_le hs.1
  have hx : 0 < 1 + (c - y) / s := by
    rw [show 1 + (c - y) / s = (c + s - y) / s by field_simp; ring]
    exact div_pos (by linarith) hs0
  have key : ∀ x, 0 < x → (y ≤ (linear c s hc hs : DemandCurve g) x ↔ x ≤ 1 + (c - y) / s) := by
    intro x hx0
    rw [linear_apply hx0, ← sub_le_iff_le_add' (a := x), le_div_iff₀ hs0]
    constructor <;> intro h <;> linarith
  apply le_antisymm
  · by_contra h1
    rw [not_le] at h1
    have h2 := hx.trans h1
    exact absurd ((key _ h2).1 ((le_apply_iff _ hy h2).2 le_rfl)) (not_le.2 h1)
  · exact (le_apply_iff _ hy hx).1 ((key _ hx).2 le_rfl)

lemma demand_linear_eq_zero {y : ℝ} (h : c + s ≤ y) :
    (linear c s hc hs : DemandCurve g).demand y = 0 := by
  have hs0 : 0 < s := g.b_pos.trans_le hs.1
  have : {x : ℝ | 0 < x ∧ y ≤ (linear c s hc hs : DemandCurve g) x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h1 := hx.2
    rw [linear_apply hx.1] at h1
    have := mul_pos hs0 hx.1
    linarith
  unfold demand; rw [this, Real.sSup_empty]

end DemandCurve

/-- The economies with one good and demand curves `c(θ) + s(θ) (1 - x)`. -/
def linearEconomy {Θ : Type*} (M : Market Unit) (c s : Θ → ℝ)
    (hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j)) (hs : ∀ θ, s θ ∈ Icc M.b M.B) :
    Economy M Θ :=
  ⟨fun j _ θ ↦ DemandCurve.linear (c θ) (s θ) (hc j θ) (hs θ)⟩

namespace linearEconomy

variable {Θ : Type*} {M : Market Unit} {c s : Θ → ℝ}
  {hc : ∀ (j : Unit) (θ : Θ), c θ ∈ Icc (M.k j + M.κ) (M.abar j)} {hs : ∀ θ, s θ ∈ Icc M.b M.B}
  {p : Unit → ℝ}

lemma v_eq (j : Unit) (P : M.Posted) (θ : Θ) :
    (linearEconomy M c s hc hs).v j P θ = DemandCurve.linear (c θ) (s θ) (hc j θ) (hs θ) := rfl

lemma v_apply (j : Unit) (P : M.Posted) (θ : Θ) {x : ℝ} (hx : 0 < x) :
    (linearEconomy M c s hc hs).v j P θ x = c θ + s θ * (1 - x) :=
  DemandCurve.linear_apply (hc := hc j θ) (hs := hs θ) hx

@[simp] lemma c_eq (j : Unit) (P : M.Posted) (θ : Θ) :
    (linearEconomy M c s hc hs).c j P θ = c θ :=
  DemandCurve.clearing_linear (hc := hc j θ) (hs := hs θ)

/-- When the uniform price is at most the clearing price, a seller sells in full at asks up to
the clearing price and sells nothing above it. -/
lemma σ_low (hp : p ∈ M.A) {θ : Θ} (h : p () ≤ c θ) (j : Unit) (y : ℝ) :
    (linearEconomy M c s hc hs).σ j y (M.uni p) θ = if y ≤ c θ then 1 else 0 := by
  unfold Economy.σ
  rw [Market.uni_apply (hp j), share_uniform_of_le _ (hp j) (by
    change _ ≤ (linearEconomy M c s hc hs).c j _ θ
    rw [c_eq]; exact h)]
  change (if y ≤ (linearEconomy M c s hc hs).c j (M.uni p) θ then (1 : ℝ) else 0) = _
  rw [c_eq]

/-- When the uniform price exceeds `c + s`, the right limit of inverse demand at zero, a seller
sells in full at asks up to `c + s` and sells nothing above it. -/
lemma σ_high (hp : p ∈ M.A) {θ : Θ} (h : c θ + s θ < p ()) (j : Unit) (y : ℝ) :
    (linearEconomy M c s hc hs).σ j y (M.uni p) θ = if y ≤ c θ + s θ then 1 else 0 := by
  unfold Economy.σ
  rw [Market.uni_apply (hp j)]
  exact share_uniform_of_no_demand _ (hp j)
    (DemandCurve.tendsto_linear (hc := hc j θ) (hs := hs θ)) h y

/-- When `c < p < c + s`, an ask below the uniform price `p` sells in full, an ask of `p` sells
the fraction `1 + (c - p) / s`, and an ask above `p` sells nothing. -/
lemma σ_mid (hp : p ∈ M.A) {θ : Θ} (h : c θ < p ()) (h' : p () < c θ + s θ) (j : Unit) (y : ℝ) :
    (linearEconomy M c s hc hs).σ j y (M.uni p) θ =
      if y < p () then 1 else if y = p () then 1 + (c θ - p ()) / s θ else 0 := by
  have hs0 : 0 < s θ := M.b_pos.trans_le (hs θ).1
  unfold Economy.σ
  rw [Market.uni_apply (hp j), v_eq]
  set v : DemandCurve (M.good j) := DemandCurve.linear (c θ) (s θ) (hc j θ) (hs θ) with hv
  have hd : v.demand (p j) = 1 + (c θ - p ()) / s θ := DemandCurve.demand_linear (hp j).1 h'
  have hneg : (c θ - p ()) / s θ < 0 := div_neg_of_neg_of_pos (by linarith) hs0
  have hpos : 0 < 1 + (c θ - p ()) / s θ := by
    rw [show 1 + (c θ - p ()) / s θ = (c θ + s θ - p ()) / s θ by field_simp; ring]
    exact div_pos (by linarith) hs0
  have hsales : sales (PostedPrice.uniform (p j) (hp j)) v = v.demand (p j) := by
    rw [sales_uniform, min_eq_left]; rw [hd]; linarith
  have hm : marginalValue (PostedPrice.uniform (p j) (hp j)) v = p () := by
    rw [marginalValue_eq_of_pos (by rw [hsales, hd]; exact hpos), hsales]
    exact v.apply_demand (hp j).1 (by rw [hd]; exact hpos)
  rcases lt_trichotomy y (p ()) with h1 | h1 | h1
  · rw [ite_eq_left h1, share_of_lt (by rwa [hm])]
  · rw [ite_eq_right h1.not_lt, ite_eq_left h1, h1]
    refine (share_uniform v (hp j)).trans ?_
    rw [hd, min_eq_left (by linarith)]; ring
  · rw [ite_eq_right h1.le.not_gt, ite_eq_right h1.ne', share_of_gt (by rwa [hm])]

lemma q_eq (hp : p ∈ M.A) (θ : Θ) (j : Unit) :
    (linearEconomy M c s hc hs).q j (p j) (M.uni p) θ =
      max
        ((DemandCurve.linear (g := M.good j) (c θ) (s θ) (hc j θ) (hs θ)).demand (p j) - 1) 0 := by
  unfold Economy.q
  rw [Market.uni_apply (hp j)]
  exact turnedAway_uniform _ (hp j)

/-- The turnaways if all sellers ask the same price and this is at most the clearing price. -/
lemma q_low (hp : p ∈ M.A) {θ : Θ} (h : p () ≤ c θ) (j : Unit) :
    (linearEconomy M c s hc hs).q j (p j) (M.uni p) θ = (c θ - p ()) / s θ := by
  have hs0 : 0 < s θ := M.b_pos.trans_le (hs θ).1
  have hd : (DemandCurve.linear (g := M.good j) (c θ) (s θ) (hc j θ) (hs θ)).demand (p j) =
      1 + (c θ - p ()) / s θ := DemandCurve.demand_linear (hp j).1 (by change p () < _; linarith)
  have h0 : 0 ≤ (c θ - p ()) / s θ := div_nonneg (by linarith) hs0.le
  rw [q_eq hp, hd, max_eq_left (by linarith)]
  ring

lemma Γ_eq (hp : p ∈ M.A) (θ : Θ) :
    (linearEconomy M c s hc hs).Γ (M.uni p) θ = |p () - c θ| := by
  rw [Economy.Γ_uni _ hp]
  simp only [Finset.univ_unique, Finset.sum_singleton, Economy.cu, c_eq]

end linearEconomy

/-! ### What sellers can infer -/

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {a : (ℕ → Θ) → ℕ → M.Asks}

omit [Finite J] in
/-- To deduce a relation on paths from equality of planned histories, prove that it holds
initially and is preserved when the next asks and observations coincide. -/
lemma planned_invariant {Ω₀ : Set (ℕ → Θ)} {j : J} {i : Firm} (Rel : ℕ → (ℕ → Θ) → (ℕ → Θ) → Prop)
    (h0 : ∀ θ θ', Rel 0 θ θ')
    (hstep : ∀ t, ∀ θ ∈ Ω₀, ∀ θ' ∈ Ω₀, Rel t θ θ' → a θ t j i = a θ' t j i →
      (a θ t).posted = (a θ' t).posted → sig j (a θ t) (θ t) = sig j (a θ' t) (θ' t) →
      own (E.σ j (a θ t j i) (a θ t).posted (θ t), E.q j (a θ t j i) (a θ t).posted (θ t)) =
        own (E.σ j (a θ' t j i) (a θ' t).posted (θ' t), E.q j (a θ' t j i) (a θ' t).posted (θ' t)) →
      Rel (t + 1) θ θ') {θ θ' : ℕ → Θ} (hθ : θ ∈ Ω₀) (hθ' : θ' ∈ Ω₀) {t : ℕ}
    (h : E.planned own hown sig a j i θ t = E.planned own hown sig a j i θ' t) : Rel t θ θ' := by
  induction t with
  | zero => exact h0 θ θ'
  | succ t ih =>
    simp only [planned, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := congrArg Prod.fst h2
    have h5 := congrArg (fun o ↦ o.2.1) h2
    have h6 := congrArg (fun o ↦ o.2.2) h2
    exact hstep t θ hθ θ' hθ' (ih h3) h1 h4 h5 h6

end Economy

/-! ### The next economy given the past -/

namespace ShockRates

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {R : ShockRates Θ} {α : ℝ} [MeasurableSpace Θ]
  [MeasurableSingletonClass Θ] {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]

/-- Given all past economies, the next one depends on the last one alone. -/
lemma IsChain.given_past (h : R.IsChain α Λ) (n : ℕ) (θ : ℕ → Θ) (b : Θ) :
    Λ.real ({θ' | ∀ s < n + 1, θ' s = θ s} ∩ {θ' | θ' (n + 1) = b}) =
      Λ.real {θ' | ∀ s < n + 1, θ' s = θ s} * R.trans α (θ n) b := by
  have h1 := h.step (Ω₀ := univ) (by simp) (n := n) (S := {θ' | ∀ s < n + 1, θ' s = θ s})
    (fun ω _ ω' _ hω ↦ propext ⟨fun hS s hs ↦ (hω s hs).symm.trans (hS s hs),
      fun hS s hs ↦ (hω s hs).trans (hS s hs)⟩) (θ n) b
  have h2 : {θ' : ℕ → Θ | ∀ s < n + 1, θ' s = θ s} ∩ {ω | ω n = θ n ∧ ω (n + 1) = b} =
      {θ' | ∀ s < n + 1, θ' s = θ s} ∩ {θ' | θ' (n + 1) = b} := by
    ext ω
    exact ⟨fun hω ↦ ⟨hω.1, hω.2.2⟩, fun hω ↦ ⟨hω.1, hω.1 n (Nat.lt_succ_self n), hω.2⟩⟩
  have h3 : {θ' : ℕ → Θ | ∀ s < n + 1, θ' s = θ s} ∩ {ω | ω n = θ n} =
      {θ' | ∀ s < n + 1, θ' s = θ s} := by
    ext ω
    exact ⟨fun hω ↦ hω.1, fun hω ↦ ⟨hω, hω n (Nat.lt_succ_self n)⟩⟩
  rwa [h2, h3] at h1

/-- The expectation of a function of two consecutive economies. -/
lemma IsChain.integral_pair (h : R.IsChain α Λ) (n : ℕ) (F : Θ → Θ → ℝ) :
    ∫ θ, F (θ n) (θ (n + 1)) ∂Λ =
      ∑ a, Λ.real {θ | θ n = a} * ∑ b, R.trans α a b * F a b := by
  have h1 := integral_comp_eq_sum (μ := Λ) (g := fun θ : ℕ → Θ ↦ (θ n, θ (n + 1)))
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) fun z ↦ F z.1 z.2
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← h.pair n x y]
  congr 2
  ext θ
  exact Prod.mk_inj

end ShockRates

end PostedPrices
