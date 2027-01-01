/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PublicHistory

/-!
# Asks when demand is uncertain

Propositions OA.6 and OA.7 use two states, one with low demand (`false`) and one with high
demand (`true`). Consider a good with zero value for unsold units. If a sale in the high state
alone cannot justify the risk of losing the sale in the low state, almost every seller asks the
low state's clearing price under the conditions below.

* `marginalValue_mono` shows that a rise in demand weakly raises the marginal value.
* `ask_eq_clearing` gives the result for one period under an expected profit bound.
* `Economy.ask_low_of_nothing_learned` applies it under (S⁺) when the public history is the same
  on all paths consistent with the rules.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {g : Good}

/-- Marginal values are higher if demand is higher at all quantities up to one. -/
lemma marginalValue_mono {P : PostedPrice g} {v v' : DemandCurve g}
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, v x ≤ v' x) : marginalValue P v ≤ marginalValue P v' := by
  have hs : sales P v ≤ sales P v' := by
    rcases (sales_nonneg P v).eq_or_lt with h0 | h0
    · rw [← h0]; exact sales_nonneg _ _
    · have hz : sales P v ∈ Ioc (0 : ℝ) 1 := ⟨h0, sales_le_one _ _⟩
      exact (le_sales_iff hz).2 (((le_sales_iff hz).1 le_rfl).trans (h _ hz))
  rcases (sales_le_one P v).eq_or_lt with h1 | h1
  · have h2 : sales P v' = 1 := le_antisymm (sales_le_one _ _) (h1 ▸ hs)
    rw [marginalValue_eq_clearing h1, marginalValue_eq_clearing h2]
    exact h 1 ⟨one_pos, le_rfl⟩
  rcases hs.eq_or_lt with h2 | h2
  · refine marginalValue_le_of_forall h1 fun x hx hx1 ↦ ?_
    exact (h x ⟨(sales_nonneg P v).trans_lt hx, hx1.le⟩).trans (apply_le_marginalValue (h2 ▸ hx))
  · have h0 : 0 < sales P v' := (sales_nonneg P v).trans_lt h2
    have hz : sales P v' ∈ Ioc (0 : ℝ) 1 := ⟨h0, sales_le_one _ _⟩
    rw [marginalValue_eq_of_pos h0]
    refine (marginalValue_le_of_forall h2 fun x hx hx1 ↦ ?_).trans ((le_sales_iff hz).1 le_rfl)
    exact ((sales_lt_iff ⟨(sales_nonneg P v).trans_lt hx, hx1.le.trans hz.2⟩).1 hx).le.trans
      (P.mono hx1.le)

/-- Suppose that unsold units have no value and that the economy has the demand curve `v` with
probability `w > 0` and `v'` with probability `w' = 1 - w`. If `w' ā` is less than the clearing
price of `v`, and almost all asks bring at least the marginal value of `v`, then almost all asks are
the clearing price of `v`. -/
theorem ask_eq_clearing (hk : g.k = 0) (a : AskProfile g) {v v' : DemandCurve g} {w w' : ℝ}
    (hw : 0 < w) (hw0 : 0 ≤ w') (hw1 : w + w' = 1) (hrare : w' * g.abar < v.clearing)
    (h : ∀ᵐ i : Firm, marginalValue a.posted v ≤
      w * (a i * share (a i) a.posted v) + w' * (a i * share (a i) a.posted v')) :
    (∀ᵐ i : Firm, a i = v.clearing) ∧ marginalValue a.posted v = v.clearing ∧
      sales a.posted v = 1 := by
  set P := a.posted with hP
  set m := marginalValue P v with hm
  have hc : v.clearing ≤ m := clearing_le_marginalValue P v
  have key : ∀ᵐ i : Firm, a i = m ∧ share (a i) P v = 1 := by
    filter_upwards [h] with i hi
    have ha0 : 0 ≤ a i := hk ▸ (show g.k ≤ a i from (a.mem i).1)
    have ha1 : a i ≤ g.abar := (a.mem i).2
    have h0 := share_nonneg P v (a i)
    have h1 := share_le_one P v (a i)
    have h0' := share_nonneg P v' (a i)
    have h1' := share_le_one P v' (a i)
    have h2 : w * (a i * share (a i) P v) ≤ w * a i :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha0 h1) hw.le
    have h3 : w' * (a i * share (a i) P v') ≤ w' * a i :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha0 h1') hw0
    have h4 : w * a i + w' * a i = a i := by rw [← add_mul, hw1, one_mul]
    have hle : m ≤ a i := by linarith
    have hge : a i ≤ m := by
      by_contra hcon
      rw [not_le] at hcon
      rw [share_of_gt hcon] at hi
      have : w' * a i ≤ w' * g.abar := mul_le_mul_of_nonneg_left ha1 hw0
      linarith
    have heq := le_antisymm hge hle
    refine ⟨heq, le_antisymm h1 ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hpos : 0 < a i := by
      have h5 : 0 < v.clearing := by
        have h6 := v.one_mem.1
        have h7 := g.κ_pos
        change 0 < v 1; rw [hk] at h6; linarith
      linarith
    have : w * (a i * share (a i) P v) < w * a i :=
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hpos hcon) hw
    linarith
  have hsales : sales P v = 1 := by
    have h1 := a.integral_one_sub_share v
    have h2 : (fun i : Firm ↦ 1 - share (a i) a.posted v) =ᵐ[volume] fun _ ↦ 0 :=
      key.mono fun i hi ↦ by simp only [← hP, hi.2, sub_self]
    rw [integral_congr_ae h2, integral_zero] at h1
    linarith
  have hmc : m = v.clearing := marginalValue_eq_clearing hsales
  exact ⟨key.mono fun i hi ↦ hi.1.trans hmc, hmc, hsales⟩

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {E : Economy M Bool}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ)}
  {a : (ℕ → Bool) → ℕ → M.Asks} {β : ℝ} {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

omit [Fintype J] in
/-- Under (S⁺) suppose the public history through the start of period `t` agrees across paths
consistent with the rules. Suppose unsold units of good `j` have zero value and the high state
weakly raises inverse demand on `(0,1]`. If the probability of the high state times the maximum
ask is strictly below the low state's clearing price, almost every seller of `j` asks that
clearing price and all stock sells in the low state. -/
theorem ask_low_of_nothing_learned [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a) {θ : ℕ → Bool} (hθ : θ ∈ E.paths φ a)
    {t : ℕ} (hall : ∀ θ' ∈ E.paths φ a, E.SamePast a t θ θ') {j : J} (hk : M.k j = 0)
    (hw : 0 < Λ.real {θ' | θ' t = false})
    (hrare : Λ.real {θ' | θ' t = true} * M.abar j < E.c j (a θ t).posted false)
    (hle : ∀ x ∈ Ioc (0 : ℝ) 1, E.v j (a θ t).posted false x ≤ E.v j (a θ t).posted true x) :
    (∀ᵐ i : Firm, a θ t j i = E.c j (a θ t).posted false) ∧
      E.x j (a θ t).posted false = 1 := by
  cases nonempty_fintype J
  have hD : E.publicEvent φ a t θ = E.paths φ a := by
    ext θ'; exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, hall θ' h1⟩⟩
  have hae : ∀ᵐ θ' ∂Λ, θ' ∈ E.paths φ a := h.follows
  have hD1 : ∀ S : Set (ℕ → Bool), Λ.real (E.publicEvent φ a t θ ∩ S) = Λ.real S := by
    intro S
    rw [hD]
    refine measureReal_congr ?_
    filter_upwards [hae] with θ' h1
    exact ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨h1, h2⟩⟩
  have hpos : 0 < Λ.real (E.publicEvent φ a t θ) := by
    have := hD1 univ
    rw [inter_univ, probReal_univ] at this
    rw [this]; exact one_pos
  have hsum : Λ.real {θ' | θ' t = false} + Λ.real {θ' | θ' t = true} = 1 := by
    rw [← ShockRates.sum_prob Λ t, Fintype.sum_bool, add_comm]
  have hmm := marginalValue_mono (P := (a θ t).posted j) hle
  have key := ask_eq_clearing (g := M.good j) hk (a θ t j) (v := E.v j (a θ t).posted false)
    (v' := E.v j (a θ t).posted true) hw measureReal_nonneg hsum hrare ?_
  · exact ⟨key.1, key.2.2⟩
  filter_upwards [hθ t j, h.optimal j, ae_goodFirm (E := E) (φ := φ) (a := a) j] with i h1 h2 h3
  refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
  have hm := marginalValue_mem_A (P := (a θ t).posted j) (v := E.v j (a θ t).posted false)
  rcases lt_or_ge z 0 with hz0 | hz0
  · have ha0 : 0 ≤ a θ t j i := by
      have := ((a θ t j).mem i).1; change M.k j ≤ _ at this; rwa [hk] at this
    have h4 := share_nonneg ((a θ t).posted j) (E.v j (a θ t).posted false) (a θ t j i)
    have h5 := share_nonneg ((a θ t).posted j) (E.v j (a θ t).posted true) (a θ t j i)
    have h6 : 0 ≤ Λ.real {θ' | θ' t = false} := measureReal_nonneg
    have h7 : 0 ≤ Λ.real {θ' | θ' t = true} := measureReal_nonneg
    exact hz0.le.trans (add_nonneg (mul_nonneg h6 (mul_nonneg ha0 h4))
      (mul_nonneg h7 (mul_nonneg ha0 h5)))
  have hzA : z ∈ (M.good j).A := ⟨by change M.k j ≤ z; rwa [hk], hz.le.trans hm.2⟩
  have h5 := best_in_period hβ0 hβ1 h hθ hpos h3 h2 hzA
  have h1' : φ j i (E.seen φ a j i θ t) = a θ t j i := h1.symm
  rw [h1'] at h5
  simp only [Fintype.sum_bool, hD1, hk, sub_zero] at h5
  have h6 : E.σ j z (a θ t).posted false = 1 := share_of_lt hz
  have h7 : E.σ j z (a θ t).posted true = 1 := share_of_lt (hz.trans_le hmm)
  rw [h6, h7] at h5
  have h8 : Λ.real {θ' | θ' t = true} * (z * 1) + Λ.real {θ' | θ' t = false} * (z * 1) = z := by
    rw [mul_one, ← add_mul, add_comm (Λ.real _), hsum, one_mul]
  rw [h8] at h5
  refine h5.trans (le_of_eq ?_)
  rw [add_comm]; rfl

end Economy

end PostedPrices
