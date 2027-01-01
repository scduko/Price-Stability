/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Shocks.Bound

/-!
# Firms that see total sales

Steps 1 to 3 of the proof of Theorem 6(ii) in Appendix C. Firms see posted prices, the total sales
of all goods and their own sales (S⁺).

* Step 1: total sales show what a firm would have sold at any ask, for almost all firms
  (`share_eq_saleShare`, `AskProfile.ae_regular`). So almost all firms know the same
  (`GoodFirm.seen_eq`), and posted prices are a function of the public history
  (`SamePast.posted_eq`).
* Step 3: if firms are nearly sure that the economy is `θ⁰`, everything is sold in `θ⁰`, and asks
  are close to the clearing prices of `θ⁰` (`right_if_sure`).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### What total sales show -/

section Shares

variable {g : Good}

/-- An ask that is not in an interval on which the supply is constant: it is itself a posted
price. -/
def PostedPrice.Regular (P : PostedPrice g) (y : ℝ) : Prop := P (P.supply y) = y ∧ 0 < P.supply y

/-- The share that a firm sells that asks `y`, as a function of posted prices and total sales
`x`. -/
def saleShare (y : ℝ) (P : PostedPrice g) (x : ℝ) : ℝ :=
  if P.supply y ≤ x then 1 else max (x - P.supplyBelow y) 0 / (P.supply y - P.supplyBelow y)

lemma measurable_saleShare (y : ℝ) (P : PostedPrice g) : Measurable (saleShare y P) := by
  unfold saleShare
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    (((measurable_id.sub_const _).max measurable_const).div_const _)

/-- Step 1: what a firm sells is determined by its ask, posted prices and total sales. -/
lemma share_eq_saleShare {P : PostedPrice g} {y : ℝ} (h : P.Regular y) (v : DemandCurve g) :
    share y P v = saleShare y P (sales P v) := by
  obtain ⟨h1, h2⟩ := h
  have hz : P.supply y ∈ Ioc (0 : ℝ) 1 := ⟨h2, P.supply_le_one y⟩
  unfold saleShare
  split_ifs with h3
  · -- the unit is among the cheapest `x_j`
    have h4 : 0 < sales P v := h2.trans_le h3
    have h5 : y ≤ marginalValue P v := by
      rw [← h1, marginalValue_eq_of_pos h4]
      exact (P.mono h3).trans ((le_sales_iff ⟨h4, sales_le_one P v⟩).1 le_rfl)
    rcases h5.lt_or_eq with h6 | h6
    · exact share_of_lt h6
    · rw [share_of_eq h6]
      have h7 : sales P v = P.supply y := le_antisymm (by
        rw [h6]; exact sales_le_supply_marginalValue P v) h3
      unfold tieShare
      rw [← h6, h7]
      split_ifs with h8
      · rfl
      · exact div_self h8
  · rw [not_le] at h3
    have h5 : marginalValue P v ≤ y := by
      by_contra h6
      exact absurd (supply_le_sales (P := P) (v := v) (not_le.1 h6)) (not_le.2 h3)
    rcases h5.lt_or_eq with h6 | h6
    · rw [share_of_gt h6]
      have h7 : sales P v ≤ P.supplyBelow y :=
        (sales_le_supply_marginalValue P v).trans (P.supply_le_supplyBelow h6)
      rw [max_eq_right (sub_nonpos.2 h7), zero_div]
    · rw [share_of_eq h6.symm]
      have h7 : P.supplyBelow y ≤ sales P v := by
        rw [← h6]; exact supplyBelow_marginalValue_le P v
      unfold tieShare
      rw [h6, ite_eq_right (by linarith), max_eq_left (sub_nonneg.2 h7)]

/-- Almost every ask is regular. -/
lemma AskProfile.ae_regular (a : AskProfile g) : ∀ᵐ i : Firm, a.posted.Regular (a i) := by
  set P := a.posted with hP
  have hms : MeasurableSet {y | P.Regular y} := by
    have h1 : Measurable P.supply := P.supply_mono.measurable
    exact (measurableSet_eq_fun (P.measurable.comp h1) measurable_id).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) h1)
  have h1 : ∀ᵐ y ∂a.law, P.Regular y := by
    rw [← a.map_posted, ae_map_iff P.measurable.aemeasurable hms,
      ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have h2 : x ≤ P.supply (P x) := (P.le_supply_iff hx).2 le_rfl
    have h3 : 0 < P.supply (P x) := hx.1.trans_le h2
    exact ⟨le_antisymm ((P.le_supply_iff ⟨h3, P.supply_le_one _⟩).1 le_rfl) (P.mono h2), h3⟩
  exact (ae_map_iff a.aemeasurable hms).1 h1

end Shares

/-! ### Step 3 for a single firm -/

/-- Let the ask `y` maximise expected profit when the economy is `θ` with probability `w θ`, and let
`θ₀` have at least the probability `1 - η`. Then the ask is sold in `θ₀`, and it is close to the
marginal value in `θ₀`. Here, `s θ z` is the share of a unit offered at `z` that is sold in `θ`. -/
lemma right_ask {Θ : Type*} [Fintype Θ] {k κ V η y : ℝ} {w : Θ → ℝ} {m : Θ → ℝ}
    {s : Θ → ℝ → ℝ} {θ₀ : Θ} (hκ : 0 < κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hηV : η * V ≤ κ / 2)
    (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1) (hw : 1 - η ≤ w θ₀)
    (hm : ∀ θ, m θ ∈ Icc (k + κ) (k + V)) (hs : ∀ θ z, s θ z ∈ Icc (0 : ℝ) 1)
    (hs1 : ∀ θ z, z < m θ → s θ z = 1) (hs0 : ∀ θ z, m θ < z → s θ z = 0)
    (hy : y ∈ Icc k (k + V))
    (hbest : ∀ z ∈ Icc k (k + V), ∑ θ, w θ * ((z - k) * s θ z) ≤ ∑ θ, w θ * ((y - k) * s θ y)) :
    s θ₀ y = 1 ∧ y ≤ m θ₀ ∧ m θ₀ - y ≤ η * V := by
  classical
  set u := ∑ θ, w θ * ((y - k) * s θ y) with hu
  have hV : 0 ≤ V := by linarith [hy.1, hy.2]
  have hyk : 0 ≤ y - k := sub_nonneg.2 hy.1
  have hw₀ : 0 < w θ₀ := by linarith
  -- the firm earns at least `κ`
  have h1 : κ ≤ u := by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hc hκ)
    have hz3 : 0 ≤ z := (le_max_right _ _).trans hz1.le
    have h2 := hbest (k + z) ⟨by linarith, by linarith [(hm θ₀).1, (hm θ₀).2]⟩
    have h3 : ∑ θ, w θ * ((k + z - k) * s θ (k + z)) = z := by
      rw [Finset.sum_congr rfl (g := fun θ ↦ w θ * z) fun θ _ ↦ by
        rw [hs1 θ _ (by linarith [(hm θ).1])]; ring, ← Finset.sum_mul, hw1, one_mul]
    rw [h3] at h2
    exact ((le_max_left c 0).trans_lt hz1).trans_le h2
  have h2 : u ≤ y - k := by
    calc u ≤ ∑ θ, w θ * (y - k) := Finset.sum_le_sum fun θ _ ↦
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hyk (hs θ y).2) (hw0 θ)
      _ = y - k := by rw [← Finset.sum_mul, hw1, one_mul]
  have hyk' : 0 < y - k := hκ.trans_le (h1.trans h2)
  -- the unit is sold in `θ₀`
  have hsold : s θ₀ y = 1 := by
    by_contra hne
    have hlt : s θ₀ y < 1 := lt_of_le_of_ne (hs θ₀ y).2 hne
    rcases le_or_gt y (m θ₀) with h3 | h3
    · -- a slightly lower ask brings more
      set A := ∑ θ, w θ * s θ y with hA
      have huA : u = (y - k) * A := by
        rw [hu, hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by ring
      have h4 : ∀ z ∈ Ico k y, (z - k) * (A + w θ₀ * (1 - s θ₀ y)) ≤ u := by
        intro z hz
        refine le_trans ?_ (hbest z ⟨hz.1, hz.2.le.trans hy.2⟩)
        have hzk : 0 ≤ z - k := sub_nonneg.2 hz.1
        have h5 : ∀ θ, s θ y ≤ s θ z := fun θ ↦ by
          rcases le_or_gt y (m θ) with h6 | h6
          · rw [hs1 θ z (hz.2.trans_le h6)]; exact (hs θ y).2
          · rw [hs0 θ y h6]; exact (hs θ z).1
        have h6 : A + w θ₀ * (1 - s θ₀ y) ≤ ∑ θ, w θ * s θ z := by
          rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ θ₀),
            ← Finset.add_sum_erase Finset.univ (fun θ ↦ w θ * s θ z) (Finset.mem_univ θ₀),
            hs1 θ₀ z (hz.2.trans_le h3)]
          have := Finset.sum_le_sum (s := Finset.univ.erase θ₀) fun θ _ ↦
            mul_le_mul_of_nonneg_left (h5 θ) (hw0 θ)
          linarith
        calc _ ≤ (z - k) * ∑ θ, w θ * s θ z := mul_le_mul_of_nonneg_left h6 hzk
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by ring
      have h5 : (y - k) * (A + w θ₀ * (1 - s θ₀ y)) ≤ u := by
        have hlim : Tendsto (fun z ↦ (z - k) * (A + w θ₀ * (1 - s θ₀ y))) (𝓝[<] y)
            (𝓝 ((y - k) * (A + w θ₀ * (1 - s θ₀ y)))) :=
          ((continuous_id.sub continuous_const).mul continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ico_mem_nhdsLT (by linarith : k < y)] with z hz using h4 z hz
      rw [huA] at h5
      have h6 := mul_pos hyk' (mul_pos hw₀ (sub_pos.2 hlt))
      linarith [mul_add (y - k) A (w θ₀ * (1 - s θ₀ y))]
    · -- the firm sells nothing in `θ₀`
      have h4 : u ≤ η * V := by
        rw [hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ θ₀), hs0 θ₀ y h3]
        have h5 : ∑ θ ∈ Finset.univ.erase θ₀, w θ * ((y - k) * s θ y) ≤
            ∑ θ ∈ Finset.univ.erase θ₀, w θ * V := Finset.sum_le_sum fun θ _ ↦
          mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hyk (hs θ y).2).trans
            (by linarith [hy.2])) (hw0 θ)
        have h6 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ θ₀)
        rw [← Finset.sum_mul] at h5
        have h7 : (∑ θ ∈ Finset.univ.erase θ₀, w θ) * V ≤ η * V :=
          mul_le_mul_of_nonneg_right (by linarith) hV
        linarith
      linarith
  have hle : y ≤ m θ₀ := by
    by_contra h3
    rw [hs0 θ₀ y (not_le.1 h3)] at hsold; exact zero_ne_one hsold
  refine ⟨hsold, hle, ?_⟩
  -- an ask between `y` and the marginal value
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.trans_le (mul_nonneg hη0 hV)
  obtain ⟨z, hz1, hz2⟩ := exists_between hc
  have h3 := hbest (y + z) ⟨by linarith, by linarith [(hm θ₀).2]⟩
  have h4 : w θ₀ * (y + z - k) ≤ ∑ θ, w θ * ((y + z - k) * s θ (y + z)) := by
    have := Finset.single_le_sum (f := fun θ ↦ w θ * ((y + z - k) * s θ (y + z)))
      (fun θ _ ↦ mul_nonneg (hw0 θ) (mul_nonneg (by linarith) (hs θ _).1)) (Finset.mem_univ θ₀)
    rwa [hs1 θ₀ (y + z) (by linarith), mul_one] at this
  have h5 : (1 - η) * (y + z - k) ≤ y - k :=
    ((mul_le_mul_of_nonneg_right hw (by linarith)).trans h4).trans (h3.trans h2)
  have h6 : η * (y + z - k) ≤ η * V := mul_le_mul_of_nonneg_left (by linarith [(hm θ₀).2]) hη0
  linarith

/-! ### Public histories -/

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ)}
  {a : (ℕ → Θ) → ℕ → M.Asks} {β : ℝ}

omit [Fintype J] in
lemma totalSales_congr : ∀ (j : J) (a a' : M.Asks) (θ : Θ), a.posted = a'.posted →
    E.totalSales j a θ = E.totalSales j a' θ := by
  intro j a a' θ h
  unfold totalSales; rw [h]

variable (E a) in
omit [Fintype J] in
/-- The paths `θ` and `θ'` agree in their public observations through date `t - 1`, including
schedules and aggregate sales. -/
def SamePast (t : ℕ) (θ θ' : ℕ → Θ) : Prop :=
  ∀ s < t, (a θ s).posted = (a θ' s).posted ∧
    ∀ l, E.x l (a θ s).posted (θ s) = E.x l (a θ' s).posted (θ' s)

namespace SamePast

variable {t : ℕ} {θ θ' θ'' : ℕ → Θ}

omit [Fintype J] in
lemma refl (t : ℕ) (θ : ℕ → Θ) : E.SamePast a t θ θ := fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩

omit [Fintype J] in
lemma symm (h : E.SamePast a t θ θ') : E.SamePast a t θ' θ :=
  fun s hs ↦ ⟨(h s hs).1.symm, fun l ↦ ((h s hs).2 l).symm⟩

omit [Fintype J] in
lemma trans (h : E.SamePast a t θ θ') (h' : E.SamePast a t θ' θ'') : E.SamePast a t θ θ'' :=
  fun s hs ↦ ⟨(h s hs).1.trans (h' s hs).1, fun l ↦ ((h s hs).2 l).trans ((h' s hs).2 l)⟩

omit [Fintype J] in
lemma mono {s : ℕ} (h : E.SamePast a t θ θ') (hs : s ≤ t) : E.SamePast a s θ θ' :=
  fun r hr ↦ h r (hr.trans_le hs)

end SamePast

variable (E φ a) in
/-- The sequences of economies in which asks follow the pricing rules, under (S⁺). -/
abbrev paths : Set (ℕ → Θ) := E.regularPaths ownS measurable_ownS E.totalSales φ a

variable (E φ a) in
/-- What a firm has seen before period `t` in the sequence `θ` of economies. -/
abbrev seen (j : J) (i : Firm) (θ : ℕ → Θ) (t : ℕ) : List (ℝ × M.Obs (J → ℝ) ℝ) :=
  (M.view ownS measurable_ownS j).hist (φ j i) (E.truth j (E.totalSales j) (a θ) θ) t

variable (E φ a) in
/-- A firm all of whose asks are regular. -/
def GoodFirm (j : J) (i : Firm) : Prop :=
  ∀ θ ∈ E.paths φ a, ∀ t, ((a θ t).posted j).Regular (φ j i (E.seen φ a j i θ t))

omit [Fintype J] in
/-- Histories depend only on the economies in earlier periods. -/
lemma seen_congr [Finite J] {θ θ' : ℕ → Θ} (hθ : θ ∈ E.paths φ a) (hθ' : θ' ∈ E.paths φ a) {t : ℕ}
    (h : ∀ s < t, θ s = θ' s) (j : J) (i : Firm) : E.seen φ a j i θ t = E.seen φ a j i θ' t := by
  cases nonempty_fintype J
  exact Market.view_hist_congr _ fun s hs ↦ knownAt_truth totalSales_congr s j θ hθ θ' hθ'
      fun r hr ↦ h r (by omega)

omit [Fintype J] in
/-- Almost all firms are good. -/
lemma ae_goodFirm [Finite J] [Finite Θ] (j : J) : ∀ᵐ i : Firm, E.GoodFirm φ a j i := by
  cases nonempty_fintype J
  have h1 : ∀ᵐ i : Firm, ∀ (t : ℕ) (z : Fin t → Θ), ∀ θ ∈ E.paths φ a, pre t θ = z →
      ((a θ t).posted j).Regular (φ j i (E.seen φ a j i θ t)) := by
    refine ae_all_iff.2 fun t ↦ ae_all_iff.2 fun z ↦ ?_
    by_cases hz : ∃ θ ∈ E.paths φ a, pre t θ = z
    · obtain ⟨θ₀, h0, hz0⟩ := hz
      filter_upwards [h0 t j, (a θ₀ t j).ae_regular] with i hi hr θ hθ hz
      have h2 : ∀ s < t, θ s = θ₀ s := pre_eq_iff.1 (hz.trans hz0.symm)
      have h3 : (a θ t).posted = (a θ₀ t).posted :=
        knownAt_posted totalSales_congr t θ hθ θ₀ h0 h2
      rw [h3, seen_congr hθ h0 h2, ← hi]
      exact hr
    · exact Eventually.of_forall fun i θ hθ h ↦ absurd ⟨θ, hθ, h⟩ hz
  exact h1.mono fun i hi θ hθ t ↦ hi t _ θ hθ rfl

omit [Fintype J] in
/-- What a firm sees shows it posted prices and total sales. -/
lemma samePast_of_seen_eq {j : J} {i : Firm} {θ θ' : ℕ → Θ} {t : ℕ}
    (h : E.seen φ a j i θ t = E.seen φ a j i θ' t) : E.SamePast a t θ θ' := by
  induction t with
  | zero => exact fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  | succ t ih =>
    rw [seen, seen, View.hist_succ, View.hist_succ] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h3 := congrArg Prod.snd h1
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h4 | rfl
    · exact ih h2 s h4
    · exact ⟨congrArg Prod.fst h3, fun l ↦ congrFun (congrArg (fun o ↦ o.2.1) h3) l⟩

omit [Fintype J] in
/-- Step 1: what a good firm has seen is a function of the public history. -/
lemma GoodFirm.seen_eq {j : J} {i : Firm} (hi : E.GoodFirm φ a j i) {θ θ' : ℕ → Θ}
    (hθ : θ ∈ E.paths φ a) (hθ' : θ' ∈ E.paths φ a) {t : ℕ} (h : E.SamePast a t θ θ') :
    E.seen φ a j i θ t = E.seen φ a j i θ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (h.mono (Nat.le_succ t))
    obtain ⟨h2, h3⟩ := h t (Nat.lt_succ_self t)
    have r1 := hi θ hθ t
    have r2 := hi θ' hθ' t
    rw [seen, seen, View.hist_succ, View.hist_succ]
    change (_, _) :: E.seen φ a j i θ t = (_, _) :: E.seen φ a j i θ' t
    have h4 : share (φ j i (E.seen φ a j i θ t)) ((a θ t).posted j)
          (E.v j (a θ t).posted (θ t)) =
        share (φ j i (E.seen φ a j i θ' t)) ((a θ' t).posted j)
          (E.v j (a θ' t).posted (θ' t)) := by
      rw [share_eq_saleShare r1, share_eq_saleShare r2, h1]
      have h5 : sales ((a θ t).posted j) (E.v j (a θ t).posted (θ t)) =
        sales ((a θ' t).posted j) (E.v j (a θ' t).posted (θ' t)) := h3 j
      rw [h5, h2]
    have h6 : φ j i (E.seen φ a j i θ t) = φ j i (E.seen φ a j i θ' t) := congrArg _ h1
    exact List.cons_eq_cons.2 ⟨Prod.ext h6 (Prod.ext h2 (Prod.ext (funext h3) h4)), h1⟩

omit [Fintype J] in
/-- Posted prices are a function of the public history. -/
lemma SamePast.posted_eq [Finite J] [Finite Θ] {θ θ' : ℕ → Θ} (hθ : θ ∈ E.paths φ a)
    (hθ' : θ' ∈ E.paths φ a) {t : ℕ} (h : E.SamePast a t θ θ') :
    (a θ t).posted = (a θ' t).posted := by
  cases nonempty_fintype J
  funext j
  refine AskProfile.posted_congr ?_
  filter_upwards [hθ t j, hθ' t j, ae_goodFirm (E := E) (φ := φ) (a := a) j] with i h1 h2 h3
  rw [h1, h2]
  exact congrArg _ (h3.seen_eq hθ hθ' h)

/-! ### Step 3 -/

variable [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]

variable (E φ a) in
/-- Paths with the same public observations as `θ` strictly before date `t`. -/
def publicEvent (t : ℕ) (θ : ℕ → Θ) : Set (ℕ → Θ) := {θ' ∈ E.paths φ a | E.SamePast a t θ θ'}

omit [DecidableEq Θ] [Fintype J] in
/-- The ask of a good firm maximises the expected profit of the current period, given the public
history: the firm could otherwise deviate for one period, since posted prices and total sales show
it what it would have sold. -/
lemma best_in_period [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a) {θ : ℕ → Θ} (hθ : θ ∈ E.paths φ a)
    {t : ℕ} (hpos : 0 < Λ.real (E.publicEvent φ a t θ)) {j : J} {i : Firm}
    (hi : E.GoodFirm φ a j i)
    (hopt : (M.view ownS measurable_ownS j).IsOptimal (E.belief E.totalSales Λ a j) β (φ j i))
    {z : ℝ} (hz : z ∈ (M.good j).A) :
    ∑ c, Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = c}) *
        ((z - M.k j) * E.σ j z (a θ t).posted c) ≤
      ∑ c, Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = c}) *
        ((φ j i (E.seen φ a j i θ t) - M.k j) *
          E.σ j (φ j i (E.seen φ a j i θ t)) (a θ t).posted c) := by
  cases nonempty_fintype J
  have := h.isProbabilityMeasure_belief j
  set V := M.view (X := J → ℝ) ownS measurable_ownS j with hV
  set Q := E.belief E.totalSales Λ a j with hQ
  set H := E.seen φ a j i θ t with hH
  set y := φ j i H with hy
  set P := (a θ t).posted with hP
  set D := E.publicEvent φ a t θ with hD
  have hlen : H.length = t := View.length_hist _ _ _
  have htr := h.aemeasurable_truth j
  -- the event that the firm has seen `H`
  have hE := View.measurableSet_event (V := V) (φ j i) H
  have hpre : (fun θ ↦ E.truth j (E.totalSales j) (a θ) θ) ⁻¹' V.event (φ j i) H =ᵐ[Λ] D := by
    refine eventuallyEqSet_iff.2 (h.follows.mono fun θ' hθ' ↦ ?_)
    change V.hist _ _ _ = _ ↔ _
    rw [hlen]
    constructor
    · intro h1; exact ⟨hθ', samePast_of_seen_eq (φ := φ) (i := i) (j := j) h1.symm⟩
    · intro h1; exact (hi.seen_eq hθ hθ' h1.2).symm
  have hQE : Q.real (V.event (φ j i) H) = Λ.real D := by
    rw [hQ, belief, measureReal_def, Measure.map_apply_of_aemeasurable htr hE, measure_congr hpre]
    rfl
  have hQE0 : Q (V.event (φ j i) H) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0] at hQE; simp at hQE; linarith
  -- what the firm would have seen
  let T : M.Obs (J → ℝ) ℝ → M.Obs (J → ℝ) ℝ := fun o ↦ (o.1, o.2.1, saleShare y (P j) (o.2.1 j))
  have hT : Measurable T := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_saleShare y (P j)).comp
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))
  have hset : MeasurableSet {ω | V.see H.length (φ j i H) ω = T (V.see H.length z ω)} := by
    have h1 : {ω | V.see H.length (φ j i H) ω = T (V.see H.length z ω)} =
        {ω | V.sold H.length y ω = saleShare y (P j) ((ω H.length).2.2 j)} := by
      ext ω
      constructor
      · intro h1; exact congrArg (fun o ↦ o.2.2) h1
      · intro h1; exact Prod.ext rfl (Prod.ext rfl h1)
    rw [h1]
    have h2 : Measurable fun ω : ℕ → M.Cond j (J → ℝ) ↦ ω H.length := measurable_pi_apply _
    refine measurableSet_eq_fun ?_ ((measurable_saleShare y (P j)).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp h2))))
    exact measurable_share measurable_const (measurable_fst.comp (V.measurable_cond _))
      (measurable_snd.comp (V.measurable_cond _))
  have hdev := View.deviation_general hβ0 hβ1 hopt.isNearOptimal hQE0 hz hT hset
  have : IsProbabilityMeasure (Q[|V.event (φ j i) H]) := cond_isProbabilityMeasure hQE0
  -- the firm is certain to learn it
  have hsure : (Q[|V.event (φ j i) H]).real
      {ω | V.see H.length (φ j i H) ω = T (V.see H.length z ω)} = 1 := by
    rw [← probReal_univ (μ := Q[|V.event (φ j i) H])]
    refine measureReal_congr (eventuallyEqSet_univ.2 ?_)
    refine Measure.ae_smul_measure ((ae_restrict_iff' hE).2 ?_) _
    refine (ae_map_iff htr (hE.imp hset)).2 ?_
    filter_upwards [h.follows, hpre.mem_iff] with θ' hθ' hmem hin
    have h1 := (hmem.1 hin).2
    have h2 : (a θ' t).posted = P := (h1.posted_eq hθ hθ').symm
    have h3 : (P j).Regular y := hi θ hθ t
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change share y ((a θ' H.length).posted j) (E.v j (a θ' H.length).posted (θ' H.length)) =
      saleShare y (P j) (sales ((a θ' H.length).posted j) _)
    rw [hlen, h2]
    exact share_eq_saleShare h3 _
  rw [hsure, sub_self, mul_zero, add_zero, add_zero] at hdev
  -- expected profits
  have hexp : ∀ y' ∈ (M.good j).A, ∫ ω, V.profit H.length y' ω ∂(Q[|V.event (φ j i) H]) =
      (Λ.real D)⁻¹ * ∑ c, Λ.real (D ∩ {θ' | θ' t = c}) * ((y' - M.k j) * E.σ j y' P c) := by
    intro y' hy'
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (Q.real _)⁻¹ * _ = _
    rw [hQE]
    congr 1
    have hmeas : Measurable fun ω ↦ V.profit H.length y' ω :=
      View.measurable_profit measurable_const measurable_id _
    rw [hQ, belief, setIntegral_map hE hmeas.aestronglyMeasurable htr, setIntegral_congr_set hpre]
    -- on the event, posted prices are `P`
    have h1 : ∫ θ' in D, V.profit H.length y' (E.truth j (E.totalSales j) (a θ') θ') ∂Λ =
        ∫ θ' in D, (y' - M.k j) * E.σ j y' P (θ' t) ∂Λ := by
      refine integral_congr_ae ?_
      have h2 : ∀ᵐ θ' ∂Λ.restrict D, θ' ∈ (fun θ ↦ E.truth j (E.totalSales j) (a θ) θ) ⁻¹'
          V.event (φ j i) H := by
        rw [← Measure.restrict_congr_set hpre]
        exact ae_restrict_mem₀ (htr.nullMeasurableSet_preimage hE)
      filter_upwards [h2, ae_restrict_of_ae hpre.mem_iff] with θ' h3 h4
      have h5 := h4.1 h3
      have h6 : (a θ' t).posted = P := (h5.2.posted_eq hθ h5.1).symm
      change (y' - M.k j) * share y' ((a θ' H.length).posted j)
        (E.v j (a θ' H.length).posted (θ' H.length)) = _
      rw [hlen, h6]; rfl
    have ht : Measurable fun θ' : ℕ → Θ ↦ θ' t := measurable_pi_apply t
    rw [h1, integral_comp_eq_sum ht
      fun c ↦ (y' - M.k j) * E.σ j y' P c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    have h7 := measureReal_restrict_apply (μ := Λ) (s := D) (ht (measurableSet_singleton c))
    exact h7.trans (by rw [inter_comm]; rfl)
  rw [hexp z hz, hexp _ ((φ j i).mem _)] at hdev
  exact le_of_mul_le_mul_left hdev (inv_pos.2 hpos)

omit [DecidableEq Θ] [Fintype Θ] in
/-- Step 3: if, given the public history of period `t`, the economy is `θ₀` with a probability of at
least `1 - η`, then everything is sold in `θ₀` at the posted prices of period `t`, and these are
close to the clearing prices of `θ₀`. -/
theorem right_if_sure [Finite Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {η δ : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 2)
    (hηκ : η * M.V ≤ M.κ / 2) (hηδ : Fintype.card J * (η * M.V) ≤ δ)
    (h : E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a) {θ : ℕ → Θ} (hθ : θ ∈ E.paths φ a)
    {t : ℕ} (hpos : 0 < Λ.real (E.publicEvent φ a t θ)) {θ₀ : Θ}
    (hsure : (1 - η) * Λ.real (E.publicEvent φ a t θ) ≤
      Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀})) :
    (∀ j, E.x j (a θ t).posted θ₀ = 1) ∧ E.Γ (a θ t).posted θ₀ ≤ δ := by
  cases nonempty_fintype Θ
  classical
  set P := (a θ t).posted with hP
  set D := E.publicEvent φ a t θ with hD
  -- the asks of almost all firms
  have hask : ∀ j, ∀ᵐ i : Firm, E.σ j (a θ t j i) P θ₀ = 1 ∧ a θ t j i ≤ E.m j P θ₀ ∧
      E.m j P θ₀ - a θ t j i ≤ η * M.V := by
    intro j
    filter_upwards [hθ t j, h.optimal j, ae_goodFirm (E := E) (φ := φ) (a := a) j] with i h1 h2 h3
    have hVj := M.V_le j
    have hsum : ∑ c, Λ.real (D ∩ {θ' | θ' t = c}) = Λ.real D :=
      (measureReal_eq_sum_fiber Λ (measurable_pi_apply t) D).symm
    have h4 := right_ask (k := M.k j) (κ := M.κ) (V := (M.good j).V) (η := η) (y := a θ t j i)
      (w := fun c ↦ (Λ.real D)⁻¹ * Λ.real (D ∩ {θ' | θ' t = c})) (m := fun c ↦ E.m j P c)
      (s := fun c z ↦ E.σ j z P c) (θ₀ := θ₀) M.κ_pos hη0 hη1
      ((mul_le_mul_of_nonneg_left hVj hη0).trans hηκ)
      (fun c ↦ by positivity)
      (by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hpos.ne'])
      (by rw [← div_eq_inv_mul, le_div_iff₀ hpos]; exact hsure)
      (fun c ↦ ⟨margin_le_marginalValue (P j) (E.v j P c), (marginalValue_le_abar _ _).trans (by
        unfold Good.V; change M.abar j ≤ M.k j + (M.abar j - M.k j); linarith)⟩)
      (fun c z ↦ share_mem _ _ z) (fun c z hz ↦ share_of_lt hz) (fun c z hz ↦ share_of_gt hz)
      (by
        have := (a θ t j).mem i
        exact ⟨this.1, this.2.trans (by
          unfold Good.V; change M.abar j ≤ M.k j + (M.abar j - M.k j); linarith)⟩)
      (fun z hz ↦ by
        have hz' : z ∈ (M.good j).A := ⟨hz.1, hz.2.trans (by
          unfold Good.V; change M.k j + (M.abar j - M.k j) ≤ M.abar j; linarith)⟩
        have h5 := best_in_period hβ0 hβ1 h hθ hpos h3 h2 hz'
        have h1' : φ j i (E.seen φ a j i θ t) = a θ t j i := h1.symm
        rw [h1'] at h5
        simp only [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h5 (by positivity))
    exact ⟨h4.1, h4.2.1, h4.2.2.trans (mul_le_mul_of_nonneg_left hVj hη0)⟩
  have hx : ∀ j, E.x j P θ₀ = 1 := by
    intro j
    have h1 := E.integral_σ (a θ t) θ₀ j
    have h2 : (fun i : Firm ↦ 1 - E.σ j (a θ t j i) (a θ t).posted θ₀) =ᵐ[volume] fun _ ↦ 0 :=
      (hask j).mono fun i hi ↦ by simp only [← hP, hi.1, sub_self]
    rw [integral_congr_ae h2, integral_zero] at h1
    linarith
  refine ⟨hx, ?_⟩
  have h1 : E.Γ P θ₀ = ∑ j, ∫ i : Firm, |a θ t j i - E.c j P θ₀| := E.Γ_posted (a θ t) θ₀
  rw [h1]
  have h2 : ∀ j, ∫ i : Firm, |a θ t j i - E.c j P θ₀| ≤ η * M.V := by
    intro j
    have hm : E.m j P θ₀ = E.c j P θ₀ := marginalValue_eq_clearing (hx j)
    calc ∫ i : Firm, |a θ t j i - E.c j P θ₀| ≤ ∫ _ : Firm, η * M.V := by
          refine integral_mono_ae (integrable_abs_sub _ _ _) (integrable_const _)
            ((hask j).mono fun i hi ↦ ?_)
          rw [← hm]
          dsimp only
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hi.2.1)]
          exact hi.2.2
      _ = η * M.V := by simp
  refine (Finset.sum_le_sum fun j _ ↦ h2 j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hηδ

end Economy

end PostedPrices
