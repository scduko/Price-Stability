/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CompetitiveEquilibriumStability.Learning.MarketBound
public import CompetitiveEquilibriumStability.Reports.SafeIncrease

/-!
# Dyadic reports of safe price increases (Online Appendix OA.2.1)

A market that records queue lengths and posted offers can report a safe price increment to the
seller. Let `L(y)` be the number from Lemma 4. Sellers are told the largest number of
the form `V_j / 2 ^ n`, `n = 1, 2, …`, that is strictly below `L(y)`, or zero if there is none. The
list can also be restricted to `n ≤ N_t` in period `t`.

* `dyadicReport V L N`: the report, where `N : ℕ∞` is the length of the list;
* `Good.viewR`: what a firm sees that is told prices, its sales and this report;
* `View.sum_abs_ask_sub_le_of_seesReport`, `Economy.sum_Γat_le_of_report`: with the whole list, both
  bounds of Theorem 3 hold with `2 B / b` in the place of `B / b`;
* `View.sum_abs_ask_sub_le_of_seesList`, `Economy.sum_Γat_le_of_list`: with a finite list, the
  bounds have the additional term `(B / b) V_j ∑ 2 ^ (- N_t)`;
* `sum_two_pow_neg_le`: this sum is at most one if `N_t = ⌈2 log₂ (t + 2)⌉`;
* `dyadicReport_mem_list`: the report takes at most `N + 1` values.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### The report -/

open Classical in
/-- The largest number of the form `V / 2 ^ n` with `1 ≤ n ≤ N` that is strictly below `L`, or zero
if there is none. -/
def dyadicReport (V L : ℝ) (N : ℕ∞) : ℝ :=
  ⨆ n : ℕ, if 1 ≤ n ∧ (n : ℕ∞) ≤ N ∧ V / 2 ^ n < L then V / 2 ^ n else 0

/-- If no listed number is below `L`, the report is zero. Otherwise, it is the one with the smallest
index. -/
lemma dyadicReport_cases {V L : ℝ} (hV : 0 < V) (N : ℕ∞) :
    (dyadicReport V L N = 0 ∧ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N → L ≤ V / 2 ^ n) ∨
      ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) ≤ N ∧ V / 2 ^ n < L ∧ dyadicReport V L N = V / 2 ^ n ∧
        ∀ k : ℕ, 1 ≤ k → k < n → L ≤ V / 2 ^ k := by
  classical
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) ≤ N ∧ V / 2 ^ n < L
  · refine Or.inr ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
      ?_, fun k hk1 hk ↦ ?_⟩
    · have h1 : ∀ n : ℕ, (if 1 ≤ n ∧ (n : ℕ∞) ≤ N ∧ V / 2 ^ n < L then V / 2 ^ n else 0) ≤
          V / 2 ^ Nat.find h := fun n ↦ by
        split_ifs with hn
        · exact div_le_div_of_nonneg_left hV.le (by positivity)
            (pow_le_pow_right₀ one_le_two (Nat.find_min' h hn))
        · positivity
      refine le_antisymm (ciSup_le h1) ?_
      refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, forall_mem_range.2 h1⟩ (Nat.find h))
      rw [ite_eq_left (Nat.find_spec h)]
    · have h2 := Nat.find_min h hk
      push Not at h2
      exact h2 hk1 ((Nat.cast_le.2 hk.le).trans (Nat.find_spec h).2.1)
  · push Not at h
    refine Or.inl ⟨?_, h⟩
    unfold dyadicReport
    have h1 : ∀ n : ℕ, (if 1 ≤ n ∧ (n : ℕ∞) ≤ N ∧ V / 2 ^ n < L then V / 2 ^ n else 0) = 0 :=
      fun n ↦
      ite_eq_right fun hn ↦ (h n hn.1 hn.2.1).not_gt hn.2.2
    simp only [h1, ciSup_const]

lemma dyadicReport_nonneg {V L : ℝ} (hV : 0 < V) (N : ℕ∞) : 0 ≤ dyadicReport V L N := by
  rcases dyadicReport_cases (L := L) hV N with h | ⟨n, _, _, _, h, _⟩
  · exact h.1.ge
  · rw [h]; positivity

/-- A positive report is below `L`, and it is at least `L / 2` if `L ≤ V`. -/
lemma dyadicReport_bounds {V L : ℝ} (hV : 0 < V) (hL : L ≤ V) {N : ℕ∞}
    (h : dyadicReport V L N ≠ 0) :
    dyadicReport V L N < L ∧ L / 2 ≤ dyadicReport V L N := by
  rcases dyadicReport_cases (L := L) hV N with h0 | ⟨n, hn1, _, hn, hr, hmin⟩
  · exact absurd h0.1 h
  · rw [hr]
    refine ⟨hn, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have h1 : L ≤ V / 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hL
      · exact hmin k hk (Nat.lt_succ_self k)
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right h1 two_pos.le

/-- With the list `n = 1, …, N`, the report takes at most `N + 1` values. -/
lemma dyadicReport_mem_list {V L : ℝ} (hV : 0 < V) (N : ℕ) :
    dyadicReport V L N ∈ insert (0 : ℝ) ((Finset.Icc 1 N).image fun n : ℕ ↦ V / 2 ^ n) ∧
      (insert (0 : ℝ) ((Finset.Icc 1 N).image fun n : ℕ ↦ V / 2 ^ n)).card ≤ N + 1 := by
  refine ⟨?_,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))⟩
  rcases dyadicReport_cases (L := L) hV N with h | ⟨n, hn1, hn2, _, hr, _⟩
  · rw [h.1]; exact Finset.mem_insert_self _ _
  · rw [hr]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hn1, by exact_mod_cast hn2⟩))

/-- For the dyadic report, if `V_j = 2` and `L(y) = 0.10`, an increase of `1/16` is certified
to yield a full sale. -/
example : dyadicReport 2 0.1 ⊤ = 1 / 16 := by
  rcases dyadicReport_cases (V := 2) (L := 0.1) two_pos ⊤ with h | ⟨n, hn1, _, hn, hr, hmin⟩
  · exact absurd (h.2 5 (by norm_num) le_top) (by norm_num)
  · have h5 : n ≤ 5 := by
      by_contra h
      exact absurd (hmin 5 (by norm_num) (not_le.1 h)) (by norm_num)
    have h4 : 4 < n := by
      by_contra h
      have h1 : (2 : ℝ) / 2 ^ 4 ≤ 2 / 2 ^ n :=
        div_le_div_of_nonneg_left two_pos.le (by positivity)
          (pow_le_pow_right₀ one_le_two (not_lt.1 h))
      norm_num at h1 hn
      linarith
    obtain rfl : n = 5 := le_antisymm h5 h4
    rw [hr]; norm_num

/-! ### Measurability -/

section Measurable

variable {g : Good} {α : Type*} [MeasurableSpace α] {y : α → ℝ} {P : α → PostedPrice g}
    {v : α → DemandCurve g}

open Classical in
/-- Rational increases suffice to determine `L(y)`. -/
lemma safeIncrease_eq_iSup {y : ℝ} (hy : y ∈ g.A) (P : PostedPrice g) (v : DemandCurve g) :
    safeIncrease y P v = ⨆ r : ℚ, if (r : ℝ) ∈ safeSet y P v then (r : ℝ) else 0 := by
  have hbd : BddAbove (range fun r : ℚ ↦ if (r : ℝ) ∈ safeSet y P v then (r : ℝ) else 0) := by
    refine ⟨safeIncrease y P v, forall_mem_range.2 fun r ↦ ?_⟩
    split_ifs with h
    exacts [le_csSup (bddAbove_safeSet hy) h, safeIncrease_nonneg]
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_) (ciSup_le fun r ↦ ?_)
  · rcases lt_or_ge r 0 with h0 | h0
    · refine h0.le.trans (le_trans (le_of_eq ?_) (le_ciSup hbd 0))
      split_ifs <;> simp
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr
      refine hq1.le.trans (le_trans (le_of_eq ?_) (le_ciSup hbd q))
      rw [ite_eq_left (mem_safeSet_of_lt_safeIncrease hy (h0.trans_lt hq1) hq2)]
  · split_ifs with h
    exacts [le_csSup (bddAbove_safeSet hy) h, safeIncrease_nonneg]

lemma measurable_safeIncrease (hy : Measurable y) (hP : Measurable P) (hv : Measurable v)
    (hyA : ∀ x, y x ∈ g.A) :
    Measurable fun x ↦ safeIncrease (y x) (P x) (v x) := by
  classical
  simp only [safeIncrease_eq_iSup (hyA _)]
  refine Measurable.iSup fun r ↦ Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable fun x ↦ (P x).supply (y x + r) - (P x).supply (y x) + r / g.b :=
    ((measurable_supply hP (hy.add_const _)).sub (measurable_supply hP hy)).add_const _
  have h2 : Measurable fun x ↦ turnedAway (y x) (P x) (v x) := measurable_turnedAway hy hP hv
  exact (measurableSet_setOfPred.2 measurable_const).inter
    (((hy.add_const (r : ℝ)) measurableSet_Icc).inter (measurableSet_lt h1 h2))

lemma measurable_dyadicReport (V : ℝ) (N : ℕ∞) : Measurable fun L ↦ dyadicReport V L N := by
  classical
  refine Measurable.iSup fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_setOfPred.2 measurable_const).inter
    ((measurableSet_setOfPred.2 measurable_const).inter measurableSet_Ioi)

end Measurable

/-! ### A single firm -/

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    {V : View g Ω Obs} {β : ℝ}

variable (V) in
/-- In period `t`, a firm is told the largest increase on the list `V_j / 2 ^ n`, `1 ≤ n ≤ N t`,
that it knows to be safe. -/
def SeesReport (N : ℕ → ℕ∞) : Prop := ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' →
  dyadicReport g.V (safeIncrease a (V.cond t ω).1 (V.cond t ω).2) (N t) =
    dyadicReport g.V (safeIncrease a (V.cond t ω').1 (V.cond t ω').2) (N t)

/-- Either the report shows that all market conditions in which the firm sees the same have marginal
values whose distances from its ask are of the same order, or the firm asks almost the marginal
value. -/
lemma SeesReport.safe_or_small {N : ℕ → ℕ∞} (hR : V.SeesReport N) {y : ℝ} (hy : y ∈ g.A) {ω₀ : Ω}
    {t : ℕ} (hym : y < V.marginal t ω₀) :
    (∀ ω, V.see t y ω = V.see t y ω₀ → V.marginal t ω₀ - y ≤ 2 * g.B / g.b * (V.marginal t ω - y)) ∨
      ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N t → V.marginal t ω₀ - y ≤ g.B / g.b * (g.V / 2 ^ n) := by
  have hm : max (V.marginal t ω₀ - y) 0 = V.marginal t ω₀ - y := max_eq_left (sub_pos.2 hym).le
  have h1 := mul_sub_le_safeIncrease (P := (V.cond t ω₀).1) (v := (V.cond t ω₀).2) hy
  change g.b / g.B * max (V.marginal t ω₀ - y) 0 ≤ _ at h1
  set L := safeIncrease y (V.cond t ω₀).1 (V.cond t ω₀).2 with hL
  rw [hm, div_mul_eq_mul_div, div_le_iff₀ g.B_pos] at h1
  have hLV : L ≤ g.V := by
    refine (safeIncrease_le hy).trans (max_le ?_ g.V_pos.le)
    have := marginalValue_le_abar (V.cond t ω₀).1 (V.cond t ω₀).2
    unfold Good.V; linarith [hy.1]
  by_cases h0 : dyadicReport g.V L (N t) = 0
  · refine Or.inr fun n hn1 hn2 ↦ ?_
    have h2 : L ≤ g.V / 2 ^ n := by
      rcases dyadicReport_cases (L := L) g.V_pos (N t) with h | ⟨k, _, _, _, hr, _⟩
      · exact h.2 n hn1 hn2
      · rw [h0] at hr
        exact absurd hr (div_pos g.V_pos (by positivity)).ne
    rw [div_mul_eq_mul_div, le_div_iff₀ g.b_pos]
    linarith [mul_le_mul_of_nonneg_left h2 g.B_pos.le]
  · refine Or.inl fun ω hω ↦ ?_
    have h2 := (dyadicReport_bounds g.V_pos hLV h0).2
    set L' := safeIncrease y (V.cond t ω).1 (V.cond t ω).2 with hL'
    have h3 : dyadicReport g.V L' (N t) = dyadicReport g.V L (N t) := hR t y hy ω ω₀ hω
    have h4 : dyadicReport g.V L' (N t) < L' := by
      rcases dyadicReport_cases (L := L') g.V_pos (N t) with h | ⟨k, _, _, hk, hr, _⟩
      · exact absurd (h3 ▸ h.1) h0
      · rw [hr]; exact hk
    have h5 : L' ≤ max (V.marginal t ω - y) 0 := safeIncrease_le hy
    have h6 : 0 < L' := (dyadicReport_nonneg g.V_pos _).trans_lt h4
    have h7 : max (V.marginal t ω - y) 0 = V.marginal t ω - y := by
      rcases le_total (V.marginal t ω - y) 0 with h | h
      · rw [max_eq_right h] at h5; exact absurd h6 h5.not_gt
      · exact max_eq_left h
    rw [h7] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ g.b_pos]
    have h8 : L ≤ 2 * (V.marginal t ω - y) := by linarith
    linarith [mul_le_mul_of_nonneg_left h8 g.B_pos.le]

variable [MeasurableSingletonClass Obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : PricingRule g Obs}

/-- The error of a firm in a single period, plus the cost `C` for each unsold unit. The firm either
knows the distance from its ask to the marginal value up to the factor `c`, or this distance is at
most `η`. -/
theorem abs_ask_sub_add_le_of_safe_or (hβ0 : 0 ≤ β) (hβ1 : β < 1) {δ : ℕ → ℝ}
    (hφ : V.IsNearOptimal μ β δ φ) (hS : V.SeesSales) {ω₀ : Ω}
    {t : ℕ} (hδ : 0 ≤ δ t) (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {c η : ℝ} (hc : 1 ≤ c)
    (hη : 0 ≤ η) (hsafe : φ (V.hist φ ω₀ t) < V.marginal t ω₀ →
      (∀ ω, V.see t (φ (V.hist φ ω₀ t)) ω = V.see t (φ (V.hist φ ω₀ t)) ω₀ →
        V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤ c * (V.marginal t ω - φ (V.hist φ ω₀ t))) ∨
      V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤ η) {C : ℝ} (hC : 0 ≤ C) :
    |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      max c ((g.V + C) / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) + η := by
  have hR : 0 ≤ max c ((g.V + C) / g.κ) * (g.V / (1 - β) * V.doubt μ φ ω₀ t + δ t) :=
    mul_nonneg (le_max_of_le_left (zero_le_one.trans hc))
      (add_nonneg (mul_nonneg (div_pos g.V_pos (sub_pos.2 hβ1)).le
      (doubt_nonneg _ _ _)) hδ)
  by_cases h : φ (V.hist φ ω₀ t) < V.marginal t ω₀
  · rcases hsafe h with h1 | h1
    · exact (abs_ask_sub_add_le_of_safe hβ0 hβ1 hφ hS hδ hh hc (fun _ ↦ h1) hC).trans
        (le_add_of_nonneg_right hη)
    · have h2 : V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1 := share_of_lt h
      rw [h2, sub_self, mul_zero, add_zero, abs_sub_comm, abs_of_pos (sub_pos.2 h)]
      linarith
  · exact (abs_ask_sub_add_le_of_safe hβ0 hβ1 hφ hS hδ hh hc (fun h1 ↦ absurd h1 h) hC).trans
      (le_add_of_nonneg_right hη)

/-- Bounds for single periods add up to a multiple of the surprise and the additional terms. -/
lemma ofReal_sum_le_surprise_add {ω₀ : Ω} {T : ℕ} {r η : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hη : ∀ t, 0 ≤ η t)
    (h : ∀ t < T, μ (V.event φ (V.hist φ ω₀ t)) ≠ 0 → r t ≤ K * V.doubt μ φ ω₀ t + η t) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, r t) ≤
      ENNReal.ofReal K * V.surprise μ φ ω₀ T + ENNReal.ofReal (∑ t ∈ Finset.range T, η t) := by
  by_cases hh : μ (V.event φ (V.hist φ ω₀ T)) = 0
  · rw [surprise_eq, ite_eq_left hh, ENNReal.mul_top (by simpa using hK), top_add]; exact le_top
  · rw [surprise_eq, ite_eq_right hh, ← ENNReal.ofReal_mul hK.le,
      ← ENNReal.ofReal_add (mul_nonneg hK.le (log_nonneg_event _ _ _))
        (Finset.sum_nonneg fun t _ ↦ hη t)]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun t ht ↦ h t (Finset.mem_range.1 ht)
      (measure_event_ne_zero_of_le (Finset.mem_range.1 ht).le hh)).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_doubt_le_log μ φ ω₀ T hh) hK.le) _

private lemma one_le_two_mul (g : Good) : 1 ≤ 2 * g.B / g.b := by
  rw [mul_div_assoc]; linarith [g.one_le_B_div_b]

/-- The error of a firm that is told a safe increase from the list `n ≤ N t`, plus the cost `C` for
each unsold unit. -/
theorem sum_add_le_of_seesList (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) {N : ℕ → ℕ} (hN : ∀ t, 1 ≤ N t)
    (hR : V.SeesReport fun t ↦ N t) (ω₀ : Ω) (T : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ENNReal.ofReal
      (∑ t ∈ Finset.range T,
      (|φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀))) ≤
      ENNReal.ofReal (g.V / (1 - β) * max (2 * g.B / g.b) ((g.V + C) / g.κ)) * V.surprise μ φ ω₀ T +
        ENNReal.ofReal (∑ t ∈ Finset.range T, g.B / g.b * (g.V / 2 ^ N t)) := by
  have hη : ∀ t, 0 ≤ g.B / g.b * (g.V / 2 ^ N t) := fun t ↦
    mul_nonneg (div_pos g.B_pos g.b_pos).le (div_nonneg g.V_pos.le (by positivity))
  refine ofReal_sum_le_surprise_add (mul_pos (div_pos g.V_pos (sub_pos.2 hβ1))
    (lt_max_of_lt_left (one_pos.trans_le (one_le_two_mul g)))) hη fun t _ hh ↦ ?_
  have h :=
    abs_ask_sub_add_le_of_safe_or hβ0 hβ1 hφ.isNearOptimal hS (ω₀ := ω₀) (t := t) le_rfl hh
      (one_le_two_mul g) (hη t)
    (fun hym ↦ (hR.safe_or_small (φ.mem _) hym).imp_right fun h1 ↦ h1 (N t) (hN t) le_rfl) hC
  rw [add_zero] at h
  exact h.trans (le_of_eq (by ring))

/-- The error of a firm that is told a safe increase from the whole list, plus the cost `C` for each
unsold unit. -/
theorem sum_add_le_of_seesReport (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) (hR : V.SeesReport fun _ ↦ ⊤)
    (ω₀ : Ω) (T : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ENNReal.ofReal
      (∑ t ∈ Finset.range T,
      (|φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀))) ≤
      ENNReal.ofReal
        (g.V / (1 - β) * max (2 * g.B / g.b) ((g.V + C) / g.κ)) * V.surprise μ φ ω₀ T := by
  have h :=
    ofReal_sum_le_surprise_add (V := V) (μ := μ) (φ := φ) (ω₀ := ω₀) (T := T) (η := fun _ ↦ 0)
    (r := fun t ↦ |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + C * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀))
    (K := g.V / (1 - β) * max (2 * g.B / g.b) ((g.V + C) / g.κ))
    (mul_pos (div_pos g.V_pos (sub_pos.2 hβ1))
      (lt_max_of_lt_left (one_pos.trans_le (one_le_two_mul g)))) (fun _ ↦ le_rfl)
    fun t _ hh ↦ by
      have h :=
        abs_ask_sub_add_le_of_safe_or hβ0 hβ1 hφ.isNearOptimal hS (ω₀ := ω₀) (t := t) le_rfl hh
          (one_le_two_mul g) (η := 0) le_rfl
        (fun hym ↦ (hR.safe_or_small (φ.mem _) hym).imp_right fun h1 ↦ ?_) hC
      · rw [add_zero] at h
        exact h.trans (le_of_eq (by ring))
      · refine ge_of_tendsto' (x := atTop) (f := fun n : ℕ ↦ g.B / g.b * (g.V / 2 ^ (n + 1))) ?_
          fun n ↦ h1 (n + 1) (by omega) le_top
        have h2 : Tendsto (fun n : ℕ ↦ g.V / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
        simpa using h2.const_mul (g.B / g.b)
  simpa using h

/-- **Online Appendix OA.2.1**, a version of Theorem 3(i) for firms that are told a safe increase.
-/
theorem sum_abs_ask_sub_le_of_seesReport (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales)
    (hR : V.SeesReport fun _ ↦ ⊤) (ω₀ : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀|) ≤
      ENNReal.ofReal (g.V / (1 - β) * max (2 * g.B / g.b) (g.V / g.κ)) * V.surprise μ φ ω₀ T := by
  simpa using sum_add_le_of_seesReport hβ0 hβ1 hφ hS hR ω₀ T (C := 0) le_rfl

/-- **Online Appendix OA.2.1**, a version of Theorem 3(i) for firms that are told a safe increase
from a list of length `N t`. -/
theorem sum_abs_ask_sub_le_of_seesList (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ)
    (hS : V.SeesSales) {N : ℕ → ℕ}
    (hN : ∀ t, 1 ≤ N t) (hR : V.SeesReport fun t ↦ N t) (ω₀ : Ω) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, |φ (V.hist φ ω₀ t) - V.marginal t ω₀|) ≤
      ENNReal.ofReal (g.V / (1 - β) * max (2 * g.B / g.b) (g.V / g.κ)) * V.surprise μ φ ω₀ T +
        ENNReal.ofReal (∑ t ∈ Finset.range T, g.B / g.b * (g.V / 2 ^ N t)) := by
  simpa using sum_add_le_of_seesList hβ0 hβ1 hφ hS hN hR ω₀ T (C := 0) le_rfl

end View

/-- With `N_t = ⌈2 log₂ (t + 2)⌉`, the additional terms add up to at most `(B / b) V_j`. -/
theorem sum_two_pow_neg_le (T : ℕ) : ∑ t ∈ Finset.range T, 1 / (2 : ℝ) ^ ⌈2 * Real.logb 2
    (t + 2)⌉₊ ≤ 1 := by
  have h1 : ∀ t : ℕ, 1 / (2 : ℝ) ^ ⌈2 * Real.logb 2 (t + 2)⌉₊ ≤ 1 / (t + 1) - 1 / (t + 2) :=
    fun t ↦ by
    have ht : (0 : ℝ) < t + 2 := by positivity
    have h2 : ((t : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ ⌈2 * Real.logb 2 (t + 2)⌉₊ := by
      have h3 : ((t : ℝ) + 2) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (t + 2)) := by
        rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) ht]
        norm_num
      rw [h3, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    refine (one_div_le_one_div_of_le (by positivity) h2).trans ?_
    rw [div_sub_div _ _ (by positivity) ht.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
  refine (Finset.sum_le_sum fun t _ ↦ h1 t).trans ?_
  have h4 : ∀ T : ℕ, ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1) - 1 / (t + 2)) = 1 - 1 / (T + 1) :=
    fun T ↦ by
    induction T with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h4]
  have : (0 : ℝ) ≤ 1 / (T + 1) := by positivity
  linarith

/-! ### A market -/

open Classical in
/-- A firm sees the prices of its good, its sales, and the largest safe increase on the list of
length `N t`. -/
def Good.viewR (g : Good) (N : ℕ → ℕ∞) : View g (ℕ → Condition g) (PostedPrice g × ℝ × ℝ) where
  cond t ω := ω t
  see t a ω := ((ω t).1, share a (ω t).1 (ω t).2,
    if a ∈ g.A then dyadicReport g.V (safeIncrease a (ω t).1 (ω t).2) (N t) else 0)
  measurable_cond t := measurable_pi_apply t
  measurable_see t := by
    have h : Measurable fun p : ℝ × (ℕ → Condition g) ↦ p.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    have h1 := measurable_fst.comp h
    have h2 := measurable_snd.comp h
    have hc : Measurable fun p : ℝ × (ℕ → Condition g) ↦ max g.k (min p.1 g.abar) :=
      measurable_const.max (measurable_fst.min measurable_const)
    have h3 :=
      (measurable_dyadicReport g.V (N t)).comp (measurable_safeIncrease (g := g) hc h1 h2 fun p ↦
      ⟨le_max_left _ _, max_le g.k_lt_abar.le (min_le_right _ _)⟩)
    refine h1.prodMk ((measurable_share measurable_fst h1 h2).prodMk ?_)
    have h4 : (fun p : ℝ × (ℕ → Condition g) ↦ if p.1 ∈ g.A then
        dyadicReport g.V (safeIncrease p.1 (p.2 t).1 (p.2 t).2) (N t) else 0) =
        fun p ↦ if p.1 ∈ g.A then
          dyadicReport g.V (safeIncrease (max g.k (min p.1 g.abar)) (p.2 t).1 (p.2 t).2) (N t) else
            0 := by
      funext p
      by_cases hp : p.1 ∈ g.A
      · rw [min_eq_left hp.2, max_eq_right hp.1]
      · rw [ite_eq_right hp, ite_eq_right hp]
    change Measurable fun p : ℝ × (ℕ → Condition g) ↦ if p.1 ∈ g.A then
        dyadicReport g.V (safeIncrease p.1 (p.2 t).1 (p.2 t).2) (N t) else 0
    rw [h4]
    exact Measurable.ite (measurable_fst measurableSet_Icc) h3 measurable_const

lemma Good.viewR_seesSales (g : Good) (N : ℕ → ℕ∞) : (g.viewR N).SeesSales :=
  fun _ _ _ _ _ h ↦ congrArg (fun o ↦ o.2.1) h

lemma Good.viewR_seesReport (g : Good) (N : ℕ → ℕ∞) : (g.viewR N).SeesReport N :=
  fun t a ha ω ω' h ↦ by
  have h1 := congrArg (fun o ↦ o.2.2) h
  simp only [Good.viewR, ite_eq_left ha] at h1
  exact h1

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {j : J} {Ω Obs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Obs]
  [MeasurableSingletonClass Obs] {V : View (M.good j) Ω Obs} {β : ℝ} {μ : Firm → Measure Ω}
  [∀ i, IsProbabilityMeasure (μ i)] {φ : Firm → PricingRule (M.good j) Obs} {ω₀ : Ω}
  {a : ℕ → M.Asks} {θ : ℕ → Θ}

omit [MeasurableSingletonClass Obs] in
private lemma sum_contribution_eq
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t))) {i : Firm}
    (hi : ∀ t, a t j i = φ i (V.hist (φ i) ω₀ t)) (T : ℕ) : ∑ t ∈ Finset.range T, E.contribution j
      (a t) (θ t) i =
      ∑ t ∈ Finset.range T,
        (|φ i (V.hist (φ i) ω₀ t) - V.marginal t ω₀| +
          M.B * (1 - V.sold t (φ i (V.hist (φ i) ω₀ t)) ω₀)) := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold contribution View.marginal View.sold
  rw [hcond, hi t]; rfl

/-- **Online Appendix OA.2.1**, a version of Theorem 3(ii) for one market. Suppose that each firm
sees its sales and is told the largest number `V_j / 2 ^ n` that is below `L(y)`. If all rules are
optimal, the errors of the market add up to at most a constant times the surprise of firms. The
constant is that of Theorem 3 with `2 B / b` in the place of `B / b`. -/
theorem sum_Γat_le_of_report (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales)
    (hR : V.SeesReport fun _ ↦ ⊤)
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal ((M.good j).V / (1 - β) * max (2 * M.B / M.b) (((M.good j).V + M.B) / M.κ)) *
        ∫⁻ i, V.surprise (μ i) (φ i) ω₀ T := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine E.ofReal_sum_Γat_le a θ ?_
  filter_upwards [ae_all_iff.2 hfol, hopt] with i hi hoi
  rw [sum_contribution_eq hcond hi]
  exact View.sum_add_le_of_seesReport hβ0 hβ1 hoi hS hR ω₀ T M.B_pos.le

/-- **Online Appendix OA.2.1**, the same with a finite list each day. The bound has the additional
term `(B / b) V_j ∑ 2 ^ (- N_t)`. -/
theorem sum_Γat_le_of_list (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales) {N : ℕ → ℕ}
    (hN : ∀ t, 1 ≤ N t) (hR : V.SeesReport fun t ↦ N t)
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal ((M.good j).V / (1 - β) * max (2 * M.B / M.b) (((M.good j).V + M.B) / M.κ)) *
        (∫⁻ i, V.surprise (μ i) (φ i) ω₀ T) +
      ENNReal.ofReal (∑ t ∈ Finset.range T, M.B / M.b * ((M.good j).V / 2 ^ N t)) := by
  have h : ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤ ∫⁻ i,
      (ENNReal.ofReal ((M.good j).V / (1 - β) * max (2 * M.B / M.b) (((M.good j).V + M.B) / M.κ)) *
        V.surprise (μ i) (φ i) ω₀ T +
        ENNReal.ofReal (∑ t ∈ Finset.range T, M.B / M.b * ((M.good j).V / 2 ^ N t))) := by
    refine E.ofReal_sum_Γat_le a θ ?_
    filter_upwards [ae_all_iff.2 hfol, hopt] with i hi hoi
    rw [sum_contribution_eq hcond hi]
    exact View.sum_add_le_of_seesList hβ0 hβ1 hoi hS hN hR ω₀ T M.B_pos.le
  rwa [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one] at h

/-- With the lists of length `N_t = ⌈2 log₂ (t + 2)⌉`, the additional term is at most `(B / b) V_j`,
whatever `T` is. -/
theorem sum_Γat_le_of_growing_list (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales)
    (hR : V.SeesReport fun t ↦ (⌈2 * Real.logb 2 (t + 2)⌉₊ : ℕ))
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal ((M.good j).V / (1 - β) * max (2 * M.B / M.b) (((M.good j).V + M.B) / M.κ)) *
        (∫⁻ i, V.surprise (μ i) (φ i) ω₀ T) + ENNReal.ofReal (M.B / M.b * (M.good j).V) := by
  have hN : ∀ t : ℕ, 1 ≤ ⌈2 * Real.logb 2 (t + 2)⌉₊ := fun t ↦ by
    refine Nat.one_le_ceil_iff.2 (mul_pos two_pos (Real.logb_pos one_lt_two ?_))
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  refine (sum_Γat_le_of_list hβ0 hβ1 hS hN hR hcond hfol hopt T).trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
  have h0 : 0 ≤ M.B / M.b * (M.good j).V :=
    mul_nonneg (div_pos M.B_pos M.b_pos).le (M.good j).V_pos.le
  calc ∑ t ∈ Finset.range T, M.B / M.b * ((M.good j).V / 2 ^ ⌈2 * Real.logb 2 (t + 2)⌉₊)
      = M.B / M.b * (M.good j).V * ∑ t ∈ Finset.range T,
        1 / (2 : ℝ) ^ ⌈2 * Real.logb 2 (t + 2)⌉₊ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ _ := mul_le_of_le_one_right h0 (sum_two_pow_neg_le T)

end Economy

end PostedPrices
