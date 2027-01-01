/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Reports.Equilibrium
public import CompetitiveEquilibriumStability.Reports.PriceReports

/-!
# Price questions that vary by date (Online Appendix OA.2.3)

Each date has a finite set of questions about price increases compatible with a full sale. In
period `t`, a firm of good `j` is told, for each number `r` in a finite
set `R t`, whether the safe increase `L(y)` at its ask `y` is larger than `r V_j`. The questions of
each day are fixed in advance.

* `Market.viewQ`: what a firm sees that is told posted prices, its sales and these answers;
* `KeepsRefining R`: condition (F). For every `ε`, there is a `δ > 0` such that, from some period
  on, there is a question between `δ` and `ε` every day;
* `Economy.tendsto_Γat_of_questions`, `Economy.tendsto_Γ_of_questions`: **Theorem OA.1(i)**. Under
  condition (F), prices converge to equilibrium;
* `KeepsRefining.tendsto_card`, `keepsRefining_twoPow`: **Theorem OA.1(iii)**. Condition (F) needs
  more and more questions, and any number of questions that goes to infinity is enough;
* `Economy.sum_Γat_le_of_questions`: **Theorem OA.1(iv)**, a bound for `M` questions a day.

Part (ii) of the theorem is in the file `Reports.QuestionsFail`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-! ### What firms see -/

/-- The questions that are asked at some time. -/
abbrev Question (R : ℕ → Finset ℝ) : Type := {r : ℝ // ∃ t, r ∈ R t}

instance (R : ℕ → Finset ℝ) : Countable (Question R) := by
  have h : {r : ℝ | ∃ t, r ∈ R t} = ⋃ t, (R t : Set ℝ) := by ext; simp
  exact (h ▸ countable_iUnion fun t ↦ (R t).countable_toSet : {r : ℝ | ∃ t, r ∈ R t}.Countable)

/-- Equation (Q). In period `t`, a firm of good `j` sees posted prices, its sales, and for each
number `r` in `R t` whether the safe increase at its ask is larger than `r V_j`. -/
def Market.viewQ {J : Type*} (M : Market J) (R : ℕ → Finset ℝ) (j : J) :
    View (M.good j) (ℕ → M.Cond j Unit) (M.Posted × ℝ × (Question R → Prop)) where
  cond t ω := ((ω t).1 j, (ω t).2.1)
  see t a ω := ((ω t).1, share a ((ω t).1 j) (ω t).2.1, fun r ↦ a ∈ (M.good j).A ∧ r.1 ∈ R t ∧
    r.1 * (M.good j).V < safeIncrease a ((ω t).1 j) (ω t).2.1)
  measurable_cond t := (M.view (X := Unit) ownC measurable_ownC j).measurable_cond t
  measurable_see t := by
    have h : Measurable fun p : ℝ × (ℕ → M.Cond j Unit) ↦ p.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    have h0 := measurable_fst.comp h
    have h1 : Measurable fun p : ℝ × (ℕ → M.Cond j Unit) ↦ (p.2 t).1 j :=
      (measurable_pi_apply j).comp h0
    have h2 : Measurable fun p : ℝ × (ℕ → M.Cond j Unit) ↦ (p.2 t).2.1 :=
      measurable_fst.comp (measurable_snd.comp h)
    refine h0.prodMk ((measurable_share measurable_fst h1 h2).prodMk
      (measurable_pi_iff.2 fun r ↦ ?_))
    have hc : Measurable fun p : ℝ × (ℕ → M.Cond j Unit) ↦
        max (M.good j).k (min p.1 (M.good j).abar) :=
      measurable_const.max (measurable_fst.min measurable_const)
    have h3 := measurable_safeIncrease (g := M.good j) hc h1 h2 fun p ↦
      ⟨le_max_left _ _, max_le (M.good j).k_lt_abar.le (min_le_right _ _)⟩
    have h4 : {p : ℝ × (ℕ → M.Cond j Unit) | p.1 ∈ (M.good j).A ∧ r.1 ∈ R t ∧
        r.1 * (M.good j).V < safeIncrease p.1 ((p.2 t).1 j) (p.2 t).2.1} =
        {p | p.1 ∈ (M.good j).A} ∩ ({p | r.1 ∈ R t} ∩ {p | r.1 * (M.good j).V <
          safeIncrease (max (M.good j).k (min p.1 (M.good j).abar)) ((p.2 t).1 j)
            (p.2 t).2.1}) := by
      ext p
      simp only [mem_ofPred, mem_inter_iff]
      refine and_congr_right fun hp ↦ ?_
      rw [min_eq_left hp.2, max_eq_right hp.1]
    refine measurableSet_setOfPred.1 ?_
    rw [h4]
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_setOfPred.2 measurable_const).inter (measurableSet_lt measurable_const h3))

lemma Market.viewQ_isReport {J : Type*} {M : Market J} {R : ℕ → Finset ℝ} {j : J} :
    M.IsReport j (M.viewQ R j) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ h ↦ by simp only [Market.viewQ, h]⟩

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    {V : View g Ω Obs} {β : ℝ} {R : ℕ → Finset ℝ}

variable (V) in
/-- In period `t`, a firm learns for each number `r` in `R t` whether the safe increase at its ask
is larger than `r V_j`. -/
def SeesAnswers (R : ℕ → Finset ℝ) : Prop :=
  ∀ t, ∀ a ∈ g.A, ∀ ω ω', V.see t a ω = V.see t a ω' → ∀ r ∈ R t,
    r * g.V < safeIncrease a (V.cond t ω).1 (V.cond t ω).2 →
      r * g.V < safeIncrease a (V.cond t ω').1 (V.cond t ω').2

lemma _root_.PostedPrices.Market.viewQ_seesSales {J : Type*} (M : Market J) (R : ℕ → Finset ℝ)
    (j : J) : (M.viewQ R j).SeesSales :=
  fun _ _ _ _ _ h ↦ congrArg (fun o ↦ o.2.1) h

lemma _root_.PostedPrices.Market.viewQ_seesAnswers {J : Type*} (M : Market J) (R : ℕ → Finset ℝ)
    (j : J) : (M.viewQ R j).SeesAnswers R := by
  intro t a ha ω ω' h r hr h1
  have h2 := congrFun (congrArg (fun o ↦ o.2.2) h) ⟨r, t, hr⟩
  have h3 : a ∈ (M.good j).A ∧ r ∈ R t ∧ r * (M.good j).V <
      safeIncrease a ((ω' t).1 j) (ω' t).2.1 := h2.mp ⟨ha, hr, h1⟩
  exact h3.2.2

/-- The inequality (OA.3). Suppose that a firm sells its whole unit and that it learns that the safe
increase at its ask is larger than `r V_j`. Then it had some doubt about what it would see: `r` is
at most `e / (1 - β)`. -/
theorem SeesAnswers.le_of_yes (hR : V.SeesAnswers R) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSingletonClass Obs] {φ : PricingRule g Obs}
    (hφ : V.IsOptimal μ β φ) {ω₀ : Ω} {t : ℕ} (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {r : ℝ}
    (hr : r ∈ R t) (hyes : r * g.V < safeIncrease (φ (V.hist φ ω₀ t)) (V.cond t ω₀).1
      (V.cond t ω₀).2) : r ≤ V.doubt μ φ ω₀ t / (1 - β) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have he : 0 ≤ V.doubt μ φ ω₀ t := doubt_nonneg _ _ _
  rcases le_or_gt r 0 with h0 | h0
  · exact h0.trans (div_nonneg he hβ.le)
  have hrV : 0 < r * g.V := mul_pos h0 g.V_pos
  have hsafe : ∀ ω, V.see t (φ (V.hist φ ω₀ t)) ω = V.see t (φ (V.hist φ ω₀ t)) ω₀ →
      r * g.V < V.marginal t ω - φ (V.hist φ ω₀ t) := fun ω hω ↦ by
    have h1 := hR t _ (φ.mem _) ω₀ ω hω.symm r hr hyes
    rcases lt_max_iff.1 (h1.trans_le (safeIncrease_le (φ.mem _))) with h2 | h2
    exacts [h2, absurd hrV h2.not_gt]
  have hs : V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1 :=
    share_of_lt (by have := hsafe ω₀ rfl; unfold marginal at this; linarith)
  have hpos : 0 < V.marginal t ω₀ - φ (V.hist φ ω₀ t) := hrV.trans (hsafe ω₀ rfl)
  -- all market conditions in which the firm sees the same have a gain of more than `r V`
  have hc : 1 ≤ (V.marginal t ω₀ - φ (V.hist φ ω₀ t)) / (r * g.V) :=
    (one_le_div hrV).2 (hsafe ω₀ rfl).le
  have h1 := (turned_of_safe hβ0 hβ1 hφ.isNearOptimal le_rfl hh hs hc fun _ ω hω ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hrV]
    exact mul_le_mul_of_nonneg_left (hsafe ω hω).le hpos.le).2
  rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ hrV] at h1
  have h2 := le_of_mul_le_mul_left h1 hpos
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ] at h2
  rw [le_div_iff₀ hβ]
  exact le_of_mul_le_mul_right (by linarith) g.V_pos

/-- Suppose that every number in `(0, 1]` is at most `η` or lies between a question `r` of period
`t` and `c r`. Then the answers show the firm the distance from its ask to the marginal value up to
the factor `(B / b) c`, or this distance is at most `(B / b) η V_j`. -/
lemma SeesAnswers.safe_or_small (hR : V.SeesAnswers R) {t : ℕ} {c η : ℝ} (hc : 0 ≤ c)
    (hgrid : ∀ s ∈ Ioc (0 : ℝ) 1, s ≤ η ∨ ∃ r ∈ R t, 0 < r ∧ r < s ∧ s ≤ c * r) {y : ℝ}
    (hy : y ∈ g.A) {ω₀ : Ω} (hym : y < V.marginal t ω₀) :
    (∀ ω, V.see t y ω = V.see t y ω₀ →
      V.marginal t ω₀ - y ≤ g.B / g.b * c * (V.marginal t ω - y)) ∨
      V.marginal t ω₀ - y ≤ g.B / g.b * (η * g.V) := by
  have hBb : 0 < g.B / g.b := div_pos g.B_pos g.b_pos
  have h1 := mul_sub_le_safeIncrease (P := (V.cond t ω₀).1) (v := (V.cond t ω₀).2) hy
  set L := safeIncrease y (V.cond t ω₀).1 (V.cond t ω₀).2 with hL
  have hm : max (marginalValue (V.cond t ω₀).1 (V.cond t ω₀).2 - y) 0 = V.marginal t ω₀ - y :=
    max_eq_left (sub_pos.2 hym).le
  rw [hm, div_mul_eq_mul_div, div_le_iff₀ g.B_pos] at h1
  have h2 : V.marginal t ω₀ - y ≤ g.B / g.b * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ g.b_pos]; linarith
  have hLV : L ≤ g.V := by
    refine (safeIncrease_le hy).trans (max_le ?_ g.V_pos.le)
    have := marginalValue_le_abar (V.cond t ω₀).1 (V.cond t ω₀).2
    unfold Good.V; linarith [hy.1]
  have hL0 : 0 < L := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hBb.le (not_lt.1 h)
    linarith
  rcases hgrid (L / g.V) ⟨div_pos hL0 g.V_pos, (div_le_one g.V_pos).2 hLV⟩ with
    h | ⟨r, hr, h0, h, h'⟩
  · refine Or.inr (h2.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ g.V_pos).1 h) hBb.le))
  · refine Or.inl fun ω hω ↦ ?_
    have h3 := hR t y hy ω₀ ω hω.symm r hr ((lt_div_iff₀ g.V_pos).1 h)
    have h4 : r * g.V ≤ V.marginal t ω - y := by
      rcases lt_max_iff.1 (h3.trans_le (safeIncrease_le hy)) with h5 | h5
      exacts [h5.le, absurd (mul_pos h0 g.V_pos) h5.not_gt]
    have h6 : L ≤ c * (r * g.V) := by rw [← mul_assoc]; exact (div_le_iff₀ g.V_pos).1 h'
    calc V.marginal t ω₀ - y ≤ g.B / g.b * L := h2
      _ ≤ g.B / g.b * (c * (V.marginal t ω - y)) :=
        mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h4 hc)) hBb.le
      _ = _ := by ring

/-- The error of a firm in a single period, plus the cost `C` for each unsold unit, if the questions
of the day are as in `SeesAnswers.safe_or_small`. -/
theorem SeesAnswers.abs_ask_sub_add_le (hR : V.SeesAnswers R) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSingletonClass Obs]
    {φ : PricingRule g Obs} (hφ : V.IsOptimal μ β φ) (hS : V.SeesSales) {ω₀ : Ω} {t : ℕ}
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) {c η : ℝ} (hc : 1 ≤ c) (hη : 0 ≤ η)
    (hgrid : ∀ s ∈ Ioc (0 : ℝ) 1, s ≤ η ∨ ∃ r ∈ R t, 0 < r ∧ r < s ∧ s ≤ c * r) :
    |φ (V.hist φ ω₀ t) - V.marginal t ω₀| + g.B * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤
      c * g.K β * V.doubt μ φ ω₀ t + g.B / g.b * (η * g.V) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hBb := g.one_le_B_div_b
  have hVB : 0 ≤ (g.V + g.B) / g.κ := (div_pos (add_pos g.V_pos g.B_pos) g.κ_pos).le
  have h := abs_ask_sub_add_le_of_safe_or hβ0 hβ1 hφ.isNearOptimal hS (ω₀ := ω₀) (t := t) le_rfl hh
    (c := g.B / g.b * c) (η := g.B / g.b * (η * g.V)) (one_le_mul_of_one_le_of_one_le hBb hc)
    (mul_nonneg (zero_le_one.trans hBb) (mul_nonneg hη g.V_pos.le))
    (hR.safe_or_small (zero_le_one.trans hc) hgrid (φ.mem _)) g.B_pos.le
  rw [add_zero] at h
  refine h.trans (add_le_add_left ?_ _)
  have h1 : max (g.B / g.b * c) ((g.V + g.B) / g.κ) ≤ c * g.C := by
    refine max_le ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hc)
    · exact (le_mul_of_one_le_left hVB hc).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hc))
  refine (mul_le_mul_of_nonneg_right h1
    (mul_nonneg (div_pos g.V_pos hβ).le (doubt_nonneg _ _ _))).trans (le_of_eq ?_)
  unfold Good.K; ring

end View

/-! ### Condition (F) -/

/-- Condition (F) for the questions `R t` of each day. For every `ε` in `(0, 1]` there is a `δ` in
`(0, ε)` such that, from some period on, there is a question in `[δ, ε)` every day. -/
def KeepsRefining (R : ℕ → Finset ℝ) : Prop :=
  ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ δ ∈ Ioo 0 ε, ∃ T, ∀ t ≥ T, ∃ r ∈ R t, r ∈ Ico δ ε

/-- **Theorem OA.1(iii)**, first claim. Condition (F) needs more and more questions a day. -/
theorem KeepsRefining.tendsto_card {R : ℕ → Finset ℝ} (hR : KeepsRefining R) :
    Tendsto (fun t ↦ (R t).card) atTop atTop := by
  classical
  have key : ∀ n : ℕ, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ T, ∀ t ≥ T, n ≤ {r ∈ R t | δ ≤ r}.card := by
    intro n
    induction n with
    | zero => exact ⟨1, ⟨one_pos, le_rfl⟩, 0, fun _ _ ↦ Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨δ, hδ, T, hT⟩ := ih
      obtain ⟨δ', hδ', T', hT'⟩ := hR δ hδ
      refine ⟨δ', ⟨hδ'.1, hδ'.2.le.trans hδ.2⟩, max T T', fun t ht ↦ ?_⟩
      obtain ⟨r, hr, hr1⟩ := hT' t ((le_max_right _ _).trans ht)
      have h1 : r ∉ {r ∈ R t | δ ≤ r} := fun h ↦ (Finset.mem_filter.1 h).2.not_gt hr1.2
      calc n + 1 ≤ {r ∈ R t | δ ≤ r}.card + 1 :=
            Nat.succ_le_succ (hT t ((le_max_left _ _).trans ht))
        _ = (insert r {r ∈ R t | δ ≤ r}).card := (Finset.card_insert_of_notMem h1).symm
        _ ≤ _ := Finset.card_le_card fun s hs ↦ by
            rcases Finset.mem_insert.1 hs with rfl | hs
            · exact Finset.mem_filter.2 ⟨hr, hr1.1⟩
            · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
                hδ'.2.le.trans (Finset.mem_filter.1 hs).2⟩
  refine tendsto_atTop.2 fun n ↦ ?_
  obtain ⟨δ, _, T, hT⟩ := key n
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (hT t ht).trans (Finset.card_filter_le _ _)

/-- The questions `1/2, 1/4, …, 1/2 ^ N`. -/
def twoPow (N : ℕ) : Finset ℝ := (Finset.Icc 1 N).image fun n ↦ (1 / 2 : ℝ) ^ n

/-- **Theorem OA.1(iii)**, second claim. The questions `1/2, 1/4, …, 1/2 ^ N_t` satisfy condition
(F) whenever `N_t` goes to infinity. -/
theorem keepsRefining_twoPow {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    KeepsRefining fun t ↦ twoPow (N t) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε.1 (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn1 : 1 ≤ n := by
    by_contra h
    rw [Nat.lt_one_iff.1 (not_le.1 h), pow_zero] at hn
    exact hn.not_ge hε.2
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hN.eventually_ge_atTop n)
  exact ⟨(1 / 2) ^ n, ⟨by positivity, hn⟩, T, fun t ht ↦ ⟨(1 / 2) ^ n,
    Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hn1, hT t ht⟩), le_rfl, hn⟩⟩

/-! ### `M` questions a day -/

/-- The questions `(t + 2) ^ (- m / (M + 1))`, `m = 1, …, M`, of period `t`. -/
def dailyQuestions (M t : ℕ) : Finset ℝ :=
  (Finset.Icc 1 M).image fun m : ℕ ↦ ((t : ℝ) + 2) ^ (-(m / ((M : ℝ) + 1)))

/-- Every number in `(0, 1]` is at most `(t + 2) ^ (- M / (M + 1))` or lies between a question of
period `t` and `(t + 2) ^ (1 / (M + 1))` times this question. -/
lemma dailyQuestions_grid (M t : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ≤ ((t : ℝ) + 2) ^ (-(M / ((M : ℝ) + 1))) ∨ ∃ r ∈ dailyQuestions M t,
      0 < r ∧ r < s ∧ s ≤ ((t : ℝ) + 2) ^ (1 / ((M : ℝ) + 1)) * r := by
  classical
  have hu : (0 : ℝ) < t + 2 := by positivity
  have hM : (0 : ℝ) < M + 1 := by positivity
  rw [or_iff_not_imp_left, not_le]
  intro h
  have hex : ∃ m : ℕ, ((t : ℝ) + 2) ^ (-(m / ((M : ℝ) + 1))) < s := ⟨M, h⟩
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    rw [h0] at h1
    simp only [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero] at h1
    exact h1.not_ge hs.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 : s ≤ ((t : ℝ) + 2) ^ (-(m / ((M : ℝ) + 1))) :=
    not_lt.1 (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
  rw [hm] at h1
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨Nat.succ_pos m, ?_⟩),
    Real.rpow_pos_of_pos hu _, h1, h2.trans (le_of_eq ?_)⟩
  · exact hm ▸ Nat.find_min' hex h
  · rw [← Real.rpow_add hu]
    congr 1
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- The sum of the errors that the questions of `T` days leave open. -/
lemma sum_rpow_le (M T : ℕ) : ∑ t ∈ Finset.range T, ((t : ℝ) + 2) ^ (-(M / ((M : ℝ) + 1))) ≤
    (M + 1) * ((T : ℝ) + 1) ^ (1 / ((M : ℝ) + 1)) := by
  have hM : (0 : ℝ) < M + 1 := by positivity
  set p : ℝ := 1 / ((M : ℝ) + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hM).2 (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have hpM : ((M : ℝ) + 1) * p = 1 := mul_one_div_cancel hM.ne'
  -- the terms are differences
  have h1 : ∀ t : ℕ, ((t : ℝ) + 2) ^ (-(M / ((M : ℝ) + 1))) ≤
      (M + 1) * (((t : ℝ) + 1 + 1) ^ p - ((t : ℝ) + 1) ^ p) := fun t ↦ by
    have hu : (0 : ℝ) < t + 2 := by positivity
    have h2 : ((t : ℝ) + 1) ^ p ≤ ((t : ℝ) + 2) ^ p * (1 + p * (-(1 / ((t : ℝ) + 2)))) := by
      have h3 : (t : ℝ) + 1 = (t + 2) * (1 + -(1 / ((t : ℝ) + 2))) := by field_simp; ring
      have h4 : -1 ≤ -(1 / ((t : ℝ) + 2)) := by
        rw [neg_le_neg_iff, div_le_one hu]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      calc ((t : ℝ) + 1) ^ p = ((t : ℝ) + 2) ^ p * (1 + -(1 / ((t : ℝ) + 2))) ^ p := by
            rw [← Real.mul_rpow hu.le (by linarith), ← h3]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (rpow_one_add_le_one_add_mul_self h4 hp0.le hp1) (Real.rpow_nonneg hu.le _)
    have h5 : ((t : ℝ) + 2) ^ (-(M / ((M : ℝ) + 1))) = ((t : ℝ) + 2) ^ p * (1 / ((t : ℝ) + 2)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hu]
      congr 1
      rw [hp]; field_simp; ring
    rw [show (t : ℝ) + 1 + 1 = t + 2 by ring, h5]
    calc ((t : ℝ) + 2) ^ p * (1 / ((t : ℝ) + 2))
        = (M + 1) * (((t : ℝ) + 2) ^ p - ((t : ℝ) + 2) ^ p * (1 + p * (-(1 / ((t : ℝ) + 2))))) := by
          rw [show (M + 1) * (((t : ℝ) + 2) ^ p - ((t : ℝ) + 2) ^ p *
            (1 + p * (-(1 / ((t : ℝ) + 2))))) = ((M + 1) * p) * (((t : ℝ) + 2) ^ p *
              (1 / ((t : ℝ) + 2))) by ring, hpM, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 _) hM.le
  refine (Finset.sum_le_sum fun t _ ↦ h1 t).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  have h6 := Finset.sum_range_sub (fun t : ℕ ↦ ((t : ℝ) + 1) ^ p) T
  simp only [Nat.cast_add, Nat.cast_one] at h6
  rw [h6, Nat.cast_zero, zero_add, Real.one_rpow]
  linarith

/-! ### Markets -/

namespace Economy

section OneGood

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {j : J} {Ω Obs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Obs]
  [MeasurableSingletonClass Obs] {V : View (M.good j) Ω Obs} {β : ℝ} {μ : Firm → Measure Ω}
  [∀ i, IsProbabilityMeasure (μ i)] {φ : Firm → PricingRule (M.good j) Obs} {ω₀ : Ω}
  {R : ℕ → Finset ℝ}

/-- What a firm adds to the error of its market in period `t`. -/
private lemma contribution_le_of_questions (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hS : V.SeesSales)
    (hR : V.SeesAnswers R) {a : M.Asks} {θ : Θ} {t : ℕ}
    (hcond : V.cond t ω₀ = (a.posted j, E.v j a.posted θ)) {i : Firm}
    (hfol : a j i = φ i (V.hist (φ i) ω₀ t)) (hopt : V.IsOptimal (μ i) β (φ i))
    (hh : μ i (V.event (φ i) (V.hist (φ i) ω₀ t)) ≠ 0) {c η : ℝ} (hc : 1 ≤ c) (hη : 0 ≤ η)
    (hgrid : ∀ s ∈ Ioc (0 : ℝ) 1, s ≤ η ∨ ∃ r ∈ R t, 0 < r ∧ r < s ∧ s ≤ c * r) :
    E.contribution j a θ i ≤ c * (M.good j).K β * V.doubt (μ i) (φ i) ω₀ t +
      M.B / M.b * (η * (M.good j).V) := by
  have h := hR.abs_ask_sub_add_le hβ0 hβ1 hopt hS hh hc hη hgrid
  unfold contribution
  rw [hfol]
  unfold View.marginal View.sold at h
  rw [hcond] at h
  exact h

/-- **Theorem OA.1(i)** for one good. Suppose that the questions satisfy condition (F). If the rules
of almost all firms are optimal and these firms end up sure of what they will see, the pricing error
goes to zero. -/
theorem tendsto_Γat_of_questions (hF : KeepsRefining R) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : V.SeesSales) (hR : V.SeesAnswers R) {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (hfore : ∀ᵐ i, V.Foresees (μ i) (φ i) ω₀) :
    Tendsto (fun t ↦ E.Γat j (a t).posted (θ t)) atTop (𝓝 0) := by
  have hVB : 0 ≤ (M.good j).V + M.B := add_nonneg (M.good j).V_pos.le M.B_pos.le
  have hBbV : 0 < M.B / M.b * (M.good j).V :=
    mul_pos (div_pos M.B_pos M.b_pos) (M.good j).V_pos
  -- the contribution of each firm goes to zero
  have hlim : ∀ᵐ i, Tendsto (fun t ↦ E.contribution j (a t) (θ t) i) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hfol, hopt, hfore] with i h1 h2 h3
    refine tendsto_order.2 ⟨fun x hx ↦ Eventually.of_forall fun t ↦
      hx.trans_le (E.contribution_nonneg _ _ i), fun x hx ↦ ?_⟩
    set ε : ℝ := min 1 (x / 2 / (M.B / M.b * (M.good j).V)) with hε
    have hε0 : 0 < ε := lt_min one_pos (div_pos (half_pos hx) hBbV)
    obtain ⟨δ, hδ, T, hT⟩ := hF ε ⟨hε0, min_le_left _ _⟩
    have h4 : Tendsto (fun t ↦ 1 / δ * (M.good j).K β * V.doubt (μ i) (φ i) ω₀ t) atTop (𝓝 0) := by
      simpa using (show Tendsto (V.doubt (μ i) (φ i) ω₀) atTop (𝓝 0) from h3).const_mul
        (1 / δ * (M.good j).K β)
    filter_upwards [h4.eventually (gt_mem_nhds (half_pos hx)), eventually_ge_atTop T] with t h5 h6
    have h7 := contribution_le_of_questions (E := E) (c := 1 / δ) (η := ε) hβ0 hβ1 hS hR (hcond t)
      (h1 t) h2 (h3.ne_zero t) ((one_le_div hδ.1).2 (hδ.2.le.trans (min_le_left _ _))) hε0.le
      fun s hs ↦ by
        rw [or_iff_not_imp_left, not_le]
        intro h
        obtain ⟨r, hr, hr1⟩ := hT t h6
        refine ⟨r, hr, hδ.1.trans_le hr1.1, hr1.2.trans h, hs.2.trans ?_⟩
        rw [one_div, inv_mul_eq_div]
        exact (one_le_div hδ.1).2 hr1.1
    have h8 : M.B / M.b * (ε * (M.good j).V) ≤ x / 2 := by
      rw [mul_left_comm]
      exact (le_div_iff₀ hBbV).1 (min_le_right _ _)
    linarith
  -- bounded convergence
  have hint : Tendsto (fun t ↦ ∫ i, E.contribution j (a t) (θ t) i) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Firm, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M.good j).V + M.B)
      (fun t ↦ (E.integrable_contribution (a t) (θ t)).aestronglyMeasurable) (integrable_const _)
      (fun t ↦ Eventually.of_forall fun i ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_of_nonneg (E.contribution_nonneg _ _ i)]
    exact E.contribution_le _ _ i
  exact squeeze_zero (fun t ↦ E.Γat_nonneg _ _ _)
    (fun t ↦ E.Γat_le_integral_contribution (a t) (θ t)) hint

/-- **Theorem OA.1(iv)**. If a market answers the `N` questions `(t + 2) ^ (- m / (N + 1))`,
`m = 1, …, N`, in period `t`, and if all rules are optimal, the errors of `T` periods add up to at
most `(T + 1) ^ (1 / (N + 1)) (K_j ∫ S_i^T di + (N + 1) (B / b) V_j)`. -/
theorem sum_Γat_le_of_questions {N : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : V.SeesSales) (hR : V.SeesAnswers (dailyQuestions N)) {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ t, V.cond t ω₀ = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ t, ∀ᵐ i, a t j i = φ i (V.hist (φ i) ω₀ t)) (hopt : ∀ᵐ i, V.IsOptimal (μ i) β (φ i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal (((T : ℝ) + 1) ^ (1 / ((N : ℝ) + 1))) *
        (ENNReal.ofReal ((M.good j).K β) * (∫⁻ i, V.surprise (μ i) (φ i) ω₀ T) +
          ENNReal.ofReal ((N + 1) * (M.B / M.b) * (M.good j).V)) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hK : 0 < (M.good j).K β :=
    div_pos (mul_pos (M.good j).C_pos (M.good j).V_pos) hβ
  have hBb : 0 < M.B / M.b := div_pos M.B_pos M.b_pos
  have hV := (M.good j).V_pos
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  set c : ℝ := ((T : ℝ) + 1) ^ (1 / ((N : ℝ) + 1)) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow (by linarith) (by positivity)
  set η : ℕ → ℝ := fun t ↦ ((t : ℝ) + 2) ^ (-(N / ((N : ℝ) + 1))) with hη
  have hη0 : ∀ t, 0 ≤ η t := fun t ↦ Real.rpow_nonneg (by positivity) _
  have hsum : ∑ t ∈ Finset.range T, M.B / M.b * (η t * (M.good j).V) ≤
      c * ((N + 1) * (M.B / M.b) * (M.good j).V) := by
    calc ∑ t ∈ Finset.range T, M.B / M.b * (η t * (M.good j).V)
        = M.B / M.b * (M.good j).V * ∑ t ∈ Finset.range T, η t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ M.B / M.b * (M.good j).V * ((N + 1) * c) :=
          mul_le_mul_of_nonneg_left (sum_rpow_le N T) (mul_pos hBb hV).le
      _ = _ := by ring
  have h : ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤ ∫⁻ i,
      (ENNReal.ofReal (c * (M.good j).K β) * V.surprise (μ i) (φ i) ω₀ T +
        ENNReal.ofReal (c * ((N + 1) * (M.B / M.b) * (M.good j).V))) := by
    refine E.ofReal_sum_Γat_le a θ ?_
    filter_upwards [ae_all_iff.2 hfol, hopt] with i hi hoi
    refine (View.ofReal_sum_le_surprise_add (V := V) (μ := μ i) (φ := φ i) (ω₀ := ω₀) (T := T)
      (r := fun t ↦ E.contribution j (a t) (θ t) i)
      (η := fun t ↦ M.B / M.b * (η t * (M.good j).V)) (mul_pos (one_pos.trans_le hc1) hK)
      (fun t ↦ mul_nonneg hBb.le (mul_nonneg (hη0 t) hV.le)) fun t ht hh ↦ ?_).trans
        (add_le_add_right (ENNReal.ofReal_le_ofReal hsum) _)
    refine contribution_le_of_questions hβ0 hβ1 hS hR (hcond t) (hi t) hoi hh hc1 (hη0 t)
      fun s hs ↦ ?_
    refine (dailyQuestions_grid N t hs).imp_right ?_
    rintro ⟨r, hr, h0, h1, h2⟩
    refine ⟨r, hr, h0, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ h0.le)⟩
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : (t : ℝ) + 1 ≤ T := by exact_mod_cast ht
    linarith
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (zero_le_one.trans hc1),
    ENNReal.ofReal_mul (zero_le_one.trans hc1), mul_assoc, ← mul_add] at h
  exact h

end OneGood

/-- **Theorem OA.1(i)**. Suppose that firms see what the problems `V j` say, for example
`Market.viewQ`, and that the questions satisfy condition (F). If all rules are optimal and almost
every firm gives a positive probability to its realised path, prices converge to equilibrium. -/
theorem tendsto_Γ_of_questions {J : Type*} [Fintype J] {M : Market J} {Θ : Type*}
    {E : Economy M Θ} {Ω Obs : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    [∀ j, MeasurableSpace (Obs j)] [∀ j, MeasurableSingletonClass (Obs j)]
    {V : ∀ j, View (M.good j) (Ω j) (Obs j)} {β : ℝ} {μ : ∀ j, Firm → Measure (Ω j)}
    [∀ j i, IsProbabilityMeasure (μ j i)] {φ : ∀ j, Firm → PricingRule (M.good j) (Obs j)}
    {ω₀ : ∀ j, Ω j} {R : ℕ → Finset ℝ} (hF : KeepsRefining R) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : ∀ j, (V j).SeesSales) (hR : ∀ j, (V j).SeesAnswers R) {a : ℕ → M.Asks} {θ : ℕ → Θ}
    (hcond : ∀ j t, (V j).cond t (ω₀ j) = ((a t).posted j, E.v j (a t).posted (θ t)))
    (hfol : ∀ j t, ∀ᵐ i, a t j i = φ j i ((V j).hist (φ j i) (ω₀ j) t))
    (hopt : ∀ j, ∀ᵐ i, (V j).IsOptimal (μ j i) β (φ j i)) (hgrain : ∀ j, ∀ᵐ i, μ j i {ω₀ j} ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_Γat_of_questions (E := E) hF hβ0 hβ1 (hS j) (hR j) (hcond j) (hfol j) (hopt j)
      ((hgrain j).mono fun i hi ↦ View.foresees_of_alike (View.measure_alike_ne_zero hi))
  rw [Finset.sum_const_zero] at h
  exact h

end Economy

end PostedPrices
