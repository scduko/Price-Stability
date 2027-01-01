/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
public import CompetitiveEquilibriumStability.OnlineAppendix.QueueBlock
public import CompetitiveEquilibriumStability.OnlineAppendix.QueueDemand
public import PostedPrices.ForMathlib.IndependentDraws

/-!
# A small difference in the queue: prices and rules (Online Appendix OA.4)

The two markets of `QueueInformation.economy` take turns. In period `2 n + j`, the sellers of good
`j` charge `node n`, and their queue shows the draw `n` for this market. In the next period they
charge `2` if the queue has been longer than `d`, and `3/2` otherwise.

* `QueueInformation.prior`: the state, a family of independent and uniform draws;
* `QueueInformation.price`, `QueueInformation.rule`, `QueueInformation.asks`: prices, rules and
  asks;
* `QueueInformation.sales_eq`: what a seller sells at each price;
* `QueueInformation.rule_hist`: the rules lead to these prices;
* `QueueInformation.path_congr`: nothing before the test `n` depends on the draw `n`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.4.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices.QueueInformation

/-! ### Prices -/

/-- The draws are independent and uniform. -/
def prior : Measure State := Measure.infinitePi fun _ ↦ volume

instance : IsProbabilityMeasure prior := by unfold prior; infer_instance

/-- The price of good `j` in period `t`. -/
def price (s : State) (t : ℕ) (j : Fin 2) : ℝ :=
  if t % 2 = j then node (t / 2) else if t = 0 then 3 / 2 else next (draw s j ((t - 1) / 2))

variable {s : State} {t : ℕ} {j : Fin 2}

lemma price_test (h : t % 2 = j) : price s t j = node (t / 2) := ite_eq_left h

lemma price_next (h : t % 2 = j) : price s (t + 1) j = next (draw s j (t / 2)) := by
  rw [price, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

lemma price_zero_one : price s 0 1 = 3 / 2 := by simp [price]

lemma price_other (h : ¬ t % 2 = j) : 3 / 2 ≤ price s t j ∧ price s t j ≤ 2 := by
  rw [price, ite_eq_right h]
  split_ifs
  · norm_num
  · exact next_mem _

lemma other_eq (h : ¬ t % 2 = j) : t % 2 = (1 - j : Fin 2) := by
  fin_cases j <;> simp at h ⊢ <;> omega

lemma price_mem (s : State) (t : ℕ) : price s t ∈ market.A := mem_A.2 fun j ↦ by
  by_cases h : t % 2 = j
  · rw [price_test h]
    have := node_mem (t / 2)
    constructor <;> linarith
  · have := price_other (s := s) h
    constructor <;> linarith

lemma measurable_draw (j : Fin 2) (n : ℕ) : Measurable fun s : State ↦ draw s j n := by
  unfold draw
  exact ((measurable_subtype_coe.comp (measurable_pi_apply (j, n))).const_mul 2).sub_const 1

lemma measurable_price (t : ℕ) : Measurable fun s ↦ price s t := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  unfold price
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_next.comp (measurable_draw j _)

variable {d : ℝ} (hd : Admissible d)

lemma cu_test (h : t % 2 = j) (s' : State) :
    (economy hd).cu (price s t) s' j = node (t / 2) + d := by
  have h1 := node_mem (t / 2)
  rw [cu_eq hd (price_mem s t), clear_test hd.pos.le hd.le (by rw [price_test h]; exact h1.1.le)
    (by rw [price_test h]; linarith), price_test h]

lemma cu_other (h : ¬ t % 2 = j) (s' : State) :
    (economy hd).cu (price s t) s' j = price s t j := by
  have h1 := price_other (s := s) h
  rw [cu_eq hd (price_mem s t), clear_other d h1.1 h1.2]
  rw [price_test (other_eq h)]
  linarith [(node_mem (t / 2)).2]

lemma price_le_cu (s : State) (t : ℕ) (j : Fin 2) (s' : State) :
    price s t j ≤ (economy hd).cu (price s t) s' j := by
  by_cases h : t % 2 = j
  · rw [cu_test hd h, price_test h]; linarith [hd.pos]
  · rw [cu_other hd h]

/-- A seller sells its unit if and only if it charges at most the clearing price. -/
lemma sales_eq (s : State) (t : ℕ) (j : Fin 2) (s' : State) (y : ℝ) :
    (economy hd).σ j y (market.uni (price s t)) s' =
      if y ≤ (economy hd).cu (price s t) s' j then 1 else 0 :=
  Economy.sales_uni_of_Z_nonneg _ (price_mem s t)
    ((Economy.Z_nonneg_iff _ (price_mem s t)).2 (price_le_cu hd s t j s')) y

/-! ### Demand curves -/

/-- The perturbation in period `t`. Only the current draw matters, and only in a test. -/
lemma wiggle_price (s s' : State) (t : ℕ) (j : Fin 2) : wiggle d (draw s' j) (price s t j) =
    if t % 2 = j then d * (1 / 2) ^ (t / 2) * draw s' j (t / 2) else 0 := by
  split_ifs with h
  · rw [price_test h, wiggle_node]
  · exact wiggle_of_ge _ _ (by linarith [(price_other (s := s) h).1])

/-- The demand curve depends on the state only through the perturbation. -/
lemma v_congr {p p' : Fin 2 → ℝ} (hp : p ∈ market.A) (hp' : p' ∈ market.A) {s s' : State}
    (h1 : clear d p j = clear d p' j)
    (h2 : wiggle d (draw s j) (p j) = wiggle d (draw s' j) (p' j)) :
    (economy hd).v j (market.uni p) s = (economy hd).v j (market.uni p') s' := by
  have key : ∀ {c c' τ τ' : ℝ} (hc : 1 ≤ c ∧ c ≤ 3) (hc' : 1 ≤ c' ∧ c' ≤ 3) (hτ : |τ| ≤
      d) (hτ' : |τ'| ≤ d),
      c = c' → τ = τ' → curve j d hd.pos.le c τ hc hτ = curve j d hd.pos.le c' τ' hc' hτ' := by
    rintro c c' τ τ' _ _ _ _ rfl rfl; rfl
  refine key (clear_mem' d _ j) (clear_mem' d _ j) (abs_wiggle_draw_le hd s j _)
    (abs_wiggle_draw_le hd s' j _) ?_ ?_
  · rw [Market.means_uni hp, Market.means_uni hp', h1]
  · rw [Market.means_uni hp, Market.means_uni hp', h2]

/-- The queue in a test: demand at the test price is `1 + d + ε U / 3`. -/
lemma demand_node (h : t % 2 = j) (s s' : State) :
    ((economy hd).v j (market.uni (price s t)) s').demand (node (t / 2)) =
      1 + d + d * (1 / 2) ^ (t / 2) * draw s' j (t / 2) / 3 := by
  have h1 := node_mem (t / 2)
  have h2 : clear d (market.means (market.uni (price s t))) j - d = node (t / 2) := by
    rw [Market.means_uni (price_mem s t),
      clear_test hd.pos.le hd.le (by rw [price_test h]; exact h1.1.le)
      (by rw [price_test h]; linarith), price_test h, add_sub_cancel_right]
  have h3 := demand_test (j := j) (hd := hd.pos.le)
    (hc := clear_mem' d (market.means (market.uni (price s t))) j)
    (hτ := abs_wiggle_draw_le hd s' j (market.means (market.uni (price s t)) j))
      (by rw [h2]; linarith)
  rw [h2] at h3
  refine h3.trans ?_
  rw [Market.means_uni (price_mem s t), wiggle_price, ite_eq_left h]

/-- Demand at a higher price does not show small draws. -/
lemma demand_node_add (h : t % 2 = j) (s s' : State) {w : ℝ} (hwd : w ≤ d)
    (hw : |d * (1 / 2) ^ (t / 2) * draw s' j (t / 2)| ≤ w) :
    ((economy hd).v j (market.uni (price s t)) s').demand (node (t / 2) + w) = 1 + d - w := by
  have h1 := node_mem (t / 2)
  have h2 : clear d (market.means (market.uni (price s t))) j - d = node (t / 2) := by
    rw [Market.means_uni (price_mem s t),
      clear_test hd.pos.le hd.le (by rw [price_test h]; exact h1.1.le)
      (by rw [price_test h]; linarith), price_test h, add_sub_cancel_right]
  have h4 : |wiggle d (draw s' j) (market.means (market.uni (price s t)) j)| ≤ w := by
    rwa [Market.means_uni (price_mem s t), wiggle_price, ite_eq_left h]
  have h3 := demand_above (j := j) (hd := hd.pos.le)
    (hc := clear_mem' d (market.means (market.uni (price s t))) j)
    (hτ := abs_wiggle_draw_le hd s' j (market.means (market.uni (price s t)) j))
      (by rw [h2]; linarith)
    h4 hwd
  rwa [h2] at h3

/-! ### Rules -/

/-- The rule of the sellers of good `j`: charge the test price in a test, and then `2` if the queue
has been longer than `d` and `3/2` otherwise. -/
def rule (d : ℝ) (j : Fin 2) : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)) where
  toFun h := if h.length % 2 = j then node (h.length / 2) else
    match h.head? with
    | none => 3 / 2
    | some e => next (e.2.2.2.2 - d)
  mem' h := by
    have h0 : ∀ y : ℝ, 0 ≤ y → y ≤ 3 → y ∈ (market.good j).A := fun y h1 h2 ↦ ⟨h1, h2⟩
    split_ifs
    · have := node_mem (h.length / 2)
      exact h0 _ (by linarith) (by linarith)
    · rcases h.head? with _ | e
      · exact h0 _ (by norm_num) (by norm_num)
      · have := next_mem (e.2.2.2.2 - d)
        exact h0 _ (by linarith) (by linarith)
  measurable' n := by
    simp only [List.length_ofFn]
    split_ifs
    · exact measurable_const
    · rcases n with _ | n
      · simp
      · simp only [List.ofFn_succ, List.head?_cons]
        exact measurable_next.comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_pi_apply (0 : Fin (n + 1))))))).sub_const d)

lemma rule_test {h : List (ℝ × market.Obs Unit (ℝ × ℝ))} (hl : h.length % 2 = j) :
    rule d j h = node (h.length / 2) := ite_eq_left hl

lemma rule_cons {h : List (ℝ × market.Obs Unit (ℝ × ℝ))} (hl : h.length % 2 = j)
    (e : ℝ × market.Obs Unit (ℝ × ℝ)) : rule d j (e :: h) = next (e.2.2.2.2 - d) := by
  have h1 : ¬ (e :: h).length % 2 = j := by rw [List.length_cons]; omega
  exact ite_eq_right h1

/-- The asks in period `t`. -/
def asks (η : ℕ → State) (t : ℕ) : market.Asks := market.constAsks (price (η 0) t) (price_mem _ t)

/-- What the sellers of good `j` can face. -/
def path (j : Fin 2) (s : State) : ℕ → market.Cond j Unit :=
  (economy hd).truth j (noSignal j) (asks fun _ ↦ s) fun _ ↦ s

lemma path_apply (j : Fin 2) (s : State) (t : ℕ) : path hd j s t =
    (market.uni (price s t), (economy hd).v j (market.uni (price s t)) s, ()) := by
  simp only [path, Economy.truth, asks, Market.posted_constAsks]

lemma measurable_demand : (economy hd).MeasurableDemand := fun j ↦ by
  refine DemandCurve.measurable_iff.2 fun x hx ↦ ?_
  have h1 : Continuous fun z : market.A × State ↦ (market.uni (z.1 : Fin 2 → ℝ), z.2) :=
    (Market.continuous_uni.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  exact ((continuous_v hd j hx).comp h1).measurable

lemma measurable_truth (j : Fin 2) : Measurable fun η : ℕ → State ↦
    (economy hd).truth j (noSignal j) (asks η) η :=
  Economy.measurable_truth_constAsks (measurable_demand hd)
    (fun t ↦ (measurable_price t).comp (measurable_pi_apply 0)) _ measurable_id j

lemma measurable_path (j : Fin 2) : Measurable (path hd j) :=
  (measurable_truth hd j).comp (measurable_pi_iff.2 fun _ ↦ measurable_id)

/-- The decision problem of a seller of good `j` in terms of the state. -/
def problem (j : Fin 2) : View (market.good j) State (market.Obs Unit (ℝ × ℝ)) :=
  (market.view ownC measurable_ownC j).comap (path hd j) (measurable_path hd j)

lemma problem_see (j : Fin 2) (t : ℕ) (y : ℝ) (s : State) : (problem hd j).see t y s =
    (market.uni (price s t), (), ((economy hd).σ j y (market.uni (price s t)) s,
      (economy hd).q j y (market.uni (price s t)) s)) := by
  simp only [problem, View.comap, Market.view, path_apply]; rfl

lemma problem_profit (j : Fin 2) (t : ℕ) (y : ℝ) (s : State) : (problem hd j).profit t y s =
    y * if y ≤ (economy hd).cu (price s t) s j then 1 else 0 := by
  rw [← sales_eq]
  have h1 : (problem hd j).profit t y s =
      (y - 0) * (economy hd).σ j y (market.uni (price s t)) s := by
    simp only [View.profit, problem, View.comap, Market.view, path_apply]; rfl
  rw [h1, sub_zero]

/-- The queue of a seller that charges the test price. -/
lemma queue_test (h : t % 2 = j) (s : State) : (economy hd).q j (node (t / 2))
    (market.uni (price s t)) s =
    d + d * (1 / 2) ^ (t / 2) * draw s j (t / 2) / 3 := by
  have hp : price s t j ∈ (market.good j).A := price_mem s t j
  have h1 : (market.uni (price s t) j).supply (node (t / 2)) = 1 := by
    rw [Market.uni_apply hp]
    exact supply_uniform_of_le hp (price_test h).le
  have h2 := demand_node hd h s s
  rw [Economy.q, turnedAway, h1, h2]
  have h3 : |d * (1 / 2) ^ (t / 2) * draw s j (t / 2)| ≤ d := by
    have := abs_wiggle_draw_le hd s j (price s t j)
    rwa [wiggle_price, ite_eq_left h] at this
  rw [max_eq_left (by linarith [(abs_le.1 h3).1, hd.pos])]
  ring

/-- **The rules lead to the prices `price`.** -/
lemma rule_hist (j : Fin 2) (s : State) (t : ℕ) :
    rule d j ((problem hd j).hist (rule d j) s t) = price s t j := by
  by_cases h : t % 2 = j
  · rw [rule_test (by rw [View.length_hist]; exact h), View.length_hist, price_test h]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h1 : price s 0 j = 3 / 2 := by rw [price, ite_eq_right h, ite_eq_left rfl]
      rw [h1]
      exact ite_eq_right h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      have hr : r % 2 = j := by omega
      rw [View.hist_succ, rule_cons (by rw [View.length_hist]; exact hr), price_next hr,
        problem_see,
        rule_test (by rw [View.length_hist]; exact hr), View.length_hist]
      simp only
      rw [queue_test hd hr]
      have h0 : 0 < d * (1 / 2) ^ (r / 2) := mul_pos hd.pos (by positivity)
      have h1 : (0 < d + d * (1 / 2) ^ (r / 2) * draw s j (r / 2) / 3 - d) ↔
          0 < draw s j (r / 2) := by
        rw [add_sub_cancel_left, div_pos_iff_of_pos_right three_pos, mul_pos_iff_of_pos_left h0]
      unfold next
      simp only [h1]

/-! ### What a seller knows -/

/-- **A seller knows nothing about the draw of a test before this test**: prices and demand curves
before the test `t` do not depend on it, and neither do the prices in the test. -/
lemma price_congr {s s' : State} (ht : t % 2 = j) (h : ∀ k, k ≠ (j, t / 2) → s k = s' k) {r : ℕ}
    (hr : r ≤ t) : price s r = price s' r := by
  funext l
  unfold price
  split_ifs with h1 h2
  · rfl
  · rfl
  · unfold draw
    rw [h (l, (r - 1) / 2) fun h3 ↦ ?_]
    rw [Prod.mk.injEq] at h3
    obtain ⟨rfl, h4⟩ := h3
    have : r ≠ t := fun h5 ↦ h1 (h5 ▸ ht)
    omega

lemma path_congr {s s' : State} (ht : t % 2 = j) (h : ∀ k, k ≠ (j, t / 2) → s k = s' k) {r : ℕ}
    (hr : r < t) : path hd j s r = path hd j s' r := by
  have h1 := price_congr ht h hr.le
  rw [path_apply, path_apply, h1]
  congr 2
  refine v_congr hd (price_mem s' r) (price_mem s' r) rfl ?_
  rw [wiggle_price, wiggle_price]
  split_ifs with h2
  · unfold draw
    rw [h (j, r / 2) fun h3 ↦ ?_]
    rw [Prod.mk.injEq] at h3
    omega
  · rfl

lemma hist_update (ψ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) (ht : t % 2 = j)
    (s : State)
    (u : unitInterval) : (problem hd j).hist ψ (Function.update s (j, t / 2) u) t =
      (problem hd j).hist ψ s t := by
  unfold problem
  rw [View.comap_hist, View.comap_hist]
  exact Market.view_hist_congr ψ fun r hr ↦
    path_congr hd ht (fun k hk ↦ Function.update_of_ne hk _ _) hr

end PostedPrices.QueueInformation
