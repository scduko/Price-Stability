/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import CompetitiveEquilibriumStability.Existence.NoPrivateEquilibrium

/-!
# Uniform asks under full sales

In Online Appendix OA.5.1 the stock of every good sells in full from the first date.
Pricing rules are jointly measurable. For `β > 0`, positive demand readings identify demand
curves. For `β = 0`, almost every seller's rule satisfies `View.IsOptimalAE`.

Induction shows that almost all sellers of a good have the same history before each date.
They can therefore evaluate one another's rules at that history. A seller asking less than
the highest posted price could raise its ask and still sell in full. Identification enters
only through the continuation comparison in `compare_asks`.

* `CommonBelief.ae_uniform`: the result for the firms of a good with a common belief;
* `Economy.IsNashAlong.uniform_of_fullSales`: the result for Nash equilibria. The common prior is
  arbitrary, and the economy may change over time;
* `Economy.IsNashAlong.uniformPricing_of_fullSales`: so the results on uniform prices apply.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

variable {J : Type*} [Finite J] {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}

/-! ### Recovering past conditions given an identifying demand reading

This stronger inference is separate from the induction on common histories below. -/

section Reconstruction

/-- The market condition of a period, inferred from an ask `e.1` and from what the firm has seen
after it. -/
def condOf (K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)) (e : ℝ × M.Obs X (ℝ × ℝ)) :
    M.Cond j X :=
  (e.2.1, K (e.2.1, e.2.2.1, e.1, (e.2.1 j).supply e.1 + e.2.2.2.2), e.2.2.1)

/-- The market conditions of the past, inferred from a firm's history. In later periods, they are
set to `x₀`. -/
def recon (K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)) (x₀ : M.Cond j X) :
    List (ℝ × M.Obs X (ℝ × ℝ)) → ℕ → M.Cond j X
  | [] => fun _ ↦ x₀
  | e :: l => fun s ↦ if s = l.length then condOf K e else recon K x₀ l s

omit [Finite J] in
lemma measurable_condOf {K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)} (hK : Measurable K) :
    Measurable (condOf K) := by
  have m1 : Measurable fun e : ℝ × M.Obs X (ℝ × ℝ) ↦ e.2.1 := by fun_prop
  have m2 : Measurable fun e : ℝ × M.Obs X (ℝ × ℝ) ↦ e.2.2.1 := by fun_prop
  have m3 : Measurable fun e : ℝ × M.Obs X (ℝ × ℝ) ↦ e.2.2.2.2 := by fun_prop
  have m4 : Measurable fun e : ℝ × M.Obs X (ℝ × ℝ) ↦ e.2.1 j := (measurable_pi_apply j).comp m1
  exact m1.prodMk ((hK.comp (m1.prodMk (m2.prodMk (measurable_fst.prodMk
    ((measurable_supply m4 measurable_fst).add m3))))).prodMk m2)

omit [Finite J] in
lemma measurable_recon {K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)} (hK : Measurable K)
    (x₀ : M.Cond j X) (n : ℕ) :
    Measurable fun f : Fin n → ℝ × M.Obs X (ℝ × ℝ) ↦ recon K x₀ (List.ofFn f) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact measurable_const
  | succ n ih =>
    refine measurable_pi_iff.2 fun s ↦ ?_
    simp only [List.ofFn_succ, recon, List.length_ofFn]
    by_cases hs : s = n
    · simp only [hs, ite_true]
      exact (measurable_condOf hK).comp (measurable_pi_apply 0)
    · simp only [hs, ite_false]
      exact (measurable_pi_apply s).comp
        (ih.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _))

omit [Finite J] in
/-- If demand is at least one at the asks of a firm, then the firm can infer the past market
conditions. -/
lemma recon_hist {K : M.Posted × X × ℝ × ℝ → DemandCurve (M.good j)} (x₀ : M.Cond j X)
    {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))} {ω : ℕ → M.Cond j X} {n : ℕ}
    (hK : ∀ s < n, K ((ω s).1, (ω s).2.2, φ ((M.viewC j X).hist φ ω s),
      (ω s).2.1.demand (φ ((M.viewC j X).hist φ ω s))) = (ω s).2.1)
    (hD : ∀ s < n, 1 ≤ (ω s).2.1.demand (φ ((M.viewC j X).hist φ ω s))) :
    ∀ s < n, recon K x₀ ((M.viewC j X).hist φ ω n) s = ω s := by
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    intro s hs
    rw [View.hist_succ, recon, View.length_hist]
    beta_reduce
    by_cases h : s = n
    · subst h
      rw [ite_eq_left rfl]
      set y := φ ((M.viewC j X).hist φ ω s) with hy
      have h1 : ((ω s).1 j).supply y + turnedAway y ((ω s).1 j) (ω s).2.1 = (ω s).2.1.demand y := by
        unfold turnedAway
        rw [max_eq_left (sub_nonneg.2 ((PostedPrice.supply_le_one _ _).trans (hD s hs)))]
        ring
      change ((ω s).1, K ((ω s).1, (ω s).2.2, y, ((ω s).1 j).supply y +
        turnedAway y ((ω s).1 j) (ω s).2.1), (ω s).2.2) = ω s
      rw [h1, hK s hs]
    · rw [ite_eq_right h]
      exact ih (fun r hr ↦ hK r (hr.trans (Nat.lt_succ_self n)))
        (fun r hr ↦ hD r (hr.trans (Nat.lt_succ_self n))) s (by omega)

end Reconstruction

omit [Finite J] in
/-- What firms ask in period `n` depends only on the market conditions before. -/
lemma askOf_congr {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    {ω ω' : ℕ → M.Cond j X} {n : ℕ}
    (h : ∀ s < n, ω s = ω' s) (i : Firm) : askOf φ ω i n = askOf φ ω' i n :=
  congrArg (φ i) (Market.view_hist_congr _ h)

/-- The highest price is at most `z` if and only if almost all firms ask at most `z`. -/
lemma top_le_iff {g : Good} (a : AskProfile g) {z : ℝ} : a.posted 1 ≤ z ↔ ∀ᵐ i, a i ≤ z := by
  rw [← PrivateSales.supply_eq_one_iff, ← a.supply_posted,
    ← PostedPrice.le_supply_iff _ ⟨one_pos, le_rfl⟩]
  exact ⟨fun h ↦ le_antisymm (PostedPrice.supply_le_one _ _) h, fun h ↦ h.ge⟩

/-! ### Uniform pricing from a common history -/

omit [Finite J] in
/-- Sellers facing the same market conditions and making the same past offers have the same
history, even if their rules differ. -/
lemma hist_eq_of_askOf_eq {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}
    {ω : ℕ → M.Cond j X} {i i' : Firm} {n : ℕ}
    (h : ∀ s < n, askOf φ ω i s = askOf φ ω i' s) :
    (M.viewC j X).hist (φ i) ω n = (M.viewC j X).hist (φ i') ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := h n (Nat.lt_succ_self n)
    unfold askOf at e
    simp only [View.hist_succ]
    rw [e, ih (fun s hs ↦ h s (by omega))]

namespace CommonBelief

variable [MeasurableSingletonClass X] {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : Firm → PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

omit [Finite J] [MeasurableSingletonClass X] in
/-- **Uniform asks.** Suppose rules are jointly measurable and the highest posted price is
almost surely at most the clearing price at every date. Under `CommonBelief`, almost surely
almost all firms quote that highest price at every date. At zero discount, `CommonBelief`
requires continuation optimality but no identification of demand. -/
theorem ae_uniform (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : CommonBelief β μ φ)
    (hφ : JointlyMeasurable φ)
    (hfull : ∀ᵐ ω ∂μ, ∀ t, pricesOf ω t 1 ≤ (curvesOf ω t).clearing) :
    ∀ᵐ ω ∂μ, ∀ᵐ i : Firm, ∀ t, askOf φ ω i t = pricesOf ω t 1 := by
  have mφ := measurable_askOf hφ
  have mP : ∀ t, Measurable fun ω : ℕ → M.Cond j X ↦ pricesOf ω t 1 := fun t ↦
    (PostedPrice.measurable_eval 1).comp (measurable_pricesOf t)
  have mφt : ∀ t, Measurable fun x : (ℕ → M.Cond j X) × Firm ↦ askOf φ x.1 x.2 t := fun t ↦
    (measurable_pi_apply t).comp mφ
  -- the highest price in terms of asks
  have htop : ∀ᵐ ω ∂μ, ∀ t z, pricesOf ω t 1 ≤ z ↔ ∀ᵐ i : Firm, askOf φ ω i t ≤ z := by
    filter_upwards [h.consistent] with ω hω t z
    obtain ⟨a, ha, hi⟩ := hω t
    rw [← ha, top_le_iff]
    exact eventually_congr (hi.mono fun i e ↦ by rw [e])
  have hle : ∀ᵐ ω ∂μ, ∀ᵐ i : Firm, ∀ t, askOf φ ω i t ≤ pricesOf ω t 1 :=
    htop.mono fun ω hω ↦ ae_all_iff.2 fun t ↦ (hω t _).1 le_rfl
  have hle' : ∀ᵐ i : Firm, ∀ᵐ ω ∂μ, ∀ t, askOf φ ω i t ≤ pricesOf ω t 1 := by
    refine ae_ae_swap (p := fun i ω ↦ ∀ t, askOf φ ω i t ≤ pricesOf ω t 1) ?_ hle
    have : {x : Firm × (ℕ → M.Cond j X) | ∀ t, askOf φ x.2 x.1 t ≤ pricesOf x.2 t 1} =
        ⋂ t, {x | askOf φ x.2 x.1 t ≤ pricesOf x.2 t 1} := by ext x; simp
    rw [this]
    exact (MeasurableSet.iInter fun t ↦ measurableSet_le ((mφt t).comp measurable_swap)
      ((mP t).comp measurable_snd)).nullMeasurableSet
  -- At a common history the firms can compute the distribution of current asks.
  have step : ∀ n, (∀ᵐ i : Firm, ∀ᵐ ω ∂μ, ∀ s < n, pricesOf ω s 1 ≤ askOf φ ω i s) →
      ∀ᵐ i : Firm, ∀ᵐ ω ∂μ, pricesOf ω n 1 ≤ askOf φ ω i n := by
    intro n prev
    have past : ∀ᵐ ω ∂μ, ∀ᵐ i : Firm, ∀ s < n, pricesOf ω s 1 ≤ askOf φ ω i s := by
      refine ae_ae_swap (p := fun ω i ↦ ∀ s < n, pricesOf ω s 1 ≤ askOf φ ω i s) ?_ prev
      have : {x : (ℕ → M.Cond j X) × Firm | ∀ s < n, pricesOf x.1 s 1 ≤ askOf φ x.1 x.2 s} =
          ⋂ s, ⋂ (_ : s < n), {x | pricesOf x.1 s 1 ≤ askOf φ x.1 x.2 s} := by ext x; simp
      rw [this]
      exact (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le ((mP s).comp measurable_fst) (mφt s)).nullMeasurableSet
    filter_upwards [h.optimal, hle', prev] with i hopt hi hp
    have hrat : ∀ q : ℚ, ∀ᵐ ω ∂μ, ¬ (askOf φ ω i n < q ∧ (q : ℝ) < pricesOf ω n 1) := by
      intro q
      by_cases hq : (q : ℝ) ∈ (M.good j).A
      swap
      · refine Eventually.of_forall fun ω h1 ↦ hq ⟨((φ i).mem _).1.trans h1.1.le, ?_⟩
        exact h1.2.le.trans ((pricesOf ω n).le_abar 1)
      set V := M.viewC j X
      -- The seller can detect a strictly profitable increase to the rational price `q`.
      set G : Set (List (ℝ × M.Obs X (ℝ × ℝ))) :=
        {l | volume {i' : Firm | φ i' l ≤ q} ≠ 1 ∧ φ i l < q} with hG
      have mG : MeasHist n G := by
        have m1 : Measurable fun f : Fin n → ℝ × M.Obs X (ℝ × ℝ) ↦
            volume {i' : Firm | φ i' (List.ofFn f) ≤ q} := by
          have m2 : MeasurableSet {x : (Fin n → ℝ × M.Obs X (ℝ × ℝ)) × Firm |
              φ x.2 (List.ofFn x.1) ≤ q} :=
            measurableSet_le ((hφ n).comp measurable_swap) measurable_const
          exact measurable_measure_prodMk_left m2
        exact (measurableSet_eq_fun m1 measurable_const).compl.inter
          (measurableSet_lt ((φ i).measurable' n) measurable_const)
      have hiff : ∀ᵐ ω ∂μ, V.hist (φ i) ω n ∈ G ↔ askOf φ ω i n < q ∧ (q : ℝ) < pricesOf ω n 1 := by
        filter_upwards [hp, hi, past, hle, htop] with ω hpω hiω hprev hleω htopω
        have he : ∀ᵐ i' : Firm, φ i' (V.hist (φ i) ω n) = askOf φ ω i' n := by
          filter_upwards [hprev, hleω] with i' hp' hi'
          refine congrArg (φ i') (hist_eq_of_askOf_eq (φ := φ) (ω := ω) (i := i)
            (i' := i') (n := n) ?_)
          intro s hs
          exact (le_antisymm (hiω s) (hpω s hs)).trans (le_antisymm (hp' s hs) (hi' s))
        have hv : volume {i' : Firm | φ i' (V.hist (φ i) ω n) ≤ q} =
            volume {i' : Firm | askOf φ ω i' n ≤ q} := by
          refine measure_congr (eventuallyEqSet_iff.2 ?_)
          filter_upwards [he] with i' hi' using iff_of_eq (congrArg (· ≤ (q : ℝ)) hi')
        have h6 : volume {i' : Firm | φ i' (V.hist (φ i) ω n) ≤ q} ≠ 1 ↔
            (q : ℝ) < pricesOf ω n 1 := by
          rw [hv, ← not_le, htopω n q, not_iff_not]
          exact (prob_compl_eq_zero_iff (measurableSet_le ((mφt n).comp measurable_prodMk_left)
            measurable_const)).symm
        change _ ∧ _ ↔ _
        rw [h6, and_comm]
        rfl
      -- compare the rule with asking `q` after these histories
      set S := {ω | V.hist (φ i) ω n ∈ G} with hS
      have mS : MeasurableSet S := mG.preimage (View.histMeas_hist (φ i) n)
      set N :=
        toMeasurable μ
          {ω | ¬ ((V.hist (φ i) ω n ∈ G ↔ askOf φ ω i n < q ∧ (q : ℝ) < pricesOf ω n 1) ∧
        pricesOf ω n 1 ≤ (curvesOf ω n).clearing)} with hN
      have hbad : ∀ᵐ ω ∂μ, (V.hist (φ i) ω n ∈ G ↔ askOf φ ω i n < q ∧ (q : ℝ) < pricesOf ω n 1) ∧
          pricesOf ω n 1 ≤ (curvesOf ω n).clearing := by
        filter_upwards [hiff, hfull] with ω h1 h2 using ⟨h1, h2 n⟩
      have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact hbad
      have hgood : ∀ ω, V.hist (φ i) ω n ∈ G → ω ∉ N → askOf φ ω i n < q ∧
          (q : ℝ) < marginalValue ((ω n).1 j) (ω n).2.1 := by
        intro ω h1 h2
        have h3 := not_not.1 fun hc ↦ h2 (subset_toMeasurable _ _ hc)
        have h4 := h3.1.1 h1
        exact ⟨h4.1, (h4.2.trans_le h3.2).trans_le (clearing_le_marginalValue _ _)⟩
      have hcmp := compare_asks hβ0 hβ1 hopt h.identified mG (PricingRule.const q hq)
        (measurableSet_toMeasurable _ _ : MeasurableSet N) fun ω h1 h2 ↦
          Or.inl ((turnedAway_pos_iff _ _ hq).2 (hgood ω h1 h2).2)
      have hSN : μ.real (S ∩ N) = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hN0, ENNReal.toReal_zero]
      rw [hSN, mul_zero, add_zero] at hcmp
      have hNae : ∀ᵐ ω ∂μ, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      have hpos : ∀ᵐ ω ∂(μ.restrict S), 0 < V.profit n ((PricingRule.const q hq :
          PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (V.hist (φ i) ω n)) ω -
            V.profit n (φ i (V.hist (φ i) ω n)) ω := by
        filter_upwards [ae_restrict_mem mS, ae_restrict_of_ae hNae] with ω h1 h2
        have h3 := hgood ω h1 h2
        have h4 : V.profit n q ω = q - (M.good j).k := by
          change (q - (M.good j).k) * share q ((ω n).1 j) (ω n).2.1 = _
          rw [share_of_lt h3.2, mul_one]
        have h5 := View.profit_le_sub (V := V) ((φ i).mem (V.hist (φ i) ω n)) n ω
        have h6 : φ i (V.hist (φ i) ω n) < q := h3.1
        rw [PricingRule.const_apply, h4]
        linarith
      have i1 := (integrable_profit_hist (V := V) (μ := μ) (φ := φ i) (PricingRule.const q hq) n)
      have i2 := (integrable_profit_hist (V := V) (μ := μ) (φ := φ i) (φ i) n)
      have h0 : μ S = 0 := by
        by_contra hne
        have h1 : 0 < ∫ ω in S, (V.profit n ((PricingRule.const q hq :
            PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (V.hist (φ i) ω n)) ω -
              V.profit n (φ i (V.hist (φ i) ω n)) ω) ∂μ := by
          rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω h ↦ h.le)
            (i1.sub i2).integrableOn]
          have h2 : (μ.restrict S) (Function.support fun ω ↦ V.profit n ((PricingRule.const q hq :
              PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) (V.hist (φ i) ω n)) ω -
                V.profit n (φ i (V.hist (φ i) ω n)) ω) = (μ.restrict S) univ :=
            measure_congr (eventuallyEqSet_univ.2 (hpos.mono fun ω h ↦ h.ne'))
          rw [h2, Measure.restrict_apply_univ]
          exact pos_iff_ne_zero.2 hne
        rw [integral_sub i1.integrableOn i2.integrableOn] at h1
        linarith
      filter_upwards [hiff, measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 h3
      exact h2 (h1.2 h3)
    filter_upwards [ae_all_iff.2 hrat] with ω hω
    by_contra hc
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
    exact hω q ⟨h1, h2⟩
  have initial : ∀ n : ℕ, ∀ᵐ i : Firm, ∀ᵐ ω ∂μ, ∀ s < n, pricesOf ω s 1 ≤ askOf φ ω i s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih, step n ih] with i hi hn
      filter_upwards [hi, hn] with ω hprev hnow s hs
      by_cases he : s = n
      · subst s
        exact hnow
      · exact hprev s (by omega)
  have hge : ∀ᵐ i : Firm, ∀ᵐ ω ∂μ, ∀ t, pricesOf ω t 1 ≤ askOf φ ω i t := by
    filter_upwards [ae_all_iff.2 initial] with i hi
    filter_upwards [ae_all_iff.2 hi] with ω hω t using hω (t + 1) t (Nat.lt_succ_self t)
  have hge' : ∀ᵐ ω ∂μ, ∀ᵐ i : Firm, ∀ t, pricesOf ω t 1 ≤ askOf φ ω i t := by
    refine ae_ae_swap (p := fun ω i ↦ ∀ t, pricesOf ω t 1 ≤ askOf φ ω i t) ?_ hge
    have : {x : (ℕ → M.Cond j X) × Firm | ∀ t, pricesOf x.1 t 1 ≤ askOf φ x.1 x.2 t} =
        ⋂ t, {x | pricesOf x.1 t 1 ≤ askOf φ x.1 x.2 t} := by ext x; simp
    rw [this]
    exact (MeasurableSet.iInter fun t ↦ measurableSet_le ((mP t).comp measurable_fst)
      (mφt t)).nullMeasurableSet
  filter_upwards [hle, hge'] with ω h1 h2
  filter_upwards [h1, h2] with i h3 h4 t using le_antisymm (h3 t) (h4 t)

end CommonBelief

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {a : (ℕ → Θ) → ℕ → M.Asks} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}

omit [Fintype J] in
/-- The result in terms of the belief of the firms. -/
theorem IsNashAlong.ae_belief_uniform [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) (hfull : ∀ᵐ θ ∂Λ, ∀ t j, E.x j (a θ t).posted (θ t) = 1)
    (j : J) :
    ∀ᵐ ω ∂(E.belief sig Λ a j), ∀ᵐ i : Firm, ∀ t, askOf (φ j) ω i t = pricesOf ω t 1 := by
  cases nonempty_fintype J
  have := h.isProbabilityMeasure_belief j
  have hT := h.aemeasurable_truth j
  have hsold : ∀ᵐ ω ∂(E.belief sig Λ a j), ∀ t, pricesOf ω t 1 ≤ (curvesOf ω t).clearing := by
    rw [Economy.belief]
    refine (ae_map_iff hT ?_).2 ?_
    · have : {ω : ℕ → M.Cond j (X j) | ∀ t, pricesOf ω t 1 ≤ (curvesOf ω t).clearing} =
          ⋂ t, {ω | pricesOf ω t 1 ≤ (curvesOf ω t).clearing} := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun t ↦ measurableSet_le
        ((PostedPrice.measurable_eval 1).comp (measurable_pricesOf t)) (measurable_clearingOf t)
    · filter_upwards [hfull] with θ h1 t
      exact (le_sales_iff (P := (a θ t).posted j) (v := E.v j (a θ t).posted (θ t)) ⟨one_pos,
        le_rfl⟩).1 (h1 t j).ge
  exact (h.commonBelief hβ1 (hid j) (hopt.imp id fun h0 ↦ h0 j) (hφ j)).ae_uniform
    hβ0 hβ1 (hφ j) hsold

omit [Fintype J] in
/-- **Full sales imply uniform asks (OA.5.1).** Assume (C) and jointly measurable rules.
For positive discount factors require identification from positive demand readings. At zero
discount require the continuation comparisons at each date. If all markets sell out at all
dates almost surely, then almost surely almost all firms of each good ask that market's
highest posted price at every date. -/
theorem IsNashAlong.uniform_of_fullSales [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) (hfull : ∀ᵐ θ ∂Λ, ∀ t j, E.x j (a θ t).posted (θ t) = 1) :
    ∀ᵐ θ ∂Λ, ∀ j, ∀ᵐ i : Firm, ∀ t, a θ t j i = (a θ t).posted j 1 ∧
      askOf (φ j) (E.truth j (sig j) (a θ) θ) i t = (a θ t).posted j 1 := by
  cases nonempty_fintype J
  refine ae_all_iff.2 fun j ↦ ?_
  have hT := h.aemeasurable_truth j
  have h1 := IsNashAlong.ae_belief_uniform hβ0 hβ1 h hid hopt hφ hfull j
  filter_upwards [ae_of_ae_map hT h1, h.follows] with θ h2 h3
  filter_upwards [h2, ae_all_iff.2 fun t ↦ h3 t j] with i h4 h5 t
  exact ⟨(h5 t).trans (h4 t), h4 t⟩

omit [Fintype J] in
/-- Under these assumptions, almost surely posted prices are uniform in every period. -/
theorem IsNashAlong.posted_of_fullSales [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) (hfull : ∀ᵐ θ ∂Λ, ∀ t j, E.x j (a θ t).posted (θ t) = 1) :
    ∀ᵐ θ ∂Λ, ∀ t, (fun j ↦ (a θ t).posted j 1) ∈ M.A ∧
      (a θ t).posted = M.uni fun j ↦ (a θ t).posted j 1 := by
  cases nonempty_fintype J
  filter_upwards [IsNashAlong.uniform_of_fullSales hβ0 hβ1 h hid hopt hφ hfull] with θ h1 t
  have hA : (fun j ↦ (a θ t).posted j 1) ∈ M.A := fun j ↦ ((a θ t).posted j).mem 1
  refine ⟨hA, funext fun j ↦ ?_⟩
  rw [Market.uni_apply (hA j)]
  exact (a θ t j).posted_eq_uniform (hA j) ((h1 j).mono fun i hi ↦ (hi t).1)

omit [Fintype J] in
/-- **Hence the results on uniform prices apply**, such as Theorem 5. -/
theorem IsNashAlong.uniformPricing_of_fullSales [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) (hfull : ∀ᵐ θ ∂Λ, ∀ t j, E.x j (a θ t).posted (θ t) = 1) :
    E.UniformPricing sig Λ β a fun θ t j ↦ (a θ t).posted j 1 :=
  h.uniformPricing hβ1 hid hopt hφ
    (IsNashAlong.posted_of_fullSales hβ0 hβ1 h hid hopt hφ hfull)

end Economy

end PostedPrices
