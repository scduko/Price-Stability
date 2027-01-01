/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Posterior
public import PostedPrices.Equilibrium.UniformPaths
public import PostedPrices.Models.MeanMarket

/-!
# Pricing plans that use the reports of the first period

In the examples with a diffuse prior, a permanent economy `s` is drawn once. All firms of good `j`
ask `p⁰_j` in period `0` and learn the unmet demand `q_j` at this price. In period `t ≥ 1` they ask
`F_j t q_j`. This file sets up such plans under the information structure (C) and the decision
problem of a firm if all others follow the plan.

* `Plan`, `Plan.rule`, `Plan.price`, `Plan.asks`: the plan, the pricing rules, the resulting prices;
* `Plan.problem`: what a firm sees, as a function of the economy `s`;
* `Plan.isNash`: a plan is a Nash equilibrium if every firm's rule is optimal in this problem.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-- The beliefs `κ` make the pricing rule `φ` of a firm of good `j` sequentially optimal if a
permanent economy is drawn from `μ` once and all firms ask `a`. Here `κ t s` is the posterior
distribution of the economy in period `t` if it is in fact `s`, and optimality is required after
almost every history. -/
def Economy.IsSequentiallyOptimal {J : Type*} {M : Market J} {S : Type*}
    [MeasurableSpace S]
    (E : Economy M S) {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
    (own : ℝ × ℝ → Y) (hown : Measurable own) (sig : ∀ j, M.Asks → S → X j) (μ : Measure S) (β : ℝ)
    (a : (ℕ → S) → ℕ → M.Asks) (j : J) (φ : PricingRule (M.good j) (M.Obs (X j) Y))
    (κ : ℕ → S → Measure S) : Prop :=
  ∃ hf : Measurable fun s ↦ E.truth j (sig j) (a fun _ ↦ s) fun _ ↦ s,
    ((M.view own hown j).comap _ hf).IsSequentiallyOptimal μ β φ κ

/-- The expected profit from the ask `y` of a firm that sells if and only if its ask is at most `hi`
in the event `H`, and at most `lo` otherwise. -/
lemma setIntegral_threshold {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {F H : Set S} (hH : MeasurableSet H) [DecidablePred (· ∈ H)] {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) :
    ∫ z in F, y * (if y ≤ (if z ∈ H then hi else lo) then (1 : ℝ) else 0) ∂ν =
      if y ≤ lo then y * ν.real F else if y ≤ hi then y * ν.real (F ∩ H) else 0 := by
  rw [integral_const_mul]
  split_ifs with h1 h2
  · have : ∀ z, (if y ≤ (if z ∈ H then hi else lo) then (1 : ℝ) else 0) = 1 := fun z ↦
      ite_eq_left (by split_ifs; exacts [h1.trans h, h1])
    simp only [this]; simp
  · have : ∀ z, (if y ≤ (if z ∈ H then hi else lo) then (1 : ℝ) else 0) =
        H.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
      by_cases hz : z ∈ H
      · simp [indicator, hz, h2]
      · simp only [indicator, hz, ite_false, ite_eq_right h1]
    simp only [this]
    rw [setIntegral_indicator hH]; simp
  · have : ∀ z, (if y ≤ (if z ∈ H then hi else lo) then (1 : ℝ) else 0) = 0 := fun z ↦
      ite_eq_right (by split_ifs; exacts [h2, h1])
    simp only [this]; simp

/-- Initial prices, and for every later period and every good the price as a function of the unmet
demand for this good in period `0`. -/
structure Plan {J : Type*} (M : Market J) where
  /-- The prices in period `0`. -/
  p0 : J → ℝ
  p0_mem : p0 ∈ M.A
  /-- The price of each good in each later period, given the unmet demand for it in period `0`. -/
  F : J → ℕ → ℝ → ℝ
  F_mem : ∀ j t q, F j t q ∈ (M.good j).A
  measurable_F : ∀ j t, Measurable (F j t)

namespace Plan

variable {J : Type*} {M : Market J} (D : Plan M) {S : Type*} (E : Economy M S)

/-- The pricing rule of the firms of good `j`. -/
def rule {X : Type*} [MeasurableSpace X] (j : J) :
    PricingRule (M.good j) (M.Obs X (ℝ × ℝ)) where
  toFun h := match h.getLast? with
    | none => D.p0 j
    | some e => D.F j h.length e.2.2.2.2
  mem' h := by
    rcases h.getLast? with _ | e
    · exact D.p0_mem j
    · exact D.F_mem j _ _
  measurable' n := by
    rcases n with _ | n
    · simp
    · have : ∀ f : Fin (n + 1) → ℝ × M.Obs X (ℝ × ℝ),
          (List.ofFn f).getLast? = some (f (Fin.last n)) := by
        intro f
        rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn]
        simp [Fin.last]
      simp only [this, List.length_ofFn]
      exact (D.measurable_F j _).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_pi_apply (Fin.last n))))))

lemma rule_nil {X : Type*} [MeasurableSpace X] (j : J) :
    (D.rule j : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) [] = D.p0 j := rfl

lemma rule_of_getLast {X : Type*} [MeasurableSpace X] (j : J)
    {h : List (ℝ × M.Obs X (ℝ × ℝ))} {e : ℝ × M.Obs X (ℝ × ℝ)} (he : h.getLast? = some e) :
    (D.rule j : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))) h = D.F j h.length e.2.2.2.2 := by
  simp only [rule, he]

/-- The unmet demand for good `j` in period `0`. -/
def report (j : J) (s : S) : ℝ := E.q j (D.p0 j) (M.uni D.p0) s

/-- The uniform prices in period `t` if the economy is `s`. -/
def price (s : S) (t : ℕ) : J → ℝ := fun j ↦ if t = 0 then D.p0 j else D.F j t (D.report E j s)

@[simp] lemma price_zero (s : S) : D.price E s 0 = D.p0 := funext fun j ↦ by simp [price]

lemma price_of_pos (s : S) {t : ℕ} (ht : 1 ≤ t) (j : J) :
    D.price E s t j = D.F j t (D.report E j s) := by
  simp [price, Nat.one_le_iff_ne_zero.1 ht]

lemma price_mem (s : S) (t : ℕ) : D.price E s t ∈ M.A := fun j ↦ by
  unfold price; split_ifs; exacts [D.p0_mem j, D.F_mem j _ _]

/-- The asks in period `t`. -/
def asks (η : ℕ → S) (t : ℕ) : M.Asks := M.constAsks (D.price E (η 0) t) (D.price_mem E _ t)

/-- Along the path, the rule asks the prices of the plan. -/
lemma rule_hist_truth (j : J) (η : ℕ → S) (t : ℕ) :
    D.rule j ((M.view ownC measurable_ownC j).hist (D.rule j)
      (E.truth j (noSignal j) (D.asks E η) η) t) = D.price E (η 0) t j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [rule_nil]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [D.rule_of_getLast j (View.getLast?_hist _ _ _), View.length_hist, D.price_of_pos E _ ht,
      rule_nil]
    simp only [Market.view, Economy.truth, asks, Market.posted_constAsks, price_zero]
    rfl

/-- What the firms of good `j` see if the economy is always `s`. -/
def path (j : J) (s : S) : ℕ → M.Cond j Unit :=
  E.truth j (noSignal j) (D.asks E fun _ ↦ s) fun _ ↦ s

lemma path_apply (j : J) (s : S) (t : ℕ) : D.path E j s t =
    (M.uni (D.price E s t), E.v j (M.uni (D.price E s t)) s, ()) := by
  simp only [path, Economy.truth, asks, Market.posted_constAsks]

variable [MeasurableSpace S]

variable {E} (hE : E.MeasurableDemand)

include hE in
lemma measurable_report (j : J) : Measurable (D.report E j) := by
  have h1 : Measurable fun s ↦ E.v j (M.uni D.p0) s :=
    (hE j).comp ((measurable_const (a := (⟨D.p0, D.p0_mem⟩ : M.A))).prodMk measurable_id)
  exact measurable_turnedAway measurable_const measurable_const h1

include hE in
lemma measurable_price (t : ℕ) : Measurable fun s ↦ D.price E s t := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  unfold price
  split_ifs
  · exact measurable_const
  · exact (D.measurable_F j t).comp (D.measurable_report hE j)

variable [Finite J]

include hE in
lemma measurable_truth_asks (j : J) : Measurable fun η : ℕ → S ↦
    E.truth j (noSignal j) (D.asks E η) η :=
  Economy.measurable_truth_constAsks hE
    (fun t ↦ (D.measurable_price hE t).comp (measurable_pi_apply 0)) _ measurable_id j

include hE in
lemma measurable_path (j : J) : Measurable (D.path E j) :=
  (D.measurable_truth_asks hE j).comp (measurable_pi_iff.2 fun _ ↦ measurable_id)

/-- The decision problem of a firm of good `j` in terms of the economy `s`. -/
def problem (j : J) : View (M.good j) S (M.Obs Unit (ℝ × ℝ)) :=
  (M.view ownC measurable_ownC j).comap (D.path E j) (D.measurable_path hE j)

variable {hE}

lemma problem_see (j : J) (t : ℕ) (y : ℝ) (s : S) : (D.problem hE j).see t y s =
    (M.uni (D.price E s t), (),
      (E.σ j y (M.uni (D.price E s t)) s, E.q j y (M.uni (D.price E s t)) s)) := by
  simp only [problem, View.comap, Market.view, path_apply]; rfl

lemma problem_profit (j : J) (t : ℕ) (y : ℝ) (s : S) : (D.problem hE j).profit t y s =
    (y - M.k j) * E.σ j y (M.uni (D.price E s t)) s := by
  simp only [View.profit, problem, View.comap, Market.view, path_apply]; rfl

/-- Along the path, the rule asks the prices of the plan. -/
lemma rule_hist (j : J) (s : S) (t : ℕ) :
    D.rule j ((D.problem hE j).hist (D.rule j) s t) = D.price E s t j := by
  unfold problem
  rw [View.comap_hist]; exact D.rule_hist_truth E j (fun _ ↦ s) t

lemma observed_apply (j : J) (s : S) {t : ℕ} (u : Fin t) :
    (D.problem hE j).observed (D.rule j) t s u =
      (M.uni (D.price E s u), (), (E.σ j (D.price E s u j) (M.uni (D.price E s u)) s,
        E.q j (D.price E s u j) (M.uni (D.price E s u)) s)) := by
  unfold View.observed; rw [D.rule_hist, problem_see]

/-- What a firm has seen does not depend on the economy if prices and the demand curve it has faced
do not, whatever its rule is. -/
lemma hist_congr {j : J} (ψ : PricingRule (M.good j) (M.Obs Unit (ℝ × ℝ))) {s s' : S} {t : ℕ}
    (h : ∀ u < t, D.price E s u = D.price E s' u ∧
      E.v j (M.uni (D.price E s u)) s = E.v j (M.uni (D.price E s' u)) s') :
    (D.problem hE j).hist ψ s t = (D.problem hE j).hist ψ s' t := by
  unfold problem
  rw [View.comap_hist, View.comap_hist]
  refine Market.view_hist_congr ψ fun u hu ↦ ?_
  rw [path_apply, path_apply, (h u hu).1, ← (h u hu).2, (h u hu).1]

/-- The plan is a Nash equilibrium if, for every good, the rule is optimal when all others follow
the plan. -/
theorem isNash {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : Measure S} [IsProbabilityMeasure ν]
    (hopt : ∀ j, (D.problem hE j).IsOptimal ν β (D.rule j)) :
    E.IsNash ownC measurable_ownC noSignal (ν.map fun s _ ↦ s) β (fun j _ ↦ D.rule j)
    (D.asks E) := by
  have hconst : Measurable fun (s : S) (_ : ℕ) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  refine Economy.isNash_of_state hβ0 hβ1 hconst
    (fun j ↦ (D.measurable_truth_asks hE j).aemeasurable)
    (fun j ↦ D.measurable_path hE j) (Eventually.of_forall fun η t j ↦ Eventually.of_forall fun _ ↦
      (D.rule_hist_truth E j η t).symm) fun j _ ↦ hopt j

section Optimality

variable {S₁ S₂ K : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] [Countable K]
  [MeasurableSpace K] [MeasurableSingletonClass K] {ν₁ : Measure S₁} {ν₂ : Measure S₂}
  [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {f : S₁ × S₂ → S} {R : ℕ → S₂ → K} {β : ℝ}

/-- **When a plan is optimal for the firms of good `j`.** Let the economy be a function `f (s₁, s₂)`
of two independent random variables. The unmet demand in period `0` shows `s₁` to a firm of good
`j`, and the prices before period `t ≥ 1` show `R t s₂`. Prices and the demand curve of the firm
before period `t` depend on nothing else. If the prices of the plan maximise the expected profit of
every single period given this information, the rule is sequentially optimal. If what the firm knows
confines the economy to small neighbourhoods, the posterior beliefs concentrate on the realised
economy. -/
theorem exists_isSequentiallyOptimal {j : J} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hf : MeasurableEmbedding f) (hR : ∀ t, Measurable (R t))
    (hmono : ∀ t t' s s', t ≤ t' → R t' s = R t' s' → R t s = R t s')
    (hpos : ∀ t, ∀ᵐ s₂ ∂ν₂, ν₂ (R t ⁻¹' {R t s₂}) ≠ 0)
    (hpath : ∀ t s₁ s₂ s₂', R t s₂ = R t s₂' → ∀ u < t,
      D.price E (f (s₁, s₂)) u = D.price E (f (s₁, s₂')) u ∧
        E.v j (M.uni (D.price E (f (s₁, s₂)) u)) (f (s₁, s₂)) =
          E.v j (M.uni (D.price E (f (s₁, s₂')) u)) (f (s₁, s₂')))
    (hdec : ∀ t, 1 ≤ t → ∃ ρ : ℝ × (Fin t → J → ℝ) → S₁ × K, Measurable ρ ∧
      ∀ s, ρ (D.report E j (f s), fun u ↦ D.price E (f s) u) = (s.1, R t s.2))
    (h0 : ∀ y ∈ (M.good j).A, ∫ s, (y - M.k j) * E.σ j y (M.uni D.p0) (f s) ∂(ν₁.prod ν₂) ≤
      ∫ s, (D.p0 j - M.k j) * E.σ j (D.p0 j) (M.uni D.p0) (f s) ∂(ν₁.prod ν₂))
    (hbest : ∀ t, 1 ≤ t → ∀ s₁ s₂, ∀ y ∈ (M.good j).A,
      ∫ z in R t ⁻¹' {R t s₂},
          (y - M.k j) * E.σ j y (M.uni (D.price E (f (s₁, z)) t)) (f (s₁, z)) ∂ν₂ ≤
        ∫ z in R t ⁻¹' {R t s₂}, (D.price E (f (s₁, s₂)) t j - M.k j) *
          E.σ j (D.price E (f (s₁, s₂)) t j) (M.uni (D.price E (f (s₁, z)) t)) (f (s₁, z)) ∂ν₂) :
    ∃ κ, (D.problem hE j).IsSequentiallyOptimal ((ν₁.prod ν₂).map f) β (D.rule j) κ ∧
      ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 (f s), ∀ᶠ t in atTop, ∀ s₂, R t s₂ = R t s.2 →
        f (s.1, s₂) ∈ U) → Concentrates ((ν₁.prod ν₂).map f) κ := by
  have h1 := View.exists_isSequentiallyOptimal_of_split (V := D.problem hE j) (φ := D.rule j)
    (ν₁ := ν₁) (ν₂ := ν₂) hβ0 hβ1 hf hR hmono (fun ψ t s₁ s₂ s₂' h ↦
      D.hist_congr ψ (hpath t s₁ s₂ s₂' h))
    hpos ?_ ?_ ?_
  · obtain ⟨κ, hκ, hκ'⟩ := h1
    exact ⟨κ, hκ, fun hconc ↦ View.concentrates_of_split hf hR hpos hκ' hconc⟩
  · intro t ht
    obtain ⟨ρ, hρ, hρs⟩ := hdec t ht
    -- what the firm has observed shows the first report and all prices
    let r : (Fin t → M.Obs Unit (ℝ × ℝ)) → ℝ × (Fin t → J → ℝ) := fun o ↦
      ((o ⟨0, ht⟩).2.2.2, fun u l ↦ (o u).1 l 1)
    have hr : Measurable r := by
      refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun l ↦ ?_)
      · exact measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))
      · exact (PostedPrice.measurable_eval 1).comp ((measurable_pi_apply l).comp
          (measurable_fst.comp (measurable_pi_apply u)))
    have hrs : ∀ s, r ((D.problem hE j).observed (D.rule j) t s) =
        (D.report E j s, fun u : Fin t ↦ D.price E s u) := by
      intro s
      refine Prod.ext ?_ (funext fun u ↦ funext fun l ↦ ?_)
      · simp only [r, observed_apply, price_zero, report]
      · simp only [r, observed_apply]
        exact Market.uni_apply_apply (D.price_mem E s u l) ⟨one_pos, le_rfl⟩
    refine ⟨Prod.fst ∘ ρ ∘ r, measurable_fst.comp (hρ.comp hr), Prod.snd ∘ ρ ∘ r,
      measurable_snd.comp (hρ.comp hr), fun s ↦ ?_⟩
    simp only [Function.comp_apply, hrs, hρs, and_self]
  · intro y hy
    simp only [problem_profit, price_zero, rule_nil]
    exact h0 y hy
  · intro t ht s₁ s₂ y hy
    simp only [problem_profit, rule_hist]
    exact hbest t ht s₁ s₂ y hy

/-- Firms that learn the economy from the unmet demand in period `0`. They need only ask the
marginal value from then on. -/
theorem exists_isSequentiallyOptimal_informed {j : J} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : Measure S}
    [IsProbabilityMeasure ν] {dec : ℝ → S} (hdec : Measurable dec)
    (hds : ∀ s, dec (D.report E j s) = s)
    (h0 : ∀ y ∈ (M.good j).A, ∫ s, (y - M.k j) * E.σ j y (M.uni D.p0) s ∂ν ≤
      ∫ s, (D.p0 j - M.k j) * E.σ j (D.p0 j) (M.uni D.p0) s ∂ν)
    (hbest : ∀ t, 1 ≤ t → ∀ s, ∀ y ∈ (M.good j).A,
      (y - M.k j) * E.σ j y (M.uni (D.price E s t)) s ≤ (D.price E s t j - M.k j) *
        E.σ j (D.price E s t j) (M.uni (D.price E s t)) s) :
    ∃ κ, (D.problem hE j).IsSequentiallyOptimal ν β (D.rule j) κ ∧
      ∀ [TopologicalSpace S], Concentrates ν κ := by
  have hmap : (ν.prod (Measure.dirac ())).map (MeasurableEquiv.prodPUnit : S × Unit ≃ᵐ S) = ν := by
    rw [show ⇑(MeasurableEquiv.prodPUnit : S × Unit ≃ᵐ S) = Prod.fst from rfl]
    exact Measure.fst_prod
  have hint : ∀ F : S → ℝ, ∫ s, F (MeasurableEquiv.prodPUnit s) ∂(ν.prod (Measure.dirac ())) =
      ∫ s, F s ∂ν := fun F ↦ by
    conv_rhs => rw [← hmap]
    rw [MeasurableEmbedding.integral_map (MeasurableEquiv.prodPUnit :
      S × Unit ≃ᵐ S).measurableEmbedding]
  have h1 := D.exists_isSequentiallyOptimal (hE := hE) (j := j) (ν₁ := ν)
    (ν₂ := Measure.dirac ()) (K := Unit) (R := fun _ _ ↦ ()) hβ0 hβ1
    (MeasurableEquiv.prodPUnit : S × Unit ≃ᵐ S).measurableEmbedding (fun _ ↦ measurable_const)
      (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by simp) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun t _ ↦ ⟨fun z ↦ (dec z.1, ()), (hdec.comp measurable_fst).prodMk measurable_const,
      fun s ↦ Prod.ext (hds _) rfl⟩) ?_ ?_
  · obtain ⟨κ, hκ, hκ'⟩ := h1
    rw [hmap] at hκ hκ'
    refine ⟨κ, hκ, hκ' fun s U hU ↦ Eventually.of_forall fun _ _ _ ↦ ?_⟩
    exact mem_of_mem_nhds hU
  · intro y hy
    have e := h0 y hy
    rwa [← hint, ← hint] at e
  · intro t ht s₁ s₂ y hy
    simp only [preimage_const_of_mem (mem_singleton _), Measure.restrict_univ, integral_dirac]
    exact hbest t ht s₁ y hy

/-- Firms whose demand curve depends on prices alone. They learn about the economy only from the
prices that others ask. -/
theorem exists_isSequentiallyOptimal_uninformed {j : J} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : Measure S}
    [IsProbabilityMeasure ν] {R : ℕ → S → K} (hR : ∀ t, Measurable (R t))
    (hmono : ∀ t t' s s', t ≤ t' → R t' s = R t' s' → R t s = R t s')
    (hpos : ∀ t, ∀ᵐ s ∂ν, ν (R t ⁻¹' {R t s}) ≠ 0)
    (hpath : ∀ t s s', R t s = R t s' → ∀ u < t, D.price E s u = D.price E s' u ∧
        E.v j (M.uni (D.price E s u)) s = E.v j (M.uni (D.price E s' u)) s')
    (hdec : ∀ t, 1 ≤ t → ∃ ρ : (Fin t → J → ℝ) → K, Measurable ρ ∧
      ∀ s, ρ (fun u ↦ D.price E s u) = R t s)
    (h0 : ∀ y ∈ (M.good j).A, ∫ s, (y - M.k j) * E.σ j y (M.uni D.p0) s ∂ν ≤
      ∫ s, (D.p0 j - M.k j) * E.σ j (D.p0 j) (M.uni D.p0) s ∂ν)
    (hbest : ∀ t, 1 ≤ t → ∀ s, ∀ y ∈ (M.good j).A,
      ∫ z in R t ⁻¹' {R t s}, (y - M.k j) * E.σ j y (M.uni (D.price E z t)) z ∂ν ≤
        ∫ z in R t ⁻¹' {R t s}, (D.price E s t j - M.k j) *
          E.σ j (D.price E s t j) (M.uni (D.price E z t)) z ∂ν) :
    ∃ κ, (D.problem hE j).IsSequentiallyOptimal ν β (D.rule j) κ ∧
      ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
        Concentrates ν κ := by
  have hmap : ((Measure.dirac ()).prod ν).map (MeasurableEquiv.punitProd : Unit × S ≃ᵐ S) = ν := by
    rw [show ⇑(MeasurableEquiv.punitProd : Unit × S ≃ᵐ S) = Prod.snd from rfl]
    exact Measure.snd_prod
  have hint : ∀ F : S → ℝ, ∫ s, F (MeasurableEquiv.punitProd s) ∂((Measure.dirac ()).prod ν) =
      ∫ s, F s ∂ν := fun F ↦ by
    conv_rhs => rw [← hmap]
    rw [MeasurableEmbedding.integral_map (MeasurableEquiv.punitProd :
      Unit × S ≃ᵐ S).measurableEmbedding]
  have h1 := D.exists_isSequentiallyOptimal (hE := hE) (j := j) (ν₁ := Measure.dirac ()) (ν₂ := ν)
    (R := R) hβ0 hβ1 (MeasurableEquiv.punitProd : Unit × S ≃ᵐ S).measurableEmbedding hR hmono hpos
    (fun t _ s s' h ↦ hpath t s s' h)
    (fun t ht ↦ ?_) ?_ fun t ht _ s y hy ↦ hbest t ht s y hy
  · obtain ⟨κ, hκ, hκ'⟩ := h1
    rw [hmap] at hκ hκ'
    exact ⟨κ, hκ, fun hconc ↦ hκ' fun s U hU ↦ hconc _ U hU⟩
  · obtain ⟨ρ, hρ, hρs⟩ := hdec t ht
    exact ⟨fun z ↦ ((), ρ z.2), measurable_const.prodMk (hρ.comp measurable_snd),
      fun s ↦ Prod.ext rfl (hρs _)⟩
  · intro y hy
    have e := h0 y hy
    rwa [← hint, ← hint] at e

end Optimality

end Plan

end PostedPrices
