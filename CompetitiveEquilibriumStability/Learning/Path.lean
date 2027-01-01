/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import PostedPrices.Equilibrium.ConstantAsks
public import PostedPrices.Learning.Optimality
public import PostedPrices.Shocks.Chain

/-!
# Almost any path of prices is optimal for some beliefs

This file formalizes Proposition 1 (Section 4.2 and Appendix B.1) and the remarks that follow it.

Take any sequence of economies and any asks, possibly dispersed and for ever, that exceed costs by
at least `κ` and are such that an ask at marginal value sells the entire unit. One can construct
beliefs for which it is optimal to follow these asks by date, and they do not depend on the discount
factor. In every period, a firm expects either the actual market conditions or conditions in which
the marginal value is its own ask. The draws are independent across periods, so there is nothing to
learn.

* `hazard`, `hazard_best`: the probabilities that make an ask optimal;
* `switches`, `mix`: independent draws that decide between two sequences;
* `isOptimal_switches`, `isOptimal_mix_timed`: following the asks by date is optimal for a firm;
* `Economy.exists_belief_path`: **Proposition 1**, for any asks;
* `Economy.exists_belief_uniform_path`: **Proposition 1** for uniform prices at which no good is in
  excess supply, with the doubts and the surprise of equation (17);
* `Economy.exists_belief_constant`: constant prices can persist for ever;
* `log_ratio_bounds`, `Economy.surprise_order`: the summands of equation (17) are between
  `(c - p) / V` and `(c - p) / κ`, so the bound of Theorem 3 is of the right order.

The paper lets offers in the alternative be `x ↦ a - δ (1 - x)`. Uniform offers at `a` are enough:
only the marginal value matters for optimality, and firms need not notice which case occurred.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Probabilities that make an ask optimal -/

/-- The probability that a firm gives to a marginal value equal to its ask `a`, if the marginal
value is `m` otherwise and its cost is `k`. -/
def hazard (k a m : ℝ) : ℝ :=
  if a < m then 1 - (a - k) / (m - k) else if m < a then 1 - (a - m) / (a - k) else 0

lemma hazard_mem {k a m : ℝ} (ha : k < a) (hm : k < m) : hazard k a m ∈ Ico 0 1 := by
  unfold hazard
  have h1 : 0 < a - k := sub_pos.2 ha
  have h2 : 0 < m - k := sub_pos.2 hm
  split_ifs with h3 h4
  · exact ⟨sub_nonneg.2 ((div_le_one h2).2 (by linarith)), by have := div_pos h1 h2; linarith⟩
  · refine ⟨sub_nonneg.2 ((div_le_one h1).2 (by linarith)), ?_⟩
    have := div_pos (sub_pos.2 h4) h1; linarith
  · exact ⟨le_rfl, one_pos⟩

@[simp] lemma hazard_self (k a : ℝ) : hazard k a a = 0 := by simp [hazard]

/-- If the ask is at most the marginal value, the actual conditions have probability
`(a - k) / (m - k)`. -/
lemma one_sub_hazard {k a m : ℝ} (ha : k < a) (h : a ≤ m) :
    1 - hazard k a m = (a - k) / (m - k) := by
  rcases h.lt_or_eq with h | rfl
  · rw [hazard, ite_eq_left h, sub_sub_cancel]
  · rw [hazard_self, div_self (sub_pos.2 ha).ne', sub_zero]

/-- The ask `a` is best if the marginal value is `a` with probability `hazard k a m` and `m`
otherwise. Here, `s y` is the share of a unit offered at `y` that is sold in the second case. -/
lemma hazard_best {k a m : ℝ} (ha : k < a) (hm : k < m) {s : ℝ → ℝ}
    (h1 : ∀ y, s y ≤ 1) (hs : ∀ y, y ≤ m → s y = 1) (hs' : ∀ y, m < y → s y = 0) {y : ℝ}
    (hy : k ≤ y) :
    hazard k a m * ((y - k) * if y ≤ a then 1 else 0) + (1 - hazard k a m) * ((y - k) * s y) ≤
      hazard k a m * ((a - k) * if a ≤ a then 1 else 0) +
        (1 - hazard k a m) * ((a - k) * s a) := by
  have h2 : 0 < a - k := sub_pos.2 ha
  have h3 : 0 < m - k := sub_pos.2 hm
  have h4 : 0 ≤ y - k := sub_nonneg.2 hy
  obtain ⟨hπ0, hπ1⟩ := hazard_mem ha hm
  set π := hazard k a m with hπ
  rw [ite_eq_left (le_refl a), mul_one]
  have h5 : (y - k) * s y ≤ m - k := by
    rcases le_or_gt y m with h | h
    · rw [hs y h]; linarith
    · rw [hs' y h]; linarith
  have h6 : (y - k) * s y ≤ y - k := mul_le_of_le_one_right h4 (h1 y)
  have h7 : 0 ≤ 1 - π := by linarith
  rcases lt_trichotomy a m with h | h | h
  · -- the ask is lower than the marginal value
    rw [hs a h.le, mul_one]
    have h8 : (1 - π) * (m - k) = a - k := by
      rw [hπ, hazard, ite_eq_left h]; field_simp; ring
    split_ifs with h9
    · have := mul_le_mul_of_nonneg_left h6 h7
      linarith
    · have := mul_le_mul_of_nonneg_left h5 h7
      linarith
  · -- the ask is the marginal value
    have h8 : π = 0 := by
      rw [hπ, hazard, ite_eq_right h.not_lt, ite_eq_right h.symm.not_lt]
    rw [h8, hs a h.le]; linarith
  · -- the ask is higher than the marginal value
    rw [hs' a h]
    have h8 : π * (a - k) = m - k := by
      rw [hπ, hazard, ite_eq_right h.not_gt, ite_eq_left h]; field_simp; ring
    rcases le_or_gt y m with h9 | h9
    · rw [ite_eq_left (h9.trans h.le), hs y h9]; linarith
    · rw [hs' y h9]
      split_ifs with h10
      · have := mul_le_mul_of_nonneg_left (sub_le_sub_right h10 k) hπ0; linarith
      · linarith

/-- The probability `1 - hazard k a m` of the actual conditions, as a number in the unit
interval. -/
def stay (k a m : ℝ) : unitInterval := projIcc 0 1 zero_le_one (1 - hazard k a m)

lemma coe_stay {k a m : ℝ} (ha : k < a) (hm : k < m) : (stay k a m : ℝ) = 1 - hazard k a m := by
  obtain ⟨h1, h2⟩ := hazard_mem ha hm
  rw [stay, projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

lemma stay_pos {k a m : ℝ} (ha : k < a) (hm : k < m) : 0 < (stay k a m : ℝ) := by
  rw [coe_stay ha hm]; linarith [(hazard_mem ha hm).2]

/-! ### Independent draws -/

section Switches

/-- The law of a sequence of independent draws; the draw in period `t` is `true` with probability
`r t`. -/
def switches (r : ℕ → unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun t ↦ bernoulliMeasure true false (r t)

variable {r : ℕ → unitInterval}

instance : IsProbabilityMeasure (switches r) := by unfold switches; infer_instance

lemma bernoulliMeasure_true {r : unitInterval} : (bernoulliMeasure true false r).real
    {true} = r := by
  classical
  rw [bernoulliMeasure_real_apply r (measurableSet_singleton true)]
  simp

lemma switches_pi (s : Finset ℕ) (B : ℕ → Set Bool) :
    (switches r).real {b | ∀ t ∈ s, b t ∈ B t} =
      ∏ t ∈ s, (bernoulliMeasure true false (r t)).real (B t) := by
  have h1 : {b : ℕ → Bool | ∀ t ∈ s, b t ∈ B t} = Set.pi (s : Set ℕ) B := by
    ext b; exact ⟨fun h ↦ h, fun h ↦ h⟩
  rw [h1, switches, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    ENNReal.toReal_prod]
  rfl

/-- The draws of the first periods are all `true` with the product of the probabilities. -/
lemma switches_prefix (T : ℕ) :
    (switches r).real {b | ∀ t < T, b t = true} = ∏ t ∈ Finset.range T, (r t : ℝ) := by
  have := switches_pi (r := r) (Finset.range T) fun _ ↦ {true}
  simpa [bernoulliMeasure_true] using this

/-- If all but finitely many draws are certain, all draws are `true` with positive probability. -/
lemma switches_always (h0 : ∀ t, 0 < (r t : ℝ)) (hr : {t | r t ≠ 1}.Finite) :
    switches r {fun _ ↦ true} ≠ 0 := by
  rw [switches, Measure.infinitePi_singleton]
  have h1 : ∀ t, bernoulliMeasure true false (r t) {true} = ENNReal.ofReal (r t) := fun t ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _), bernoulliMeasure_true]
  simp only [h1]
  rw [tprod_eq_prod (s := hr.toFinset)]
  · exact Finset.prod_ne_zero_iff.2 fun t _ ↦ (ENNReal.ofReal_pos.2 (h0 t)).ne'
  · intro t ht
    have : r t = 1 := by simpa using ht
    rw [this]; simp

/-- What happened before period `t` says nothing about the draw in period `t`. -/
lemma switches_inter (t : ℕ) (z : ℕ → Bool) (c : Bool) :
    (switches r).real (pre t ⁻¹' {pre t z} ∩ {b | b t = c}) =
      (switches r).real (pre t ⁻¹' {pre t z}) * (bernoulliMeasure true false (r t)).real {c} := by
  have h1 : pre t ⁻¹' {pre t z} =
      {b : ℕ → Bool | ∀ s ∈ Finset.range t, b s ∈ ({z s} : Set Bool)} := by
    ext b; simp [pre_eq_iff]
  have h2 : pre t ⁻¹' {pre t z} ∩ {b | b t = c} = {b : ℕ → Bool | ∀ s ∈ Finset.range (t + 1),
      b s ∈ ({if s = t then c else z s} : Set Bool)} := by
    ext b
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, pre_eq_iff, mem_ofPred_eq,
      Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨h3, h4⟩ s (hs | rfl)
      · rw [ite_eq_right hs.ne, h3 s hs]
      · rw [ite_eq_left rfl, h4]
    · intro h3
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · have := h3 s (Or.inl hs); rwa [ite_eq_right hs.ne] at this
      · have := h3 t (Or.inr rfl); rwa [ite_eq_left rfl] at this
  rw [h2, h1, switches_pi, switches_pi, Finset.prod_range_succ, ite_eq_left rfl]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [ite_eq_right (Finset.mem_range.1 hs).ne]

/-- The expected value, after what happened before period `t`, of something that depends on the draw
in period `t`. -/
lemma setIntegral_switches (t : ℕ) (z : ℕ → Bool) (f : Bool → ℝ) :
    ∫ b in pre t ⁻¹' {pre t z}, f (b t) ∂switches r =
      (switches r).real (pre t ⁻¹' {pre t z}) * (r t * f true + (1 - r t) * f false) := by
  set F := pre (Θ := Bool) t ⁻¹' {pre t z} with hF
  have hT : ∀ c, MeasurableSet {b : ℕ → Bool | b t = c} := fun c ↦
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  have h1 : (fun b : ℕ → Bool ↦ f (b t)) = fun b ↦
      {b : ℕ → Bool | b t = true}.indicator (fun _ ↦ f true) b +
        {b : ℕ → Bool | b t = false}.indicator (fun _ ↦ f false) b := by
    funext b; cases h : b t <;> simp [indicator, h]
  have h2 : (bernoulliMeasure true false (r t)).real {false} = 1 - r t := by
    classical
    rw [bernoulliMeasure_real_apply (r t) (measurableSet_singleton false)]
    simp
  rw [h1, integral_add (((integrable_const _).indicator (hT _)).integrableOn)
    (((integrable_const _).indicator (hT _)).integrableOn), setIntegral_indicator (hT _),
    setIntegral_indicator (hT _), setIntegral_const, setIntegral_const, switches_inter,
    switches_inter, bernoulliMeasure_true, h2, smul_eq_mul, smul_eq_mul]
  ring

end Switches

section Mix

variable {Z : Type*} {u w : ℕ → Z} {b : ℕ → Bool} {t : ℕ}

/-- The sequence that is equal to `u` in the periods with `b t = true` and to `w` in all others. -/
def mix (u w : ℕ → Z) (b : ℕ → Bool) : ℕ → Z := fun t ↦ bif b t then u t else w t

lemma mix_of_true (h : b t = true) : mix u w b t = u t := by simp [mix, h]
lemma mix_of_false (h : b t = false) : mix u w b t = w t := by simp [mix, h]

lemma measurable_mix [MeasurableSpace Z] : Measurable (mix u w) :=
  measurable_pi_iff.2 fun t ↦
    (measurable_of_countable fun c : Bool ↦ bif c then u t else w t).comp (measurable_pi_apply t)

end Mix

/-! ### One firm -/

section Firm

variable {J : Type*} {M : Market J} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {j : J}

lemma mem_A_of_margin {a : ℝ} (ha : a ∈ Icc (M.k j + M.κ) (M.abar j)) : a ∈ (M.good j).A :=
  ⟨(le_add_of_nonneg_right M.κ_pos.le).trans ha.1, ha.2⟩

open Classical in
/-- Conditions in which the marginal value for good `j` is `a`: all firms of good `j` ask `a`, and
exactly their units are demanded at `a`. Everything else is as in `ω`. -/
def clearAt (ω : M.Cond j X) (a : ℝ) (ha : a ∈ Icc (M.k j + M.κ) (M.abar j)) : M.Cond j X :=
  (Function.update ω.1 j (PostedPrice.uniform (g := M.good j) a (mem_A_of_margin ha)),
    DemandCurve.linear (g := M.good j) a M.b ha ⟨le_rfl, M.b_le_B⟩, ω.2.2)

omit [MeasurableSpace X] in
/-- Exactly the asks up to `a` sell in the conditions `clearAt ω a`. -/
lemma share_clearAt (ω : M.Cond j X) {a : ℝ} (ha : a ∈ Icc (M.k j + M.κ) (M.abar j)) (y : ℝ) :
    share y ((clearAt ω a ha).1 j) (clearAt ω a ha).2.1 = if y ≤ a then 1 else 0 := by
  have h1 : (DemandCurve.linear (g := M.good j) a M.b ha ⟨le_rfl, M.b_le_B⟩).clearing = a :=
    DemandCurve.linear_one
  simp only [clearAt, Function.update_self]
  rw [share_of_sales_eq_one _ _ (sales_uniform_eq_one _ _ h1.ge), h1]

/-- **Independent draws.** In every period `t`, the market conditions are `ω₀ t` with probability
`r t` and `ω₁ t` otherwise, independently across periods. If the ask `a t` is best in period `t` for
these probabilities, it is optimal to ask `a t` in period `t`, for every discount factor: there is
nothing to learn. -/
theorem isOptimal_switches {own : ℝ × ℝ → Y} {hown : Measurable own} [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [Finite J] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ω₀ ω₁ : ℕ → M.Cond j X} {r : ℕ → unitInterval} {a : ℕ → ℝ} (ha : ∀ t, a t ∈ (M.good j).A)
    (hbest : ∀ t, ∀ y ∈ (M.good j).A,
      r t * ((y - M.k j) * share y ((ω₀ t).1 j) (ω₀ t).2.1) +
        (1 - r t) * ((y - M.k j) * share y ((ω₁ t).1 j) (ω₁ t).2.1) ≤
      r t * ((a t - M.k j) * share (a t) ((ω₀ t).1 j) (ω₀ t).2.1) +
        (1 - r t) * ((a t - M.k j) * share (a t) ((ω₁ t).1 j) (ω₁ t).2.1)) :
    (M.view own hown j).IsOptimal ((switches r).map (mix ω₀ ω₁)) β (PricingRule.timed a ha) := by
  have hf : Measurable (mix ω₀ ω₁) := measurable_mix
  rw [View.isOptimal_map_iff (hf := hf) hβ0 hβ1]
  set V := (M.view (X := X) own hown j).comap _ hf with hV
  -- profits in the two cases
  let f : ℕ → ℝ → Bool → ℝ := fun t y c ↦ (y - M.k j) *
    share y ((bif c then ω₀ t else ω₁ t).1 j) (bif c then ω₀ t else ω₁ t).2.1
  have hprof : ∀ t y b, V.profit t y b = f t y (b t) := fun t y b ↦ rfl
  refine View.isOptimal_of_fibers hβ0 hβ1 (fun t ↦ pre t)
    (fun t κ ↦ measurable_pre t (measurableSet_singleton κ)) ?_ ?_
  · intro ψ t b b' h
    rw [hV, View.comap_hist, View.comap_hist]
    refine Market.view_hist_congr ψ fun s hs ↦ ?_
    simp only [mix, pre_eq_iff.1 h s hs]
  · intro t b₀ y hy
    rw [PricingRule.timed_apply, View.length_hist]
    have hint : ∀ y, ∫ b in pre t ⁻¹' {pre t b₀}, V.profit t y b ∂switches r =
        (switches r).real (pre t ⁻¹' {pre t b₀}) * (r t * f t y true + (1 - r t) * f t y false) :=
      fun y ↦ (integral_congr_ae (Eventually.of_forall (hprof t y))).trans
        (setIntegral_switches t b₀ (f t y))
    rw [hint, hint]
    exact mul_le_mul_of_nonneg_left (hbest t y hy) measureReal_nonneg

/-- **Probabilities that make a path of asks optimal.** Suppose that in every period `t`, exactly
the asks up to `m t` sell in the conditions `ω₀ t`. A firm expects these conditions with probability
`stay k (a t) (m t)`, and otherwise that exactly the asks up to `a t` sell, independently across
periods. Then it is optimal to ask `a t` in period `t`, for every discount factor. -/
theorem isOptimal_mix_timed {own : ℝ × ℝ → Y} {hown : Measurable own} [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [Finite J] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ω₀ ω₁ : ℕ → M.Cond j X} {a m : ℕ → ℝ} (ha : ∀ t, a t ∈ (M.good j).A) (hka : ∀ t, M.k j < a t)
    (hkm : ∀ t, M.k j < m t)
    (h0 : ∀ t y, share y ((ω₀ t).1 j) (ω₀ t).2.1 = if y ≤ m t then 1 else 0)
    (h1 : ∀ t y, share y ((ω₁ t).1 j) (ω₁ t).2.1 = if y ≤ a t then 1 else 0) :
    (M.view own hown j).IsOptimal
      ((switches fun t ↦ stay (M.k j) (a t) (m t)).map (mix ω₀ ω₁)) β (PricingRule.timed a ha) := by
  refine isOptimal_switches hβ0 hβ1 ha fun t y hy ↦ ?_
  have h2 := hazard_best (hka t) (hkm t) (s := fun y ↦ if y ≤ m t then 1 else 0)
    (fun y ↦ by split_ifs <;> norm_num)
    (fun y h ↦ ite_eq_left h) (fun y h ↦ ite_eq_right (not_le.2 h)) (y := y) hy.1
  rw [coe_stay (hka t) (hkm t), h0, h0, h1, h1]
  linarith

end Firm

/-! ### Proposition 1 -/

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ) {X : J → Type*} {Y : Type*}
  [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]

/-- In period `t`, a firm of good `j` that asks the marginal value would sell its whole unit, and
all asks exceed costs by at least `κ`. -/
structure Sustainable (θ : ℕ → Θ) (a : ℕ → M.Asks) : Prop where
  margin : ∀ t j i, M.k j + M.κ ≤ a t j i
  sells : ∀ t j, E.σ j (E.m j (a t).posted (θ t)) (a t).posted (θ t) = 1

variable {E} {θ : ℕ → Θ} {a : ℕ → M.Asks}

lemma Sustainable.mem (h : E.Sustainable θ a) (t : ℕ) (j : J) (i : Firm) :
    a t j i ∈ Icc (M.k j + M.κ) (M.abar j) := ⟨h.margin t j i, ((a t j).mem i).2⟩

lemma Sustainable.lt (h : E.Sustainable θ a) (t : ℕ) (j : J) (i : Firm) : M.k j < a t j i := by
  have := h.margin t j i; have := M.κ_pos; linarith

lemma lt_m (P : ∀ j, PostedPrice (M.good j)) (θ : Θ) (j : J) : M.k j < E.m j P θ := by
  have h : M.k j + M.κ ≤ E.m j P θ :=
    margin_le_marginalValue (P j) (E.v j P θ)
  have := M.κ_pos; linarith

/-- Exactly the asks up to the marginal value sell. -/
lemma Sustainable.share_eq (h : E.Sustainable θ a) (t : ℕ) (j : J) (y : ℝ) :
    share y ((a t).posted j) (E.v j (a t).posted (θ t)) =
      if y ≤ E.m j (a t).posted (θ t) then 1 else 0 := by
  rcases lt_trichotomy y (E.m j (a t).posted (θ t)) with h1 | h1 | h1
  · rw [ite_eq_left h1.le]; exact share_of_lt h1
  · rw [ite_eq_left h1.le, h1]; exact h.sells t j
  · rw [ite_eq_right (not_le.2 h1)]; exact share_of_gt h1

/-- The probabilities with which a firm expects the actual market conditions. -/
def pathStay (E : Economy M Θ) (θ : ℕ → Θ) (a : ℕ → M.Asks) (j : J) (i : Firm) (t : ℕ) :
    unitInterval := stay (M.k j) (a t j i) (E.m j (a t).posted (θ t))

/-- The belief of firm `i` of good `j` in the proof of Proposition 1: in every period,
independently, it expects either the actual market conditions or that the marginal value is its
ask. -/
def pathBelief (h : E.Sustainable θ a) (sig : ∀ j, M.Asks → Θ → X j) (j : J) (i : Firm) :
    Measure (ℕ → M.Cond j (X j)) :=
  (switches (E.pathStay θ a j i)).map (mix (E.truth j (sig j) a θ) fun t ↦
    clearAt (E.truth j (sig j) a θ t) (a t j i) (h.mem t j i))

/-- The rules that follow the asks `a` by date. -/
def pathRules (a : ℕ → M.Asks) (j : J) (i : Firm) : PricingRule (M.good j) (M.Obs (X j) Y) :=
  PricingRule.timed (fun t ↦ a t j i) fun t ↦ (a t j).mem i

variable (sig : ∀ j, M.Asks → Θ → X j)

instance (h : E.Sustainable θ a) (j : J) (i : Firm) : IsProbabilityMeasure (pathBelief h sig j i) :=
  (Measure.isProbabilityMeasure_map_iff measurable_mix.aemeasurable).2 inferInstance

lemma follows_pathRules (own : ℝ × ℝ → Y) (hown : Measurable own) :
    E.Follows own hown sig (pathRules a) ⊤ a θ := fun t j ↦ Eventually.of_forall fun i ↦ by
  rw [pathRules, PricingRule.timed_apply, View.length_hist]

variable [Finite J] [∀ j, MeasurableSingletonClass (X j)]

/-- A firm gives the actual market conditions of the first `T` periods at least the product of the
probabilities `1 - hazard`. -/
lemma prod_le_pathBelief (h : E.Sustainable θ a) (j : J) (i : Firm) (T : ℕ) :
    ∏ t ∈ Finset.range T, (1 - hazard (M.k j) (a t j i) (E.m j (a t).posted (θ t))) ≤
      (pathBelief h sig j i).real {ω | ∀ t < T, ω t = E.truth j (sig j) a θ t} := by
  have hm : MeasurableSet {ω : ℕ → M.Cond j (X j) | ∀ t < T, ω t = E.truth j (sig j) a θ t} := by
    have : {ω : ℕ → M.Cond j (X j) | ∀ t < T, ω t = E.truth j (sig j) a θ t} =
        ⋂ t, ⋂ _ : t < T, {ω | ω t = E.truth j (sig j) a θ t} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurable_pi_apply t (measurableSet_singleton _)
  rw [pathBelief, map_measureReal_apply measurable_mix hm]
  calc _ = ∏ t ∈ Finset.range T, (E.pathStay θ a j i t : ℝ) :=
        Finset.prod_congr rfl fun t _ ↦ (coe_stay (h.lt t j i) (lt_m _ _ j)).symm
    _ = _ := (switches_prefix T).symm
    _ ≤ _ := by
        refine measureReal_mono fun b hb ↦ ?_
        exact fun t ht ↦ mix_of_true (hb t ht)

/-- The actual market conditions of any finite number of periods have positive probability. -/
lemma pathBelief_prefix_ne_zero (h : E.Sustainable θ a) (j : J) (i : Firm) (T : ℕ) :
    pathBelief h sig j i {ω | ∀ t < T, ω t = E.truth j (sig j) a θ t} ≠ 0 := by
  refine (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (lt_of_lt_of_le ?_
    (prod_le_pathBelief sig h j i T)).ne'
  exact Finset.prod_pos fun t _ ↦ sub_pos.2 (hazard_mem (h.lt t j i) (lt_m _ _ j)).2

/-- It is optimal to follow the asks by date, for every discount factor. -/
theorem isOptimal_pathRules [MeasurableSingletonClass Y] {own : ℝ × ℝ → Y} {hown : Measurable own}
    (h : E.Sustainable θ a) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : J) (i : Firm) :
    (M.view own hown j).IsOptimal (pathBelief h sig j i) β (pathRules a j i) :=
  isOptimal_mix_timed hβ0 hβ1 (fun t ↦ (a t j).mem i) (fun t ↦ h.lt t j i) (fun _ ↦ lt_m _ _ j)
    (fun t y ↦ h.share_eq t j y) fun _ y ↦ share_clearAt _ _ y

/-- **Proposition 1.** Fix any sequence of economies `θ` and any asks `a` that exceed costs by at
least `κ` and are such that an ask at marginal value sells in full in every market at every date.
One can construct beliefs, which do not depend on the discount factor, for which it is
optimal to follow these asks by date for *every* discount factor. The actual market conditions of
any finite number of periods have positive probability. If the asks of a firm differ from the
marginal value in only finitely many periods, the whole path has positive probability.

Along with posted prices, sellers may observe any measurable function `own` of their own sales and
turnaways and any extra signal `sig` allowed by the model. This includes (C). -/
theorem exists_belief_path [MeasurableSingletonClass Y] (own : ℝ × ℝ → Y) (hown : Measurable own)
    (h : E.Sustainable θ a) : ∃ (Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j)))
      (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)),
      (∀ j i, IsProbabilityMeasure (Q j i)) ∧ E.Follows own hown sig φ ⊤ a θ ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) ∧
      (∀ j i T, Q j i {ω | ∀ t < T, ω t = E.truth j (sig j) a θ t} ≠ 0) ∧
      ∀ j i, {t | a t j i ≠ E.m j (a t).posted (θ t)}.Finite →
        Q j i {E.truth j (sig j) a θ} ≠ 0 := by
  refine ⟨pathBelief h sig, pathRules a, fun j i ↦ inferInstance, follows_pathRules sig own hown,
    fun β hβ0 hβ1 j i ↦ isOptimal_pathRules sig h hβ0 hβ1 j i, pathBelief_prefix_ne_zero sig h,
    fun j i hfin ↦ ?_⟩
  · rw [pathBelief, Measure.map_apply measurable_mix (measurableSet_singleton _)]
    have h1 : ({fun _ ↦ true} : Set (ℕ → Bool)) ⊆ mix (E.truth j (sig j) a θ) (fun t ↦
        clearAt (E.truth j (sig j) a θ t) (a t j i) (h.mem t j i)) ⁻¹' {E.truth j (sig j) a θ} := by
      rintro b rfl
      exact funext fun t ↦ mix_of_true rfl
    refine fun h2 ↦ switches_always (r := E.pathStay θ a j i)
      (fun t ↦ stay_pos (h.lt t j i) (lt_m _ _ j)) (hfin.subset fun t ht ha ↦ ht ?_)
      (measure_mono_null h1 h2)
    refine Subtype.ext ?_
    rw [pathStay, coe_stay (h.lt t j i) (lt_m _ _ j), ha, hazard_self, sub_zero]; rfl

/-! ### Uniform prices -/

omit [Finite J] in
/-- Uniform prices are sustainable if they exceed costs by at least `κ` and no good is in excess
supply in any period. -/
lemma sustainable_uniform {p : ℕ → J → ℝ} (hp : ∀ t, p t ∈ M.A)
    (h1 : ∀ t j, M.k j + M.κ ≤ p t j) (h2 : ∀ t j, p t j ≤ E.cu (p t) (θ t) j) :
    E.Sustainable θ fun t ↦ M.constAsks (p t) (hp t) where
  margin t j _ := h1 t j
  sells t j := by
    have h3 := E.uniform_sold (hp t) ((E.Z_nonneg_iff (hp t)).2 (h2 t j))
    rw [Market.posted_constAsks, h3.2.1]
    exact (share_of_sales_eq_one _ _ h3.1).trans (ite_eq_left le_rfl)

omit [Finite J] in
/-- What a firm sees under (C) at uniform prices without excess supply: it can tell the actual
conditions from the alternative if and only if there is a shortage. -/
lemma see_clearAt_iff {X : Type*} [MeasurableSpace X] {p : J → ℝ} (hp : p ∈ M.A) {η : Θ} {j : J}
    (h1 : M.k j + M.κ ≤ p j) (h2 : p j ≤ E.cu p η j) {t : ℕ} {x : X} {ω ω' : ℕ → M.Cond j X}
    (hω : ω t = (M.uni p, E.v j (M.uni p) η, x))
    (hω' : ω' t = clearAt (ω t) (p j) ⟨h1, (hp j).2⟩) :
    (M.view ownC measurable_ownC j).see t (p j) ω' =
      (M.view ownC measurable_ownC j).see t (p j) ω ↔ p j = E.cu p η j := by
  have hZ := (E.Z_nonneg_iff hp).2 h2
  obtain ⟨h3, h4⟩ := E.uniform_outcome hp η j
  rw [min_eq_right hZ, add_zero] at h3
  rw [max_eq_left hZ] at h4
  have h5 : (DemandCurve.linear (g := M.good j) (p j) M.b ⟨h1, (hp j).2⟩
      ⟨le_rfl, M.b_le_B⟩).clearing = p j := DemandCurve.linear_one
  have h6 : (clearAt (ω t) (p j) ⟨h1, (hp j).2⟩).1 = M.uni p := by
    classical
    funext i
    simp only [clearAt, hω]
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self, Market.uni_apply (hp i)]
    · rw [Function.update_of_ne hi]
  have h7 : share (p j) (M.uni p j) (ω' t).2.1 = 1 := by
    have := share_clearAt (ω t) ⟨h1, (hp j).2⟩ (p j)
    rwa [h6, ite_eq_left le_rfl, ← hω'] at this
  have h8 : turnedAway (p j) (M.uni p j) (ω' t).2.1 = 0 := by
    rw [hω', Market.uni_apply (hp j)]
    refine (turnedAway_uniform _ (hp j)).trans (max_eq_right (sub_nonpos.2 (le_of_eq ?_)))
    exact (demand_eq_one_iff _ (hp j)).2 h5
  have h9 : (ω' t).1 = M.uni p := by rw [hω', h6]
  have h10 : (ω' t).2.2 = x := by rw [hω']; simp [clearAt, hω]
  have h11 : share (p j) (M.uni p j) (E.v j (M.uni p) η) = 1 := h3
  have h12 : turnedAway (p j) (M.uni p j) (E.v j (M.uni p) η) = E.Z j p η := h4
  simp only [Market.view, h9, h10, h7, h8, hω, h11, h12, ownC, id, Prod.mk.injEq, true_and]
  rw [eq_comm, E.Z_eq_zero_iff hp, eq_comm]

omit [Finite J] [∀ j, MeasurableSingletonClass (X j)] in
/-- A firm that follows given asks by date has seen the same in two states if and only if it saw the
same in each period. -/
lemma _root_.PostedPrices.View.hist_timed_eq_iff {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Obs] {V : View g Ω Obs} {a : ℕ → ℝ} (ha : ∀ t, a t ∈ g.A) {ω ω' : Ω} {T : ℕ} :
    V.hist (PricingRule.timed a ha) ω T = V.hist (PricingRule.timed a ha) ω' T ↔
      ∀ t < T, V.see t (a t) ω = V.see t (a t) ω' := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [View.hist_succ, View.hist_succ]
    simp only [PricingRule.timed_apply, View.length_hist, List.cons.injEq, Prod.mk.injEq, true_and]
    rw [ih]
    exact ⟨fun h t ht ↦ (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (h.2 t) fun h' ↦ h' ▸ h.1,
      fun h ↦ ⟨h T T.lt_succ_self, fun t ht ↦ h t (ht.trans T.lt_succ_self)⟩⟩

section Uniform

variable {p : ℕ → J → ℝ} (hp : ∀ t, p t ∈ M.A) (h1 : ∀ t j, M.k j + M.κ ≤ p t j)
  (h2 : ∀ t j, p t j ≤ E.cu (p t) (θ t) j)

/-- The probability that a firm gives to what it sees before period `T`, at uniform prices without
excess supply, is `∏_{t < T} (p_t - k) / (c_t - k)`. -/
lemma pathBelief_event (j : J) (i : Firm) (T : ℕ) :
    (pathBelief (sustainable_uniform hp h1 h2) sig j i).real
      ((M.view ownC measurable_ownC j).event (pathRules (fun t ↦ M.constAsks (p t) (hp t)) j i)
        ((M.view ownC measurable_ownC j).hist (pathRules (fun t ↦ M.constAsks (p t) (hp t)) j i)
          (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) T)) =
      ∏ t ∈ Finset.range T, (p t j - M.k j) / (E.cu (p t) (θ t) j - M.k j) := by
  set a : ℕ → M.Asks := fun t ↦ M.constAsks (p t) (hp t) with ha
  have h := sustainable_uniform (E := E) hp h1 h2
  have hm : ∀ t, E.m j (a t).posted (θ t) = E.cu (p t) (θ t) j := fun t ↦ by
    rw [ha, Market.posted_constAsks]
    exact (E.uniform_sold (hp t) ((E.Z_nonneg_iff (hp t)).2 (h2 t j))).2.1
  have hstay : ∀ t, (E.pathStay θ a j i t : ℝ) =
      (p t j - M.k j) / (E.cu (p t) (θ t) j - M.k j) := fun t ↦ by
    have h3 : M.k j < p t j := h.lt t j i
    have h4 : a t j i = p t j := rfl
    rw [pathStay, h4, coe_stay h3 (lt_m _ _ j), hm]
    exact one_sub_hazard h3 (h2 t j)
  classical
  rw [pathBelief, map_measureReal_apply measurable_mix (View.measurableSet_event _ _)]
  have h3 : mix (E.truth j (sig j) a θ) (fun t ↦
        clearAt (E.truth j (sig j) a θ t) (a t j i) (h.mem t j i)) ⁻¹'
        (M.view ownC measurable_ownC j).event (pathRules a j i)
          ((M.view ownC measurable_ownC j).hist (pathRules a j i) (E.truth j (sig j) a θ) T) =
      {b | ∀ t ∈ Finset.range T,
        b t ∈ (if p t j = E.cu (p t) (θ t) j then univ else {true} : Set Bool)} := by
    ext b
    simp only [mem_preimage, View.event_eq, mem_ofPred_eq, View.length_hist, pathRules,
      View.hist_timed_eq_iff, Finset.mem_range]
    refine forall₂_congr fun t _ ↦ ?_
    have hω : E.truth j (sig j) a θ t =
        (M.uni (p t), E.v j (M.uni (p t)) (θ t), sig j (a t) (θ t)) := by
      change ((a t).posted, E.v j (a t).posted (θ t), sig j (a t) (θ t)) = _
      rw [ha, Market.posted_constAsks]
    cases hb : b t
    · have h4 := see_clearAt_iff (E := E) (hp t) (h1 t j) (h2 t j) hω
        (ω' := mix (E.truth j (sig j) a θ) (fun t ↦
          clearAt (E.truth j (sig j) a θ t) (a t j i) (h.mem t j i)) b) (mix_of_false hb)
      refine h4.trans ?_
      split_ifs with h5 <;> simp [h5]
    · refine iff_of_true ?_ (by split_ifs <;> simp)
      have h4 := mix_of_true (u := E.truth j (sig j) a θ) (w := fun t ↦
          clearAt (E.truth j (sig j) a θ t) (a t j i) (h.mem t j i)) hb
      simp only [Market.view, h4]
  rw [h3, switches_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← hstay]
  split_ifs with h5
  · have h6 : 0 < p t j - M.k j := sub_pos.2 (h.lt t j i)
    rw [probReal_univ, hstay, ← h5, div_self h6.ne']
  · exact bernoulliMeasure_true

include h1 h2 in
omit [Finite J] [∀ j, MeasurableSingletonClass (X j)] in
private lemma gaps_pos (t : ℕ) (j : J) :
    0 < p t j - M.k j ∧ 0 < E.cu (p t) (θ t) j - M.k j := by
  have := h1 t j; have := h2 t j; have := M.κ_pos
  constructor <;> linarith

/-- **Equation (17)**, first part: a firm gives the probability `(c_t - p_t) / (c_t - k)` to seeing
something other than what it sees in period `t`. -/
theorem doubt_pathBelief (j : J) (i : Firm) (t : ℕ) :
    (M.view ownC measurable_ownC j).doubt (pathBelief (sustainable_uniform hp h1 h2) sig j i)
      (pathRules (fun t ↦ M.constAsks (p t) (hp t)) j i)
      (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) t =
        (E.cu (p t) (θ t) j - p t j) / (E.cu (p t) (θ t) j - M.k j) := by
  have h3 := View.measureReal_event_succ (V := M.view ownC measurable_ownC j)
    (pathBelief (sustainable_uniform hp h1 h2) sig j i)
    (pathRules (fun t ↦ M.constAsks (p t) (hp t)) j i)
    (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) t
  rw [pathBelief_event sig hp h1 h2 j i, pathBelief_event sig hp h1 h2 j i,
    Finset.prod_range_succ] at h3
  have h4 : 0 < ∏ t ∈ Finset.range t, (p t j - M.k j) / (E.cu (p t) (θ t) j - M.k j) :=
    Finset.prod_pos fun t _ ↦ div_pos (gaps_pos h1 h2 t j).1 (gaps_pos h1 h2 t j).2
  have h5 := mul_left_cancel₀ h4.ne' h3
  have h6 := (gaps_pos h1 h2 t j).2
  rw [eq_div_iff h6.ne']
  rw [div_eq_iff h6.ne'] at h5
  linarith

/-- **Equation (17)**, second part: the surprise of a firm before period `T` is
`∑_{t < T} ln ((c_t - k) / (p_t - k))`. -/
theorem surprise_pathBelief (j : J) (i : Firm) (T : ℕ) :
    (M.view ownC measurable_ownC j).surprise (pathBelief (sustainable_uniform hp h1 h2) sig j i)
      (pathRules (fun t ↦ M.constAsks (p t) (hp t)) j i)
      (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) T =
        ENNReal.ofReal (∑ t ∈ Finset.range T,
          Real.log ((E.cu (p t) (θ t) j - M.k j) / (p t j - M.k j))) := by
  have h3 := fun t ↦ div_pos (gaps_pos h1 h2 t j).1 (gaps_pos h1 h2 t j).2
  have h4 : 0 < ∏ t ∈ Finset.range T, (p t j - M.k j) / (E.cu (p t) (θ t) j - M.k j) :=
    Finset.prod_pos fun t _ ↦ h3 t
  have h5 := pathBelief_event sig hp h1 h2 j i T
  simp only [View.surprise_eq]
  rw [ite_eq_right, h5, one_div, Real.log_inv, Real.log_prod fun t _ ↦ (h3 t).ne',
    ← Finset.sum_neg_distrib]
  · congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Real.log_inv, inv_div]
  · intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h5
    exact h4.ne h5

end Uniform

/-- **Proposition 1**, uniform prices. Let prices `p t` be uniform, exceed costs by at least `κ`,
and be at most the clearing prices `c_j(p t, θ t)`. Under (C), there are beliefs, which do not
depend on the discount factor, for which it is optimal to follow these prices by date for *every*
discount factor. The actual market conditions of any finite number of periods have positive
probability. The doubts and the surprise of firms are given by equation (17). -/
theorem exists_belief_uniform_path {p : ℕ → J → ℝ} (hp : ∀ t, p t ∈ M.A)
    (h1 : ∀ t j, M.k j + M.κ ≤ p t j) (h2 : ∀ t j, p t j ≤ E.cu (p t) (θ t) j) :
    ∃ (Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j)))
      (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))),
      (∀ j i, IsProbabilityMeasure (Q j i)) ∧
      E.Follows ownC measurable_ownC sig φ ⊤ (fun t ↦ M.constAsks (p t) (hp t)) θ ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) ∧
      (∀ j i T, Q j i {ω | ∀ t < T,
        ω t = E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ t} ≠ 0) ∧
      (∀ j i t, (M.view ownC measurable_ownC j).doubt (Q j i) (φ j i)
        (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) t =
          (E.cu (p t) (θ t) j - p t j) / (E.cu (p t) (θ t) j - M.k j)) ∧
      ∀ j i T, (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
        (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) T =
          ENNReal.ofReal (∑ t ∈ Finset.range T,
            Real.log ((E.cu (p t) (θ t) j - M.k j) / (p t j - M.k j))) := by
  have h := sustainable_uniform (E := E) hp h1 h2
  exact ⟨pathBelief h sig, pathRules _, fun j i ↦ inferInstance,
    follows_pathRules sig ownC measurable_ownC,
    fun β hβ0 hβ1 j i ↦ isOptimal_pathRules sig h hβ0 hβ1 j i, pathBelief_prefix_ne_zero sig h,
    doubt_pathBelief sig hp h1 h2, surprise_pathBelief sig hp h1 h2⟩

/-- **Any price vector below clearing prices can persist for ever.** Let the uniform prices `p`
exceed costs by at least `κ` and be at most the clearing prices in every period. Then there are
beliefs for which it is optimal to ask `p` for ever, for every discount factor, even if firms see
the volume of turnaways. The prices `k_j + κ` always qualify. -/
theorem exists_belief_constant {p : J → ℝ} (hp : p ∈ M.A) (h1 : ∀ j, M.k j + M.κ ≤ p j)
    (h2 : ∀ t j, p j ≤ E.cu p (θ t) j) :
    ∃ (Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))), (∀ j i, IsProbabilityMeasure (Q j i)) ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β
        (PricingRule.const (p j) (hp j))) ∧
      ∀ j i T, Q j i {ω | ∀ t < T, ω t = E.truth j (sig j) (fun _ ↦ M.constAsks p hp) θ t} ≠ 0 := by
  have h := sustainable_uniform (E := E) (θ := θ) (fun _ ↦ hp) (fun _ ↦ h1) h2
  exact ⟨pathBelief h sig, fun j i ↦ inferInstance,
    fun β hβ0 hβ1 j i ↦ isOptimal_pathRules sig h hβ0 hβ1 j i, pathBelief_prefix_ne_zero sig h⟩

omit [Finite J] in
/-- The lowest prices `k_j + κ` are never above clearing prices. -/
lemma margin_mem_and_le (E : Economy M Θ) :
    (fun j ↦ M.k j + M.κ) ∈ M.A ∧ ∀ η j, M.k j + M.κ ≤ E.cu (fun j ↦ M.k j + M.κ) η j :=
  ⟨fun j ↦ ⟨le_add_of_nonneg_right M.κ_pos.le, M.le_abar j⟩, fun η j ↦ E.margin_le_c j _ η⟩

/-! ### The size of surprise -/

/-- After Proposition 1: each summand of the surprise in equation (17) is at least `(c - p) / V` and
at most `(c - p) / κ`. So the bound in Theorem 3 is of the right order, even in a fixed economy. -/
theorem _root_.PostedPrices.log_ratio_bounds {k κ V p c : ℝ} (hκ : 0 < κ) (hp : k + κ ≤ p)
    (hpc : p ≤ c) (hc : c - k ≤ V) : (c - p) / V ≤ Real.log ((c - k) / (p - k)) ∧
      Real.log ((c - k) / (p - k)) ≤ (c - p) / κ := by
  have h1 : 0 < p - k := by linarith
  have h2 : 0 < c - k := by linarith
  constructor
  · calc (c - p) / V ≤ (c - p) / (c - k) := div_le_div_of_nonneg_left (sub_nonneg.2 hpc) h2 hc
      _ = 1 - ((c - k) / (p - k))⁻¹ := by rw [inv_div]; field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  · calc Real.log ((c - k) / (p - k)) ≤ (c - k) / (p - k) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos h2 h1)
      _ = (c - p) / (p - k) := by field_simp; ring
      _ ≤ (c - p) / κ := by gcongr; linarith

omit [Finite J] in
/-- At uniform prices that are at most clearing prices, the surprise in equation (17) is of the
order of the pricing errors: `κ ∑_j S_j^T ≤ ∑_{t < T} Γ(p^t, θ_t) ≤ V ∑_j S_j^T` if no firm can earn
more than `V`. -/
theorem surprise_order [Fintype J] {p : ℕ → J → ℝ} (hp : ∀ t, p t ∈ M.A)
    (h1 : ∀ t j, M.k j + M.κ ≤ p t j) (h2 : ∀ t j, p t j ≤ E.cu (p t) (θ t) j) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (T : ℕ) :
    M.κ * ∑ j, ∑ t ∈ Finset.range T,
        Real.log ((E.cu (p t) (θ t) j - M.k j) / (p t j - M.k j)) ≤
      ∑ t ∈ Finset.range T, E.Γ (M.uni (p t)) (θ t) ∧
    ∑ t ∈ Finset.range T, E.Γ (M.uni (p t)) (θ t) ≤ V * ∑ j, ∑ t ∈ Finset.range T,
        Real.log ((E.cu (p t) (θ t) j - M.k j) / (p t j - M.k j)) := by
  have hΓ : ∀ t, E.Γ (M.uni (p t)) (θ t) = ∑ j, (E.cu (p t) (θ t) j - p t j) := fun t ↦ by
    rw [E.Γ_uni (hp t)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h2 t j))]
  have hb : ∀ t j, (E.cu (p t) (θ t) j - p t j) / V ≤ _ ∧ _ := fun t j ↦
    log_ratio_bounds M.κ_pos (h1 t j) (h2 t j) (V := V) (by
      have h3 : E.cu (p t) (θ t) j ≤ M.abar j := (E.v j (M.uni (p t)) (θ t)).one_mem.2
      have h4 : M.abar j - M.k j ≤ V := hV j
      linarith)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hΓ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm]; exact (le_div_iff₀ M.κ_pos).1 (hb t j).2
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hΓ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hV0 : 0 < V := (M.good j).V_pos.trans_le (hV j)
    rw [mul_comm V]; exact (div_le_iff₀ hV0).1 (hb t j).1

end Economy

end PostedPrices
