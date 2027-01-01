/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import CompetitiveEquilibriumStability.Recovery.RegularMeanMarket
public import CompetitiveEquilibriumStability.DiffusePriors.Digits
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure

/-!
# Persistent errors with a diffuse prior: Proposition 2

There are two goods with `k_j = 0`, `A_j = [0,2]` and `b = B = κ = 1`. The sellers of the second
good learn the parameter in the first period and then choose between two prices that clear their
market. They use the binary digits of the parameter to do so. The sellers of the first good see each
digit only after they have chosen their own asks. They cannot predict the next one, and their price
is too low half the time.

The economies are indexed by a type `S` with a parameter `val s ∈ [0,1)`. For part (i), the
parameter is uniform on `(0,1)`. For part (ii), it is `L / (N + 1)`, where `L` is uniform on
`{0, …, N}`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace TwoGoods

/-- The market with two goods, asks in `[0,2]`, `k_j = 0` and `b = B = κ = 1`. -/
abbrev market : Market (Fin 2) := unitMarket (Fin 2) 2 one_le_two

/-- The excess of the price of the second good over `3/2`. -/
def excess (z : ℝ) : ℝ := max (z - 3 / 2) 0

/-- The clearing prices as a function of mean asks and the parameter `u`:
`c₁ = 1 + 2 h²` and `c₂ = w + u (3/2 - w) (2 - w) - (p₁ - 1)² h²`, where `w = max {1, p₂}` and
`h = (w - 3/2)₊`. If the parameter is zero, `c₂ = 1`. -/
def clear (p : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![1 + 2 * excess (max 1 (p 1)) ^ 2,
    if u = 0 then 1 else max 1 (p 1) + u * (3 / 2 - max 1 (p 1)) * (2 - max 1 (p 1)) -
      (p 0 - 1) ^ 2 * excess (max 1 (p 1)) ^ 2]

lemma mem_A {p : Fin 2 → ℝ} : p ∈ market.A ↔ (0 ≤ p 0 ∧ p 0 ≤ 2) ∧ (0 ≤ p 1 ∧ p 1 ≤ 2) := by
  rw [Market.mem_A, Fin.forall_fin_two]; rfl

variable {S : Type*} (val : S → ℝ)

/-- What we assume about the parameter. -/
def Unit01 : Prop := ∀ s, val s ∈ Ico (0 : ℝ) 1

variable {val}

lemma excess_of_le {z : ℝ} (h : z ≤ 3 / 2) : excess z = 0 := max_eq_right (by linarith)

lemma excess_of_ge {z : ℝ} (h : 3 / 2 ≤ z) : excess z = z - 3 / 2 := max_eq_left (by linarith)

lemma feasible (hval : Unit01 val) : market.Feasible fun p s ↦ clear p (val s) := by
  intro p hp s j
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := mem_A.1 hp
  obtain ⟨hu0, hu1⟩ := hval s
  change 0 + 1 ≤ _ ∧ _ ≤ (2 : ℝ)
  have hw1 : 1 ≤ max 1 (p 1) := le_max_left _ _
  have hw2 : max 1 (p 1) ≤ 2 := max_le one_le_two h1'
  set w := max 1 (p 1)
  set u := val s
  have hsq : (p 0 - 1) ^ 2 ≤ 1 := by nlinarith
  fin_cases j
  · simp only [clear, Fin.zero_eta, Matrix.cons_val_zero]
    rcases le_total w (3 / 2) with h | h
    · rw [excess_of_le h]; norm_num
    · rw [excess_of_ge h]; constructor <;> nlinarith
  · simp only [clear, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    split_ifs with hu
    · norm_num
    · rcases le_total w (3 / 2) with h | h
      · rw [excess_of_le h]
        have e1 : 0 ≤ u * ((3 / 2 - w) * (2 - w)) :=
          mul_nonneg hu0 (mul_nonneg (by linarith) (by linarith))
        have e2 : u * ((3 / 2 - w) * (2 - w)) ≤ (3 / 2 - w) * (2 - w) :=
          mul_le_of_le_one_left (mul_nonneg (by linarith) (by linarith)) hu1.le
        constructor <;> nlinarith
      · rw [excess_of_ge h]
        have e1 : 0 ≤ (w - 3 / 2) * (2 - w) := mul_nonneg (by linarith) (by linarith)
        have e2 : u * ((w - 3 / 2) * (2 - w)) ≤ (w - 3 / 2) * (2 - w) :=
          mul_le_of_le_one_left e1 hu1.le
        have e3 : 0 ≤ u * ((w - 3 / 2) * (2 - w)) := mul_nonneg hu0 e1
        have e4 : (p 0 - 1) ^ 2 * (w - 3 / 2) ^ 2 ≤ (w - 3 / 2) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hsq
        have e5 : 0 ≤ (p 0 - 1) ^ 2 * (w - 3 / 2) ^ 2 := by positivity
        constructor <;> nlinarith

/-- The economies of the example. -/
def economy (hval : Unit01 val) : Economy market S := meanEconomy market _ (feasible hval)

variable {hval : Unit01 val}

lemma cu_eq {p : Fin 2 → ℝ} (hp : p ∈ market.A) (s : S) :
    (economy hval).cu p s = clear p (val s) := cu_meanEconomy hp s

/-! ### Competitive equilibria -/

lemma clear_fixed {p : Fin 2 → ℝ} (hp : p ∈ market.A) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    clear p u = p ↔ p = if u = 0 then ![1, 1] else ![1, 3 / 2] := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := mem_A.1 hp
  have hext : ∀ q p : Fin 2 → ℝ, q = p ↔ q 0 = p 0 ∧ q 1 = p 1 := fun q p ↦ by
    rw [funext_iff, Fin.forall_fin_two]
  constructor
  · intro h
    obtain ⟨e0, e1⟩ := (hext _ _).1 h
    simp only [clear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    split_ifs at e1 ⊢ with hu0
    · refine ((hext _ _).2 ⟨?_, ?_⟩).symm
      · simp only [Matrix.cons_val_zero]
        rw [← e1, max_self, excess_of_le (by norm_num)] at e0
        linarith
      · simpa using e1
    · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      -- the price of the second good is at least one
      have hp1 : 1 ≤ p 1 := by
        by_contra hcon
        rw [max_eq_left (not_le.1 hcon).le, excess_of_le (by norm_num)] at e1
        nlinarith
      rw [max_eq_right hp1] at e0 e1
      have key : p 1 = 3 / 2 := by
        rcases lt_trichotomy (p 1) (3 / 2) with h | h | h
        · rw [excess_of_le h.le] at e1
          have : 0 < u * ((3 / 2 - p 1) * (2 - p 1)) :=
            mul_pos hupos (mul_pos (by linarith) (by linarith))
          nlinarith
        · exact h
        · rw [excess_of_ge h.le] at e0 e1
          have a1 : 0 ≤ u * ((p 1 - 3 / 2) * (2 - p 1)) :=
            mul_nonneg hu.1 (mul_nonneg (by linarith) (by linarith))
          have a2 : 0 < (p 0 - 1) ^ 2 * (p 1 - 3 / 2) ^ 2 := by
            have : p 0 - 1 = 2 * (p 1 - 3 / 2) ^ 2 := by linarith
            rw [this]
            have : 0 < p 1 - 3 / 2 := by linarith
            positivity
          nlinarith
      refine ((hext _ _).2 ⟨?_, ?_⟩).symm
      · simp only [Matrix.cons_val_zero]
        rw [key, excess_of_le le_rfl] at e0; linarith
      · simpa using key.symm
  · rintro rfl
    split_ifs with hu0
    · refine (hext _ _).2 ⟨?_, ?_⟩ <;>
        simp [clear, hu0, excess_of_le (show (1 : ℝ) ≤ 3 / 2 by norm_num)]
    · refine (hext _ _).2 ⟨?_, ?_⟩ <;>
        simp [clear, hu0, max_eq_right (show (1 : ℝ) ≤ 3 / 2 by norm_num), excess_of_le le_rfl]

/-- The only competitive equilibrium is `(1, 3/2)` if the parameter is positive, and `(1, 1)` if it
is zero. -/
theorem W_eq (s : S) :
    (economy hval).W s = {if val s = 0 then ![1, 1] else ![1, 3 / 2]} := by
  ext p
  unfold economy
  rw [mem_W_meanEconomy, mem_singleton_iff]
  constructor
  · rintro ⟨hp, h⟩; exact (clear_fixed hp (hval s)).1 h
  · intro h
    have hp : p ∈ market.A := by
      rw [h, mem_A]; split_ifs <;> norm_num
    exact ⟨hp, (clear_fixed hp (hval s)).2 h⟩

lemma hasDerivAt_excess_sq (z : ℝ) : HasDerivAt (fun z ↦ excess z ^ 2) (2 * excess z) z := by
  rcases lt_trichotomy z (3 / 2) with h | h | h
  · rw [excess_of_le h.le, mul_zero]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [excess_of_le (le_of_lt hy)]; norm_num
  · subst h
    rw [excess_of_le le_rfl, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    simp only [excess_of_le le_rfl, smul_eq_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h1 : (fun x : ℝ ↦ excess x ^ 2) =O[𝓝 (3 / 2)] fun x ↦ (x - 3 / 2) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      rcases le_total x (3 / 2) with hx | hx
      · rw [excess_of_le hx]; norm_num; positivity
      · rw [excess_of_ge hx]
    refine h1.trans_isLittleO ?_
    have h2 : (fun x : ℝ ↦ (x - 3 / 2) ^ 2) =o[𝓝 (3 / 2)] fun x ↦ (x - 3 / 2) ^ 1 := by
      have := (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) one_lt_two)
      exact this.comp_tendsto (by
        have : Tendsto (fun x : ℝ ↦ x - 3 / 2) (𝓝 (3 / 2)) (𝓝 (3 / 2 - 3 / 2)) :=
          (continuous_id.sub continuous_const).tendsto _
        simpa using this)
    simpa using h2
  · rw [excess_of_ge h.le]
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 3 / 2) ^ 2) (2 * (z - 3 / 2)) z := by
      convert ((hasDerivAt_id' z).sub_const (3 / 2 : ℝ)).fun_pow 2 using 1
      simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [excess_of_ge (le_of_lt hy)]

lemma continuous_excess : Continuous excess := by unfold excess; fun_prop

lemma contDiff_excess_sq : ContDiff ℝ 1 fun z ↦ excess z ^ 2 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_excess_sq z).differentiableAt, ?_⟩
  rw [show deriv (fun z ↦ excess z ^ 2) = fun z ↦ 2 * excess z from
    funext fun z ↦ (hasDerivAt_excess_sq z).deriv]
  exact continuous_const.mul continuous_excess

/-- Clearing prices are continuous in posted prices. -/
lemma continuousClearing (s : S) : (economy hval).ContinuousClearing s := by
  refine continuousClearing_meanEconomy (continuous_pi fun j ↦ ?_)
  have h1 : Continuous fun p : Fin 2 → ℝ ↦ max 1 (p 1) := continuous_const.max (continuous_apply 1)
  have he : Continuous fun p : Fin 2 → ℝ ↦ excess (max 1 (p 1)) := continuous_excess.comp h1
  revert j
  refine Fin.forall_fin_two.2 ⟨continuous_const.add ((he.pow 2).const_mul 2), ?_⟩
  change Continuous fun p : Fin 2 → ℝ ↦ if val s = 0 then 1 else _
  split_ifs
  · exact continuous_const
  · fun_prop

/-- The only competitive equilibrium is regular. -/
theorem isRegular (s : S) :
    (economy hval).IsRegular s (if val s = 0 then ![1, 1] else ![1, 3 / 2]) := by
  set p : Fin 2 → ℝ := if val s = 0 then ![1, 1] else ![1, 3 / 2] with hp
  have hpW : p ∈ (economy hval).W s := by rw [W_eq]; exact mem_singleton _
  have hfix := (mem_W_meanEconomy.1 hpW).2
  have hint : p ∈ interior market.A := by
    rw [market.A_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
    intro j _
    change p j ∈ interior (Icc (0 : ℝ) 2)
    rw [interior_Icc]
    change 0 < p j ∧ p j < 2
    rw [hp]
    fin_cases j <;> split_ifs <;> norm_num
  have hp1 : Continuous fun q : Fin 2 → ℝ ↦ q 1 := continuous_apply 1
  by_cases hu0 : val s = 0
  · -- clearing prices are constant near the equilibrium
    have hp' : p = ![1, 1] := by rw [hp, ite_eq_left hu0]
    refine meanEconomy_isRegular hint hfix (G := fun _ ↦ ![1, 1]) contDiff_const ?_ ?_
    · have h1 : ∀ᶠ q in 𝓝 p, q 1 < 3 / 2 := hp1.continuousAt.eventually_lt_const (by
        rw [hp']; norm_num)
      filter_upwards [h1] with q hq
      have : max 1 (q 1) ≤ 3 / 2 := max_le (by norm_num) hq.le
      simp [clear, hu0, excess_of_le this]
    · intro v hv
      rw [fderiv_const_apply] at hv; exact hv.symm
  · have hp' : p = ![1, 3 / 2] := by rw [hp, ite_eq_right hu0]
    set u := val s with hu
    have hupos : 0 < u := lt_of_le_of_ne (hval s).1 (Ne.symm hu0)
    set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun q ↦ ![1 + 2 * excess (q 1) ^ 2,
      q 1 + u * (3 / 2 - q 1) * (2 - q 1) - (q 0 - 1) ^ 2 * excess (q 1) ^ 2] with hG
    have e0 : ContDiff ℝ 1 fun q : Fin 2 → ℝ ↦ q 0 := by fun_prop
    have e0' : ContDiff ℝ 1 fun q : Fin 2 → ℝ ↦ q 1 := by fun_prop
    have e1 : ContDiff ℝ 1 fun q : Fin 2 → ℝ ↦ excess (q 1) ^ 2 := contDiff_excess_sq.comp e0'
    have hGc : ContDiff ℝ 1 G := by
      rw [contDiff_pi]
      intro j
      fin_cases j
      · exact contDiff_const.add (contDiff_const.mul e1)
      · exact (e0'.add ((contDiff_const.mul (contDiff_const.sub e0')).mul
          (contDiff_const.sub e0'))).sub (((e0.sub contDiff_const).pow 2).mul e1)
    refine meanEconomy_isRegular hint hfix hGc ?_ ?_
    · have h1 : ∀ᶠ q in 𝓝 p, 1 < q 1 := hp1.continuousAt.eventually_const_lt (by
        rw [hp']; norm_num)
      filter_upwards [h1] with q hq
      simp [clear, hu0, hG, max_eq_right hq.le, ← hu]
    · intro v hv
      have d1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1) (ContinuousLinearMap.proj (R := ℝ) 1) p :=
        hasFDerivAt_apply 1 p
      have d0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0) (ContinuousLinearMap.proj (R := ℝ) 0) p :=
        hasFDerivAt_apply 0 p
      have p0 : p 0 = 1 := by rw [hp']; rfl
      have p1 : p 1 = 3 / 2 := by rw [hp']; rfl
      have dh : HasFDerivAt (fun q : Fin 2 → ℝ ↦ excess (q 1) ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p := by
        have := (hasDerivAt_excess_sq (p 1)).comp_hasFDerivAt p d1
        rw [p1, excess_of_le le_rfl, mul_zero, zero_smul] at this
        exact this
      have dsq : HasFDerivAt (fun q : Fin 2 → ℝ ↦ (q 0 - 1) ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (p 0 - 1)) (p 0) := by
          convert ((hasDerivAt_id' (p 0)).sub_const (1 : ℝ)).fun_pow 2 using 1
          simp
        have := h1.comp_hasFDerivAt p d0
        rw [p0, sub_self, mul_zero, zero_smul] at this
        exact this
      have dw : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 + u * (3 / 2 - q 1) * (2 - q 1))
          ((1 - u / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p := by
        have h1 : HasDerivAt (fun z : ℝ ↦ z + u * (3 / 2 - z) * (2 - z)) (1 - u / 2) (p 1) := by
          have h2 :=
            (hasDerivAt_id' (p 1)).fun_add ((((hasDerivAt_id' (p 1)).const_sub (3 / 2)).const_mul
            u).fun_mul ((hasDerivAt_id' (p 1)).const_sub 2))
          convert h2 using 1
          rw [p1]; ring
        exact h1.comp_hasFDerivAt p d1
      have hL : HasFDerivAt G (ContinuousLinearMap.pi ![0,
          (1 - u / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]) p := by
        rw [hasFDerivAt_pi]
        intro j
        fin_cases j
        · have := (dh.const_mul 2).const_add 1
          simpa [hG] using this
        · have := dw.fun_sub (dsq.fun_mul dh)
          simpa [hG] using this
      rw [hL.fderiv] at hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 : v 1 = 0 := by
        have : u / 2 * v 1 = 0 := by
          have h3 : (1 - u / 2) * v 1 = v 1 := by simpa using h1
          linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      ext j
      fin_cases j
      · simpa using h0.symm
      · exact h2

/-! ### The plan -/

/-- The price of the second good in period `t ≥ 1` if the parameter is `u`: both `3/2` and `2` clear
this market, and `bit t u` selects one of them. If the parameter is zero, the price is one. -/
def price₂ (bit : ℕ → ℝ → ℕ) (t : ℕ) (u : ℝ) : ℝ :=
  if u = 0 then 1 else if bit t u = 1 then 2 else 3 / 2

lemma price₂_mem (bit : ℕ → ℝ → ℕ) (t : ℕ) (u : ℝ) : 1 ≤ price₂ bit t u ∧ price₂ bit t u ≤ 2 := by
  unfold price₂; split_ifs <;> norm_num

lemma measurable_price₂ {bit : ℕ → ℝ → ℕ} (hbit : ∀ t, Measurable (bit t)) (t : ℕ) :
    Measurable (price₂ bit t) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite ((hbit t) (measurableSet_singleton 1)) measurable_const measurable_const)

/-- Both prices are one in period `0`. The first price stays at one. The sellers of the second good
infer the parameter `u = 2 q` from the unmet demand `q` in period `0` and ask `price₂ bit t u` in
period `t`. -/
def plan (bit : ℕ → ℝ → ℕ) (hbit : ∀ t, Measurable (bit t)) : Plan market where
  p0 := ![1, 1]
  p0_mem := by rw [mem_A]; norm_num
  F := ![fun _ _ ↦ 1, fun t q ↦ price₂ bit t (2 * q)]
  F_mem j t q := by
    change 0 ≤ _ ∧ _ ≤ (2 : ℝ)
    fin_cases j
    · simp
    · have := price₂_mem bit t (2 * q)
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> linarith [this.1, this.2]
  measurable_F j t := by
    fin_cases j
    · exact measurable_const
    · exact (measurable_price₂ hbit t).comp (measurable_const.mul measurable_id)

variable {bit : ℕ → ℝ → ℕ} {hbit : ∀ t, Measurable (bit t)}

lemma clear_one (u : ℝ) : clear ![1, 1] u = ![1, 1 + u / 2] := by
  unfold clear
  have : (1 : ℝ) ≤ 3 / 2 := by norm_num
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, max_self,
    excess_of_le this]
  congr 1
  · norm_num
  · split_ifs with h
    · rw [h]; simp
    · congr 1; norm_num; ring

lemma clear_price₂ (t : ℕ) (u : ℝ) : clear ![1, price₂ bit t u] u =
    ![if u ≠ 0 ∧ bit t u = 1 then 3 / 2 else 1, price₂ bit t u] := by
  unfold clear
  have hw : max 1 (price₂ bit t u) = price₂ bit t u := max_eq_right (price₂_mem bit t u).1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, hw]
  by_cases h : u = 0
  · simp [h, price₂, excess_of_le (show (1 : ℝ) ≤ 3 / 2 by norm_num)]
  · by_cases h1 : bit t u = 1
    · simp only [price₂, h, h1, ite_true, ite_false, ne_eq, not_false_eq_true, and_self,
        excess_of_ge (show (3 : ℝ) / 2 ≤ 2 by norm_num)]
      norm_num
    · simp [price₂, h, h1, excess_of_le le_rfl]

lemma report_one (s : S) : (plan bit hbit).report (economy hval) 1 s = val s / 2 := by
  have hp : (![1, 1] : Fin 2 → ℝ) ∈ market.A := (plan bit hbit).p0_mem
  have h1 := q_meanEconomy (hC := feasible hval) (j := 1) hp (θ := s) (by
    rw [clear_one]
    have := (hval s).1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
  rw [clear_one] at h1
  have h2 : market.b = 1 := rfl
  rw [h2, div_one] at h1
  refine Eq.trans h1 ?_
  simp

lemma price_eq (s : S) {t : ℕ} (ht : 1 ≤ t) :
    (plan bit hbit).price (economy hval) s t = ![1, price₂ bit t (val s)] := by
  funext j
  rw [Plan.price_of_pos _ _ _ ht]
  fin_cases j
  · rfl
  · change price₂ bit t (2 * (plan bit hbit).report (economy hval) 1 s) = _
    rw [report_one]
    congr 1; ring

lemma price_zero (s : S) : (plan bit hbit).price (economy hval) s 0 = ![1, 1] :=
  Plan.price_zero _ _ s

/-- What a firm sells in period `t ≥ 1` if all others follow the plan. -/
lemma sales_eq (s : S) {t : ℕ} (ht : 1 ≤ t) (j : Fin 2) (y : ℝ) :
    (economy hval).σ j y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
      if y ≤ ![if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1, price₂ bit t (val s)] j
        then 1 else 0 := by
  have hp := (plan bit hbit).price_mem (economy hval) s t
  rw [price_eq s ht] at hp ⊢
  have hc := (cu_eq (hval := hval) hp s).trans (clear_price₂ t (val s))
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; split_ifs <;> norm_num
  · simp

/-- What a firm sells in period `0`. -/
lemma sales_zero (s : S) (j : Fin 2) (y : ℝ) :
    (economy hval).σ j y (market.uni (plan bit hbit).p0) s =
      if y ≤ ![1, 1 + val s / 2] j then 1 else 0 := by
  have hp : (![1, 1] : Fin 2 → ℝ) ∈ market.A := (plan bit hbit).p0_mem
  change (economy hval).σ j y (market.uni ![1, 1]) s = _
  have hc := (cu_eq (hval := hval) hp s).trans (clear_one (val s))
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  have := (hval s).1
  fin_cases j
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

lemma sales_first (s : S) {t : ℕ} (ht : 1 ≤ t) (y : ℝ) :
    (economy hval).σ 0 y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
      if y ≤ (if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1) then 1 else 0 :=
  sales_eq s ht 0 y

lemma sales_second (s : S) {t : ℕ} (ht : 1 ≤ t) (y : ℝ) :
    (economy hval).σ 1 y (market.uni ((plan bit hbit).price (economy hval) s t)) s =
      if y ≤ price₂ bit t (val s) then 1 else 0 :=
  sales_eq s ht 1 y

lemma sales_zero_first (s : S) (y : ℝ) :
    (economy hval).σ 0 y (market.uni (plan bit hbit).p0) s = if y ≤ 1 then 1 else 0 :=
  sales_zero s 0 y

lemma sales_zero_second (s : S) (y : ℝ) :
    (economy hval).σ 1 y (market.uni (plan bit hbit).p0) s = if y ≤ 1 + val s / 2 then 1 else 0 :=
  sales_zero s 1 y

/-- All sellers of a good ask the same price and sell everything. -/
lemma sells_out (s : S) (t : ℕ) (j : Fin 2) :
    ∃ p, ∀ i, (plan bit hbit).asks (economy hval) (fun _ ↦ s) t j i = p ∧
      (economy hval).σ j p ((plan bit hbit).asks (economy hval) (fun _ ↦ s) t).posted s = 1 := by
  refine ⟨(plan bit hbit).price (economy hval) s t j, fun i ↦ ⟨rfl, ?_⟩⟩
  unfold Plan.asks
  rw [Market.posted_constAsks]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Plan.price_zero, sales_zero, ite_eq_left]
    have := (hval s).1
    revert j
    exact Fin.forall_fin_two.2 ⟨le_rfl, by change (1 : ℝ) ≤ 1 + val s / 2; linarith⟩
  · rw [sales_eq s ht, ite_eq_left]
    rw [price_eq s ht]
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, le_rfl⟩
    change (1 : ℝ) ≤ if val s ≠ 0 ∧ bit t (val s) = 1 then 3 / 2 else 1
    split_ifs <;> norm_num

/-- The pricing error in period `t ≥ 1`. -/
theorem Γ_eq (s : S) {t : ℕ} (ht : 1 ≤ t) :
    (economy hval).Γ ((plan bit hbit).asks (economy hval) (fun _ ↦ s) t).posted s =
      if val s ≠ 0 ∧ bit t (val s) = 1 then 1 / 2 else 0 := by
  have hp := (plan bit hbit).price_mem (economy hval) s t
  unfold Plan.asks
  rw [Market.posted_constAsks, Economy.Γ_uni _ hp, cu_eq hp, price_eq s ht, clear_price₂,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero,
    add_zero]
  split_ifs <;> norm_num [abs_of_neg]

lemma Γ_zero (s : S) :
    (economy hval).Γ ((plan bit hbit).asks (economy hval) (fun _ ↦ s) 0).posted s = val s / 2 := by
  have hp := (plan bit hbit).price_mem (economy hval) s 0
  unfold Plan.asks
  rw [Market.posted_constAsks, Economy.Γ_uni _ hp, cu_eq hp, price_zero, clear_one,
    Fin.sum_univ_two]
  have := (hval s).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero,
    zero_add]
  rw [abs_of_nonpos (by linarith)]; ring

section Nash

variable [MeasurableSpace S]

lemma measurable_clear (hval : Measurable val) (j : Fin 2) :
    Measurable fun z : (Fin 2 → ℝ) × S ↦ clear z.1 (val z.2) j := by
  have h0 : Measurable fun z : (Fin 2 → ℝ) × S ↦ z.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have h1 : Measurable fun z : (Fin 2 → ℝ) × S ↦ max 1 (z.1 1) :=
    measurable_const.max ((measurable_pi_apply 1).comp measurable_fst)
  have hv : Measurable fun z : (Fin 2 → ℝ) × S ↦ val z.2 := hval.comp measurable_snd
  have he : Measurable fun z : (Fin 2 → ℝ) × S ↦ excess (max 1 (z.1 1)) :=
    continuous_excess.measurable.comp h1
  fin_cases j
  · exact measurable_const.add ((he.pow_const 2).const_mul 2)
  · refine Measurable.ite (hv (measurableSet_singleton 0)) measurable_const ?_
    exact (h1.add ((hv.mul (measurable_const.sub h1)).mul (measurable_const.sub h1))).sub
      (((h0.sub measurable_const).pow_const 2).mul (he.pow_const 2))

lemma measurableDemand (hm : Measurable val) : (economy hval).MeasurableDemand := fun j ↦
  measurable_v_meanEconomy (measurable_clear hm j) (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2) measurable_snd

omit [MeasurableSpace S] in
/-- The demand for the first good depends on prices alone. -/
lemma v_zero_congr (P : market.Posted) (s s' : S) :
    (economy hval).v 0 P s = (economy hval).v 0 P s' := v_meanEconomy_congr rfl

/-- What the construction needs from the prior `ν`, the parameter `val` and the rule `bit` by which
the informed sellers choose their prices. The variable `R t s` is what the prices before period `t`
show. -/
structure DigitPrior {K : Type*} [MeasurableSpace K] (val : S → ℝ) (bit : ℕ → ℝ → ℕ) (ν : Measure S)
    (R : ℕ → S → K) : Prop where
  /-- An ask above one in period `0` is not better for sellers who learn from unmet demand. -/
  first_report : ∀ y ∈ Ioc (1 : ℝ) (3 / 2), y * ν.real {s | y ≤ 1 + val s / 2} ≤ 1
  measurable : ∀ t, Measurable (R t)
  mono : ∀ t t' s s', t ≤ t' → R t' s = R t' s' → R t s = R t s'
  pos : ∀ t, ∀ᵐ s ∂ν, ν (R t ⁻¹' {R t s}) ≠ 0
  price_congr : ∀ t s s', R t s = R t s' → ∀ u, 1 ≤ u → u < t →
    price₂ bit u (val s) = price₂ bit u (val s')
  /-- Earlier prices reveal `R t`. -/
  decode : ∀ t, 1 ≤ t → ∃ ρ : (ℕ → ℝ) → K, Measurable ρ ∧
    ∀ s, ρ (fun u ↦ if 1 ≤ u ∧ u < t then price₂ bit u (val s) else 0) = R t s
  /-- Given `R t`, the next price is high with probability at most one half. -/
  half : ∀ t, 1 ≤ t → ∀ s, ν.real (R t ⁻¹' {R t s} ∩ {z | val z ≠ 0 ∧ bit t (val z) = 1}) ≤
    ν.real (R t ⁻¹' {R t s}) / 2

variable {K : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {ν : Measure S} [IsProbabilityMeasure ν] {R : ℕ → S → K} {β : ℝ}

/-- **The equilibrium.** Under the assumptions of `DigitPrior`, the plan is a Nash equilibrium. The
rules are optimal after almost every history, and the beliefs of all firms concentrate on the
realised economy if `R t s` confines it to small neighbourhoods. -/
theorem nash (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hemb : MeasurableEmbedding val)
    (hprior : DigitPrior val bit ν R) :
    (economy hval).IsNash ownC measurable_ownC noSignal (ν.map fun s _ ↦ s) β
        (fun j _ ↦ (plan bit hbit).rule j) ((plan bit hbit).asks (economy hval)) ∧
      ∀ j, ∃ κ, ((plan bit hbit).problem (measurableDemand (hval := hval) hemb.measurable)
          j).IsSequentiallyOptimal ν β ((plan bit hbit).rule j) κ ∧
        ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
          Concentrates ν κ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure ν
  obtain ⟨h0, hR, hmono, hpos, hRb, hdec, hhalf⟩ := hprior
  set D := plan bit hbit with hD
  set hEm := measurableDemand (hval := hval) hemb.measurable
  have hkey : ∀ j, ∃ κ, (D.problem hEm j).IsSequentiallyOptimal ν β (D.rule j) κ ∧
        ∀ [TopologicalSpace S], (∀ s, ∀ U ∈ 𝓝 s, ∀ᶠ t in atTop, ∀ s', R t s' = R t s → s' ∈ U) →
          Concentrates ν κ := by
    have hk : ∀ j, market.k j = 0 := fun _ ↦ rfl
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · -- the sellers of the first good learn from the prices of the second good
      refine D.exists_isSequentiallyOptimal_uninformed (hE := hEm) (j := 0) hβ0 hβ1 hR hmono hpos
        ?_ ?_ ?_ ?_
      · intro t s s' h u hu
        have h1 : D.price (economy hval) s u = D.price (economy hval) s' u := by
          rcases Nat.eq_zero_or_pos u with rfl | hu0
          · rw [price_zero, price_zero]
          · rw [price_eq s hu0, price_eq s' hu0, hRb t s s' h u hu0 hu]
        exact ⟨h1, by rw [h1]; exact v_zero_congr _ s s'⟩
      · intro t ht
        obtain ⟨ρ, hρ, hρs⟩ := hdec t ht
        refine ⟨fun o ↦ ρ fun u ↦ if h : 1 ≤ u ∧ u < t then o ⟨u, h.2⟩ 1 else 0, ?_, fun s ↦ ?_⟩
        · refine hρ.comp (measurable_pi_iff.2 fun u ↦ ?_)
          by_cases h : 1 ≤ u ∧ u < t
          · simp only [h, and_self, dite_true]
            exact (measurable_pi_apply 1).comp (measurable_pi_apply _)
          · simp only [h, dite_false]; exact measurable_const
        · rw [← hρs s]
          refine congrArg ρ (funext fun u ↦ ?_)
          by_cases h : 1 ≤ u ∧ u < t
          · simp only [h, and_self, dite_true, ite_true]
            rw [price_eq s h.1]; rfl
          · simp only [h, dite_false, ite_false]
      · intro y hy
        have hp0 : D.p0 0 = 1 := rfl
        have hy0 : 0 ≤ y := hy.1
        have e : ∀ y s, (y - market.k 0) * (economy hval).σ 0 y (market.uni D.p0) s = y * if y ≤
            1 then 1 else 0 :=
          fun y s ↦ by rw [sales_zero_first, hk, sub_zero]
        simp only [e, hp0, le_refl, ite_true, mul_one, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        split_ifs <;> linarith
      · intro t ht s y hy
        have hy0 : 0 ≤ y := hy.1
        have hF : MeasurableSet (R t ⁻¹' {R t s}) := hR t (measurableSet_singleton _)
        have hH : MeasurableSet {z | val z ≠ 0 ∧ bit t (val z) = 1} :=
          (hemb.measurable (measurableSet_singleton 0)).compl.inter
            (((hbit t).comp hemb.measurable) (measurableSet_singleton 1))
        have hp0 : D.price (economy hval) s t 0 = 1 := by rw [price_eq s ht]; rfl
        have hge : ∀ z, (1 : ℝ) ≤ if val z ≠ 0 ∧ bit t (val z) = 1 then 3 / 2 else 1 := fun z ↦ by
          split_ifs <;> norm_num
        have hle : ∀ z, (if val z ≠ 0 ∧ bit t (val z) = 1 then (3 : ℝ) / 2 else 1) ≤ 3 / 2 :=
          fun z ↦ by
          split_ifs <;> norm_num
        have e1 : ∫ z in R t ⁻¹' {R t s}, (D.price (economy hval) s t 0 - market.k 0) *
            (economy hval).σ 0 (D.price (economy hval) s t 0)
              (market.uni (D.price (economy hval) z t)) z ∂ν = ν.real (R t ⁻¹' {R t s}) := by
          have : ∀ z, (D.price (economy hval) s t 0 - market.k 0) *
              (economy hval).σ 0 (D.price (economy hval) s t 0)
                (market.uni (D.price (economy hval) z t)) z = 1 := fun z ↦ by
            rw [sales_first z ht, hk, hp0, ite_eq_left (hge z)]; norm_num
          simp only [this]; simp
        have e2 : ∀ z,
            (y - market.k 0) * (economy hval).σ 0 y (market.uni (D.price (economy hval) z t)) z =
            y * if y ≤ (if val z ≠ 0 ∧ bit t (val z) = 1 then 3 / 2 else 1) then 1 else 0 :=
          fun z ↦ by
          rw [sales_first z ht, hk, sub_zero]
        have hhalf' := hhalf t ht s
        refine le_trans ?_ e1.ge
        simp only [e2]
        rw [integral_const_mul]
        rcases le_or_gt y 1 with h1 | h1
        · have : ∀ z, (if y ≤ (if val z ≠ 0 ∧ bit t (val z) = 1 then (3 : ℝ) / 2 else 1)
              then (1 : ℝ) else 0) = 1 := fun z ↦ ite_eq_left (h1.trans (hge z))
          simp only [this]
          simpa using mul_le_of_le_one_left measureReal_nonneg h1
        rcases le_or_gt y (3 / 2) with h2 | h2
        · have : ∀ z, (if y ≤ (if val z ≠ 0 ∧ bit t (val z) = 1 then (3 : ℝ) / 2 else 1)
              then (1 : ℝ) else 0) =
                {z | val z ≠ 0 ∧ bit t (val z) = 1}.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
            by_cases h : val z ≠ 0 ∧ bit t (val z) = 1
            · simp [indicator, h, h2]
            · simp only [indicator, h, mem_ofPred_eq, ite_false, ite_eq_right (not_le.2 h1)]
          simp only [this]
          rw [setIntegral_indicator hH]
          have h3 : ∫ _ in R t ⁻¹' {R t s} ∩ {z | val z ≠ 0 ∧ bit t (val z) = 1}, (1 : ℝ) ∂ν =
              ν.real (R t ⁻¹' {R t s} ∩ {z | val z ≠ 0 ∧ bit t (val z) = 1}) := by simp
          rw [h3]
          have h4 : 0 ≤ ν.real (R t ⁻¹' {R t s}) := measureReal_nonneg
          have h5 := mul_le_mul_of_nonneg_left hhalf' hy0
          nlinarith
        · have : ∀ z, (if y ≤ (if val z ≠ 0 ∧ bit t (val z) = 1 then (3 : ℝ) / 2 else 1)
              then (1 : ℝ) else 0) = 0 := fun z ↦ ite_eq_right (not_le.2 ((hle z).trans_lt h2))
          simp only [this]; simp
    · -- the sellers of the second good learn the parameter in period `0`
      obtain ⟨dec, hdec, hdecv⟩ := hemb.exists_measurable_extend measurable_id fun _ ↦ ‹Nonempty S›
      have hinf := D.exists_isSequentiallyOptimal_informed (hE := hEm) (j := 1) (ν := ν)
        hβ0 hβ1 (dec := fun q ↦ dec (2 * q)) (hdec.comp (measurable_const.mul measurable_id))
        (fun s ↦ by
          rw [report_one, show 2 * (val s / 2) = val s by ring]; exact congrFun hdecv s) ?_ ?_
      · obtain ⟨κ, hκ, hκ'⟩ := hinf
        exact ⟨κ, hκ, fun _ ↦ hκ'⟩
      · intro y hy
        have hy0 : 0 ≤ y := hy.1
        have hp0 : D.p0 1 = 1 := rfl
        have hset : MeasurableSet {s | y ≤ 1 + val s / 2} :=
          measurableSet_le measurable_const (measurable_const.add (hemb.measurable.div_const 2))
        have e1 : ∫ s, (D.p0 1 - market.k 1) * (economy hval).σ 1 (D.p0 1) (market.uni D.p0) s ∂ν =
            1 := by
          have : ∀ s, (D.p0 1 - market.k 1) * (economy hval).σ 1 (D.p0 1) (market.uni D.p0) s = 1 :=
            fun s ↦ by
            have := (hval s).1
            rw [sales_zero_second, hk, hp0, ite_eq_left (by linarith)]; norm_num
          simp only [this]; simp
        have e2 : ∫ s, (y - market.k 1) * (economy hval).σ 1 y (market.uni D.p0) s ∂ν =
            y * ν.real {s | y ≤ 1 + val s / 2} := by
          have : ∀ s, (y - market.k 1) * (economy hval).σ 1 y (market.uni D.p0) s =
              y * {s | y ≤ 1 + val s / 2}.indicator (fun _ ↦ (1 : ℝ)) s := fun s ↦ by
            rw [sales_zero_second, hk, sub_zero]; simp [indicator]
          simp only [this]
          rw [integral_const_mul, integral_indicator hset]; simp
        rw [e1, e2]
        rcases le_or_gt y 1 with h1 | h1
        · exact (mul_le_of_le_one_left measureReal_nonneg h1).trans measureReal_le_one
        rcases le_or_gt y (3 / 2) with h2 | h2
        · exact h0 y ⟨h1, h2⟩
        · have : {s | y ≤ 1 + val s / 2} = ∅ := eq_empty_of_forall_notMem fun s hs ↦ by
            have := (hval s).2; have hs : y ≤ 1 + val s / 2 := hs; linarith
          rw [this]; simp
      · intro t ht s y hy
        have h1 : D.price (economy hval) s t 1 = price₂ bit t (val s) := by rw [price_eq s ht]; rfl
        have := price₂_mem bit t (val s)
        rw [sales_second s ht, sales_second s ht, h1, hk, ite_eq_left le_rfl]
        split_ifs <;> linarith
  refine ⟨D.isNash (hE := hEm) hβ0 hβ1 fun j ↦ ?_, hkey⟩
  obtain ⟨κ, hκ, -⟩ := hkey j
  exact hκ.isOptimal

end Nash

end TwoGoods

end PostedPrices
