/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Recovery.RegularMeanMarket
public import CompetitiveEquilibriumStability.DiffusePriors.ThreeGoods

/-!
# Complete loss of sales at high asks in a two-good economy (Online Appendix OA.5.2)

There are two goods, and the state consists of two independent uniform numbers. The sellers of each
good learn their own number from the unmet demand in period `0`. Given the prices of the other good,
there is exactly one price that clears a market, even if the asks for the other good are dispersed.
There is also a unique competitive equilibrium. It is the same in all states, it is regular, and the
derivative of clearing prices vanishes there. Yet there is a Nash equilibrium in which prices never
settle down.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*, Online Appendix OA.5.2.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace WideRange

open TwoGoods (volume_first_report assemble measurable_assemble)

/-- Two goods with asks in `[0,7]`, `k_j = 0` and `b = B = κ = 1`. -/
abbrev market : Market (Fin 2) := unitMarket (Fin 2) 7 (by norm_num)

/-- The state consists of two numbers in `(0,1)`. -/
abbrev State : Type := OpenUnit × OpenUnit

/-- The number that the sellers of good `j` learn. -/
def coord (j : Fin 2) (s : State) : ℝ := (![s.1, s.2] : Fin 2 → OpenUnit) j

lemma coord_mem (j : Fin 2) (s : State) : 0 < coord j s ∧ coord j s < 1 :=
  ((![s.1, s.2] : Fin 2 → OpenUnit) j).2

/-- Truncation to `[3/2, 6]`. -/
def clamp (x : ℝ) : ℝ := min 6 (max (3 / 2) x)

lemma clamp_mem (x : ℝ) : 3 / 2 ≤ clamp x ∧ clamp x ≤ 6 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma clamp_of_mem {x : ℝ} (h1 : 3 / 2 ≤ x) (h2 : x ≤ 6) : clamp x = x := by
  unfold clamp; rw [max_eq_right h1, min_eq_right h2]

/-- `f(x) = m₀ + ([x] - m₀)³ / h²` for `m₀ = 15/4` and `h = 9/4`. -/
def f (x : ℝ) : ℝ := 15 / 4 + (clamp x - 15 / 4) ^ 3 / (9 / 4) ^ 2

lemma f_mem (x : ℝ) : 3 / 2 ≤ f x ∧ f x ≤ 6 := by
  have h := clamp_mem x
  unfold f
  set z := clamp x - 15 / 4 with hz
  have h1 : -(9 / 4) ≤ z := by linarith [h.1]
  have h2 : z ≤ 9 / 4 := by linarith [h.2]
  have h3 : z ^ 2 ≤ (9 / 4) ^ 2 := by nlinarith
  have h4 : z ^ 3 / (9 / 4) ^ 2 = z * (z ^ 2 / (9 / 4) ^ 2) := by ring
  have h5 : z ^ 2 / (9 / 4) ^ 2 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h3
  have h6 : 0 ≤ z ^ 2 / (9 / 4) ^ 2 := by positivity
  rw [h4]
  constructor <;> nlinarith

/-- The price that clears market `j` if the cap is slack, as a function of the other price. -/
def react : Fin 2 → ℝ → ℝ := ![f, fun x ↦ 15 / 2 - f x]

lemma react_mem (j : Fin 2) (x : ℝ) : 3 / 2 ≤ react j x ∧ react j x ≤ 6 := by
  have h := f_mem x
  revert j
  refine Fin.forall_fin_two.2 ⟨h, ?_⟩
  change 3 / 2 ≤ 15 / 2 - f x ∧ 15 / 2 - f x ≤ 6
  constructor <;> linarith [h.1, h.2]

/-- `s(x, u) = max {1, x} + (7 - max {1, x}) u / 12`. -/
def cap (x u : ℝ) : ℝ := max 1 x + (7 - max 1 x) / 12 * u

lemma cap_mem {x u : ℝ} (hx : x ≤ 7) (hu : 0 ≤ u) : 1 ≤ cap x u := by
  have h1 : 1 ≤ max 1 x := le_max_left _ _
  have h2 : max 1 x ≤ 7 := max_le (by norm_num) hx
  unfold cap
  nlinarith [mul_nonneg (by linarith : 0 ≤ (7 - max 1 x) / 12) hu]

/-- Clearing prices `c_j = min {r_j(p_{-j}), s(p_j, U_j)}`. Here `1 - j` is the other good. -/
def clear (p : Fin 2 → ℝ) (s : State) (j : Fin 2) : ℝ :=
  min (react j (p (1 - j))) (cap (p j) (coord j s))

lemma eq_or_other (j l : Fin 2) : l = j ∨ l = 1 - j := by revert l j; decide

lemma one_sub_ne (j : Fin 2) : 1 - j ≠ j := by revert j; decide

lemma mem_A {p : Fin 2 → ℝ} : p ∈ market.A ↔ ∀ j, 0 ≤ p j ∧ p j ≤ 7 := Iff.rfl

lemma feasible : market.Feasible clear := by
  intro p hp s j
  change 0 + 1 ≤ _ ∧ _ ≤ (7 : ℝ)
  have h1 := react_mem j (p (1 - j))
  have h2 := cap_mem (mem_A.1 hp j).2 (coord_mem j s).1.le
  exact ⟨by rw [zero_add]; exact le_min (by linarith) h2, (min_le_left _ _).trans (by linarith)⟩

/-- The economies of the example. -/
def economy : Economy market State := meanEconomy market clear feasible

lemma cu_eq {p : Fin 2 → ℝ} (hp : p ∈ market.A) (s : State) :
    economy.cu p s = clear p s := cu_meanEconomy hp s

/-! ### Uniqueness -/

/-- Excess demand falls in the price of the same good, whatever the asks for the other good. -/
theorem strictAnti_react (j : Fin 2) (s : State) (z : ℝ) :
    StrictAnti fun x ↦ min (react j z) (cap x (coord j s)) - x := by
  intro x y hxy
  have h4 : cap y (coord j s) - y < cap x (coord j s) - x := by
    have hu := coord_mem j s
    have h1 : max 1 x ≤ max 1 y := max_le_max le_rfl hxy.le
    have h2 : max 1 y - max 1 x ≤ y - x := by
      rcases le_total 1 y with h | h
      · rw [max_eq_right h]; linarith [le_max_right 1 x]
      · rw [max_eq_left h, max_eq_left (hxy.le.trans h)]; linarith
    have h3 : cap y (coord j s) - cap x (coord j s) ≤ (1 - coord j s / 12) * (y - x) := by
      unfold cap
      have : max 1 y + (7 - max 1 y) / 12 * coord j s - (max 1 x + (7 - max 1 x) / 12 * coord j s) =
        (1 - coord j s / 12) * (max 1 y - max 1 x) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by linarith [hu.2])
    nlinarith [mul_pos hu.1 (sub_pos.2 hxy)]
  change min _ (cap y _) - y < min _ (cap x _) - x
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  exact min_lt_min (by linarith) h4

lemma lt_cap {x u : ℝ} (hx : x < 7) (hu : 0 < u) : x < cap x u := by
  unfold cap
  have h1 : max 1 x < 7 := max_lt (by norm_num) hx
  have h2 : x ≤ max 1 x := le_max_right _ _
  have : 0 < (7 - max 1 x) / 12 * u := mul_pos (by linarith) hu
  linarith

/-- A price clears market `j` exactly if it equals `r_j` at the other price. -/
lemma min_react_eq_iff {j : Fin 2} {s : State} {z x : ℝ} (hx : x ≤ 7) :
    min (react j z) (cap x (coord j s)) = x ↔ x = react j z := by
  have h1 := react_mem j z
  constructor
  · intro h
    rcases hx.eq_or_lt with rfl | hx
    · have := min_le_left (react j z) (cap 7 (coord j s)); linarith
    · have h2 := lt_cap hx (coord_mem j s).1
      rcases min_choice (react j z) (cap x (coord j s)) with h3 | h3 <;> rw [h3] at h <;> linarith
  · rintro h
    have h2 := lt_cap (by linarith : x < 7) (coord_mem j s).1
    rw [← h]; exact min_eq_left h2.le

/-- **Conditional uniqueness.** Whatever the asks for the other good, exactly one price clears a
market. -/
theorem existsUnique_clear (j : Fin 2) (s : State) (P : market.Posted) :
    ∃! x : (market.good j).A,
      economy.c j (Function.update P j (PostedPrice.uniform x.1 x.2)) s = x := by
  have key : ∀ x : (market.good j).A,
      economy.c j (Function.update P j (PostedPrice.uniform x.1 x.2)) s =
        min (react j ((P (1 - j)).mean)) (cap x (coord j s)) := by
    intro x
    unfold economy
    rw [c_meanEconomy]
    have hne : 1 - j ≠ j := one_sub_ne j
    unfold clear Market.means
    rw [Function.update_self, Function.update_of_ne hne, PostedPrice.mean_uniform]
  have hr := react_mem j (P (1 - j)).mean
  have hrA : react j (P (1 - j)).mean ∈ (market.good j).A := by
    change 0 ≤ _ ∧ _ ≤ (7 : ℝ); constructor <;> linarith [hr.1, hr.2]
  refine ⟨⟨_, hrA⟩, ?_, fun x hx ↦ ?_⟩
  · change economy.c j _ s = _
    rw [key]; exact (min_react_eq_iff hrA.2).2 rfl
  · have hx : economy.c j (Function.update P j (PostedPrice.uniform x.1 x.2)) s = x := hx
    rw [key] at hx
    exact Subtype.ext ((min_react_eq_iff x.2.2).1 hx)

lemma f_lt {x : ℝ} (h1 : 3 / 2 ≤ x) (h2 : x ≤ 6) : (15 / 4 < f x ↔ 15 / 4 < x) ∧
    (f x < 15 / 4 ↔ x < 15 / 4) := by
  unfold f
  rw [clamp_of_mem h1 h2]
  have e : (0 : ℝ) < (9 / 4) ^ 2 := by norm_num
  have h3 : Odd 3 := by decide
  constructor
  · rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right e, h3.pow_pos_iff, sub_pos]
  · rw [add_lt_iff_neg_left, div_lt_iff₀ e, zero_mul, h3.pow_neg_iff, sub_neg]

/-- The only competitive equilibrium is `(15/4, 15/4)`. -/
theorem W_eq (s : State) : economy.W s = {![15 / 4, 15 / 4]} := by
  ext p
  unfold economy
  rw [mem_W_meanEconomy, mem_singleton_iff]
  have hiff : ∀ p ∈ market.A, clear p s = p ↔ p 0 = f (p 1) ∧ p 1 = 15 / 2 - f (p 0) := by
    intro p hp
    rw [funext_iff, Fin.forall_fin_two]
    exact and_congr (min_react_eq_iff (hp 0).2) (min_react_eq_iff (hp 1).2)
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨h0, h1⟩ := (hiff p hp).1 h
    have m0 := f_mem (p 1)
    have m1 := f_mem (p 0)
    have e0 := f_lt (x := p 0) (by linarith) (by linarith)
    have e1 := f_lt (x := p 1) (by linarith) (by linarith)
    have : p 0 = 15 / 4 := by
      rcases lt_trichotomy (p 0) (15 / 4) with h | h | h
      · have a := e0.2.2 h; have b := e1.2.1 (by linarith); linarith
      · exact h
      · have a := e0.1.2 h; have b := e1.1.1 (by linarith); linarith
    have h' : p 1 = 15 / 4 := by
      rcases lt_trichotomy (p 1) (15 / 4) with h | h | h
      · have := e1.2.2 h; linarith
      · exact h
      · have := e1.1.2 h; linarith
    funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨this, h'⟩
  · rintro rfl
    have hp : (![15 / 4, 15 / 4] : Fin 2 → ℝ) ∈ market.A := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> change (0 : ℝ) ≤ 15 / 4 ∧ (15 / 4 : ℝ) ≤ 7 <;>
        norm_num
    have hf : f (15 / 4) = 15 / 4 := by
      unfold f; rw [clamp_of_mem (by norm_num) (by norm_num)]; norm_num
    refine ⟨hp, (hiff _ hp).2 ⟨hf.symm, ?_⟩⟩
    change (15 / 4 : ℝ) = 15 / 2 - f (15 / 4)
    rw [hf]; norm_num

/-! ### Regularity -/

/-- Near the equilibrium, clearing prices are polynomials. -/
def smooth (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![15 / 4 + (q 1 - 15 / 4) ^ 3 / (9 / 4) ^ 2, 15 / 2 - (15 / 4 + (q 0 - 15 / 4) ^ 3 / (9 / 4) ^ 2)]

lemma contDiff_smooth : ContDiff ℝ 1 smooth := by
  have e0 : ContDiff ℝ 1 fun q : Fin 2 → ℝ ↦ q 0 := by fun_prop
  have e1 : ContDiff ℝ 1 fun q : Fin 2 → ℝ ↦ q 1 := by fun_prop
  rw [contDiff_pi]
  exact Fin.forall_fin_two.2 ⟨contDiff_const.add (((e1.sub contDiff_const).pow 3).div_const _),
    contDiff_const.sub (contDiff_const.add (((e0.sub contDiff_const).pow 3).div_const _))⟩

lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

lemma continuous_react (j : Fin 2) : Continuous (react j) := by
  have hf : Continuous f :=
    continuous_const.add (((continuous_clamp.sub continuous_const).pow 3).div_const _)
  revert j
  exact Fin.forall_fin_two.2 ⟨hf, continuous_const.sub hf⟩

lemma continuous_cap : Continuous fun z : ℝ × ℝ ↦ cap z.1 z.2 := by unfold cap; fun_prop

lemma f_center : f (15 / 4) = 15 / 4 := by
  unfold f; rw [clamp_of_mem (by norm_num) (by norm_num)]; norm_num

lemma center_apply (j : Fin 2) : (![15 / 4, 15 / 4] : Fin 2 → ℝ) j = 15 / 4 := by
  revert j; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

lemma react_center (j : Fin 2) : react j (15 / 4) = 15 / 4 := by
  revert j
  refine Fin.forall_fin_two.2 ⟨f_center, ?_⟩
  change 15 / 2 - f (15 / 4) = 15 / 4
  rw [f_center]; norm_num

lemma center_mem : (![15 / 4, 15 / 4] : Fin 2 → ℝ) ∈ interior market.A := by
  rw [market.A_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
  intro j _
  change _ ∈ interior (Icc (0 : ℝ) 7)
  rw [interior_Icc, center_apply]; norm_num

lemma clear_eq_smooth (s : State) :
    ∀ᶠ q in 𝓝 (![15 / 4, 15 / 4] : Fin 2 → ℝ), clear q s = smooth q := by
  have hp := center_apply
  generalize (![15 / 4, 15 / 4] : Fin 2 → ℝ) = p at hp ⊢
  have hc : ∀ j, ContinuousAt (fun q : Fin 2 → ℝ ↦ q j) p :=
    fun j ↦ (continuous_apply j).continuousAt
  have h1 : ∀ j, ∀ᶠ q in 𝓝 p, 3 / 2 < q j ∧ q j < 6 := fun j ↦
    ((hc j).eventually_const_lt (by simp only [hp]; norm_num)).and
      ((hc j).eventually_lt_const (by simp only [hp]; norm_num))
  -- the cap is slack
  have h2 : ∀ j, ∀ᶠ q in 𝓝 p, react j (q (1 - j)) < cap (q j) (coord j s) := by
    intro j
    have hu := (coord_mem j s).1
    generalize coord j s = u at hu ⊢
    have e1 : Continuous fun q : Fin 2 → ℝ ↦ react j (q (1 - j)) :=
      (continuous_react j).comp (continuous_apply (1 - j))
    have e2 : Continuous fun q : Fin 2 → ℝ ↦ cap (q j) u :=
      (continuous_cap.comp (continuous_id.prodMk continuous_const)).comp (continuous_apply j)
    refine e1.continuousAt.eventually_lt e2.continuousAt ?_
    simp only [hp, react_center]
    exact lt_cap (by norm_num) hu
  filter_upwards [h1 0, h1 1, h2 0, h2 1] with q h10 h11 h20 h21
  funext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine (min_eq_left h20.le).trans ?_
    change 15 / 4 + (clamp (q 1) - 15 / 4) ^ 3 / (9 / 4) ^ 2 = _
    rw [clamp_of_mem h11.1.le h11.2.le]; rfl
  · refine (min_eq_left h21.le).trans ?_
    change 15 / 2 - (15 / 4 + (clamp (q 0) - 15 / 4) ^ 3 / (9 / 4) ^ 2) = _
    rw [clamp_of_mem h10.1.le h10.2.le]; rfl

lemma hasFDerivAt_smooth :
    HasFDerivAt smooth (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![15 / 4, 15 / 4] := by
  have hp := center_apply
  generalize (![15 / 4, 15 / 4] : Fin 2 → ℝ) = p at hp ⊢
  have key : ∀ j, HasFDerivAt (fun q : Fin 2 → ℝ ↦ 15 / 4 + (q j - 15 / 4) ^ 3 / (9 / 4) ^ 2)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p := by
    intro j
    have h1 : HasDerivAt (fun z : ℝ ↦ 15 / 4 + (z - 15 / 4) ^ 3 / (9 / 4) ^ 2) 0 (p j) := by
      have := ((((hasDerivAt_id' (p j)).sub_const (15 / 4)).fun_pow
        3).div_const ((9 / 4 : ℝ) ^ 2)).const_add (15 / 4)
      rw [hp] at this ⊢
      simpa using this
    have h2 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q j) (ContinuousLinearMap.proj (R := ℝ) j) p :=
      hasFDerivAt_apply j p
    have := h1.comp_hasFDerivAt p h2
    rw [zero_smul] at this
    exact this
  rw [hasFDerivAt_pi']
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact key 1
  · have := (key 0).const_sub (15 / 2)
    rw [neg_zero] at this
    exact this

/-- The equilibrium is regular. -/
theorem isRegular (s : State) : economy.IsRegular s ![15 / 4, 15 / 4] := by
  have hpW : (![15 / 4, 15 / 4] : Fin 2 → ℝ) ∈ economy.W s := by rw [W_eq]; exact mem_singleton _
  refine meanEconomy_isRegular center_mem (mem_W_meanEconomy.1 hpW).2 contDiff_smooth
    (clear_eq_smooth s) fun v hv ↦ ?_
  rw [hasFDerivAt_smooth.fderiv] at hv
  exact hv.symm

/-- The derivative of clearing prices vanishes at the equilibrium. In particular, the equilibrium
attracts nearby prices if sellers always ask the last clearing price. -/
theorem hasFDerivAt_cu (s : State) :
    HasFDerivAt (fun p ↦ economy.cu p s) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![15 / 4, 15 / 4] := by
  refine hasFDerivAt_smooth.congr_of_eventuallyEq ?_
  filter_upwards [clear_eq_smooth s, isOpen_interior.mem_nhds center_mem] with q hq hqA
  rw [cu_eq (interior_subset hqA), hq]

/-! ### The plan -/

/-- The low price `3/2` stands for the digit zero and the high price `6` for the digit one. -/
def level (t : ℕ) (u : ℝ) : ℝ := if digit t u = 1 then 6 else 3 / 2

lemma level_mem (t : ℕ) (u : ℝ) : 3 / 2 ≤ level t u ∧ level t u ≤ 6 := by
  unfold level; split_ifs <;> norm_num

lemma measurable_level (t : ℕ) : Measurable (level t) :=
  Measurable.ite (measurable_digit t (measurableSet_singleton 1)) measurable_const measurable_const

/-- All prices are one in period `0`. The sellers of good `j` infer their number `U_j = 2 q` from
the unmet demand `q` in period `0` and then follow its binary digits. -/
def plan : Plan market where
  p0 _ := 1
  p0_mem := by rw [mem_A]; intro j; norm_num
  F _ t q := level t (2 * q)
  F_mem j t q := by
    change 0 ≤ _ ∧ _ ≤ (7 : ℝ)
    have h := level_mem t (2 * q)
    constructor <;> linarith [h.1, h.2]
  measurable_F j t := (measurable_level t).comp (measurable_const.mul measurable_id)

lemma clear_one (s : State) (j : Fin 2) : clear (fun _ ↦ 1) s j = 1 + coord j s / 2 := by
  have h : cap 1 (coord j s) = 1 + coord j s / 2 := by unfold cap; rw [max_self]; ring
  unfold clear
  rw [h]
  exact min_eq_right (by linarith [(react_mem j 1).1, (coord_mem j s).2])

lemma report_eq (s : State) (j : Fin 2) : plan.report economy j s = coord j s / 2 := by
  have hp : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ market.A := plan.p0_mem
  have h1 := q_meanEconomy (hC := feasible) (j := j) hp (θ := s) (by
    rw [clear_one]; linarith [(coord_mem j s).1])
  rw [clear_one, show market.b = 1 from rfl, div_one, add_sub_cancel_left] at h1
  exact h1

lemma price_eq (s : State) {t : ℕ} (ht : 1 ≤ t) :
    plan.price economy s t = fun j ↦ level t (coord j s) := by
  funext j
  rw [Plan.price_of_pos _ _ _ ht, report_eq]
  change level t (2 * (coord j s / 2)) = _
  congr 1; ring

/-- The digit of the other number that makes the price of the other good favourable for good `j`. -/
def good : Fin 2 → ℕ := ![1, 0]

lemma react_level (j : Fin 2) (t : ℕ) (u : ℝ) :
    react j (level t u) = if digit t u = good j then 6 else 3 / 2 := by
  have h6 : f 6 = 6 := by unfold f; rw [clamp_of_mem (by norm_num) le_rfl]; norm_num
  have h3 : f (3 / 2) = 3 / 2 := by unfold f; rw [clamp_of_mem le_rfl (by norm_num)]; norm_num
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change f (level t u) = if digit t u = 1 then 6 else 3 / 2
    unfold level; split_ifs
    exacts [h6, h3]
  · change 15 / 2 - f (level t u) = if digit t u = 0 then 6 else 3 / 2
    unfold level
    rcases digit_eq t u with h | h <;> simp [h, h6, h3] <;> norm_num

/-- What a firm sells in period `0`. -/
lemma sales_zero (s : State) (j : Fin 2) (y : ℝ) :
    economy.σ j y (market.uni plan.p0) s = if y ≤ 1 + coord j s / 2 then 1 else 0 := by
  have hp : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ market.A := plan.p0_mem
  change economy.σ j y (market.uni fun _ ↦ 1) s = _
  have hc : economy.cu (fun _ ↦ 1) s j = 1 + coord j s / 2 := by rw [cu_eq hp, clear_one]
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]
  linarith [(coord_mem j s).1]

/-- Clearing prices on the path. -/
lemma clear_level (s : State) (j : Fin 2) (t : ℕ) :
    clear (fun j ↦ level t (coord j s)) s j =
      if digit t (coord (1 - j) s) = good j then
        (if digit t (coord j s) = 1 then 6 else 3 / 2 + 11 / 24 * coord j s) else 3 / 2 := by
  have hu := coord_mem j s
  have h1 : cap 6 (coord j s) = 6 + coord j s / 12 := by
    unfold cap; rw [max_eq_right (by norm_num)]; ring
  have h2 : cap (3 / 2) (coord j s) = 3 / 2 + 11 / 24 * coord j s := by
    unfold cap; rw [max_eq_right (by norm_num)]; ring
  unfold clear
  simp only [react_level]
  unfold level
  split_ifs with h3 h4 h4
  · rw [h1]; exact min_eq_left (by linarith)
  · rw [h2]; exact min_eq_right (by linarith)
  · rw [h1]; exact min_eq_left (by linarith)
  · rw [h2]; exact min_eq_left (by linarith)

/-- What a firm sells in period `t ≥ 1` if all others follow the plan. -/
lemma sales_eq (s : State) {t : ℕ} (ht : 1 ≤ t) (j : Fin 2) (y : ℝ) :
    economy.σ j y (market.uni (plan.price economy s t)) s =
      if y ≤ (if digit t (coord (1 - j) s) = good j then
        (if digit t (coord j s) = 1 then 6 else 3 / 2 + 11 / 24 * coord j s) else
        if digit t (coord j s) = 1 then 5 / 2 else 3 / 2) then 1 else 0 := by
  have hp := plan.price_mem economy s t
  have hu := coord_mem j s
  rw [price_eq s ht] at hp ⊢
  set p : Fin 2 → ℝ := fun j ↦ level t (coord j s) with hpdef
  have hc : economy.cu p s j = _ := (congrFun (cu_eq hp s) j).trans (clear_level s j t)
  have hpj : p j = if digit t (coord j s) = 1 then 6 else 3 / 2 := rfl
  by_cases h : digit t (coord (1 - j) s) = good j
  · simp only [h, ite_true] at hc ⊢
    rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
    rw [Economy.Z_nonneg_iff _ hp, hc, hpj]
    split_ifs <;> linarith
  · simp only [h, ite_false] at hc ⊢
    by_cases h1 : digit t (coord j s) = 1
    · -- the market asks the high price and the other price is not favourable
      simp only [h1, ite_true] at hpj ⊢
      have hw := tendsto_v_meanEconomy (hC := feasible) j (market.uni p) s
      have hcl : clear (market.means (market.uni p)) s j + market.b = 5 / 2 := by
        have := cu_eq hp s
        rw [Market.means_uni hp, ← this, hc]; change (3 / 2 : ℝ) + 1 = 5 / 2; norm_num
      rw [hcl] at hw
      have := share_uniform_of_no_demand _ (hp j) hw (by rw [hpj]; norm_num) y
      rw [← this, ← Market.uni_apply (hp j)]; rfl
    · simp only [h1, ite_false] at hpj ⊢
      rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
      rw [Economy.Z_nonneg_iff _ hp, hc, hpj]

/-- The clearing price of good `j` depends only on prices and on the number of good `j`. -/
lemma v_congr {j : Fin 2} (P : market.Posted) {s s' : State} (h : coord j s = coord j s') :
    economy.v j P s = economy.v j P s' := v_meanEconomy_congr (by unfold clear; rw [h])

/-! ### The equilibrium -/

lemma continuous_coord (j : Fin 2) : Continuous (coord j) := by
  revert j
  exact Fin.forall_fin_two.2 ⟨continuous_subtype_val.comp continuous_fst,
    continuous_subtype_val.comp continuous_snd⟩

lemma continuous_clear (j : Fin 2) :
    Continuous fun z : (Fin 2 → ℝ) × State ↦ clear z.1 z.2 j := by
  have h1 : Continuous fun z : (Fin 2 → ℝ) × State ↦ react j (z.1 (1 - j)) :=
    (continuous_react j).comp ((continuous_apply (1 - j)).comp continuous_fst)
  have hu := (continuous_coord j).comp (continuous_snd (X := Fin 2 → ℝ))
  have hx := (continuous_apply j).comp (continuous_fst (X := Fin 2 → ℝ) (Y := State))
  have h2 : Continuous fun z : (Fin 2 → ℝ) × State ↦ cap (z.1 j) (coord j z.2) := by
    have := continuous_cap.comp (hx.prodMk hu)
    exact this
  exact h1.min h2

lemma measurableDemand : economy.MeasurableDemand := fun j ↦
  measurable_v_meanEconomy (continuous_clear j).measurable
    (measurable_subtype_coe.comp measurable_fst)
    (fun z ↦ z.1.2) measurable_snd

/-- Write a state as the pair of the own number of good `j` and the other number. -/
def place : Fin 2 → State ≃ₜ State := ![Homeomorph.refl _, Homeomorph.prodComm _ _]

lemma coord_place (j : Fin 2) (s : State) :
    coord j (place j s) = s.1 ∧ coord (1 - j) (place j s) = s.2 := by
  revert j; exact Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The prior: two independent uniform numbers. -/
abbrev prior : Measure State := (volume : Measure OpenUnit).prod volume

lemma map_place (j : Fin 2) : prior.map (place j) = prior := by
  revert j
  exact Fin.forall_fin_two.2 ⟨Measure.map_id, Measure.prod_swap⟩

lemma good_lt (j : Fin 2) : good j < 2 := by
  revert j; exact Fin.forall_fin_two.2 ⟨one_lt_two, two_pos⟩

/-- The rules are optimal after almost every history. -/
lemma optimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : Fin 2) :
    ∃ κ, (plan.problem measurableDemand j).IsSequentiallyOptimal prior β (plan.rule j) κ ∧
      Concentrates prior κ := by
  have hk : market.k j = 0 := rfl
  have hemb : MeasurableEmbedding (Subtype.val : OpenUnit → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  obtain ⟨dec, hdec, hdecv⟩ := hemb.exists_measurable_extend measurable_id fun _ ↦
    (nonempty_of_isProbabilityMeasure (volume : Measure OpenUnit))
  have key := plan.exists_isSequentiallyOptimal (hE := measurableDemand) (j := j) (ν₁ := volume)
    (ν₂ := volume) (f := place j) (R := fun t (θ : OpenUnit) ↦ block (t - 1) θ) hβ0 hβ1
    (place j).measurableEmbedding
    (fun t ↦ (measurable_block _).comp measurable_subtype_coe)
    (fun t t' s s' htt' h ↦ block_congr (Nat.sub_le_sub_right htt' 1) h)
    (fun t ↦ Eventually.of_forall fun θ ↦ volume_block_ne_zero _ θ) ?_ ?_ ?_ ?_
  · rw [map_place] at key
    obtain ⟨κ, hκ, hκ'⟩ := key
    refine ⟨κ, hκ, hκ' fun s U hU ↦ ?_⟩
    -- numbers with the same first digits are close to each other
    have hU2 : (fun z ↦ place j (s.1, z)) ⁻¹' U ∈ 𝓝 s.2 :=
      ((place j).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt hU
    obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU2
    have h1 : Tendsto (fun t : ℕ ↦ ((1 : ℝ) / 2) ^ (t - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 1)
    filter_upwards [h1.eventually_lt_const hε] with t ht s' hs'
    refine hU' (a := s') ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact (abs_sub_lt_of_block s'.2.1.le s.2.2.1.le hs').trans ht
  · intro t s₁ s₂ s₂' h u hu
    have h1 : plan.price economy (place j (s₁, s₂)) u =
        plan.price economy (place j (s₁, s₂')) u := by
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · rw [Plan.price_zero, Plan.price_zero]
      · rw [price_eq _ hu0, price_eq _ hu0]
        have e1 : level u (coord j (place j (s₁, s₂))) = level u (coord j (place j (s₁, s₂'))) := by
          rw [(coord_place j _).1, (coord_place j _).1]
        have e2 : level u (coord (1 - j) (place j (s₁, s₂))) =
            level u (coord (1 - j) (place j (s₁, s₂'))) := by
          rw [(coord_place j _).2, (coord_place j _).2]
          unfold level
          rw [digit_congr (Nat.le_sub_one_of_lt hu) h]
        funext l
        rcases eq_or_other j l with rfl | rfl
        exacts [e1, e2]
    exact ⟨h1, by rw [h1]; exact v_congr _ (by rw [(coord_place j _).1, (coord_place j _).1])⟩
  · intro t ht
    refine ⟨fun o ↦ (dec (2 * o.1), assemble (t - 1) fun u ↦
      if h : 1 ≤ u ∧ u < t then (if o.2 ⟨u, h.2⟩ (1 - j) = 6 then 2 else 0) else 0), ?_, fun s ↦ ?_⟩
    · refine (hdec.comp (measurable_fst.const_mul 2)).prodMk
        ((measurable_assemble _).comp (measurable_pi_iff.2 fun u ↦ ?_))
      by_cases h : 1 ≤ u ∧ u < t
      · simp only [h, and_self, dite_true]
        exact Measurable.ite (((measurable_pi_apply (1 - j)).comp ((measurable_pi_apply _).comp
          measurable_snd)) (measurableSet_singleton 6)) measurable_const measurable_const
      · simp only [h, dite_false]; exact measurable_const
    · refine Prod.ext ?_ ?_
      · change dec (2 * plan.report economy j (place j s)) = s.1
        rw [report_eq, (coord_place j s).1, show 2 * ((s.1 : ℝ) / 2) = s.1 by ring]
        exact congrFun hdecv s.1
      · change assemble (t - 1) _ = block (t - 1) (s.2 : ℝ)
        have : ∀ n, n ≤ t - 1 → assemble n (fun u ↦ if h : 1 ≤ u ∧ u < t then
            (if plan.price economy (place j s) u (1 - j) = 6 then (2 : ℝ) else 0) else 0) =
              block n (s.2 : ℝ) := by
          intro n
          induction n with
          | zero => intro _; rw [block_zero]; rfl
          | succ n ih =>
            intro hn
            have h1 : 1 ≤ n + 1 ∧ n + 1 < t := ⟨by omega, by omega⟩
            rw [assemble, ih (by omega), block_succ, dite_eq_left h1, price_eq _ h1.1]
            simp only [(coord_place j s).2, level]
            rcases digit_eq (n + 1) (s.2 : ℝ) with h | h <;>
              simp [h, show (3 / 2 : ℝ) ≠ 6 by norm_num]
        exact this _ le_rfl
  · intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hs0 : ∀ y s, (y - market.k j) * economy.σ j y (market.uni plan.p0) (place j s) =
        (fun θ : OpenUnit ↦ y * if y ≤ 1 + (θ : ℝ) / 2 then 1 else 0) s.1 := fun y s ↦ by
      rw [sales_zero, (coord_place j s).1, hk, sub_zero]
    simp only [hs0]
    rw [integral_fun_fst (fun θ : OpenUnit ↦ y * if y ≤ 1 + (θ : ℝ) / 2 then (1 : ℝ) else 0),
      integral_fun_fst (fun θ : OpenUnit ↦ plan.p0 j *
        if plan.p0 j ≤ 1 + (θ : ℝ) / 2 then (1 : ℝ) else 0)]
    simp only [probReal_univ, one_smul]
    have hset : MeasurableSet {θ : OpenUnit | y ≤ 1 + (θ : ℝ) / 2} :=
      measurableSet_le measurable_const (measurable_const.add (measurable_subtype_coe.div_const 2))
    have e1 : ∀ θ : OpenUnit, (plan.p0 j * if plan.p0 j ≤ 1 + (θ : ℝ) / 2 then (1 : ℝ) else 0) =
        1 :=
      fun θ ↦ by
        rw [show plan.p0 j = 1 from rfl, ite_eq_left (by linarith [θ.2.1]), one_mul]
    have e2 : ∀ θ : OpenUnit, (y * if y ≤ 1 + (θ : ℝ) / 2 then (1 : ℝ) else 0) =
        y * {θ : OpenUnit | y ≤ 1 + (θ : ℝ) / 2}.indicator (fun _ ↦ (1 : ℝ)) θ := fun θ ↦ by
      simp [indicator]
    simp only [e1, e2]
    rw [integral_const_mul, integral_indicator hset]
    simp only [integral_const, probReal_univ, smul_eq_mul, measureReal_restrict_apply_univ,
      mul_one]
    rcases le_or_gt y 1 with h1 | h1
    · exact (mul_le_of_le_one_left measureReal_nonneg h1).trans measureReal_le_one
    rcases le_or_gt y (3 / 2) with h2 | h2
    · exact volume_first_report ⟨h1, h2⟩
    · have : {θ : OpenUnit | y ≤ 1 + (θ : ℝ) / 2} = ∅ := eq_empty_of_forall_notMem fun θ hs ↦ by
        have := θ.2.2; have hs : y ≤ 1 + (θ : ℝ) / 2 := hs; linarith
      rw [this]; simp
  · intro t ht s₁ s₂ y hy
    have hy0 : 0 ≤ y := hy.1
    have hu := s₁.2
    have hH : MeasurableSet {θ : OpenUnit | digit t θ = good j} :=
      ((measurable_digit t).comp measurable_subtype_coe) (measurableSet_singleton (good j))
    have hst : ∀ y (z : OpenUnit), (y - market.k j) *
        economy.σ j y (market.uni (plan.price economy (place j (s₁, z)) t)) (place j (s₁, z)) =
          y * if y ≤ (if z ∈ {θ : OpenUnit | digit t θ = good j} then
            (if digit t (s₁ : ℝ) = 1 then 6 else 3 / 2 + 11 / 24 * (s₁ : ℝ)) else
              if digit t (s₁ : ℝ) = 1 then 5 / 2 else 3 / 2) then 1 else 0 := by
      intro y z
      rw [sales_eq _ ht, hk, sub_zero, (coord_place j _).1, (coord_place j _).2]; rfl
    have hp0 : plan.price economy (place j (s₁, s₂)) t j = if digit t (s₁ : ℝ) = 1 then 6 else
        3 / 2 := by
      rw [price_eq _ ht]; simp only [(coord_place j _).1]; rfl
    have hlo : (if digit t (s₁ : ℝ) = 1 then (5 : ℝ) / 2 else 3 / 2) ≤
        if digit t (s₁ : ℝ) = 1 then 6 else 3 / 2 + 11 / 24 * (s₁ : ℝ) := by
      split_ifs <;> linarith [hu.1]
    simp only [hst, hp0]
    rw [setIntegral_threshold hH hlo, setIntegral_threshold hH hlo]
    have h1 := volume_block_digit (n := t - 1) (good_lt j) (block_lt (t - 1) s₂)
    rw [Nat.sub_add_cancel ht] at h1
    have h2 : volume.real ((fun θ : OpenUnit ↦ block (t - 1) (θ : ℝ)) ⁻¹' {block (t - 1) (s₂ : ℝ)} ∩
        {θ : OpenUnit | digit t θ = good j}) =
        volume.real ((fun θ : OpenUnit ↦ block (t - 1) (θ : ℝ)) ⁻¹' {block (t - 1) (s₂ : ℝ)}) / 2 :=
      h1
    rw [h2]
    set m := volume.real ((fun θ : OpenUnit ↦ block (t - 1) (θ : ℝ)) ⁻¹' {block (t - 1) (s₂ : ℝ)})
    have hm : 0 ≤ m := measureReal_nonneg
    rcases digit_eq t (s₁ : ℝ) with h | h
    · -- the market asks the low price
      simp only [h, zero_ne_one, ite_false, le_refl, ite_true]
      split_ifs with h3 h4
      · exact mul_le_mul_of_nonneg_right h3 hm
      · nlinarith [hu.1, hu.2]
      · positivity
    · -- the market asks the high price
      simp only [h, ite_true, le_refl]
      rw [ite_eq_right (by norm_num : ¬(6 : ℝ) ≤ 5 / 2)]
      split_ifs with h3 h4
      · nlinarith
      · nlinarith
      · positivity

/-! ### Pricing errors -/

/-- The pricing error in period `t ≥ 1`. -/
theorem Γ_eq (s : State) {t : ℕ} (ht : 1 ≤ t) :
    economy.Γ (plan.asks economy (fun _ ↦ s) t).posted s =
      digit t s.1 * (9 / 2) + (1 - digit t s.1 - digit t s.2 + digit t s.1 * digit t s.2) *
        (11 / 24 * s.2) + (digit t s.2 - digit t s.1 * digit t s.2) * (11 / 24 * s.1) := by
  have hp := plan.price_mem economy s t
  unfold Plan.asks
  rw [Market.posted_constAsks, Economy.Γ_uni _ hp, cu_eq hp, price_eq s ht, Fin.sum_univ_two,
    clear_level, clear_level]
  have h1 := s.1.2.1
  have h2 := s.2.2.1
  change |level t s.1 - if digit t s.2 = 1 then (if digit t s.1 = 1 then 6 else
    3 / 2 + 11 / 24 * (s.1 : ℝ)) else 3 / 2| + |level t s.2 - if digit t s.1 = 0 then
      (if digit t s.2 = 1 then 6 else 3 / 2 + 11 / 24 * (s.2 : ℝ)) else 3 / 2| = _
  unfold level
  rcases digit_eq t (s.1 : ℝ) with h | h <;> rcases digit_eq t (s.2 : ℝ) with h' | h' <;>
    simp only [h, h', ite_true, ite_false, zero_ne_one, one_ne_zero, Nat.cast_zero,
    Nat.cast_one] <;>
    simp [abs_of_pos, h1, h2] <;> norm_num [abs_of_pos]

/-- **Loss of all sales at high asks (OA.5.2).** The two-good example has unique conditional
roots and a common, unique regular competitive price vector. The derivative of the clearing map
vanishes there. For every discount factor, a Nash equilibrium under (C) has concentrating
posteriors, yet average pricing error almost surely tends to a limit above `9/4`. The ask
interval is `[0,7]` and `b = B = κ = 1`. -/
theorem exists_two_goods {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ E : Economy market State,
      (∀ j x, Continuous fun z : market.Posted × State ↦ E.v j z.1 z.2 x) ∧
      (∀ j s (P : market.Posted), ∃! x : (market.good j).A,
        E.c j (Function.update P j (PostedPrice.uniform x.1 x.2)) s = x) ∧
      (∃ p, ∀ s, E.W s = {p} ∧ E.IsRegular s p ∧
        HasFDerivAt (fun p ↦ E.cu p s) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → State) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (prior.map fun s _ ↦ s) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal prior β a j (φ j) κ ∧
          Concentrates prior κ) ∧
        (∀ s j i, a s 0 j i = 1) ∧
        ∀ᵐ s ∂prior, 9 / 4 < 9 / 4 + 11 / 24 * ((s.1 : ℝ) + s.2) / 4 ∧ Tendsto (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ s) t).posted s) / T) atTop
            (𝓝 (9 / 4 + 11 / 24 * ((s.1 : ℝ) + s.2) / 4)) := by
  refine ⟨economy, continuous_v_meanEconomy continuous_clear, existsUnique_clear,
    ⟨_, fun s ↦ ⟨W_eq s, isRegular s, hasFDerivAt_cu s⟩⟩, fun j ↦ plan.rule j, plan.asks economy,
    plan.isNash (hE := measurableDemand) hβ0 hβ1 fun j ↦ ?_, fun j ↦ ?_, fun s j i ↦ ?_, ?_⟩
  · obtain ⟨κ, hκ, -⟩ := optimal hβ0 hβ1 j
    exact hκ.isOptimal
  · obtain ⟨κ, hκ, hκ'⟩ := optimal hβ0 hβ1 j
    exact ⟨κ, ⟨_, hκ⟩, hκ'⟩
  · simp only [Plan.asks, Market.constAsks, AskProfile.const_apply, Plan.price_zero]; rfl
  · have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure OpenUnit))
      (ν := (volume : Measure OpenUnit))).ae tendsto_average_digit
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure OpenUnit))
      (ν := (volume : Measure OpenUnit))).ae tendsto_average_digit
    filter_upwards [h1, h2, tendsto_average_digits] with s hs1 hs2 hs12
    refine ⟨by linarith [s.1.2.1, s.2.2.1], ?_⟩
    refine tendsto_average_shift (f := fun t ↦ (digit (t + 1) s.1 : ℝ) * (9 / 2) +
      (1 - digit (t + 1) s.1 - digit (t + 1) s.2 + digit (t + 1) s.1 * digit (t + 1) s.2) *
        (11 / 24 * s.2) + (digit (t + 1) s.2 - digit (t + 1) s.1 * digit (t + 1) s.2) *
          (11 / 24 * s.1)) (fun t ↦ Γ_eq s (Nat.le_add_left 1 t)) ?_
    have h3 : Tendsto (fun T : ℕ ↦ (∑ _t ∈ Finset.range T, (1 : ℝ)) / T) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have : (T : ℝ) ≠ 0 := by positivity
      simp [this]
    have h4 := ((hs1.mul_const (9 / 2)).add (((h3.sub hs1).sub hs2).add hs12 |>.mul_const
      (11 / 24 * (s.2 : ℝ)))).add ((hs2.sub hs12).mul_const (11 / 24 * (s.1 : ℝ)))
    have e : (1 / 2 * (9 / 2) + (1 - 1 / 2 - 1 / 2 + 1 / 4) * (11 / 24 * (s.2 : ℝ)) +
        (1 / 2 - 1 / 4) * (11 / 24 * (s.1 : ℝ))) =
          9 / 4 + 11 / 24 * ((s.1 : ℝ) + s.2) / 4 := by ring
    rw [e] at h4
    refine h4.congr fun T ↦ ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

end WideRange

end PostedPrices
