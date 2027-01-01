/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.DiffusePrior
public import Mathlib.Probability.UniformOn

/-!
# Proposition 2(ii): a uniform prior on finitely many economies

Let `N = 2 ^ n`, and let `L` be uniform on `{0, …, N}`. The parameter is `L / (N + 1)`. The sellers
of the second good disclose the `n` binary digits of `L - 1` one by one. The expected sum of pricing
errors over the periods `1, …, n` is `N / (N + 1) * n / 4`, and its largest value is `n / 2`. So the
logarithmic order of the bound in Theorem 3 cannot be improved, even with a common prior and in a
Nash equilibrium.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace TwoGoods

variable {n : ℕ}

/-- The parameter `L / (N + 1)`. -/
def finVal (n : ℕ) (L : Fin (2 ^ n + 1)) : ℝ := (L : ℕ) / ((2 : ℝ) ^ n + 1)

/-- The `t`th of the `n` binary digits of `L - 1`, where `u = L / (N + 1)`. All digits are zero from
period `n + 1` on. -/
def finBit (n t : ℕ) (u : ℝ) : ℕ :=
  if t ≤ n then (⌊u * (2 ^ n + 1)⌋₊ - 1) / 2 ^ (n - t) % 2 else 0

lemma unit01_finVal (n : ℕ) : Unit01 (finVal n) := fun L ↦ by
  have h : (0 : ℝ) < 2 ^ n + 1 := by positivity
  refine ⟨by unfold finVal; positivity, ?_⟩
  unfold finVal
  rw [div_lt_one h]
  exact_mod_cast L.2

lemma finVal_eq_zero_iff (L : Fin (2 ^ n + 1)) : finVal n L = 0 ↔ (L : ℕ) = 0 := by
  have h : (0 : ℝ) < 2 ^ n + 1 := by positivity
  unfold finVal
  rw [div_eq_zero_iff]
  simp [h.ne']

lemma floor_finVal (L : Fin (2 ^ n + 1)) : ⌊finVal n L * (2 ^ n + 1)⌋₊ = (L : ℕ) := by
  have h : (0 : ℝ) < 2 ^ n + 1 := by positivity
  unfold finVal
  rw [div_mul_cancel₀ _ h.ne', Nat.floor_natCast]

lemma measurable_finBit (n t : ℕ) : Measurable (finBit n t) := by
  unfold finBit
  split_ifs
  · exact (measurable_of_countable (fun m : ℕ ↦ (m - 1) / 2 ^ (n - t) % 2)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))
  · exact measurable_const

lemma finBit_eq (t : ℕ) (L : Fin (2 ^ n + 1)) :
    finBit n t (finVal n L) = if t ≤ n then ((L : ℕ) - 1) / 2 ^ (n - t) % 2 else 0 := by
  unfold finBit; rw [floor_finVal]

/-- The next digit is one. -/
def High (n t : ℕ) (L : Fin (2 ^ n + 1)) : Prop :=
  t ≤ n ∧ (L : ℕ) ≠ 0 ∧ ((L : ℕ) - 1) / 2 ^ (n - t) % 2 = 1

/-- The next digit is zero, and the state is not zero. -/
def Low (n t : ℕ) (L : Fin (2 ^ n + 1)) : Prop :=
  t ≤ n ∧ (L : ℕ) ≠ 0 ∧ ((L : ℕ) - 1) / 2 ^ (n - t) % 2 = 0

lemma high_iff (t : ℕ) (L : Fin (2 ^ n + 1)) :
    (finVal n L ≠ 0 ∧ finBit n t (finVal n L) = 1) ↔ High n t L := by
  rw [Ne, finVal_eq_zero_iff, finBit_eq, High]
  by_cases h : t ≤ n
  · simp [h]
  · simp [h]

/-- What the prices before period `t` show about `L`: nothing in periods `0` and `1`, and later
whether `L = 0` and, if not, the first `t - 1` digits of `L - 1`. -/
def known (n t : ℕ) (L : Fin (2 ^ n + 1)) : ℕ :=
  if t ≤ 1 then 0 else if (L : ℕ) = 0 then 0 else 1 + ((L : ℕ) - 1) / 2 ^ (n - (t - 1))

lemma known_mono {t t' : ℕ} {L L' : Fin (2 ^ n + 1)} (h : t ≤ t')
    (hL : known n t' L = known n t' L') :
    known n t L = known n t L' := by
  unfold known at *
  by_cases h1 : t ≤ 1
  · simp [h1]
  have h1' : ¬ t' ≤ 1 := by omega
  simp only [h1, h1', ite_false] at *
  by_cases h2 : (L : ℕ) = 0 <;> by_cases h2' : (L' : ℕ) = 0
  · simp [h2, h2']
  · simp only [h2, h2', ite_true, ite_false] at hL; exact absurd hL.symm (by simp)
  · simp only [h2, h2', ite_true, ite_false] at hL; exact absurd hL (by simp)
  · simp only [h2, h2', ite_false] at hL ⊢
    have e : 2 ^ (n - (t - 1)) = 2 ^ (n - (t' - 1)) * 2 ^ ((n - (t - 1)) - (n - (t' - 1))) := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_left_cancel hL]

lemma price_congr {t u : ℕ} {L L' : Fin (2 ^ n + 1)} (h : known n t L = known n t L') (hu : 1 ≤ u)
    (hut : u < t) : price₂ (finBit n) u (finVal n L) = price₂ (finBit n) u (finVal n L') := by
  have h' := known_mono (t := u + 1) hut h
  unfold known at h'
  have h1 : ¬ u + 1 ≤ 1 := by omega
  simp only [h1, ite_false, Nat.add_sub_cancel] at h'
  unfold price₂
  simp only [finVal_eq_zero_iff, finBit_eq]
  by_cases h2 : (L : ℕ) = 0 <;> by_cases h2' : (L' : ℕ) = 0
  · simp [h2, h2']
  · simp only [h2, h2', ite_true, ite_false] at h'; exact absurd h'.symm (by simp)
  · simp only [h2, h2', ite_true, ite_false] at h'; exact absurd h' (by simp)
  · simp only [h2, h2', ite_false] at h' ⊢
    rw [Nat.add_left_cancel h']

lemma known_eq_assemble (t : ℕ) (L : Fin (2 ^ n + 1)) :
    (fun x : ℕ → ℝ ↦ if t ≤ 1 then 0 else if x 1 = 1 then 0 else 1 + assemble (min (t - 1) n) x)
      (fun u ↦ if 1 ≤ u ∧ u < t then price₂ (finBit n) u (finVal n L) else 0) = known n t L := by
  unfold known
  dsimp only
  by_cases h1 : t ≤ 1
  · simp [h1]
  have h1t : 1 ≤ 1 ∧ 1 < t := ⟨le_rfl, by omega⟩
  simp only [h1, ite_false, h1t, and_self, ite_true]
  by_cases h2 : (L : ℕ) = 0
  · have : price₂ (finBit n) 1 (finVal n L) = 1 := ite_eq_left ((finVal_eq_zero_iff L).2 h2)
    simp [h2, this]
  have h3 : price₂ (finBit n) 1 (finVal n L) ≠ 1 := by
    unfold price₂
    simp only [finVal_eq_zero_iff, h2, ite_false]
    split_ifs <;> norm_num
  simp only [h2, h3, ite_false]
  congr 1
  -- the digits of `L - 1`
  have hL : (L : ℕ) - 1 < 2 ^ n := by have := L.2; omega
  have key : ∀ m, m ≤ min (t - 1) n → assemble m (fun u ↦ if 1 ≤ u ∧ u < t then
      price₂ (finBit n) u (finVal n L) else 0) = ((L : ℕ) - 1) / 2 ^ (n - m) := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, Nat.div_eq_of_lt hL]; rfl
    | succ m ih =>
      intro hm
      have hm1 : m + 1 ≤ t - 1 := hm.trans (min_le_left _ _)
      have hm2 : m + 1 ≤ n := hm.trans (min_le_right _ _)
      have h4 : 1 ≤ m + 1 ∧ m + 1 < t := ⟨by omega, by omega⟩
      rw [assemble, ih (by omega), ite_eq_left h4]
      simp only [price₂_eq_two_iff, high_iff, High, hm2, h2, ne_eq, not_false_eq_true, true_and]
      have e : 2 ^ (n - m) = 2 ^ (n - (m + 1)) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [e, ← Nat.div_div_eq_div_mul]
      split_ifs <;> omega
  rw [key _ le_rfl]
  rcases le_total (t - 1) n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.sub_self, show n - (t - 1) = 0 by omega]

/-! ### Counting -/

lemma sub_block {M e : ℕ} (he : 0 < e) (h : M / e % 2 = 1) :
    e ≤ M ∧ (M - e) / e = M / e - 1 ∧ (M - e) / (e * 2) = M / (e * 2) := by
  have h1 : e ≤ M := by
    by_contra hcon
    rw [Nat.div_eq_of_lt (not_le.1 hcon)] at h; omega
  have h2 : (M - e) / e = M / e - 1 := by
    rw [Nat.div_eq_sub_div he h1]; rfl
  refine ⟨h1, h2, ?_⟩
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h2]
  generalize M / e = q at h
  omega

lemma add_block {M e : ℕ} (he : 0 < e) (h : M / e % 2 = 0) :
    (M + e) / e = M / e + 1 ∧ (M + e) / (e * 2) = M / (e * 2) := by
  have h2 : (M + e) / e = M / e + 1 := Nat.add_div_right _ he
  refine ⟨h2, ?_⟩
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h2]
  generalize M / e = q at h
  omega

open Classical in
/-- Among the states with given earlier digits, at least as many have the next digit zero as one. -/
lemma card_high_le (t k : ℕ) :
    (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ known n t L = k ∧ High n t L).card ≤
      (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ known n t L = k ∧ Low n t L).card := by
  refine Finset.card_le_card_of_injOn
    (fun L ↦ ⟨(L : ℕ) - 2 ^ (n - t), (Nat.sub_le _ _).trans_lt L.2⟩) ?_ ?_
  · intro L hL
    obtain ⟨hk, htn, hL0, hodd⟩ := (Finset.mem_filter.1 hL).2
    obtain ⟨h1, h2, h3⟩ := sub_block (Nat.two_pow_pos (n - t)) hodd
    have h0 : (L : ℕ) - 2 ^ (n - t) ≠ 0 := by omega
    have e1 : (L : ℕ) - 2 ^ (n - t) - 1 = (L : ℕ) - 1 - 2 ^ (n - t) := by omega
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, htn, h0, ?_⟩)
    · rw [← hk]
      unfold known
      dsimp only
      by_cases h4 : t ≤ 1
      · simp [h4]
      · simp only [h4, h0, hL0, ite_false]
        rw [e1, show n - (t - 1) = n - t + 1 by omega, pow_succ, h3]
    · dsimp only
      rw [e1, h2]; omega
  · intro L hL L' hL' h
    obtain ⟨-, -, hL0, hodd⟩ := (Finset.mem_filter.1 hL).2
    obtain ⟨-, -, hL0', hodd'⟩ := (Finset.mem_filter.1 hL').2
    have h1 := (sub_block (Nat.two_pow_pos (n - t)) hodd).1
    have h1' := (sub_block (Nat.two_pow_pos (n - t)) hodd').1
    have h2 : (L : ℕ) - 2 ^ (n - t) = (L' : ℕ) - 2 ^ (n - t) := congrArg Fin.val h
    exact Fin.ext (by omega)

open Classical in
/-- Every digit is one in half of the states other than zero. -/
lemma card_high {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    2 * (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L).card = 2 ^ n := by
  have h1 : (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L).card ≤
      (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ Low n t L).card := by
    refine Finset.card_le_card_of_injOn
      (fun L ↦ ⟨(L : ℕ) - 2 ^ (n - t), (Nat.sub_le _ _).trans_lt L.2⟩) ?_ ?_
    · intro L hL
      obtain ⟨-, hL0, hodd⟩ := (Finset.mem_filter.1 hL).2
      obtain ⟨h1, h2, h3⟩ := sub_block (Nat.two_pow_pos (n - t)) hodd
      have e1 : (L : ℕ) - 2 ^ (n - t) - 1 = (L : ℕ) - 1 - 2 ^ (n - t) := by omega
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, htn, ?_, ?_⟩)
      · dsimp only; omega
      · dsimp only; rw [e1, h2]; omega
    · intro L hL L' hL' h
      obtain ⟨-, hL0, hodd⟩ := (Finset.mem_filter.1 hL).2
      obtain ⟨-, hL0', hodd'⟩ := (Finset.mem_filter.1 hL').2
      have h1 := (sub_block (Nat.two_pow_pos (n - t)) hodd).1
      have h1' := (sub_block (Nat.two_pow_pos (n - t)) hodd').1
      have h2 : (L : ℕ) - 2 ^ (n - t) = (L' : ℕ) - 2 ^ (n - t) := congrArg Fin.val h
      exact Fin.ext (by omega)
  have hpow : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
  have hpow2 : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 : (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ Low n t L).card ≤
      (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L).card := by
    -- adding `2 ^ (n - t)` does not lead out of the range
    have hbd : ∀ L : Fin (2 ^ n + 1), Low n t L → (L : ℕ) + 2 ^ (n - t) < 2 ^ n + 1 := by
      rintro L ⟨-, hL0, heven⟩
      have hL := L.2
      have h3 : ((L : ℕ) - 1) / 2 ^ (n - t) < 2 ^ t := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← hpow]; omega
      have h4 : ((L : ℕ) - 1) / 2 ^ (n - t) + 1 < 2 ^ t := by
        generalize ((L : ℕ) - 1) / 2 ^ (n - t) = q at h3 heven
        omega
      have h5 : ((L : ℕ) - 1 + 2 ^ (n - t)) / 2 ^ (n - t) < 2 ^ t := by
        rw [(add_block (Nat.two_pow_pos (n - t)) heven).1]; exact h4
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← hpow] at h5
      omega
    refine Finset.card_le_card_of_injOn (fun L ↦ if h : (L : ℕ) + 2 ^ (n - t) < 2 ^ n + 1 then
      ⟨(L : ℕ) + 2 ^ (n - t), h⟩ else L) ?_ ?_
    · intro L hL
      have hlow := (Finset.mem_filter.1 hL).2
      obtain ⟨-, hL0, heven⟩ := id hlow
      obtain ⟨h1, -⟩ := add_block (Nat.two_pow_pos (n - t)) heven
      simp only [hbd L hlow, dite_true]
      have hpos := Nat.two_pow_pos (n - t)
      have e1 : (L : ℕ) + 2 ^ (n - t) - 1 = (L : ℕ) - 1 + 2 ^ (n - t) := by omega
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, htn, ?_, ?_⟩)
      · change (L : ℕ) + 2 ^ (n - t) ≠ 0; omega
      · change ((L : ℕ) + 2 ^ (n - t) - 1) / 2 ^ (n - t) % 2 = 1
        rw [e1, h1]
        generalize ((L : ℕ) - 1) / 2 ^ (n - t) = q at heven
        omega
    · intro L hL L' hL' h
      have hlow := (Finset.mem_filter.1 hL).2
      have hlow' := (Finset.mem_filter.1 hL').2
      simp only [hbd L hlow, hbd L' hlow', dite_true, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
  -- the two sets make up all states other than zero
  have h3 : (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L).card +
      (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ Low n t L).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L) ∪
          (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ Low n t L) = Finset.univ.erase 0 := by
        ext L
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, High, Low, htn]
        have h4 : L ≠ 0 ↔ (L : ℕ) ≠ 0 := by rw [Ne, Fin.ext_iff]; rfl
        rw [h4]
        rcases Nat.mod_two_eq_zero_or_one (((L : ℕ) - 1) / 2 ^ (n - t)) with h | h <;> simp [h]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · refine Finset.disjoint_filter.2 fun L _ h h' ↦ ?_
      have := h.2.2; have := h'.2.2; omega
  omega

/-! ### The equilibrium -/

/-- The uniform distribution on `{0, …, N}`. -/
abbrev unif (n : ℕ) : Measure (Fin (2 ^ n + 1)) := uniformOn univ

lemma unif_real (s : Finset (Fin (2 ^ n + 1))) :
    (unif n).real s = s.card / ((2 : ℝ) ^ n + 1) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Fintype.card_fin]
  push_cast; rfl

instance (n : ℕ) : IsProbabilityMeasure (unif n) :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

lemma unif_singleton_ne_zero (L : Fin (2 ^ n + 1)) : unif n {L} ≠ 0 := by
  rw [uniformOn_univ, Measure.count_singleton]
  exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)).ne'

open Classical in
lemma unif_first_report {y : ℝ} (hy : y ∈ Ioc (1 : ℝ) (3 / 2)) :
    y * (unif n).real {L | y ≤ 1 + finVal n L / 2} ≤ 1 := by
  have hN : (0 : ℝ) < 2 ^ n + 1 := by positivity
  set a : ℝ := 2 * (2 ^ n + 1) * (y - 1) with ha
  have ha0 : 0 ≤ a := by have := hy.1; have : 0 ≤ y - 1 := by linarith
                         positivity
  have haN : a ≤ 2 ^ n + 1 := by rw [ha]; nlinarith [hy.2]
  have e : {L | y ≤ 1 + finVal n L / 2} =
      ↑(Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ ⌈a⌉₊ ≤ (L : ℕ)) := by
    ext L
    simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, Nat.ceil_le, finVal]
    rw [ha]
    constructor
    · intro h
      have h1 : 2 * (y - 1) ≤ (L : ℕ) / ((2 : ℝ) ^ n + 1) := by linarith
      rw [le_div_iff₀ hN] at h1; linarith
    · intro h
      have h1 : 2 * (y - 1) ≤ (L : ℕ) / ((2 : ℝ) ^ n + 1) := by rw [le_div_iff₀ hN]; linarith
      linarith
  have hcard : (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ ⌈a⌉₊ ≤ (L : ℕ)).card ≤
      2 ^ n + 1 - ⌈a⌉₊ := by
    rw [← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn (fun L ↦ (L : ℕ)) (fun L hL ↦ ?_) fun L _ L' _ h ↦ Fin.ext h
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hL).2, L.2⟩)
  have hceil : ⌈a⌉₊ ≤ 2 ^ n + 1 := by rw [Nat.ceil_le]; exact_mod_cast haN
  have hcard' : ((Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ ⌈a⌉₊ ≤ (L : ℕ)).card : ℝ) ≤
      2 ^ n + 1 - a := by
    have h1 : ((Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ ⌈a⌉₊ ≤ (L : ℕ)).card : ℝ) ≤
        ((2 ^ n + 1 - ⌈a⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub hceil] at h1
    push_cast at h1
    linarith [Nat.le_ceil a]
  rw [e, unif_real, ← mul_div_assoc, div_le_one hN]
  have h2 := mul_le_mul_of_nonneg_left hcard' (by linarith [hy.1] : 0 ≤ y)
  have h3 : y * (2 ^ n + 1 - a) = (2 ^ n + 1) * (y * (3 - 2 * y)) := by rw [ha]; ring
  have h4 : y * (3 - 2 * y) ≤ 1 := by nlinarith [hy.1, hy.2]
  nlinarith

/-- The economies of Proposition 2(ii). -/
abbrev finiteEconomy (n : ℕ) : Economy market (Fin (2 ^ n + 1)) := economy (unit01_finVal n)

lemma measurableEmbedding_finVal (n : ℕ) : MeasurableEmbedding (finVal n) := by
  refine ⟨fun L L' h ↦ Fin.ext ?_, measurable_of_countable _,
    fun _ _ ↦ (Set.toFinite _).measurableSet⟩
  rw [← floor_finVal L, ← floor_finVal L', h]

open Classical in
/-- The sellers of the second good choose their prices by the `n` binary digits of `L - 1`, where
`L` is uniform on `{0, …, N}`. -/
lemma digitPrior_finBit (n : ℕ) : DigitPrior (finVal n) (finBit n) (unif n) (known n) where
  first_report _ hy := unif_first_report hy
  measurable _ := measurable_of_countable _
  mono _ _ _ _ htt' h := known_mono htt' h
  pos _ := Eventually.of_forall fun L h ↦ unif_singleton_ne_zero L
    (measure_mono_null (singleton_subset_iff.2 (by exact rfl)) h)
  price_congr _ _ _ h _ hu hut := TwoGoods.price_congr h hu hut
  decode t ht := by
    refine ⟨fun x ↦ if t ≤ 1 then 0 else if x 1 = 1 then 0 else
      1 + assemble (min (t - 1) n) x, ?_, fun L ↦ known_eq_assemble t L⟩
    split_ifs
    · exact measurable_const
    · exact Measurable.ite ((measurable_pi_apply 1) (measurableSet_singleton 1)) measurable_const
        ((measurable_assemble _).const_add 1)
  half t ht L := by
    have e1 : known n t ⁻¹' {known n t L} ∩ {z | finVal n z ≠ 0 ∧ finBit n t (finVal n z) = 1} =
        ↑(Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦ known n t L' = known n t L ∧
          High n t L') := by
      ext L'
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, high_iff,
        Finset.coe_filter, Finset.mem_univ, true_and]
    have e2 : known n t ⁻¹' {known n t L} =
        ↑(Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦ known n t L' = known n t L) := by
      ext L'; simp
    rw [e1, e2, unif_real, unif_real, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := card_high_le (n := n) t (known n t L)
    have h2 : (Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦
          known n t L' = known n t L ∧ High n t L').card +
        (Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦
          known n t L' = known n t L ∧ Low n t L').card ≤
        (Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦ known n t L' = known n t L).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun L' hL' ↦ ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hL' ⊢
        tauto
      · refine Finset.disjoint_filter.2 fun L' _ h h' ↦ ?_
        have := h.2.2.2; have := h'.2.2.2; omega
    have h3 : 2 * ((Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦
          known n t L' = known n t L ∧ High n t L').card : ℝ) ≤
        (Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦ known n t L' = known n t L).card := by
      have := h1.trans (Nat.le_sub_of_add_le' h2)
      exact_mod_cast (by omega : 2 * (Finset.univ.filter fun L' : Fin (2 ^ n + 1) ↦
          known n t L' = known n t L ∧ High n t L').card ≤ _)
    have hN : (0 : ℝ) < 2 ^ n + 1 := by positivity
    nlinarith

/-- If the pricing error is `1/2` whenever the digit is one, and zero otherwise, the expected sum
over the periods `1, …, n` is `N / (N + 1) * n / 4`, the largest sum is `n / 2`, and there are no
later errors. -/
lemma sum_of_finBit {Γ : Fin (2 ^ n + 1) → ℕ → ℝ} (h : ∀ L t, 1 ≤ t →
    Γ L t = if finVal n L ≠ 0 ∧ finBit n t (finVal n L) = 1 then 1 / 2 else 0) :
    ∫ L, ∑ t ∈ Finset.Icc 1 n, Γ L t ∂(unif n) = 2 ^ n / (2 ^ n + 1) * (n / 4) ∧
      IsGreatest (range fun L ↦ ∑ t ∈ Finset.Icc 1 n, Γ L t) (n / 2) ∧
      ∀ L, ∀ t > n, Γ L t = 0 := by
  classical
  have hΓ : ∀ L : Fin (2 ^ n + 1), ∀ t, 1 ≤ t → Γ L t = if High n t L then 1 / 2 else 0 :=
    fun L t ht ↦ by rw [h L t ht]; simp only [high_iff]
  have hsum : ∀ L : Fin (2 ^ n + 1), ∑ t ∈ Finset.Icc 1 n, Γ L t =
      ∑ t ∈ Finset.Icc 1 n, if High n t L then (1 : ℝ) / 2 else 0 := fun L ↦
    Finset.sum_congr rfl fun t ht ↦ hΓ L t (Finset.mem_Icc.1 ht).1
  refine ⟨?_, ⟨?_, ?_⟩, fun L t ht ↦ ?_⟩
  · -- the expected sum
    simp only [hsum]
    rw [integral_finsetSum _ fun t _ ↦ Integrable.of_finite]
    have h1 : ∀ t ∈ Finset.Icc 1 n, ∫ L, (if High n t L then (1 : ℝ) / 2 else 0) ∂(unif n) =
        2 ^ n / (2 ^ n + 1) / 4 := by
      intro t ht
      obtain ⟨ht1, htn⟩ := Finset.mem_Icc.1 ht
      have h2 : (fun L ↦ if High n t L then (1 : ℝ) / 2 else 0) =
          (↑(Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L) :
            Set (Fin (2 ^ n + 1))).indicator fun _ ↦ (1 : ℝ) / 2 := by
        funext L; simp [indicator]
      rw [h2, integral_indicator (Finset.measurableSet _), setIntegral_const, unif_real,
        smul_eq_mul]
      have h3 : (2 : ℝ) * (Finset.univ.filter fun L : Fin (2 ^ n + 1) ↦ High n t L).card =
          2 ^ n := by
        exact_mod_cast card_high ht1 htn
      rw [← h3]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]; ring
  · -- the largest sum is reached if all digits are one
    refine ⟨Fin.last _, ?_⟩
    dsimp only
    rw [hsum]
    have h1 : ∀ t ∈ Finset.Icc 1 n, (if High n t (Fin.last (2 ^ n)) then (1 : ℝ) / 2 else 0) =
        1 / 2 := by
      intro t ht
      obtain ⟨ht1, htn⟩ := Finset.mem_Icc.1 ht
      refine ite_eq_left ⟨htn, by simp, ?_⟩
      have hpow : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
      have hpos := Nat.two_pow_pos (n - t)
      have hpos' := Nat.two_pow_pos (t - 1)
      have h2 : (2 ^ n - 1) / 2 ^ (n - t) = 2 ^ t - 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [Nat.sub_mul, one_mul, mul_comm (2 ^ t), ← hpow]
          exact Nat.sub_le_sub_left hpos _
        · rw [Nat.sub_add_cancel (Nat.two_pow_pos t), mul_comm, ← hpow]
          exact Nat.sub_lt (Nat.two_pow_pos n) one_pos
      rw [Fin.val_last, h2]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]; ring
  · rintro _ ⟨L, rfl⟩
    dsimp only
    rw [hsum]
    calc _ ≤ ∑ t ∈ Finset.Icc 1 n, (1 : ℝ) / 2 := Finset.sum_le_sum fun t _ ↦ by
          split_ifs <;> norm_num
      _ = _ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]; ring
  · have h1 : ¬ High n t L := fun h ↦ absurd h.1 (not_le.2 ht)
    rw [hΓ L t (by omega), ite_eq_right h1]

open Classical in
/-- **Proposition 2(ii).** In the two-good model with linear inverse demand, give equal weight to
`N + 1` permanent states, where `N = 2 ^ n`. Each state has a unique regular competitive
equilibrium. A Nash equilibrium under (C) has uniform asks and full sales. Over dates `1` through
`n`, expected cumulative pricing error is `(N / (N + 1)) * (n / 4)` and the largest cumulative
error is `n / 2`. The initial error is at most `1/2` and all errors after date `n` vanish. -/
theorem exists_finite_prior {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∃ E : Economy market (Fin (2 ^ n + 1)),
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ θ, E.ContinuousClearing θ) ∧
      (∀ θ, ∃ p, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → Fin (2 ^ n + 1)) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal ((uniformOn univ).map fun θ _ ↦ θ) β
          (fun j _ ↦ φ j) a ∧
        ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) =
          2 ^ n / (2 ^ n + 1) * (n / 4) ∧
        (∀ θ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧ E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        IsGreatest (range fun θ ↦ ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ) (n / 2) ∧
        ∀ θ, E.Γ (a (fun _ ↦ θ) 0).posted θ ≤ 1 / 2 ∧
          ∀ t > n, E.Γ (a (fun _ ↦ θ) t).posted θ = 0 := by
  have hnash := nash (hval := unit01_finVal n) (hbit := measurable_finBit n) hβ0 hβ1
    (measurableEmbedding_finVal n) (digitPrior_finBit n)
  obtain ⟨h1, h2, h3⟩ := sum_of_finBit (n := n) fun L t ht ↦
    Γ_eq (hval := unit01_finVal n) (hbit := measurable_finBit n) L ht
  refine ⟨finiteEconomy n, meanEconomy_unitMarket, continuousClearing,
    fun θ ↦ ⟨_, W_eq θ, isRegular θ⟩, _, _, hnash.1, h1, sells_out, h2,
    fun θ ↦ ⟨?_, fun t ht ↦ h3 θ t ht⟩⟩
  rw [Γ_zero]
  have := (unit01_finVal n θ).2; linarith

end TwoGoods

end PostedPrices
