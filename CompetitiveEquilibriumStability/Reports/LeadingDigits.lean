/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Digits

/-!
# The binary digits after the first one that is not zero

The example in Online Appendix OA.10 uses the binary digits of a number `U` that follow the first
digit that is not zero.

* `lead U`: the position of this first digit, and `later t U`, the `t`th digit after it;
* `leadSet m`: the numbers for which this position is `m`, that is, the interval `[2⁻ᵐ, 2¹⁻ᵐ)`;
* `setIntegral_leadSet`: the numbers in `leadSet m` whose digit `later t` is `1` arise from those
  for which it is `0` if one adds `2^(-(m + t))`, which changes no other digit;
* `setIntegral_le_of_pair`: the consequence that is used in the example.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- The position of the first binary digit of `U` that is not zero, and `0` if there is none. -/
def lead (U : ℝ) : ℕ := sInf {n | digit n U = 1}

/-- Read the binary digit at offset `t` from the leading one of `U`. For zero the result is
always zero. -/
def later (t : ℕ) (U : ℝ) : ℕ := digit (lead U + t) U

/-- The numbers whose first binary digit that is not zero has the position `m`. -/
def leadSet (m : ℕ) : Set ℝ := {U | block m U = 1}

lemma measurable_lead : Measurable lead := by
  have hd : ∀ m, MeasurableSet {U : ℝ | digit m U = 1} := fun m ↦
    measurable_digit m (measurableSet_singleton 1)
  refine measurable_to_countable' fun n ↦ ?_
  have : lead ⁻¹' {n} = ({U | digit n U = 1} ∩ ⋂ m, ⋂ (_ : m < n), {U | digit m U = 1}ᶜ) ∪
      ({_U : ℝ | n = 0} ∩ ⋂ m, {U | digit m U = 1}ᶜ) := by
    ext U
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_compl_iff]
    constructor
    · intro h
      by_cases hne : {n | digit n U = 1}.Nonempty
      · left
        have h1 := Nat.sInf_mem hne
        change digit (lead U) U = 1 at h1
        rw [h] at h1
        exact ⟨h1, fun m hm ↦ by rw [← h] at hm; exact Nat.notMem_of_lt_sInf hm⟩
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨?_, fun m hm ↦ ?_⟩
        · rw [← h, lead, hne, Nat.sInf_empty]
        · have : m ∈ {n | digit n U = 1} := hm
          rw [hne] at this; exact this
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact IsLeast.csInf_eq ⟨h1, fun m hm ↦ not_lt.1 fun h3 ↦ h2 m h3 hm⟩
      · have : {n | digit n U = 1} = ∅ := eq_empty_of_forall_notMem fun m hm ↦ h2 m hm
        rw [lead, this, Nat.sInf_empty, h1]
  rw [this]
  exact ((hd n).inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    (hd m).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m ↦ (hd m).compl))

lemma measurable_later (t : ℕ) : Measurable (later t) := by
  have h1 : Measurable fun z : ℕ × ℝ ↦ digit (z.1 + t) z.2 :=
    measurable_from_prod_countable_right fun n ↦ measurable_digit (n + t)
  have h2 : Measurable fun U : ℝ ↦ (lead U, U) := measurable_lead.prodMk measurable_id
  have h3 : later t = (fun z : ℕ × ℝ ↦ digit (z.1 + t) z.2) ∘ fun U : ℝ ↦ (lead U, U) := by
    funext U; simp only [Function.comp_apply, later]
  rw [h3]; exact h1.comp h2

lemma later_eq (t : ℕ) (U : ℝ) : later t U = 0 ∨ later t U = 1 := digit_eq _ _

@[simp] lemma block_at_zero (n : ℕ) : block n 0 = 0 := by simp [block]

@[simp] lemma later_zero (t : ℕ) : later t 0 = 0 := by simp [later, digit]

lemma lead_eq {m : ℕ} {U : ℝ} (hU : U ∈ leadSet m) : lead U = m := by
  have h1 : block m U = 1 := hU
  refine IsLeast.csInf_eq ⟨show block m U % 2 = 1 by rw [h1], fun i hi ↦ not_lt.1 fun h ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h2 : block m U = block m 0 := by rw [← block_succ_div, h1]; simp
  have h3 := digit_congr (Nat.lt_succ_iff.1 h) h2
  have h4 : digit i U = 1 := hi
  rw [h4] at h3; simp [digit] at h3

lemma later_of_mem {m : ℕ} {U : ℝ} (hU : U ∈ leadSet m) (t : ℕ) : later t U = digit (m + t) U := by
  rw [later, lead_eq hU]

lemma leadSet_eq (m : ℕ) : leadSet m = Ico ((1 / 2 : ℝ) ^ m) (2 * (1 / 2) ^ m) := by
  ext U
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have e : (1 / 2 : ℝ) ^ m = (2 ^ m)⁻¹ := by rw [one_div, inv_pow]
  rw [leadSet, mem_ofPred_eq, block, Nat.floor_eq_iff' one_ne_zero, mem_Ico, e]
  have h3 : (2 ^ m)⁻¹ * (2 : ℝ) ^ m = 1 := inv_mul_cancel₀ h2.ne'
  constructor
  · rintro ⟨h4, h5⟩
    push_cast at h4 h5
    constructor
    · rw [inv_le_iff_one_le_mul₀ h2, mul_comm]; exact h4
    · rw [← div_eq_mul_inv, lt_div_iff₀ h2, mul_comm]; linarith
  · rintro ⟨h4, h5⟩
    push_cast
    constructor
    · rw [inv_le_iff_one_le_mul₀ h2, mul_comm] at h4; exact h4
    · rw [← div_eq_mul_inv, lt_div_iff₀ h2, mul_comm] at h5; linarith

lemma measurableSet_leadSet (m : ℕ) : MeasurableSet (leadSet m) := by
  rw [leadSet_eq]; exact measurableSet_Ico

lemma volume_leadSet (m : ℕ) : volume.real (leadSet m) = (1 / 2) ^ m := by
  rw [leadSet_eq, Real.volume_real_Ico_of_le (by nlinarith [pow_pos (one_half_pos (α := ℝ)) m])]
  ring

lemma volume_leadSet_ne_top (m : ℕ) : volume (leadSet m) ≠ ⊤ := by
  rw [leadSet_eq]; exact measure_Ico_lt_top.ne

lemma pairwise_disjoint_leadSet : Pairwise (Function.onFun Disjoint leadSet) := fun _ _ h ↦
  disjoint_left.2 fun _ h1 h2 ↦ h ((lead_eq h1).symm.trans (lead_eq h2))

lemma block_add {U : ℝ} (hU : 0 ≤ U) (n : ℕ) : block n (U + (1 / 2) ^ n) = block n U + 1 := by
  have : (2 : ℝ) ^ n * (U + (1 / 2) ^ n) = 2 ^ n * U + 1 := by
    rw [mul_add, ← mul_pow]; norm_num
  rw [block, this, Nat.floor_add_one (by positivity)]; rfl

/-- If the `n + 1`st binary digit is `0`, adding `2^(-(n + 1))` changes this digit and no earlier
one. -/
lemma block_add_of_digit {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (h : digit (n + 1) U = 0) :
    block n (U + (1 / 2) ^ (n + 1)) = block n U ∧ digit (n + 1) (U + (1 / 2) ^ (n + 1)) = 1 := by
  have h1 := block_add hU (n + 1)
  have h2 : block (n + 1) U % 2 = 0 := h
  constructor
  · rw [← block_succ_div n (U + _), ← block_succ_div n U, h1]; omega
  · rw [digit, h1]; omega

/-- The numbers with first digit at the position `m` and with `later t` equal to `d`. -/
def leadPart (m t d : ℕ) : Set ℝ := leadSet m ∩ {U | digit (m + t) U = d}

lemma measurableSet_leadPart (m t d : ℕ) : MeasurableSet (leadPart m t d) :=
  (measurableSet_leadSet m).inter (measurable_digit _ (measurableSet_singleton d))

lemma nonneg_of_mem_leadSet {m : ℕ} {U : ℝ} (h : U ∈ leadSet m) : 0 < U := by
  rw [leadSet_eq] at h; exact (pow_pos one_half_pos m).trans_le h.1

/-- Adding `2^(-(m + t))` turns `later t` from `0` into `1` and changes nothing before. -/
lemma leadPart_add {m t : ℕ} {U : ℝ} (h : U ∈ leadPart m (t + 1) 0) :
    U + (1 / 2) ^ (m + (t + 1)) ∈ leadPart m (t + 1) 1 ∧
      ∀ s ≤ t, later s (U + (1 / 2) ^ (m + (t + 1))) = later s U := by
  obtain ⟨h1, h2⟩ := block_add_of_digit (n := m + t) (nonneg_of_mem_leadSet h.1).le h.2
  have h3 : U + (1 / 2) ^ (m + (t + 1)) ∈ leadSet m :=
    (block_congr (Nat.le_add_right m t) h1).trans h.1
  refine ⟨⟨h3, h2⟩, fun s hs ↦ ?_⟩
  rw [later_of_mem h3, later_of_mem h.1]
  exact digit_congr (Nat.add_le_add_left hs m) h1

lemma preimage_leadPart (m t : ℕ) :
    (fun U : ℝ ↦ U + (1 / 2) ^ (m + (t + 1))) ⁻¹' leadPart m (t + 1) 1 = leadPart m (t + 1) 0 := by
  ext U
  refine ⟨fun h ↦ ?_, fun h ↦ (leadPart_add h).1⟩
  have h2 : digit (m + (t + 1)) (U + (1 / 2) ^ (m + (t + 1))) = 1 := h.2
  have hU : 0 ≤ U := by
    by_contra h0
    rw [not_le] at h0
    have h3 : block (m + (t + 1)) (U + (1 / 2) ^ (m + (t + 1))) = 0 := by
      refine Nat.floor_eq_zero.2 ?_
      rw [mul_add, ← mul_pow]
      have : (2 : ℝ) ^ (m + (t + 1)) * U < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      norm_num; exact this
    rw [digit, h3] at h2; simp at h2
  have h4 := block_add hU (m + (t + 1))
  have h5 : digit (m + (t + 1)) U = 0 := by
    rw [digit, h4] at h2; unfold digit; omega
  have h6 : U + (1 / 2) ^ (m + (t + 1)) ∈ leadSet m := h.1
  exact ⟨(block_congr (Nat.le_add_right m t) (block_add_of_digit hU h5).1).symm.trans h6, h5⟩

/-- An integral over the numbers with first digit at the position `m` as an integral over pairs of
numbers that differ only in the digit `later (t + 1)` and the ones after it. -/
lemma setIntegral_leadSet (m t : ℕ) {f : ℝ → ℝ} (hf : IntegrableOn f (leadSet m)) :
    ∫ U in leadSet m, f U = ∫ U in leadPart m (t + 1) 0,
      (f U + f (U + (1 / 2) ^ (m + (t + 1)))) := by
  have hsub : ∀ d, leadPart m (t + 1) d ⊆ leadSet m := fun d ↦ inter_subset_left
  have hU : leadSet m = leadPart m (t + 1) 0 ∪ leadPart m (t + 1) 1 := by
    ext U
    constructor
    · intro h
      rcases digit_eq (m + (t + 1)) U with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h) <;> exact h.1
  have hdis : Disjoint (leadPart m (t + 1) 0) (leadPart m (t + 1) 1) :=
    disjoint_left.2 fun U h h' ↦ by
      have h1 : digit (m + (t + 1)) U = 0 := h.2
      have h2 : digit (m + (t + 1)) U = 1 := h'.2
      omega
  have hmp := measurePreserving_add_right (volume : Measure ℝ) ((1 / 2) ^ (m + (t + 1)))
  have hemb := (MeasurableEquiv.addRight ((1 / 2 : ℝ) ^ (m + (t + 1)))).measurableEmbedding
  have e1 : ∫ U in leadPart m (t + 1) 1, f U =
      ∫ U in leadPart m (t + 1) 0, f (U + (1 / 2) ^ (m + (t + 1))) := by
    rw [← preimage_leadPart]
    exact (hmp.setIntegral_preimage_emb hemb f _).symm
  have hi : IntegrableOn (fun U ↦ f (U + (1 / 2) ^ (m + (t + 1)))) (leadPart m (t + 1) 0) := by
    rw [← preimage_leadPart]
    exact (hmp.integrableOn_comp_preimage hemb).2 (hf.mono_set (hsub 1))
  conv_lhs => rw [hU]
  rw [setIntegral_union hdis (measurableSet_leadPart _ _ _) (hf.mono_set (hsub 0))
    (hf.mono_set (hsub 1)), e1, integral_add (hf.mono_set (hsub 0)) hi]

/-- If the values of `f` at any two numbers that differ only in the digit `later (t + 1)` and the
ones after it add up to at most `-1`, the integral of `f` over the numbers with first digit at `m`
is at most `-1/2` times their measure. -/
lemma setIntegral_le_of_pair {m t : ℕ} {f : ℝ → ℝ} (hf : IntegrableOn f (leadSet m))
    (h : ∀ U ∈ leadPart m (t + 1) 0, f U + f (U + (1 / 2) ^ (m + (t + 1))) ≤ -1) :
    ∫ U in leadSet m, f U ≤ -((1 / 2) ^ m / 2) := by
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (leadSet m) :=
    integrableOn_const (volume_leadSet_ne_top m)
  have h1 := setIntegral_leadSet m t (f := fun U ↦ f U + 1 / 2) (hf.add hc)
  have h2 : ∫ U in leadPart m (t + 1) 0, ((f U + 1 / 2) +
      (f (U + (1 / 2) ^ (m + (t + 1))) + 1 / 2)) ≤ 0 := by
    refine setIntegral_nonpos (measurableSet_leadPart _ _ _) fun U hU ↦ ?_
    linarith [h U hU]
  rw [← h1] at h2
  rw [integral_add hf hc, setIntegral_const, volume_leadSet, smul_eq_mul] at h2
  linarith

/-- Let `f ≤ 0` on `(0,1)`, and suppose that, for all numbers below `w`, the values of `f` at any
two numbers that differ only in the digit `later (t + 1)` and the ones after it add up to at most
`-1`. Then the integral of `f` over `(0,1)` is at most `-w/4`. -/
lemma integral_le_of_pairs {t : ℕ} {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 1)) (h0 : ∀ U ∈ Ioo (0 : ℝ) 1, f U ≤ 0)
    (h : ∀ m, ∀ U ∈ leadPart m (t + 1) 0, U + (1 / 2) ^ (m + (t + 1)) ≤ w →
      f U + f (U + (1 / 2) ^ (m + (t + 1))) ≤ -1) :
    ∫ U in Ioo (0 : ℝ) 1, f U ≤ -(w / 4) := by
  obtain ⟨k, hk1, hk2⟩ :=
    exists_nat_pow_near_of_lt_one hw.1 hw.2 (one_half_pos (α := ℝ)) one_half_lt_one
  have hk0 : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hkey : ∀ i, ∀ U ∈ leadSet (k + 2 + i), 0 < U ∧ U ≤ w := by
    intro i U hU
    refine ⟨nonneg_of_mem_leadSet hU, ?_⟩
    rw [leadSet_eq] at hU
    have h1 : (1 / 2 : ℝ) ^ (k + 2 + i) ≤ (1 / 2) ^ (k + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (2 : ℝ) * (1 / 2) ^ (k + 2) = (1 / 2) ^ (k + 1) := by rw [pow_succ _ (k + 1)]; ring
    linarith [hU.2]
  have hsub : ⋃ i, leadSet (k + 2 + i) ⊆ Ioo (0 : ℝ) 1 := by
    refine iUnion_subset fun i U hU ↦ ⟨(hkey i U hU).1, ?_⟩
    rw [leadSet_eq] at hU
    have h1 : (1 / 2 : ℝ) ^ (k + 2 + i) ≤ (1 / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h1 hU ⊢; linarith [hU.2]
  have hdis : Pairwise (Function.onFun Disjoint fun i ↦ leadSet (k + 2 + i)) := fun i j hij ↦
    pairwise_disjoint_leadSet (by omega)
  have hsum :=
    hasSum_integral_iUnion (fun i ↦ measurableSet_leadSet (k + 2 + i)) hdis (hf.mono_set hsub)
  have hgeo : HasSum (fun i : ℕ ↦ -((1 / 2 : ℝ) ^ (k + 2 + i) / 2)) (-((1 / 2) ^ (k + 2))) := by
    have h1 := ((hasSum_geometric_two).mul_left ((1 / 2 : ℝ) ^ (k + 2) / 2)).neg
    convert h1 using 1
    · funext i; rw [pow_add _ (k + 2) i]; ring
    · ring
  have h1 : ∫ U in ⋃ i, leadSet (k + 2 + i), f U ≤ -((1 / 2) ^ (k + 2)) := by
    refine hasSum_le (fun i ↦ ?_) hsum hgeo
    refine setIntegral_le_of_pair (t := t) (hf.mono_set ((subset_iUnion _ i).trans hsub)) fun U hU ↦
      ?_
    exact h _ U hU (hkey i _ (leadPart_add hU).1.1).2
  have h2 : ∫ U in Ioo (0 : ℝ) 1, f U ≤ ∫ U in ⋃ i, leadSet (k + 2 + i), f U := by
    have := setIntegral_mono_set (f := fun U ↦ -f U) hf.neg
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun U hU ↦ by
        simpa using h0 U hU)) (Eventually.of_forall hsub)
    simp only [integral_neg] at this; linarith
  have h3 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ k / 4 := by rw [pow_add]; norm_num; ring
  linarith
end PostedPrices
