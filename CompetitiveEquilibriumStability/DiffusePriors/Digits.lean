/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Binary digits of a uniform random variable

Let `θ` be uniform on `(0,1)`. The examples with a diffuse prior in Section 4.4 and Online
Appendix OA.5.2 use that, given the first `n` binary digits of `θ`, the next one is a fair bit.

* `block n θ` is the number that the first `n` digits of `θ` form, and `digit n θ` is the `n`th
  digit;
* `setIntegral_digit`: given the first `n` digits, the next digit is `0` or `1` with equal
  probabilities;
* `tendsto_average`: a law of large numbers for events that are pairwise independent and have the
  same probability; `tendsto_average_digit` and `tendsto_average_digits` apply it to the digits of
  one and of two uniform random variables.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Function

@[expose] public noncomputable section

namespace PostedPrices

/-- The open unit interval. -/
abbrev OpenUnit : Type := Ioo (0 : ℝ) 1

instance : MeasureSpace OpenUnit := Measure.Subtype.measureSpace

instance : IsProbabilityMeasure (volume : Measure OpenUnit) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]; simp⟩

/-- The probability that a uniform number is at least `a`. -/
lemma volume_openUnit_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    volume.real {u : OpenUnit | a ≤ (u : ℝ)} = 1 - a := by
  have e : volume (Subtype.val ⁻¹' Ici a : Set OpenUnit) = volume (Ici a ∩ Ioo (0 : ℝ) 1) := by
    have :=
      (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comap_preimage
      volume (Ici a)
    rw [Subtype.range_coe] at this; exact this
  have e' : volume (Ici a ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal (1 - a) := by
    refine le_antisymm ?_ ?_
    · rw [← Real.volume_Ico]
      exact measure_mono fun x hx ↦ ⟨hx.1, hx.2.2⟩
    · rw [← Real.volume_Ioo]
      exact measure_mono fun x hx ↦ ⟨hx.1.le, h0.trans_lt hx.1, hx.2⟩
  change (volume (Subtype.val ⁻¹' Ici a : Set OpenUnit)).toReal = _
  rw [e, e', ENNReal.toReal_ofReal (by linarith)]

/-- The number formed by the first `n` binary digits of `θ`. -/
def block (n : ℕ) (θ : ℝ) : ℕ := ⌊2 ^ n * θ⌋₊

/-- The `n`th binary digit of `θ`, for `n ≥ 1`, where terminating expansions are used for dyadic
rationals. -/
def digit (n : ℕ) (θ : ℝ) : ℕ := block n θ % 2

lemma measurable_block (n : ℕ) : Measurable (block n) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_id)

lemma measurable_digit (n : ℕ) : Measurable (digit n) :=
  (measurable_of_countable (· % 2)).comp (measurable_block n)

lemma digit_lt (n : ℕ) (θ : ℝ) : digit n θ < 2 := Nat.mod_lt _ two_pos

lemma digit_eq (n : ℕ) (θ : ℝ) : digit n θ = 0 ∨ digit n θ = 1 := by
  have := digit_lt n θ; omega

lemma block_succ_div (n : ℕ) (θ : ℝ) : block (n + 1) θ / 2 = block n θ := by
  unfold block
  have := Nat.floor_div_natCast (2 ^ (n + 1) * θ : ℝ) 2
  rw [← this]
  congr 1; push_cast; rw [pow_succ]; ring

lemma block_succ (n : ℕ) (θ : ℝ) : block (n + 1) θ = 2 * block n θ + digit (n + 1) θ := by
  have := block_succ_div n θ
  unfold digit; omega

lemma block_congr {m n : ℕ} (h : m ≤ n) {θ θ' : ℝ} (hθ : block n θ = block n θ') :
    block m θ = block m θ' := by
  induction n, h using Nat.le_induction with
  | base => exact hθ
  | succ n _ ih => exact ih (by rw [← block_succ_div n θ, ← block_succ_div n θ', hθ])

lemma digit_congr {m n : ℕ} (h : m ≤ n) {θ θ' : ℝ} (hθ : block n θ = block n θ') :
    digit m θ = digit m θ' := by unfold digit; rw [block_congr h hθ]

lemma block_zero (θ : OpenUnit) : block 0 θ = 0 := by
  simp only [block, pow_zero, one_mul]
  exact Nat.floor_eq_zero.2 θ.2.2

/-- Numbers with the same first `n` digits are close to each other. -/
lemma abs_sub_lt_of_block {n : ℕ} {θ θ' : ℝ} (h0 : 0 ≤ θ) (h0' : 0 ≤ θ')
    (h : block n θ = block n θ') :
    |θ - θ'| < (1 / 2) ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := (Nat.floor_eq_iff (by positivity : 0 ≤ 2 ^ n * θ)).1 h
  have h1' := (Nat.floor_eq_iff (by positivity : 0 ≤ 2 ^ n * θ')).1 rfl
  unfold block at h1
  have e : |θ - θ'| * 2 ^ n < 1 := by
    have h3 : |θ - θ'| * 2 ^ n = |(θ - θ') * 2 ^ n| := by rw [abs_mul, abs_of_pos h2]
    rw [h3, abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h1'.1, h1'.2]
  rw [one_div, inv_pow, ← one_div, lt_div_iff₀ h2]; exact e

lemma volume_block {n k : ℕ} (hk : k < 2 ^ n) :
    volume {θ : OpenUnit | block n θ = k} = ENNReal.ofReal ((1 / 2) ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set a : ℝ := k / 2 ^ n with ha
  set b : ℝ := (k + 1) / 2 ^ n with hb
  have hab : b - a = (1 / 2) ^ n := by rw [ha, hb, ← sub_div]; simp
  have ha0 : 0 ≤ a := by positivity
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one h2]; exact_mod_cast hk
  have e : {θ : OpenUnit | block n θ = k} = Subtype.val ⁻¹' Ico a b := by
    ext θ
    have hθ := θ.2.1
    simp only [mem_ofPred_eq, mem_preimage, mem_Ico, block]
    rw [Nat.floor_eq_iff (by positivity), ha, hb, div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm]
  have e' : volume (Subtype.val ⁻¹' Ico a b : Set OpenUnit) = volume (Ico a b ∩ Ioo (0 : ℝ) 1) := by
    have :=
      (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comap_preimage
      volume (Ico a b)
    rw [Subtype.range_coe] at this; exact this
  rw [e, e']
  refine le_antisymm ?_ ?_
  · refine (measure_mono inter_subset_left).trans ?_
    rw [Real.volume_Ico, hab]
  · rw [← hab, ← Real.volume_Ioo]
    exact measure_mono fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, ha0.trans_lt hx.1, hx.2.trans_le hb1⟩

lemma block_lt (n : ℕ) (θ : OpenUnit) : block n θ < 2 ^ n := by
  unfold block
  rw [Nat.floor_lt (by have := θ.2.1; positivity)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) θ.2.2

lemma measurableSet_block (n : ℕ) (K : Set ℕ) : MeasurableSet {θ : OpenUnit | block n θ ∈ K} :=
  (measurable_block n).comp measurable_subtype_coe MeasurableSet.of_discrete

lemma volume_block_ne_zero (n : ℕ) (θ : OpenUnit) :
    volume {θ' : OpenUnit | block n θ' = block n θ} ≠ 0 := by
  rw [volume_block (block_lt n θ)]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

lemma setOf_block_eq (n k d : ℕ) (hd : d < 2) :
    {θ : OpenUnit | block n θ = k ∧ digit (n + 1) θ = d} =
      {θ : OpenUnit | block (n + 1) θ = 2 * k + d} := by
  ext θ
  have h1 := block_succ n θ
  have h2 := digit_lt (n + 1) θ
  simp only [mem_ofPred_eq]; omega

lemma volume_block_digit {n k d : ℕ} (hd : d < 2) (hk : k < 2 ^ n) :
    volume.real {θ : OpenUnit | block n θ = k ∧ digit (n + 1) θ = d} =
      volume.real {θ : OpenUnit | block n θ = k} / 2 := by
  rw [setOf_block_eq n k d hd, measureReal_def, measureReal_def,
    volume_block (by rw [pow_succ]; omega), volume_block hk, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), pow_succ]; ring

/-- Given the first `n` digits, the next one is a fair bit. -/
lemma setIntegral_digit (n : ℕ) (θ : OpenUnit) (F : ℕ → ℝ) :
    ∫ z in {z : OpenUnit | block n z = block n θ}, F (digit (n + 1) z) =
      volume.real {z : OpenUnit | block n z = block n θ} * ((F 0 + F 1) / 2) := by
  set S : ℕ → Set OpenUnit := fun d ↦ {z | block n z = block n θ ∧ digit (n + 1) z = d} with hS
  have hm : ∀ d, MeasurableSet (S d) := fun d ↦
    (measurableSet_block n {block n θ}).inter
      (((measurable_digit (n + 1)).comp measurable_subtype_coe) (measurableSet_singleton d))
  have hU : {z : OpenUnit | block n z = block n θ} = S 0 ∪ S 1 := by
    ext z
    have := digit_eq (n + 1) z
    simp only [hS, mem_ofPred_eq, mem_union]; tauto
  have hdisj : Disjoint (S 0) (S 1) := disjoint_left.2 fun z h h' ↦ by
    have := h.2; have := h'.2; simp_all
  have hc : ∀ d, ∫ z in S d, F (digit (n + 1) z) = volume.real (S d) * F d := fun d ↦ by
    rw [setIntegral_congr_fun (g := fun _ ↦ F d) (hm d) fun z hz ↦ by
      change F (digit (n + 1) z) = F d; rw [show digit (n + 1) (z : ℝ) = d from hz.2]]
    simp
  have hint : ∀ d, IntegrableOn (fun z : OpenUnit ↦ F (digit (n + 1) z)) (S d) := fun d ↦
    (integrableOn_const (C := F d) (measure_ne_top _ _)).congr_fun (fun z hz ↦ by
      change F d = F (digit (n + 1) z); rw [show digit (n + 1) (z : ℝ) = d from hz.2]) (hm d)
  rw [hU, setIntegral_union hdisj (hm 1) (hint 0) (hint 1), hc, hc, ← hU]
  have h0 := volume_block_digit (n := n) (d := 0) two_pos (block_lt n θ)
  have h1 := volume_block_digit (n := n) (d := 1) one_lt_two (block_lt n θ)
  rw [show volume.real (S 0) = _ from h0, show volume.real (S 1) = _ from h1]; ring

/-! ### Laws of large numbers -/

/-- The strong law of large numbers for the frequency of events `S t` that have the same probability
`c` and are pairwise independent. -/
theorem tendsto_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Set Ω} (hS : ∀ t, MeasurableSet (S t)) {c : ℝ} (h1 : ∀ t, μ.real (S t) = c)
    (h2 : ∀ s t, s < t → μ.real (S s ∩ S t) = c * c) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (S t).indicator (fun _ ↦ (1 : ℝ)) ω) / T)
      atTop (𝓝 c) := by
  classical
  set X : ℕ → Ω → ℝ := fun t ↦ (S t).indicator fun _ ↦ 1 with hX
  have hXm : ∀ t, Measurable (X t) := fun t ↦ measurable_const.indicator (hS t)
  have hint : Integrable (X 0) μ := (integrable_const _).indicator (hS 0)
  have hsets : ∀ s t, s < t → IndepSet (S s) (S t) μ := fun s t hst ↦ by
    rw [indepSet_iff_measure_inter_eq_mul (hS s) (hS t) μ,
      ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    exact (h2 s t hst).trans (congrArg₂ (· * ·) (h1 s).symm (h1 t).symm)
  -- the indicators of independent events are independent
  have hgen : ∀ t, MeasurableSpace.comap (X t) inferInstance ≤
      MeasurableSpace.generateFrom {S t} := by
    intro t
    have : Measurable[MeasurableSpace.generateFrom {S t}] (X t) :=
      Measurable.indicator (@measurable_const _ _ _ (MeasurableSpace.generateFrom {S t}) _)
        (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))
    exact this.comap_le
  have hind : ∀ s t, s < t → X s ⟂ᵢ[μ] X t := fun s t hst ↦
    indep_of_indep_of_le_left (indep_of_indep_of_le_right (hsets s t hst) (hgen t)) (hgen s)
  have hpair : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun s t hst ↦ by
    rcases lt_or_gt_of_ne hst with h | h
    · exact hind s t h
    · exact (hind t s h).symm
  -- the indicators have the same distribution
  have hident : ∀ t, IdentDistrib (X t) (X 0) μ μ := fun t ↦ by
    refine ⟨(hXm t).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    have hmap : ∀ t, μ.map (X t) = ENNReal.ofReal c • Measure.dirac 1 +
        ENNReal.ofReal (1 - c) • Measure.dirac 0 := fun t ↦ by
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply (hXm t) hA]
      have e1 : μ (S t) = ENNReal.ofReal c := by
        rw [← h1 t, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have e2 : μ (S t)ᶜ = ENNReal.ofReal (1 - c) := by
        rw [← h1 t, ← probReal_compl_eq_one_sub (hS t), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
      have e3 : X t ⁻¹' A = (if (1 : ℝ) ∈ A then S t else ∅) ∪ if (0 : ℝ) ∈ A then
          (S t)ᶜ else ∅ := by
        ext ω
        by_cases hω : ω ∈ S t
        · by_cases h1A : (1 : ℝ) ∈ A <;> by_cases h0A : (0 : ℝ) ∈ A <;>
            simp [hX, hω, h1A, h0A]
        · by_cases h1A : (1 : ℝ) ∈ A <;> by_cases h0A : (0 : ℝ) ∈ A <;>
            simp [hX, hω, h1A, h0A]
      rw [e3]
      by_cases h1A : (1 : ℝ) ∈ A <;> by_cases h0A : (0 : ℝ) ∈ A
      · simp only [h1A, h0A, ite_true, indicator_of_mem, Pi.one_apply, mul_one]
        rw [measure_union disjoint_compl_right (hS t).compl, e1, e2]
      · simp [h1A, h0A, e1]
      · simp [h1A, h0A, e2]
      · simp [h1A, h0A]
    rw [hmap, hmap]
  have hlim := strong_law_ae_real X hint hpair hident
  have hmean : μ[X 0] = c := by
    rw [integral_indicator (hS 0)]; simp [h1]
  rw [hmean] at hlim
  exact hlim

open Classical in
lemma volume_digit_inter (n : ℕ) (K : Set ℕ) :
    volume.real ({θ : OpenUnit | block n θ ∈ K} ∩ {θ : OpenUnit | digit (n + 1) θ = 1}) =
      volume.real {θ : OpenUnit | block n θ ∈ K} / 2 := by
  have hU : ∀ B : Set OpenUnit, {θ : OpenUnit | block n θ ∈ K} ∩ B =
      ⋃ k ∈ (Finset.range (2 ^ n)).filter (· ∈ K), {θ : OpenUnit | block n θ = k} ∩ B := by
    intro B
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range,
      exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨block_lt n θ, h1⟩, rfl, h2⟩
    · rintro ⟨k, ⟨-, h1⟩, h2, h3⟩; exact ⟨h2 ▸ h1, h3⟩
  have hdig : MeasurableSet {θ : OpenUnit | digit (n + 1) θ = 1} :=
    ((measurable_digit (n + 1)).comp measurable_subtype_coe) (measurableSet_singleton 1)
  have hsum : ∀ B : Set OpenUnit, MeasurableSet B →
      volume.real ({θ : OpenUnit | block n θ ∈ K} ∩ B) =
      ∑ k ∈ (Finset.range (2 ^ n)).filter (· ∈ K),
        volume.real ({θ : OpenUnit | block n θ = k} ∩ B) := by
    intro B hB
    rw [hU B, measureReal_biUnion_finset]
    · intro k _ k' _ hkk'
      exact disjoint_left.2 fun θ h h' ↦ hkk' (h.1.symm.trans h'.1)
    · intro k _; exact (measurableSet_block n {k}).inter hB
  have h1 := hsum univ MeasurableSet.univ
  simp only [inter_univ] at h1
  rw [hsum _ hdig, h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact volume_block_digit one_lt_two (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)

lemma volume_digit (n : ℕ) : volume.real {θ : OpenUnit | digit (n + 1) θ = 1} = 1 / 2 := by
  have h := volume_digit_inter n univ
  simpa using h

lemma volume_digit_digit {m n : ℕ} (h : m < n) : volume.real ({θ : OpenUnit | digit (m + 1) θ = 1} ∩
    {θ : OpenUnit | digit (n + 1) θ = 1}) = 1 / 2 * (1 / 2) := by
  set K : Set ℕ := {k | ∃ θ : OpenUnit, block n θ = k ∧ digit (m + 1) θ = 1} with hK
  have e : {θ : OpenUnit | digit (m + 1) θ = 1} = {θ : OpenUnit | block n θ ∈ K} := by
    ext θ
    refine ⟨fun hθ ↦ ⟨θ, rfl, hθ⟩, ?_⟩
    rintro ⟨θ', h1, h2⟩
    exact (digit_congr (Nat.succ_le_of_lt h) h1).symm.trans h2
  rw [e, volume_digit_inter, ← e, volume_digit]; ring

lemma measurableSet_digit (n : ℕ) : MeasurableSet {θ : OpenUnit | digit n θ = 1} :=
  ((measurable_digit n).comp measurable_subtype_coe) (measurableSet_singleton 1)

/-- Almost surely, half of the binary digits are equal to one. -/
theorem tendsto_average_digit : ∀ᵐ θ : OpenUnit,
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (digit (t + 1) θ : ℝ)) / T) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_average (μ := (volume : Measure OpenUnit)) (fun t ↦ measurableSet_digit (t + 1))
    volume_digit fun s t hst ↦ volume_digit_digit hst
  filter_upwards [h] with θ hθ
  refine hθ.congr fun T ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases digit_eq (t + 1) θ with h1 | h1 <;> simp [indicator, h1]

/-- Almost surely, a quarter of the pairs of digits of two independent uniform random variables are
equal to `(1,1)`. -/
theorem tendsto_average_digits :
    ∀ᵐ θ ∂((volume : Measure OpenUnit).prod (volume : Measure OpenUnit)), Tendsto
      (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (digit (t + 1) θ.1 * digit (t + 1) θ.2 : ℝ)) / T)
      atTop (𝓝 (1 / 4)) := by
  have hprod : ∀ A B : Set OpenUnit,
      ((volume : Measure OpenUnit).prod (volume : Measure OpenUnit)).real
      (A ×ˢ B) = volume.real A * volume.real B := fun A B ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have h := tendsto_average (μ := (volume : Measure OpenUnit).prod (volume : Measure OpenUnit))
    (S := fun t ↦ {θ : OpenUnit | digit (t + 1) θ = 1} ×ˢ {θ : OpenUnit | digit (t + 1) θ = 1})
    (c := 1 / 4) (fun t ↦ (measurableSet_digit (t + 1)).prod (measurableSet_digit (t + 1)))
    (fun t ↦ by rw [hprod, volume_digit]; norm_num) fun s t hst ↦ by
      rw [prod_inter_prod, hprod, volume_digit_digit hst]; norm_num
  filter_upwards [h] with θ hθ
  refine hθ.congr fun T ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases digit_eq (t + 1) θ.1 with h1 | h1 <;> rcases digit_eq (t + 1) θ.2 with h2 | h2 <;>
    simp [indicator, h1, h2]

/-- The first element of a sequence does not matter for the limit of averages. -/
lemma tendsto_average_shift {f g : ℕ → ℝ} {c : ℝ} (h : ∀ t, g (t + 1) = f t)
    (hf : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, f t) / T) atTop (𝓝 c)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, g t) / T) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ) / (T + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun T : ℕ ↦ g 0 / ((T : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := (hf.mul h1).add h2
  rw [mul_one, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun t _ ↦ h t]
  push_cast; field_simp

end PostedPrices
