/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ConditionalProbability

/-!
# A finite Markov chain of economies

In Section 5, the probability of moving from `θ` to `θ′ ≠ θ` in one period is `α ℓ(θ, θ′)`.
The remaining mass stays at `θ`. `ShockRates.IsChain` describes the path law.
`ShockRates.exists_isChain` constructs it for any initial distribution via the
Ionescu–Tulcea theorem.

`ShockRates.IsChain.integral_log_path_le` bounds the entropy of a finite prefix.
Under irreducibility and `0 < α ≤ 1`, `ShockRates.exists_occupation` gives an eventual
positive lower bound on the expected share of periods spent in a given economy. The bound
is independent of `α` and the initial distribution.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### Sequences and their beginnings -/

section Prefix

variable {Θ : Type*}

/-- The first `n` elements of a sequence. -/
def pre (n : ℕ) (ω : ℕ → Θ) : Fin n → Θ := fun s ↦ ω s

lemma pre_eq_iff {n : ℕ} {ω ω' : ℕ → Θ} : pre n ω = pre n ω' ↔ ∀ s < n, ω s = ω' s :=
  ⟨fun h s hs ↦ congrFun h ⟨s, hs⟩, fun h ↦ funext fun s ↦ h s s.2⟩

/-- On the set `Ω₀`, the value `F ω` depends only on the first `n` elements of `ω`. -/
def KnownAt {Z : Type*} (Ω₀ : Set (ℕ → Θ)) (n : ℕ) (F : (ℕ → Θ) → Z) : Prop :=
  ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, (∀ s < n, ω s = ω' s) → F ω = F ω'

lemma KnownAt.mono {Z : Type*} {Ω₀ : Set (ℕ → Θ)} {n m : ℕ} {F : (ℕ → Θ) → Z}
    (h : KnownAt Ω₀ n F) (hnm : n ≤ m) : KnownAt Ω₀ m F :=
  fun ω hω ω' hω' h' ↦ h ω hω ω' hω' fun s hs ↦ h' s (hs.trans_le hnm)

variable [MeasurableSpace Θ]

lemma measurable_pre (n : ℕ) : Measurable (pre (Θ := Θ) n) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

variable [Fintype Θ] [MeasurableSingletonClass Θ]

omit [MeasurableSpace Θ] [Fintype Θ] [MeasurableSingletonClass Θ] in
/-- A quantity that depends only on the beginning of the sequence is, almost surely, a function of
the beginning. -/
lemma KnownAt.exists_eq {Z : Type*} [Nonempty Z] {Ω₀ : Set (ℕ → Θ)} {n : ℕ}
    {F : (ℕ → Θ) → Z} (h : KnownAt Ω₀ n F) :
    ∃ G : (Fin n → Θ) → Z, ∀ ω ∈ Ω₀, F ω = G (pre n ω) := by
  classical
  refine ⟨fun z ↦ if hz : ∃ ω ∈ Ω₀, pre n ω = z then F hz.choose else Classical.arbitrary Z,
    fun ω hω ↦ ?_⟩
  have hz : ∃ ω' ∈ Ω₀, pre n ω' = pre n ω := ⟨ω, hω, rfl⟩
  dsimp only
  rw [dite_eq_left hz]
  exact h ω hω _ hz.choose_spec.1 fun s hs ↦ (pre_eq_iff.1 hz.choose_spec.2 s hs).symm

omit [Fintype Θ] in
lemma KnownAt.aemeasurable [Finite Θ] {Z : Type*} [Nonempty Z] [MeasurableSpace Z]
    {Λ : Measure (ℕ → Θ)}
    {Ω₀ : Set (ℕ → Θ)} (h0 : ∀ᵐ ω ∂Λ, ω ∈ Ω₀) {n : ℕ} {F : (ℕ → Θ) → Z} (h : KnownAt Ω₀ n F) :
    AEMeasurable F Λ := by
  cases nonempty_fintype Θ
  obtain ⟨G, hG⟩ := h.exists_eq
  exact ⟨G ∘ pre n, (measurable_of_countable G).comp (measurable_pre n),
    h0.mono fun ω hω ↦ hG ω hω⟩

omit [Fintype Θ] in
/-- A bounded quantity that depends only on the beginning of the sequence is integrable. -/
lemma KnownAt.integrable [Finite Θ] {Λ : Measure (ℕ → Θ)} [IsFiniteMeasure Λ] {Ω₀ : Set (ℕ → Θ)}
    (h0 : ∀ᵐ ω ∂Λ, ω ∈ Ω₀) {n : ℕ} {F : (ℕ → Θ) → ℝ} (h : KnownAt Ω₀ n F) :
    Integrable F Λ := by
  cases nonempty_fintype Θ
  obtain ⟨G, hG⟩ := h.exists_eq
  refine Integrable.of_bound (h.aemeasurable h0).aestronglyMeasurable (∑ z, |G z|)
    (h0.mono fun ω hω ↦ ?_)
  rw [hG ω hω, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun z ↦ |G z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

end Prefix

/-- The probability of a set, split up by the value of a random variable with finitely many
values. -/
lemma measureReal_eq_sum_fiber {Ω F : Type*} [MeasurableSpace Ω] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → F}
    (hf : Measurable f) (s : Set Ω) : μ.real s = ∑ z, μ.real (s ∩ {ω | f ω = z}) := by
  have h1 := sum_measureReal_preimage_singleton (μ := μ.restrict s) Finset.univ (f := f)
    (fun z _ ↦ hf (measurableSet_singleton z))
  rw [Finset.coe_univ, preimage_univ, measureReal_restrict_apply .univ, univ_inter] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [measureReal_restrict_apply (hf (measurableSet_singleton z)), inter_comm]; rfl

lemma integral_comp_eq_sum {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] {g : Ω → F} (hg : Measurable g)
    (f : F → ℝ) : ∫ ω, f (g ω) ∂μ = ∑ z, μ.real {ω | g ω = z} * f z := by
  rw [← integral_map hg.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_measureReal_apply hg (measurableSet_singleton z), smul_eq_mul]; rfl

/-! ### The Markov chain -/

/-- The off-diagonal rates `ℓ(θ, θ′)` give conditional probabilities of moving to other
economies given a shock. Any residual probability leaves the economy unchanged. Diagonal
entries do not enter the transition probabilities. -/
structure ShockRates (Θ : Type*) [Fintype Θ] [DecidableEq Θ] where
  /-- Off-diagonal transition probabilities conditional on a shock. -/
  ℓ : Θ → Θ → ℝ
  nonneg : ∀ θ θ', 0 ≤ ℓ θ θ'
  sum_le_one : ∀ θ, ∑ θ' ∈ Finset.univ.erase θ, ℓ θ θ' ≤ 1

/-- The transition relation connects each ordered pair of states by a finite path. -/
class ShockRates.IsIrreducible {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (R : ShockRates Θ) : Prop where
  reach : ∀ θ θ', Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < R.ℓ a b) θ θ'

/-! ### Distributions on a finite set -/

section Distributions

variable (Θ : Type*) [Fintype Θ]

/-- The distributions on a finite set, given by the probabilities of its elements. -/
def distributions : Set (Θ → ℝ) := {π | (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1}

lemma isCompact_distributions : IsCompact (distributions Θ) := by
  refine (isCompact_univ_pi fun _ : Θ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun π hπ a _ ↦ ⟨hπ.1 a, ?_⟩
  · have h1 : IsClosed {π : Θ → ℝ | ∀ a, 0 ≤ π a} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {π : Θ → ℝ | ∑ a, π a = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · exact (Finset.single_le_sum (fun b _ ↦ hπ.1 b) (Finset.mem_univ a)).trans_eq hπ.2

lemma convex_distributions : Convex ℝ (distributions Θ) := by
  intro π hπ π' hπ' a b ha hb hab
  refine ⟨fun c ↦ add_nonneg (mul_nonneg ha (hπ.1 c)) (mul_nonneg hb (hπ'.1 c)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hπ.2, hπ'.2, mul_one, hab]

lemma distributions_nonempty [Nonempty Θ] : (distributions Θ).Nonempty := by
  classical
  refine ⟨Pi.single (Classical.arbitrary Θ) 1, fun a ↦ ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

end Distributions

namespace ShockRates

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (R : ShockRates Θ) {α : ℝ}

/-- Sum of off-diagonal rates out of `θ`. Multiplying by `α` gives the probability of leaving
`θ` in one period. -/
def out (θ : Θ) : ℝ := ∑ θ' ∈ Finset.univ.erase θ, R.ℓ θ θ'

/-- The probability with which the economy moves from `θ` to `θ'` in a period. -/
def trans (α : ℝ) (θ θ' : Θ) : ℝ := if θ' = θ then 1 - α * R.out θ else α * R.ℓ θ θ'

lemma out_nonneg (θ : Θ) : 0 ≤ R.out θ := Finset.sum_nonneg fun _ _ ↦ R.nonneg _ _
lemma out_le_one (θ : Θ) : R.out θ ≤ 1 := R.sum_le_one θ

@[simp] lemma trans_self (θ : Θ) : R.trans α θ θ = 1 - α * R.out θ := ite_eq_left rfl

lemma trans_of_ne {θ θ' : Θ} (h : θ' ≠ θ) : R.trans α θ θ' = α * R.ℓ θ θ' := ite_eq_right h

lemma ℓ_le_out {θ θ' : Θ} (h : θ' ≠ θ) : R.ℓ θ θ' ≤ R.out θ :=
  Finset.single_le_sum (f := fun θ' ↦ R.ℓ θ θ') (fun _ _ ↦ R.nonneg _ _)
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)

lemma trans_nonneg (h0 : 0 ≤ α) (h1 : α ≤ 1) (θ θ' : Θ) : 0 ≤ R.trans α θ θ' := by
  unfold trans
  split_ifs
  · have := (mul_le_of_le_one_left (R.out_nonneg θ) h1).trans (R.out_le_one θ); linarith
  · exact mul_nonneg h0 (R.nonneg _ _)

lemma sum_trans_erase (θ : Θ) :
    ∑ θ' ∈ Finset.univ.erase θ, R.trans α θ θ' = α * R.out θ := by
  rw [out, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ' h ↦ R.trans_of_ne (Finset.ne_of_mem_erase h)

lemma sum_trans (θ : Θ) : ∑ θ', R.trans α θ θ' = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ), sum_trans_erase, trans_self]; ring

variable [MeasurableSpace Θ]

/-- The law `Λ` of the sequence of economies is that of a Markov chain which moves from `θ` to `θ'`
with probability `R.trans α θ θ'`: the probability of each path is the probability of its beginning
times the probability of its last step. -/
def IsChain (α : ℝ) (Λ : Measure (ℕ → Θ)) : Prop :=
  ∀ (n : ℕ) (u : ℕ → Θ), Λ.real {ω | ∀ s < n + 2, ω s = u s} =
    Λ.real {ω | ∀ s < n + 1, ω s = u s} * R.trans α (u n) (u (n + 1))

variable {R} [MeasurableSingletonClass Θ] {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]

/-- The Markov property for events that are known at the start of the next period. -/
lemma IsChain.step (h : R.IsChain α Λ) {Ω₀ : Set (ℕ → Θ)} (h0 : ∀ᵐ ω ∂Λ, ω ∈ Ω₀) {n : ℕ}
    {S : Set (ℕ → Θ)} (hS : KnownAt Ω₀ (n + 1) (· ∈ S)) (a b : Θ) :
    Λ.real (S ∩ {ω | ω n = a ∧ ω (n + 1) = b}) =
      Λ.real (S ∩ {ω | ω n = a}) * R.trans α a b := by
  rw [measureReal_eq_sum_fiber Λ (measurable_pre (n + 1)) (S ∩ _),
    measureReal_eq_sum_fiber Λ (measurable_pre (n + 1)) (S ∩ {ω | ω n = a}), Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : ∃ ω ∈ Ω₀, pre (n + 1) ω = z ∧ ω ∈ S ∧ ω n = a
  · obtain ⟨u, hu0, rfl, huS, hua⟩ := hz
    -- the first `n + 1` elements are those of `u`
    let u' : ℕ → Θ := fun s ↦ if s = n + 1 then b else u s
    have h1 : ∀ s < n + 1, u' s = u s := fun s hs ↦ ite_eq_right hs.ne
    have h2 := h n u'
    have h3 : u' n = a := by rw [h1 n (Nat.lt_succ_self n), hua]
    have h4 : u' (n + 1) = b := ite_eq_left rfl
    rw [h3, h4] at h2
    have hmem : ∀ ω ∈ Ω₀, pre (n + 1) ω = pre (n + 1) u → (ω ∈ S ∧ ω n = a) := fun ω hω h5 ↦
      ⟨(hS u hu0 ω hω fun s hs ↦ (pre_eq_iff.1 h5 s hs).symm).mp huS,
        (pre_eq_iff.1 h5 n (Nat.lt_succ_self n)).trans hua⟩
    have e1 : Λ.real (S ∩ {ω | ω n = a ∧ ω (n + 1) = b} ∩ {ω | pre (n + 1) ω = pre (n + 1) u}) =
        Λ.real {ω | ∀ s < n + 2, ω s = u' s} := by
      refine measureReal_congr (h0.mono fun ω hω ↦ ?_)
      refine ⟨?_, fun h5 ↦ ?_⟩
      · rintro ⟨⟨-, -, h5⟩, h6⟩ s hs
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h7 | rfl
        · rw [h1 s h7]; exact pre_eq_iff.1 h6 s h7
        · rw [h4]; exact h5
      · have h6 : pre (n + 1) ω = pre (n + 1) u :=
          pre_eq_iff.2 fun s hs ↦ (h5 s (hs.trans (Nat.lt_succ_self _))).trans (h1 s hs)
        obtain ⟨h7, h8⟩ := hmem ω hω h6
        exact ⟨⟨h7, h8, (h5 (n + 1) (Nat.lt_succ_self _)).trans h4⟩, h6⟩
    have e2 : Λ.real (S ∩ {ω | ω n = a} ∩ {ω | pre (n + 1) ω = pre (n + 1) u}) =
        Λ.real {ω | ∀ s < n + 1, ω s = u' s} := by
      refine measureReal_congr (h0.mono fun ω hω ↦ ?_)
      refine ⟨?_, fun h5 ↦ ?_⟩
      · rintro ⟨-, h6⟩ s hs
        rw [h1 s hs]; exact pre_eq_iff.1 h6 s hs
      · have h6 : pre (n + 1) ω = pre (n + 1) u :=
          pre_eq_iff.2 fun s hs ↦ (h5 s hs).trans (h1 s hs)
        exact ⟨hmem ω hω h6, h6⟩
    rw [e1, e2, h2]
  · -- both sides are zero
    have e : ∀ s : Set (ℕ → Θ), s ⊆ {ω | ω n = a} →
        Λ.real (S ∩ s ∩ {ω | pre (n + 1) ω = z}) = 0 := by
      intro s hs
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h0)
      exact fun h1 ↦ hz ⟨ω, h1, hω.2, hω.1.1, hs hω.1.2⟩
    rw [e {ω | ω n = a ∧ ω (n + 1) = b} fun ω hω ↦ hω.1, e _ subset_rfl, zero_mul]

lemma IsChain.pair (h : R.IsChain α Λ) (n : ℕ) (a b : Θ) :
    Λ.real {ω | ω n = a ∧ ω (n + 1) = b} = Λ.real {ω | ω n = a} * R.trans α a b := by
  have := h.step (Ω₀ := univ) (S := univ) (by simp) (fun _ _ _ _ _ ↦ rfl) (n := n) a b
  simpa using this

/-- The distribution of the economy in the next period. -/
lemma IsChain.next (h : R.IsChain α Λ) (n : ℕ) (b : Θ) :
    Λ.real {ω | ω (n + 1) = b} = ∑ a, Λ.real {ω | ω n = a} * R.trans α a b := by
  rw [measureReal_eq_sum_fiber Λ (measurable_pi_apply n)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← h.pair]; congr 1; ext ω; exact and_comm

omit [DecidableEq Θ] in
lemma sum_prob (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] (n : ℕ) :
    ∑ a, Λ.real {ω | ω n = a} = 1 := by
  have := measureReal_eq_sum_fiber Λ (measurable_pi_apply n) univ
  simpa using this.symm

/-! ### Entropy -/

/-- A form of `ln x ≤ x - 1`. -/
lemma entropy_term {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    q * -Real.log q ≤ r - q + q * -Real.log r := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [hr.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hr hq)
    rw [Real.log_div hr.ne' hq.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    have h3 : q * (r / q - 1) = r - q := by field_simp
    rw [h3] at h2; linarith

/-- The bound `α (1 + ln ((|Θ| - 1) / α))` on the entropy of the next economy. -/
def entropyBound (Θ : Type*) [Fintype Θ] (α : ℝ) : ℝ :=
  α * (1 + Real.log ((Fintype.card Θ - 1) / α))

omit [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma one_le_card_sub_one [Nontrivial Θ] : (1 : ℝ) ≤ Fintype.card Θ - 1 := by
  have : (2 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast Fintype.one_lt_card (α := Θ)
  linarith

omit [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
lemma entropyBound_nonneg [Nontrivial Θ] (h0 : 0 < α) (h1 : α ≤ 1) : 0 ≤ entropyBound Θ α := by
  have := one_le_card_sub_one (Θ := Θ)
  have h2 : 0 ≤ Real.log ((Fintype.card Θ - 1) / α) :=
    Real.log_nonneg ((one_le_div h0).2 (h1.trans this))
  unfold entropyBound; positivity

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The entropy of the next economy, given the current one. -/
lemma row_entropy_le [Nontrivial Θ] (R : ShockRates Θ) (h0 : 0 < α) (h1 : α ≤ 1) (a : Θ) :
    ∑ b, R.trans α a b * -Real.log (R.trans α a b) ≤ entropyBound Θ α := by
  have hN := one_le_card_sub_one (Θ := Θ)
  set N : ℝ := Fintype.card Θ - 1 with hNdef
  set α' := α * R.out a with hα'
  have h2 : 0 ≤ α' := mul_nonneg h0.le (R.out_nonneg a)
  have h3 : α' ≤ α := mul_le_of_le_one_right h0.le (R.out_le_one a)
  have hlog : 0 ≤ Real.log (N / α) := Real.log_nonneg ((one_le_div h0).2 (h1.trans hN))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), trans_self]
  -- staying
  have h4 : (1 - α') * -Real.log (1 - α') ≤ α' := by
    have := entropy_term (q := 1 - α') (r := 1) (by linarith) one_pos
    rw [Real.log_one] at this; linarith
  -- moving
  have hr : 0 < α / N := div_pos h0 (by linarith)
  have h5 : ∑ b ∈ Finset.univ.erase a, R.trans α a b * -Real.log (R.trans α a b) ≤
      ∑ b ∈ Finset.univ.erase a, (α / N - R.trans α a b + R.trans α a b * -Real.log (α / N)) :=
    Finset.sum_le_sum fun b _ ↦ entropy_term (R.trans_nonneg h0.le h1 a b) hr
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_trans_erase,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← hNdef, ← hα',
    mul_div_cancel₀ _ (by linarith : N ≠ 0), ← Real.log_inv, inv_div] at h5
  have h6 := mul_le_mul_of_nonneg_right h3 hlog
  unfold entropyBound
  rw [← hNdef]
  linarith

/-- The probability of the first `T` economies of the path `ω`. -/
def pathProb (Λ : Measure (ℕ → Θ)) (T : ℕ) (ω : ℕ → Θ) : ℝ := Λ.real {ω' | ∀ s < T, ω' s = ω s}

omit [IsProbabilityMeasure Λ] in
omit [Fintype Θ] [DecidableEq Θ] [MeasurableSingletonClass Θ] in
lemma pathProb_knownAt (T : ℕ) : KnownAt univ T (pathProb Λ T) := by
  intro ω _ ω' _ h
  unfold pathProb
  congr 1; ext u
  exact forall₂_congr fun s hs ↦ by rw [h s hs]

omit [DecidableEq Θ] [Fintype Θ] in
lemma ae_pathProb_pos [Finite Θ] (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] (T : ℕ) :
    ∀ᵐ ω ∂Λ, 0 < pathProb Λ T ω := by
  cases nonempty_fintype Θ
  obtain ⟨G, hG⟩ := (pathProb_knownAt (Λ := Λ) T).exists_eq
  rw [ae_iff, ← measureReal_eq_zero_iff, measureReal_eq_sum_fiber Λ (measurable_pre T)]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rcases ({ω | ¬ 0 < pathProb Λ T ω} ∩ {ω | pre T ω = z}).eq_empty_or_nonempty with he | ⟨ω, h1, h2⟩
  · rw [he, measureReal_empty]
  · refine le_antisymm ((measureReal_mono fun ω' hω' ↦ ?_).trans (not_lt.1 h1)) measureReal_nonneg
    exact pre_eq_iff.1 (hω'.2.trans h2.symm)

omit [DecidableEq Θ] [Fintype Θ] in
lemma integrable_log_pathProb [Finite Θ] (T : ℕ) : Integrable
    (fun ω ↦ -Real.log (pathProb Λ T ω)) Λ := by
  cases nonempty_fintype Θ
  exact KnownAt.integrable (Ω₀ := univ) (by simp) (n := T) fun ω h ω' h' hs ↦ by
      rw [pathProb_knownAt T ω h ω' h' hs]

/-- The entropy of the first `T + 1` economies is at most `ln |Θ| + T α (1 + ln ((|Θ| - 1)/α))`. -/
theorem IsChain.integral_log_path_le [Nontrivial Θ] (h : R.IsChain α Λ) (h0 : 0 < α) (h1 : α ≤ 1)
    (T : ℕ) : ∫ ω, -Real.log (pathProb Λ (T + 1) ω) ∂Λ ≤
      Real.log (Fintype.card Θ) + T * entropyBound Θ α := by
  induction T with
  | zero =>
    have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
    have e : ∀ ω : ℕ → Θ, pathProb Λ (0 + 1) ω = Λ.real {ω' | ω' 0 = ω 0} := fun ω ↦ by
      unfold pathProb; congr 1; ext u; simp
    simp only [e]
    have hg : Measurable fun ω : ℕ → Θ ↦ ω 0 := measurable_pi_apply 0
    rw [integral_comp_eq_sum hg fun a ↦ -Real.log (Λ.real {ω' | ω' 0 = a})]
    have h2 : ∑ a, Λ.real {ω | ω 0 = a} * -Real.log (Λ.real {ω' | ω' 0 = a}) ≤
        ∑ a : Θ, ((1 : ℝ) / Fintype.card Θ - Λ.real {ω | ω 0 = a} +
          Λ.real {ω | ω 0 = a} * -Real.log (1 / Fintype.card Θ)) :=
      Finset.sum_le_sum fun a _ ↦ entropy_term measureReal_nonneg (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prob,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne', one_div,
        Real.log_inv] at h2
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ T ih =>
    have e : ∀ᵐ ω ∂Λ, -Real.log (pathProb Λ (T + 1 + 1) ω) =
        -Real.log (pathProb Λ (T + 1) ω) + -Real.log (R.trans α (ω T) (ω (T + 1))) := by
      filter_upwards [ae_pathProb_pos Λ (T + 1 + 1), ae_pathProb_pos Λ (T + 1)] with ω h2 h3
      have h4 : pathProb Λ (T + 1 + 1) ω =
        pathProb Λ (T + 1) ω * R.trans α (ω T) (ω (T + 1)) := h T ω
      rw [h4] at h2 ⊢
      rw [Real.log_mul h3.ne' (pos_of_mul_pos_right h2 h3.le).ne']; ring
    have hg : Measurable fun ω : ℕ → Θ ↦ (ω T, ω (T + 1)) :=
      (measurable_pi_apply T).prodMk (measurable_pi_apply (T + 1))
    rw [integral_congr_ae e, integral_add (integrable_log_pathProb (T + 1))
      (KnownAt.integrable (Ω₀ := univ) (by simp) (n := T + 2) fun ω _ ω' _ hs ↦ by
        rw [hs T (by omega), hs (T + 1) (by omega)]),
      integral_comp_eq_sum hg fun z ↦ -Real.log (R.trans α z.1 z.2), Fintype.sum_prod_type]
    have h2 : ∑ a, ∑ b, Λ.real {ω | (ω T, ω (T + 1)) = (a, b)} * -Real.log (R.trans α a b) ≤
        entropyBound Θ α := by
      calc _ = ∑ a, Λ.real {ω | ω T = a} *
            ∑ b, R.trans α a b * -Real.log (R.trans α a b) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← mul_assoc, ← h.pair]
            simp only [Prod.mk.injEq]
        _ ≤ ∑ a, Λ.real {ω | ω T = a} * entropyBound Θ α :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (row_entropy_le R h0 h1 a)
              measureReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, sum_prob, one_mul]
    push_cast
    linarith

/-! ### Every economy recurs -/

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- A stationary distribution, that is, a distribution that a move according to `ℓ` does not change,
is positive everywhere. -/
lemma stationary_pos (R : ShockRates Θ) [R.IsIrreducible] {π : Θ → ℝ} (h0 : ∀ a, 0 ≤ π a)
    (h1 : ∑ a, π a = 1)
    (hπ : ∀ b, ∑ a ∈ Finset.univ.erase b, π a * R.ℓ a b = π b * R.out b) (b : Θ) : 0 < π b := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < π a := by
    by_contra hcon
    push Not at hcon
    have : ∑ a, π a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hcon a
    linarith
  induction IsIrreducible.reach (R := R) a b with
  | refl => exact ha
  | @tail c d _ hcd ih =>
    refine (h0 d).lt_of_ne fun h2 ↦ ?_
    have h3 := hπ d
    rw [← h2, zero_mul, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (h0 x) (R.nonneg _ _)] at h3
    exact (mul_pos ih hcd.2).ne' (h3 c (Finset.mem_erase.2 ⟨hcd.1, Finset.mem_univ _⟩))

/-- Under irreducibility the expected fraction of periods spent in `b` eventually exceeds a
positive constant independent of `0 < α ≤ 1` and of the initial distribution. -/
theorem exists_occupation (R : ShockRates Θ) [R.IsIrreducible] (b : Θ) : ∃ π₀ > 0, ∀ α,
    0 < α → α ≤ 1 →
    ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ], R.IsChain α Λ →
      ∀ᶠ T : ℕ in atTop, π₀ < (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Λ.real {ω | ω t = b} := by
  -- how a move according to `ℓ` changes a distribution
  let Φ : (Θ → ℝ) → Θ → ℝ := fun π b ↦
    ∑ a ∈ Finset.univ.erase b, π a * R.ℓ a b - π b * R.out b
  have hΦ : Continuous Φ := by fun_prop
  have hK := isCompact_distributions Θ
  -- distributions that change little give `b` a probability that is bounded away from zero
  obtain ⟨π₀, hπ₀, ε, hε, hkey⟩ : ∃ π₀ > 0, ∃ ε > 0, ∀ π ∈ distributions Θ, ‖Φ π‖ < ε →
      π₀ < π b := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ n : ℕ, ∃ π ∈ distributions Θ, ‖Φ π‖ < 1 / ((n : ℝ) + 1) ∧
        π b ≤ 1 / ((n : ℝ) + 1) := fun n ↦ hcon _ (by positivity) _ (by positivity)
    choose π h2 h3 h4 using h1
    obtain ⟨π', hπ', φ, hφ, hlim⟩ := hK.tendsto_subseq h2
    have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h6 : Φ π' = 0 := by
      have h7 : Tendsto (fun n ↦ ‖Φ (π (φ n))‖) atTop (𝓝 ‖Φ π'‖) :=
        ((hΦ.tendsto π').comp hlim).norm
      have h8 : ‖Φ π'‖ ≤ 0 := le_of_tendsto_of_tendsto' h7 h5 fun n ↦ (h3 _).le
      exact norm_eq_zero.1 (le_antisymm h8 (norm_nonneg _))
    have h7 : π' b ≤ 0 := le_of_tendsto_of_tendsto'
      (((continuous_apply b).tendsto π').comp hlim) h5 fun n ↦ h4 _
    exact absurd (R.stationary_pos hπ'.1 hπ'.2 (fun c ↦ sub_eq_zero.1 (congrFun h6 c)) b)
      (not_lt.2 h7)
  refine ⟨π₀, hπ₀, fun α h0 h1 Λ _ hΛ ↦ ?_⟩
  -- the average distribution changes little
  let avg : ℕ → Θ → ℝ := fun T b ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Λ.real {ω | ω t = b}
  have havg : ∀ T : ℕ, 0 < T → avg T ∈ distributions Θ := fun T hT ↦ by
    refine ⟨fun a ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg), ?_⟩
    simp only [avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_prob, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have hstep : ∀ t c, α * Φ (fun a ↦ Λ.real {ω | ω t = a}) c =
      Λ.real {ω | ω (t + 1) = c} - Λ.real {ω | ω t = c} := by
    intro t c
    rw [hΛ.next, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), trans_self]
    simp only [Φ]
    rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (g := fun a ↦
      Λ.real {ω | ω t = a} * R.trans α a c) fun a ha ↦ by
        rw [R.trans_of_ne (Finset.ne_of_mem_erase ha).symm]; ring]
    ring
  have hΦavg : ∀ T c, α * Φ (avg T) c =
      (T : ℝ)⁻¹ * (Λ.real {ω | ω T = c} - Λ.real {ω | ω 0 = c}) := by
    intro T c
    rw [← Finset.sum_range_sub (fun t ↦ Λ.real {ω : ℕ → Θ | ω t = c}),
      ← Finset.sum_congr rfl fun t _ ↦ hstep t c, ← Finset.mul_sum]
    have : Φ (avg T) c = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Φ (fun a ↦ Λ.real {ω | ω t = a}) c := by
      simp only [Φ, avg]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, mul_sub, ← Finset.sum_mul, ← mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_mul, mul_assoc]
    rw [this]; ring
  have hsmall : ∀ᶠ T : ℕ in atTop, (T : ℝ)⁻¹ < α * ε / 2 :=
    tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  filter_upwards [hsmall, eventually_gt_atTop 0] with T hT hT0
  refine hkey _ (havg T hT0) ?_
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).2 fun c ↦ ?_)
    (half_lt_self hε)
  have h2 := hΦavg T c
  have h3 : |Λ.real {ω : ℕ → Θ | ω T = c} - Λ.real {ω | ω 0 = c}| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      linarith [measureReal_nonneg (μ := Λ) (s := {ω | ω T = c}),
        measureReal_nonneg (μ := Λ) (s := {ω | ω 0 = c}),
        measureReal_le_one (μ := Λ) (s := {ω | ω T = c}),
        measureReal_le_one (μ := Λ) (s := {ω | ω 0 = c})]
  have h4 : α * |Φ (avg T) c| ≤ (T : ℝ)⁻¹ := by
    have h5 : α * |Φ (avg T) c| = |α * Φ (avg T) c| := by rw [abs_mul, abs_of_pos h0]
    rw [h5, h2, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) h3
  rw [Real.norm_eq_abs]
  have h5 : α * |Φ (avg T) c| ≤ α * (ε / 2) := by linarith
  exact le_of_mul_le_mul_left h5 h0

/-! ### Existence -/

/-- The distribution of the next economy, given the current one. -/
def rowMeasure (R : ShockRates Θ) (α : ℝ) (a : Θ) : Measure Θ :=
  ∑ b, ENNReal.ofReal (R.trans α a b) • Measure.dirac b

omit [MeasurableSingletonClass Θ] in
lemma isProbabilityMeasure_rowMeasure (R : ShockRates Θ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : Θ) :
    IsProbabilityMeasure (R.rowMeasure α a) := by
  constructor
  rw [rowMeasure, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ R.trans_nonneg h0 h1 a b, sum_trans,
    ENNReal.ofReal_one]

lemma rowMeasure_singleton (R : ShockRates Θ) (a b : Θ) :
    R.rowMeasure α a {b} = ENNReal.ofReal (R.trans α a b) := by
  rw [rowMeasure, sum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [Measure.dirac_apply' _ (measurableSet_singleton b), hc]
  · simp

/-- The transition kernel, as a function of the whole past. -/
def kern (R : ShockRates Θ) (α : ℝ) (n : ℕ) : Kernel ((i : Finset.Iic n) → Θ) Θ where
  toFun x := R.rowMeasure α (x ⟨n, Finset.mem_Iic.2 le_rfl⟩)
  measurable' := measurable_of_countable _

/-- The Markov chain exists: for every `α ∈ [0,1]` and every distribution `p` of the first economy,
there is a law of the sequence of economies as described. -/
theorem exists_isChain (R : ShockRates Θ) (h0 : 0 ≤ α) (h1 : α ≤ 1) {p : Θ → ℝ}
    (hp : p ∈ distributions Θ) : ∃ Λ : Measure (ℕ → Θ), IsProbabilityMeasure Λ ∧ R.IsChain α Λ ∧
      ∀ a, Λ.real {ω | ω 0 = a} = p a := by
  have : ∀ n, IsMarkovKernel (R.kern α n) := fun n ↦
    ⟨fun x ↦ R.isProbabilityMeasure_rowMeasure h0 h1 _⟩
  -- the chain that starts from `a`
  let P : Θ → Measure (ℕ → Θ) := fun a ↦ Kernel.traj (X := fun _ ↦ Θ) (R.kern α) 0 fun _ ↦ a
  have : ∀ a, IsProbabilityMeasure (P a) := fun a ↦ inferInstance
  have hP0 : ∀ a b, (P a).real {ω | ω 0 = b} = if a = b then 1 else 0 := by
    intro a b
    have e : {ω : ℕ → Θ | ω 0 = b} =
        Preorder.frestrictLe (π := fun _ ↦ Θ) 0 ⁻¹' {fun _ ↦ b} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff]
      refine ⟨fun h i ↦ ?_, fun h ↦ h ⟨0, Finset.mem_Iic.2 le_rfl⟩⟩
      have : (i : ℕ) = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 i.2)
      change ω i = b
      rw [this, h]
    rw [e, ← map_measureReal_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton _)]
    simp only [P]
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : a = b
    · subst h; simp
    · rw [indicator_of_notMem, ite_eq_right h, ENNReal.toReal_zero]
      intro h'
      exact h (congrFun h' ⟨0, Finset.mem_Iic.2 le_rfl⟩)
  have hPc : ∀ a, R.IsChain α (P a) := by
    intro a n u
    have h2 := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ ↦ Θ) (κ := R.kern α)
      (Nat.zero_le n) (x₀ := fun _ ↦ a)
    set μ := Kernel.partialTraj (X := fun _ ↦ Θ) (R.kern α) 0 n fun _ ↦ a with hμ
    set v : (i : Finset.Iic n) → Θ := fun i ↦ u i with hv
    have hg : Measurable fun x : ℕ → Θ ↦ (Preorder.frestrictLe (π := fun _ ↦ Θ) n x, x (n + 1)) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hv' : ∀ ω : ℕ → Θ, Preorder.frestrictLe (π := fun _ ↦ Θ) n ω = v ↔
        ∀ s < n + 1, ω s = u s := fun ω ↦
      ⟨fun h s hs ↦ congrFun h ⟨s, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hs)⟩,
        fun h ↦ funext fun i ↦ h i (Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2))⟩
    have h3 : ∀ B : Set Θ, MeasurableSet B →
        P a {ω | (∀ s < n + 1, ω s = u s) ∧ ω (n + 1) ∈ B} =
          μ {v} * R.rowMeasure α (u n) B := by
      intro B hB
      have h4 := congrArg (fun m ↦ m ({v} ×ˢ B)) h2
      rw [Measure.map_apply hg ((measurableSet_singleton v).prod hB),
        Measure.compProd_apply_prod (measurableSet_singleton v) hB, lintegral_singleton] at h4
      rw [mul_comm]
      refine Eq.trans ?_ h4.symm
      congr 1
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, hv']
    have := R.isProbabilityMeasure_rowMeasure h0 h1 (u n)
    have h5 := h3 {u (n + 1)} (measurableSet_singleton _)
    have h6 := h3 univ .univ
    rw [measure_univ, mul_one] at h6
    rw [rowMeasure_singleton, ← h6] at h5
    have e1 : {ω : ℕ → Θ | ∀ s < n + 2, ω s = u s} =
        {ω | (∀ s < n + 1, ω s = u s) ∧ ω (n + 1) ∈ ({u (n + 1)} : Set Θ)} := by
      ext ω
      refine ⟨fun h ↦ ⟨fun s hs ↦ h s (by omega), h (n + 1) (by omega)⟩, fun h s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h7 | rfl
      exacts [h.1 s h7, h.2]
    have e2 : {ω : ℕ → Θ | ∀ s < n + 1, ω s = u s} =
        {ω | (∀ s < n + 1, ω s = u s) ∧ ω (n + 1) ∈ (univ : Set Θ)} := by simp
    rw [measureReal_def, measureReal_def, e1, h5, ENNReal.toReal_mul, ← e2,
      ENNReal.toReal_ofReal (R.trans_nonneg h0 h1 _ _)]
  -- the first economy is random
  let Λ : Measure (ℕ → Θ) := ∑ a, ENNReal.ofReal (p a) • P a
  have hΛ : ∀ S, Λ.real S = ∑ a, p a * (P a).real S := by
    intro S
    simp only [Λ, measureReal_def, sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 a)]
  refine ⟨Λ, ⟨?_⟩, fun n u ↦ ?_, fun b ↦ ?_⟩
  · simp only [Λ, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp.1 a, hp.2, ENNReal.ofReal_one]
  · rw [hΛ, hΛ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hPc a n u, mul_assoc]
  · rw [hΛ]; simp [hP0]

end ShockRates

end PostedPrices
