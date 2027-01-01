/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.PSeries
public import PostedPrices.Shocks.Chain
public import CompetitiveEquilibriumStability.Extensions.ContinuumGoods

/-!
# Long-run averages of a finite Markov chain

The pathwise bound for Theorem 6(i) uses almost-sure convergence of empirical transition
frequencies in a finite irreducible Markov chain.

* `ae_tendsto_div_of_sq_le`: sums with bounded increments and second moments of at most order `n`
  are almost surely `o(n)`;
* `ShockRates.exists_isStationary`, `ShockRates.IsStationary.unique`, `ShockRates.IsStationary.pos`:
  the chain has a unique stationary distribution, and it is positive;
* `ShockRates.exists_poisson`: the Poisson equation `f - π f = h - M h` has a solution `h` for every
  `f`;
* `ShockRates.IsChain.ae_tendsto_average`: the ergodic theorem for functions of transitions;
* `ShockRates.IsChain.ae_tendsto_log_path`: almost surely, `-(1/T) ln ℙ(θ_0, …, θ_{T-1})` converges
  to the entropy `∑_s π_s H(M_{s,·})` of a transition.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### A law of large numbers -/

/-- If the increments of `S` are at most `C` and `E S_n² ≤ C² n`, then `S_n / n → 0` almost
surely. -/
theorem ae_tendsto_div_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ → Ω → ℝ} {C : ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ S n ω ^ 2) μ) (hinc : ∀ n ω, |S (n + 1) ω - S n ω| ≤ C)
    (hsq : ∀ n : ℕ, ∫ ω, S n ω ^ 2 ∂μ ≤ C ^ 2 * n) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ S n ω / n) atTop
      (𝓝 0) := by
  -- along the squares
  have h1 : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ S (n ^ 2) ω / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    set Y : ℕ → Ω → ENNReal := fun n ω ↦ ENNReal.ofReal ((S (n ^ 2) ω / (n : ℝ) ^ 2) ^ 2) with hY
    have hi : ∀ n : ℕ, Integrable (fun ω ↦ (S (n ^ 2) ω / (n : ℝ) ^ 2) ^ 2) μ := fun n ↦ by
      simp only [div_pow]; exact (hint _).div_const _
    have hYm : ∀ n, AEMeasurable (Y n) μ := fun n ↦ (hi n).aemeasurable.ennreal_ofReal
    have hYi : ∀ n : ℕ, ∫⁻ ω, Y n ω ∂μ ≤ ENNReal.ofReal (C ^ 2 * (1 / (n : ℝ) ^ 2)) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun ω ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [div_pow]
      rw [integral_div]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        refine (div_le_div_of_nonneg_right (hsq _) (by positivity)).trans (le_of_eq ?_)
        push_cast; field_simp
    have hsum : Summable fun n : ℕ ↦ C ^ 2 * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    have hfin : ∫⁻ ω, ∑' n, Y n ω ∂μ ≠ ⊤ := by
      rw [lintegral_tsum hYm]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hYi)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hYm) hfin] with ω hω
    have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h3 : Tendsto (fun n : ℕ ↦ (S (n ^ 2) ω / (n : ℝ) ^ 2) ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
      refine this.congr fun n ↦ ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h4
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h4.congr fun n ↦ ?_)
    exact Real.sqrt_sq_eq_abs _
  filter_upwards [h1] with ω hω
  have hC : 0 ≤ C := (abs_nonneg _).trans (hinc 0 ω)
  -- between the squares
  have h2 : ∀ m k : ℕ, |S (m + k) ω - S m ω| ≤ C * k := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := abs_sub_le (S (m + (k + 1)) ω) (S (m + k) ω) (S m ω)
      have h3 := hinc (m + k) ω
      rw [add_assoc] at h3
      push_cast; linarith
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b * b)).mono fun n hn ↦ Nat.le_sqrt.2 hn
  have h3 : Tendsto (fun N : ℕ ↦ |S (N.sqrt ^ 2) ω / (N.sqrt : ℝ) ^ 2| + C * (2 / (N.sqrt : ℝ)))
      atTop (𝓝 0) := by
    have h4 := (hω.comp hsqrt).abs
    have h5 := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hsqrt).const_mul C
    have := h4.add h5
    simpa using this
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 1] with N hN
  set m := N.sqrt with hm
  have hm1 : 1 ≤ m := Nat.le_sqrt.2 (by simpa using hN)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hle : m ^ 2 ≤ N := by rw [pow_two]; exact Nat.sqrt_le N
  have hub : N ≤ m ^ 2 + 2 * m := by have := Nat.sqrt_le_add N; rw [← hm] at this; nlinarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hk2 : (k : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : k ≤ 2 * m)
  have h4 : |S N ω| ≤ |S (m ^ 2) ω| + C * (2 * m) := by
    have h5 := h2 (m ^ 2) k
    rw [← hk] at h5
    have h6 := abs_sub_abs_le_abs_sub (S N ω) (S (m ^ 2) ω)
    have h7 := mul_le_mul_of_nonneg_left hk2 hC
    linarith
  have hN0 : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast hle
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    abs_of_nonneg (sq_nonneg (m : ℝ))]
  calc |S N ω| / N ≤ (|S (m ^ 2) ω| + C * (2 * m)) / N :=
         div_le_div_of_nonneg_right h4 (Nat.cast_nonneg _)
    _ ≤ (|S (m ^ 2) ω| + C * (2 * m)) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN0
    _ = _ := by field_simp

namespace ShockRates

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {R : ShockRates Θ} [R.IsIrreducible] {α : ℝ}

/-! ### The stationary distribution -/

/-- `π` is a stationary distribution of the chain. -/
structure IsStationary (R : ShockRates Θ) (α : ℝ) (π : Θ → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ π a
  sum_eq_one : ∑ a, π a = 1
  stationary : ∀ b, ∑ a, π a * R.trans α a b = π b

omit [R.IsIrreducible] in
lemma IsStationary.balance {π : Θ → ℝ} (h0 : 0 < α) (hπ : R.IsStationary α π) (b : Θ) :
    ∑ a ∈ Finset.univ.erase b, π a * R.ℓ a b = π b * R.out b := by
  have h1 := hπ.stationary b
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), trans_self, Finset.sum_congr rfl (g := fun a ↦
    α * (π a * R.ℓ a b)) fun a ha ↦ by rw [R.trans_of_ne (Finset.ne_of_mem_erase ha).symm]; ring,
    ← Finset.mul_sum] at h1
  have h2 : α * ∑ a ∈ Finset.univ.erase b, π a * R.ℓ a b = α * (π b * R.out b) := by linarith
  exact mul_left_cancel₀ h0.ne' h2

/-- The stationary distribution gives every economy a positive probability. -/
theorem IsStationary.pos {π : Θ → ℝ} (h0 : 0 < α) (hπ : R.IsStationary α π) (b : Θ) : 0 < π b :=
  R.stationary_pos hπ.nonneg hπ.sum_eq_one (hπ.balance h0) b

/-- The chain has a stationary distribution. -/
theorem exists_isStationary [Nonempty Θ] (R : ShockRates Θ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∃ π, R.IsStationary α π := by
  have hc : ContinuousOn (fun (π : Θ → ℝ) b ↦ ∑ a, π a * R.trans α a b) (distributions Θ) := by
    fun_prop
  obtain ⟨π, hπ, hfix⟩ :=
    hc.exists_fixedPt_of_isConvex_isCompact (isCompact_distributions Θ) (convex_distributions Θ)
    (distributions_nonempty Θ) fun π hπ ↦ by
      refine ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.1 a) (R.trans_nonneg h0 h1 a b),
        ?_⟩
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_trans, mul_one]
      exact hπ.2
  exact ⟨π, hπ.1, hπ.2, congrFun hfix⟩

/-- A function that equals its expected value in the next period is constant. -/
lemma eq_of_next_eq (R : ShockRates Θ) [R.IsIrreducible] (h0 : 0 < α) (h1 : α ≤ 1) {f : Θ → ℝ}
    (hf : ∀ a, ∑ b, R.trans α a b * f b = f a) (a b : Θ) : f a = f b := by
  have : Nonempty Θ := ⟨a⟩
  obtain ⟨x, hx⟩ := Finite.exists_max f
  have key : ∀ c, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < R.ℓ a b) x c → f c = f x := by
    intro c hc
    induction hc with
    | refl => rfl
    | @tail c d _ hcd ih =>
      have h2 : ∑ b, R.trans α c b * (f x - f b) = 0 := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_trans, hf, ih]; ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (R.trans_nonneg h0.le h1 c b) (sub_nonneg.2 (hx b))).1 h2 d (Finset.mem_univ d)
      have h4 : 0 < R.trans α c d := by rw [R.trans_of_ne hcd.1.symm]; exact mul_pos h0 hcd.2
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact absurd h5 h4.ne'
      · linarith
  rw [key a (IsIrreducible.reach x a), key b (IsIrreducible.reach x b)]

/-- **The Poisson equation.** Every function `f` equals its stationary mean plus `h - M h` for some
`h`. -/
theorem exists_poisson (h0 : 0 < α) (h1 : α ≤ 1) {π : Θ → ℝ} (hπ : R.IsStationary α π) (f : Θ → ℝ) :
    ∃ h : Θ → ℝ, ∀ a, f a - ∑ c, π c * f c = h a - ∑ b, R.trans α a b * h b := by
  let L : (Θ → ℝ) →ₗ[ℝ] (Θ → ℝ) :=
    { toFun := fun h a ↦ h a - ∑ b, R.trans α a b * h b
      map_add' := fun x y ↦ funext fun a ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r x ↦ funext fun a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring }
  let ψ : (Θ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∑ a, π a * h a
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring }
  have hψ1 : ψ (fun _ ↦ 1) = 1 := by change ∑ a, π a * 1 = 1; simpa using hπ.sum_eq_one
  have hle : LinearMap.range L ≤ LinearMap.ker ψ := by
    rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ a, π a * (h a - ∑ b, R.trans α a b * h b) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (γ := Θ)]
    simp only [← mul_assoc, ← Finset.sum_mul, hπ.stationary, sub_self]
  have hker : LinearMap.ker L ≤ Submodule.span ℝ {fun _ : Θ ↦ (1 : ℝ)} := by
    intro h hh
    have h2 : ∀ a, ∑ b, R.trans α a b * h b = h a := fun a ↦ (sub_eq_zero.1 (congrFun hh a)).symm
    have : Nonempty Θ := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hπ.sum_eq_one
      simp at this
    refine Submodule.mem_span_singleton.2 ⟨h (Classical.arbitrary Θ), funext fun a ↦ ?_⟩
    simpa using R.eq_of_next_eq h0 h1 h2 (Classical.arbitrary Θ) a
  have hk1 : Module.finrank ℝ (LinearMap.ker L) ≤ 1 :=
    (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
  have hk2 := LinearMap.finrank_range_add_finrank_ker L
  have hk3 := LinearMap.finrank_range_add_finrank_ker ψ
  have hk4 : Module.finrank ℝ (LinearMap.range ψ) = 1 := by
    rw [LinearMap.range_eq_top.2 fun r ↦
      ⟨r • fun _ ↦ 1, by rw [map_smul, hψ1, smul_eq_mul, mul_one]⟩, finrank_top,
        Module.finrank_self]
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : (fun a ↦ f a - ∑ c, π c * f c) ∈ LinearMap.ker ψ := by
    rw [LinearMap.mem_ker]
    change ∑ a, π a * (f a - ∑ c, π c * f c) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul, sub_self]
  rw [← heq] at hmem
  obtain ⟨h, hh⟩ := hmem
  exact ⟨h, fun a ↦ (congrFun hh a).symm⟩

/-- There is only one stationary distribution. -/
theorem IsStationary.unique (h0 : 0 < α) (h1 : α ≤ 1) {π π' : Θ → ℝ} (hπ : R.IsStationary α π)
    (hπ' : R.IsStationary α π') : π = π' := by
  funext a
  obtain ⟨h, hh⟩ := exists_poisson h0 h1 hπ (Pi.single a 1)
  have h2 : ∑ b, π' b * ((Pi.single a 1 : Θ → ℝ) b - ∑ c, π c * (Pi.single a 1 : Θ → ℝ) c) = 0 := by
    simp only [hh, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (γ := Θ)]
    simp only [← mul_assoc, ← Finset.sum_mul, hπ'.stationary, sub_self]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ'.sum_eq_one, one_mul] at h2
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h2
  linarith

/-! ### The ergodic theorem -/

variable [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {Λ : Measure (ℕ → Θ)}
    [IsProbabilityMeasure Λ]

omit [DecidableEq Θ] [Fintype Θ] in
lemma integrable_of_prefix [Finite Θ] (n : ℕ) {f : (ℕ → Θ) → ℝ}
    (hf : ∀ ω ω', (∀ s < n, ω s = ω' s) → f ω = f ω') :
    Integrable f Λ := by
  cases nonempty_fintype Θ
  exact KnownAt.integrable (Ω₀ := univ) (by simp) (n := n) fun ω _ ω' _ h ↦ hf ω ω' h

omit [R.IsIrreducible] in
/-- Functions of transitions that have mean zero given the current economy are orthogonal to each
other. -/
lemma IsChain.integral_mul_eq_zero (h : R.IsChain α Λ) {G : Θ → Θ → ℝ}
    (hG : ∀ a, ∑ b, R.trans α a b * G a b = 0)
    {s t : ℕ} (hst : s < t) : ∫ ω, G (ω s) (ω (s + 1)) * G (ω t) (ω (t + 1)) ∂Λ = 0 := by
  have hg : Measurable fun ω : ℕ → Θ ↦ ((ω s, ω (s + 1)), (ω t, ω (t + 1))) :=
    ((measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))).prodMk
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
  rw [integral_comp_eq_sum hg fun z ↦ G z.1.1 z.1.2 * G z.2.1 z.2.2, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have h1 : ∀ b, Λ.real {ω : ℕ → Θ | ((ω s, ω (s + 1)), (ω t, ω (t + 1))) = (z, (a, b))} =
      Λ.real ({ω : ℕ → Θ | (ω s, ω (s + 1)) = z} ∩ {ω | ω t = a}) * R.trans α a b := by
    intro b
    rw [← h.step (Ω₀ := univ) (by simp) (S := {ω : ℕ → Θ | (ω s, ω (s + 1)) = z}) ?_ a b]
    · congr 1; ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, Prod.mk.injEq]
    · intro ω _ ω' _ hs
      simp only [mem_ofPred_eq, hs s (by omega), hs (s + 1) (by omega)]
  simp only [h1]
  calc _ = Λ.real ({ω : ℕ → Θ | (ω s, ω (s + 1)) = z} ∩ {ω | ω t = a}) * G z.1 z.2 *
        ∑ b, R.trans α a b * G a b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = 0 := by rw [hG, mul_zero]

omit [R.IsIrreducible] in
/-- Averages of functions of transitions that have mean zero given the current economy go to zero
almost surely. -/
theorem IsChain.ae_tendsto_of_mean_zero (h : R.IsChain α Λ) {G : Θ → Θ → ℝ}
    (hG : ∀ a, ∑ b, R.trans α a b * G a b = 0) :
    ∀ᵐ ω ∂Λ, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, G (ω t) (ω (t + 1))) / T) atTop (𝓝 0) := by
  set C := ∑ z : Θ × Θ, |G z.1 z.2| with hC
  have hGC : ∀ a b, |G a b| ≤ C := fun a b ↦
    Finset.single_le_sum (f := fun z : Θ × Θ ↦ |G z.1 z.2|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (a, b))
  have hpre : ∀ (n : ℕ) (ω ω' : ℕ → Θ), (∀ s < n + 1, ω s = ω' s) →
      ∑ t ∈ Finset.range n, G (ω t) (ω (t + 1)) = ∑ t ∈ Finset.range n, G (ω' t) (ω' (t + 1)) :=
    fun n ω ω' hs ↦
    Finset.sum_congr rfl fun t ht ↦ by
      have := Finset.mem_range.1 ht
      rw [hs t (by omega), hs (t + 1) (by omega)]
  have hint : ∀ n, Integrable (fun ω : ℕ → Θ ↦ (∑ t ∈ Finset.range n, G (ω t) (ω (t + 1))) ^ 2) Λ :=
    fun n ↦
    integrable_of_prefix (n + 1) fun ω ω' hs ↦ by rw [hpre n ω ω' hs]
  refine ae_tendsto_div_of_sq_le (C := C) hint (fun n ω ↦ ?_) fun n ↦ ?_
  · rw [Finset.sum_range_succ, add_sub_cancel_left]; exact hGC _ _
  · induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ∀ ω : ℕ → Θ, (∑ t ∈ Finset.range (n + 1), G (ω t) (ω (t + 1))) ^ 2 =
          (∑ t ∈ Finset.range n, G (ω t) (ω (t + 1))) ^ 2 +
            2 * ∑ t ∈ Finset.range n, G (ω t) (ω (t + 1)) * G (ω n) (ω (n + 1)) +
              G (ω n) (ω (n + 1)) ^ 2 := by
        intro ω; rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
      have i2 : ∀ t ∈ Finset.range n,
          Integrable (fun ω : ℕ → Θ ↦ G (ω t) (ω (t + 1)) * G (ω n) (ω (n + 1))) Λ :=
        fun t ht ↦ integrable_of_prefix (n + 2) fun ω ω' hs ↦ by
          have := Finset.mem_range.1 ht
          rw [hs t (by omega), hs (t + 1) (by omega), hs n (by omega), hs (n + 1) (by omega)]
      have i3 : Integrable (fun ω : ℕ → Θ ↦ G (ω n) (ω (n + 1)) ^ 2) Λ :=
        integrable_of_prefix (n + 2) fun ω ω' hs ↦ by rw [hs n (by omega), hs (n + 1) (by omega)]
      have i4 : Integrable (fun ω : ℕ → Θ ↦ (∑ t ∈ Finset.range n, G (ω t) (ω (t + 1))) ^ 2 +
          2 * ∑ t ∈ Finset.range n, G (ω t) (ω (t + 1)) * G (ω n) (ω (n + 1))) Λ :=
        (hint n).add ((integrable_finsetSum _ i2).const_mul 2)
      simp only [h1]
      rw [integral_add i4 i3, integral_add (hint n) ((integrable_finsetSum _ i2).const_mul 2),
        integral_const_mul, integral_finsetSum _ i2, Finset.sum_eq_zero fun t ht ↦
          h.integral_mul_eq_zero hG (Finset.mem_range.1 ht)]
      have h2 : ∫ ω, G (ω n) (ω (n + 1)) ^ 2 ∂Λ ≤ C ^ 2 := by
        have := integral_mono i3 (integrable_const (C ^ 2)) fun ω ↦
          sq_le_sq' (neg_le_of_abs_le (hGC (ω n) (ω (n + 1)))) (le_of_abs_le (hGC _ _))
        simpa using this
      push_cast; linarith

/-- **The ergodic theorem** for functions of transitions of an irreducible finite chain. -/
theorem IsChain.ae_tendsto_average (h : R.IsChain α Λ) (h0 : 0 < α) (h1 : α ≤ 1) {π : Θ → ℝ}
    (hπ : R.IsStationary α π)
    (F : Θ → Θ → ℝ) : ∀ᵐ ω ∂Λ, Tendsto
      (fun T : ℕ ↦ (∑ t ∈ Finset.range T, F (ω t) (ω (t + 1))) / T) atTop
      (𝓝 (∑ a, π a * ∑ b, R.trans α a b * F a b)) := by
  set c := ∑ a, π a * ∑ b, R.trans α a b * F a b with hc
  obtain ⟨f, hf⟩ := exists_poisson h0 h1 hπ fun a ↦ ∑ b, R.trans α a b * F a b
  have hG : ∀ a, ∑ b, R.trans α a b * (F a b - c - f a + f b) = 0 := by
    intro a
    have h2 := hf a
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_trans, one_mul]
    linarith
  filter_upwards [h.ae_tendsto_of_mean_zero (G := fun a b ↦ F a b - c - f a + f b) hG] with ω hω
  set C := ∑ a, |f a| with hC
  have hfC : ∀ a, |f a| ≤ C := fun a ↦
    Finset.single_le_sum (f := fun a ↦ |f a|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have h2 : Tendsto (fun T : ℕ ↦ (f (ω 0) - f (ω T)) / T) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith [abs_sub (f (ω 0)) (f (ω T)), hfC (ω 0), hfC (ω T)]
  have h3 := (hω.add h2).add_const c
  simp only [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have h4 : ∑ t ∈ Finset.range T, (F (ω t) (ω (t + 1)) - c - f (ω t) + f (ω (t + 1))) =
      ∑ t ∈ Finset.range T, F (ω t) (ω (t + 1)) - T * c + (f (ω T) - f (ω 0)) := by
    rw [← Finset.sum_range_sub (fun t ↦ f (ω t)), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp; ring
  rw [h4]
  field_simp; ring

/-- The entropy of a transition under the distribution `π`, `∑_s π_s H(M_{s,·})`. -/
def entropyRate (R : ShockRates Θ) (α : ℝ) (π : Θ → ℝ) : ℝ :=
  ∑ a, π a * ∑ b, R.trans α a b * -Real.log (R.trans α a b)

/-- **The entropy of long paths.** Almost surely, `-(1/T) ln ℙ(θ_0, …, θ_{T-1})` converges to
`∑_s π_s H(M_{s,·})`. -/
theorem IsChain.ae_tendsto_log_path (h : R.IsChain α Λ) (h0 : 0 < α) (h1 : α ≤ 1) {π : Θ → ℝ}
    (hπ : R.IsStationary α π) :
    ∀ᵐ ω ∂Λ, Tendsto (fun T : ℕ ↦ -Real.log (pathProb Λ T ω) / T) atTop
      (𝓝 (entropyRate R α π)) := by
  filter_upwards [h.ae_tendsto_average h0 h1 hπ fun a b ↦ -Real.log (R.trans α a b),
    ae_all_iff.2 fun T ↦ ae_pathProb_pos Λ T] with ω hω hpos
  have h2 : ∀ T : ℕ, -Real.log (pathProb Λ (T + 1) ω) = -Real.log (pathProb Λ 1 ω) +
      ∑ t ∈ Finset.range T, -Real.log (R.trans α (ω t) (ω (t + 1))) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have h4 : pathProb Λ (T + 1 + 1) ω = pathProb Λ (T + 1) ω * R.trans α (ω T) (ω (T + 1)) :=
        h T ω
      have h5 := hpos (T + 1 + 1)
      rw [h4] at h5 ⊢
      rw [Real.log_mul (hpos _).ne' (pos_of_mul_pos_right h5 (hpos _).le).ne',
        Finset.sum_range_succ, neg_add, ih]
      ring
  rw [← tendsto_add_atTop_iff_nat 1]
  have h3 : Tendsto (fun T : ℕ ↦ (T : ℝ) / ((T : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h4 : Tendsto (fun T : ℕ ↦ -Real.log (pathProb Λ 1 ω) / ((T : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h5 := h4.add (hω.mul h3)
  rw [zero_add, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [h2 T]
  push_cast
  field_simp

end ShockRates

end PostedPrices
