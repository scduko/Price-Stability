/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Textbook.Dynamics
public import PostedPrices.Market.Economy

/-!
# Section 6: pricing against last period’s demand

Firms clear each market at the demand of the last period. In period `t ≥ 1` the firms of good `j`
take the demand curve of period `t - 1` as given and play a Nash equilibrium of the one-period game
with this curve.

* `isOnePeriodNash_iff`: in such an equilibrium, almost every firm asks the clearing price;
* `Economy.IsAdjustmentPath`: the process;
* `Economy.IsAdjustmentPath.ae_eq` and `Economy.IsAdjustmentPath.posted_eq`: the first claims of
  Proposition 4, with the law of motion `p^{t+1} = c(p^t, θ)`;
* `Economy.sign_adjustment`: Proposition 4(i);
* `Economy.isAsymptoticallyStableAt_adjustment`, `Economy.not_isStableAt_adjustment`: Proposition
  4(ii);
* `Economy.IsAdjustmentPath.tendsto_of_monotone`: Proposition 4(iii).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-! ### The one-period game -/

/-- The asks `a` are a Nash equilibrium of the one-period game in which all firms expect the demand
curve `v`: almost no firm can raise its profit in this period. -/
def IsOnePeriodNash {g : Good} (v : DemandCurve g) (a : AskProfile g) : Prop :=
  ∀ᵐ i : Firm, ∀ y ∈ g.A, (y - g.k) * share y a.posted v ≤ (a i - g.k) * share (a i) a.posted v

/-- In the one-period game, almost every firm asks the clearing price in equilibrium, and these asks
are an equilibrium. -/
theorem isOnePeriodNash_iff {g : Good} {v : DemandCurve g} {a : AskProfile g} :
    IsOnePeriodNash v a ↔ ∀ᵐ i : Firm, a i = v.clearing := by
  set m := marginalValue a.posted v with hm
  constructor
  · intro h
    have hmk : g.k + g.κ ≤ m := margin_le_marginalValue _ _
    have hmA : m ∈ g.A := marginalValue_mem_A _ _
    have hκ := g.κ_pos
    -- firms earn at least what they get by asking slightly less than the marginal value
    have h1 : ∀ᵐ i : Firm, a i = m ∧ share (a i) a.posted v = 1 := by
      filter_upwards [h] with i hi
      have h2 : m - g.k ≤ (a i - g.k) * share (a i) a.posted v := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set y := max g.k (m - ε) with hy
        have hym : y < m := max_lt (by linarith) (by linarith)
        have hyA : y ∈ g.A := ⟨le_max_left _ _, hym.le.trans hmA.2⟩
        have h3 := hi y hyA
        rw [share_of_lt hym, mul_one] at h3
        linarith [le_max_right g.k (m - ε)]
      have h0 := share_nonneg a.posted v (a i)
      have h1 := share_le_one a.posted v (a i)
      have hai := (a.mem i).1
      have hpos : 0 < share (a i) a.posted v := by
        rcases h0.eq_or_lt with h' | h'
        · rw [← h', mul_zero] at h2; linarith
        · exact h'
      have hle : a i ≤ m := le_marginalValue_of_share_pos hpos
      have h3 : (a i - g.k) * share (a i) a.posted v ≤ a i - g.k :=
        mul_le_of_le_one_right (by linarith) h1
      have h4 : a i = m := by linarith
      refine ⟨h4, le_antisymm h1 ?_⟩
      rw [h4] at h2 ⊢
      by_contra hcon
      nlinarith
    have hs : sales a.posted v = 1 := by
      rw [← a.integral_share, integral_congr_ae (h1.mono fun i hi ↦ hi.2)]
      simp
    filter_upwards [h1] with i hi
    rw [hi.1, hm, marginalValue_eq_clearing hs]
  · intro h
    have hcA : v.clearing ∈ g.A := v.one_mem_A
    have hP := a.posted_eq_uniform hcA h
    have hs : sales a.posted v = 1 := by rw [hP]; exact sales_uniform_eq_one v hcA le_rfl
    filter_upwards [h] with i hi y hy
    rw [hi, share_of_sales_eq_one _ _ hs, share_of_sales_eq_one _ _ hs, ite_eq_left le_rfl, mul_one]
    split_ifs with hyc
    · linarith
    · rw [mul_zero]; linarith [hcA.1]

/-- The clearing price differs from a price by at least `b` times excess demand at this price. -/
lemma mul_abs_demand_sub_one_le {g : Good} (v : DemandCurve g) {p : ℝ} (hp : p ∈ g.A) :
    g.b * |v.demand p - 1| ≤ |v.clearing - p| := by
  rcases (v.demand_nonneg p).eq_or_lt with h | h
  · -- no buyer pays the price
    have hlt : ∀ x, 0 < x → v x < p := fun x hx ↦ by rw [v.apply_lt_iff hp.1 hx, ← h]; exact hx
    have h1 : ∀ x ∈ Ioo (0 : ℝ) 1, g.b * (1 - x) ≤ p - v.clearing := by
      intro x hx
      have h2 : v 1 ≤ v x := v.le_of_le hx.1 hx.2.le
      have h3 :=
        (v.slope hx.1 hx.2.le ⟨v.one_mem_A.1.trans h2, (hlt x hx.1).le.trans hp.2⟩ v.one_mem_A).1
      have h4 := hlt x hx.1
      change _ ≤ p - v 1
      linarith
    have h2 : g.b * (1 - 0) ≤ p - v.clearing := by
      have hc : Tendsto (fun x : ℝ ↦ g.b * (1 - x)) (𝓝[>] 0) (𝓝 (g.b * (1 - 0))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using h1 x hx
    rw [← h, zero_sub, abs_neg, abs_one, mul_one, abs_sub_comm]
    exact (by linarith : g.b ≤ p - v.clearing).trans (le_abs_self _)
  · have hd := v.apply_demand hp.1 h
    have hdA : v (v.demand p) ∈ g.A := by rw [hd]; exact hp
    rcases le_total (v.demand p) 1 with h1 | h1
    · have := (v.slope h h1 hdA v.one_mem_A).1
      rw [hd] at this
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - v.demand p), abs_sub_comm]
      exact this.trans (le_abs_self _)
    · have := (v.slope one_pos h1 v.one_mem_A hdA).1
      rw [hd] at this
      rw [abs_of_nonneg (by linarith : 0 ≤ v.demand p - 1)]
      exact this.trans (le_abs_self _)

/-! ### Monotone maps -/

/-- The iterates of a continuous monotone self-map of a box with a unique fixed point converge to
it. -/
theorem tendsto_iterate_of_monotoneOn {J : Type*} {f : (J → ℝ) → (J → ℝ)} {lo hi : J → ℝ}
    (hmaps : MapsTo f (Icc lo hi) (Icc lo hi)) (hmono : MonotoneOn f (Icc lo hi))
    (hc : ContinuousOn f (Icc lo hi)) {p : J → ℝ} (huniq : ∀ q ∈ Icc lo hi, f q = q → q = p)
    {x : J → ℝ} (hx : x ∈ Icc lo hi) : Tendsto (fun t : ℕ ↦ f^[t] x) atTop (𝓝 p) := by
  have hle : lo ≤ hi := hx.1.trans hx.2
  have hit : ∀ y ∈ Icc lo hi, ∀ t : ℕ, f^[t] y ∈ Icc lo hi := fun y hy t ↦ hmaps.iterate t hy
  have hmonoit : ∀ t : ℕ, MonotoneOn f^[t] (Icc lo hi) := by
    intro t
    induction t with
    | zero => exact fun _ _ _ _ h ↦ h
    | succ t ih =>
      intro y hy z hz hyz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (hit y hy t) (hit z hz t) (ih hy hz hyz)
  have hloA : lo ∈ Icc lo hi := ⟨le_rfl, hle⟩
  have hhiA : hi ∈ Icc lo hi := ⟨hle, le_rfl⟩
  -- a convergent sequence of iterates converges to a fixed point
  have hlim : ∀ y ∈ Icc lo hi, ∀ q, Tendsto (fun t : ℕ ↦ f^[t] y) atTop (𝓝 q) → q = p := by
    intro y hy q hq
    have hqA : q ∈ Icc lo hi := isClosed_Icc.mem_of_tendsto hq (Eventually.of_forall (hit y hy))
    refine huniq q hqA ?_
    have h1 : Tendsto (fun t : ℕ ↦ f (f^[t] y)) atTop (𝓝 (f q)) :=
      (hc q hqA).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall (hit y hy)⟩)
    have h2 := (tendsto_add_atTop_iff_nat 1).2 hq
    refine tendsto_nhds_unique (h1.congr fun t ↦ ?_) h2
    rw [Function.iterate_succ_apply']
  have hup : Tendsto (fun t : ℕ ↦ f^[t] lo) atTop (𝓝 p) := by
    have hm : Monotone fun t : ℕ ↦ f^[t] lo := monotone_nat_of_le_succ fun t ↦ by
      rw [Function.iterate_succ_apply]
      exact hmonoit t hloA (hmaps hloA) (hmaps hloA).1
    have h1 := tendsto_atTop_ciSup hm ⟨hi, by rintro _ ⟨t, rfl⟩; exact (hit lo hloA t).2⟩
    rwa [hlim lo hloA _ h1] at h1
  have hdown : Tendsto (fun t : ℕ ↦ f^[t] hi) atTop (𝓝 p) := by
    have hm : Antitone fun t : ℕ ↦ f^[t] hi := antitone_nat_of_succ_le fun t ↦ by
      rw [Function.iterate_succ_apply]
      exact hmonoit t (hmaps hhiA) hhiA (hmaps hhiA).2
    have h1 := tendsto_atTop_ciInf hm ⟨lo, by rintro _ ⟨t, rfl⟩; exact (hit hi hhiA t).1⟩
    rwa [hlim hi hhiA _ h1] at h1
  exact tendsto_pi_nhds.2 fun j ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_pi_nhds.1 hup j) (tendsto_pi_nhds.1 hdown j) (fun t ↦ hmonoit t hloA hx hx.1 j)
    fun t ↦ hmonoit t hx hhiA hx.2 j

/-! ### The process -/

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-- Adjustment to excess demand in the economies `θ_0, θ_1, …`. In period `t + 1`, firms expect the
demand curves of period `t`, and their asks are a one-period Nash equilibrium given these
forecasts. -/
def IsAdjustmentPath (θ : ℕ → Θ) (a : ℕ → M.Asks) : Prop :=
  ∀ t j, IsOnePeriodNash (E.v j (a t).posted (θ t)) (a (t + 1) j)

variable {E}

/-- **Proposition 4.** In a one-period equilibrium based on yesterday's demand curve, the ask of
almost every seller equals yesterday's clearing price. This holds even when the state changes. -/
theorem IsAdjustmentPath.ae_eq {θ : ℕ → Θ} {a : ℕ → M.Asks} (h : E.IsAdjustmentPath θ a) (t : ℕ)
    (j : J) : ∀ᵐ i : Firm, a (t + 1) j i = E.c j (a t).posted (θ t) := isOnePeriodNash_iff.1 (h t j)

/-- Conversely, such asks are Nash equilibria of the one-period games. -/
theorem isAdjustmentPath_iff {θ : ℕ → Θ} {a : ℕ → M.Asks} : E.IsAdjustmentPath θ a ↔
    ∀ t j, ∀ᵐ i : Firm, a (t + 1) j i = E.c j (a t).posted (θ t) :=
  forall₂_congr fun _ _ ↦ isOnePeriodNash_iff

/-- **Proposition 4.** With a fixed state, one step replaces the initial schedules by the uniform
vector `c(P⁰, θ)`. Each subsequent step applies the clearing map to a uniform vector. -/
theorem IsAdjustmentPath.posted_eq {θ : Θ} {a : ℕ → M.Asks} (h : E.IsAdjustmentPath (fun _ ↦ θ) a)
    (t : ℕ) : (a (t + 1)).posted =
      M.uni ((fun p ↦ E.cu p θ)^[t] fun j ↦ E.c j (a 0).posted θ) := by
  induction t with
  | zero =>
    funext j
    rw [Function.iterate_zero, id, Market.uni_apply (E.c_mem_A j _ θ)]
    exact (a 1 j).posted_eq_uniform _ (h.ae_eq 0 j)
  | succ t ih =>
    funext j
    rw [Function.iterate_succ_apply', Market.uni_apply (E.c_mem_A j _ θ)]
    refine (a (t + 1 + 1) j).posted_eq_uniform _ ?_
    have := h.ae_eq (t + 1) j
    rw [ih] at this
    exact this

/-- For every initial condition there is a path. -/
theorem exists_isAdjustmentPath (E : Economy M Θ) (θ : ℕ → Θ) (a₀ : M.Asks) :
    ∃ a, a 0 = a₀ ∧ E.IsAdjustmentPath θ a := by
  refine ⟨fun t ↦
    Nat.rec a₀ (fun t a j ↦ AskProfile.const (E.c j a.posted (θ t)) (E.c_mem_A j _ _)) t, rfl,
      isAdjustmentPath_iff.2 fun t j ↦ Eventually.of_forall fun i ↦ rfl⟩

/-- **Proposition 4(i)**: the change `c_j(p, θ) - p_j` of a price has the sign of excess demand
`Z_j(p, θ)`, and its size is at least `b |Z_j(p, θ)|`. -/
theorem sign_adjustment (E : Economy M Θ) {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) (j : J) :
    SignType.sign (E.cu p θ j - p j) = SignType.sign (E.Z j p θ) ∧
      M.b * |E.Z j p θ| ≤ |E.cu p θ j - p j| := by
  refine ⟨?_, mul_abs_demand_sub_one_le _ (hp j)⟩
  rcases lt_trichotomy (E.Z j p θ) 0 with h | h | h
  · rw [sign_neg h, sign_neg (sub_neg.2 ((E.Z_neg_iff hp).1 h))]
  · rw [h, (E.Z_eq_zero_iff hp).1 h, sub_self]
  · rw [sign_pos h, sign_pos (sub_pos.2 ((E.Z_pos_iff hp).1 h))]

section Stability

variable [Fintype J] [DecidableEq J]

/-- **Proposition 4(ii)**, stability. Let `c(·, θ)` be differentiable at an equilibrium `p` of `θ`.
If all eigenvalues of `D_p c(p, θ)` are smaller than one in modulus, the equilibrium is
asymptotically stable for the process `p^{t+1} = c(p^t, θ)`. -/
theorem isAsymptoticallyStableAt_adjustment (E : Economy M Θ) {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ)
    (hd : DifferentiableAt ℝ (fun p ↦ E.cu p θ) p)
    (h : ∀ μ ∈ spectrum ℂ (cmatrix (fderiv ℝ (fun p ↦ E.cu p θ) p)), ‖μ‖ < 1) :
    IsAsymptoticallyStableAt (fun p ↦ E.cu p θ) p :=
  isAsymptoticallyStableAt_of_spectrum (E.mem_W_iff.1 hp).2 hd.hasFDerivAt h

/-- **Proposition 4(ii)**, instability. If an eigenvalue of `D_p c(p, θ)` is larger than one in
modulus, the equilibrium is not stable. -/
theorem not_isStableAt_adjustment (E : Economy M Θ) {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ)
    (hd : DifferentiableAt ℝ (fun p ↦ E.cu p θ) p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (cmatrix (fderiv ℝ (fun p ↦ E.cu p θ) p))) (hμ1 : 1 < ‖μ‖) :
    ¬ IsStableAt (fun p ↦ E.cu p θ) p :=
  not_isStableAt_of_spectrum (E.mem_W_iff.1 hp).2 hd.hasFDerivAt hμ hμ1

end Stability

/-- **Proposition 4(iii)**. If clearing prices are continuous on `A` and nondecreasing in every
price and `p` is the only equilibrium of `θ`, prices converge to `p` from everywhere. -/
theorem IsAdjustmentPath.tendsto_of_monotone [Finite J] {θ : Θ} {a : ℕ → M.Asks}
    (h : E.IsAdjustmentPath (fun _ ↦ θ) a) (hc : ContinuousOn (fun p ↦ E.cu p θ) M.A)
    (hmono : MonotoneOn (fun p ↦ E.cu p θ) M.A) {p : J → ℝ} (hW : E.W θ = {p}) :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) := by
  cases nonempty_fintype J
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [h.posted_eq]
  refine (Market.continuous_uni.tendsto p).comp ?_
  have hA := M.A_eq
  refine tendsto_iterate_of_monotoneOn (lo := M.k) (hi := M.abar) ?_ ?_ ?_ ?_ ?_
  · rw [← hA]; exact fun q _ ↦ E.cu_mem_A q θ
  · rwa [← hA]
  · rwa [← hA]
  · intro q hq hfix
    have : q ∈ E.W θ := E.mem_W_iff.2 ⟨by rw [hA]; exact hq, hfix⟩
    rw [hW] at this; exact this
  · rw [← hA]; exact fun j ↦ E.c_mem_A j _ θ

end Economy

end PostedPrices
