/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.NoEquilibrium

/-!
# Proposition OA.6(i): no equilibrium when firms see their customers

In the example of `CompetitiveEquilibriumStability.Existence.NoEquilibrium`, suppose that each firm
sees posted prices, its sales and the volume of turnaways. A seller in market 1 can
experiment just below the clearing price to learn the change in market 2's demand, yet the
experimental asks have no maximizer. So there is no Nash equilibrium, whatever the discount factor
`β ∈ (0,1)`, if `α ≤ 1/4`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace LinkedGoods

variable {α β : ℝ} {Λ : Measure (ℕ → Bool)} [IsProbabilityMeasure Λ]

/-! ### What asks bring and show -/

lemma clear_le_m (j : Fin 2) (P : market.Posted) (θ : Bool) : clear P θ j ≤ economy.m j P θ := by
  rw [← c_eq]; exact clearing_le_marginalValue _ _

lemma m_mem (j : Fin 2) (P : market.Posted) (θ : Bool) : economy.m j P θ ∈ (market.good j).A := by
  have h1 : (0 : ℝ) + 3 / 4 ≤ _ := (clear_mem P θ j).1
  have h2 := clear_le_m j P θ
  exact ⟨by change (0 : ℝ) ≤ _; linarith, marginalValue_le_abar _ _⟩

lemma m_le (j : Fin 2) (P : market.Posted) (θ : Bool) :
    economy.m j P θ ≤ clear P θ j + slope θ j := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, h1, h2⟩ := exists_between hcon
  have h0 := clear_mem P θ j
  have hs := slope_mem θ j
  have hm : economy.m j P θ ∈ (market.good j).A := m_mem j P θ
  have hy : y ∈ (market.good j).A := by
    have h3 : (0 : ℝ) + 3 / 4 ≤ clear P θ j := h0.1
    have h4 : (1 / 10 : ℝ) ≤ slope θ j := hs.1
    exact ⟨by change (0 : ℝ) ≤ y; linarith, h2.le.trans hm.2⟩
  have h3 := (turnedAway_pos_iff (P j) (economy.v j P θ) hy).2 h2
  have h4 : (economy.v j P θ).demand y = 0 :=
    DemandCurve.demand_linear_eq_zero (hc := h0) (hs := hs) h1.le
  rw [turnedAway, h4, max_eq_right] at h3
  · exact lt_irrefl _ h3
  · have : 0 ≤ (P j).supply y := measureReal_nonneg
    linarith

lemma m_L_le_m_H (j : Fin 2) (P : market.Posted) : economy.m j P false ≤ economy.m j P true :=
  marginalValue_mono (v_mono j P)

/-- Customers turned away at an ask below the marginal value. -/
lemma q_of_lt {j : Fin 2} {P : market.Posted} {θ : Bool} {y : ℝ} (h0 : 0 ≤ y)
    (h : y < economy.m j P θ) :
    economy.q j y P θ = 1 + (clear P θ j - y) / slope θ j - (P j).supply y := by
  have hm : economy.m j P θ ∈ (market.good j).A := m_mem j P θ
  have hy : y ∈ (market.good j).A := ⟨h0, h.le.trans hm.2⟩
  have h1 := (turnedAway_pos_iff (P j) (economy.v j P θ) hy).2 h
  have h2 : (economy.v j P θ).demand y = 1 + (clear P θ j - y) / slope θ j :=
    DemandCurve.demand_linear (hc := clear_mem P θ j) (hs := slope_mem θ j) h0
      (h.trans_le (m_le j P θ))
  rw [Economy.q, turnedAway, h2, max_eq_left]
  rw [turnedAway, h2] at h1
  rcases lt_max_iff.1 h1 with h3 | h3
  · exact h3.le
  · exact absurd h3 (lt_irrefl _)

/-- An ask below the marginal values, other than the clearing price of good 1, shows the economy. -/
lemma reveal {j : Fin 2} {P : market.Posted} {y : ℝ} (h0 : 0 ≤ y) (h : y < economy.m j P false)
    (hne : j = 0 → y ≠ clear P false 0) {c c' : Bool}
    (hc : ownC (economy.σ j y P c, economy.q j y P c) =
      ownC (economy.σ j y P c', economy.q j y P c')) : c = c' := by
  have key : economy.q j y P false ≠ economy.q j y P true := by
    rw [q_of_lt h0 h, q_of_lt h0 (h.trans_le (m_L_le_m_H j P))]
    intro h1
    have h2 : (clear P false j - y) / slope false j = (clear P true j - y) / slope true j := by
      linarith
    fin_cases j
    · change (clear P false 0 - y) / slope false 0 = (clear P false 0 - y) / slope true 0 at h2
      rw [slope_false, slope_zero_true] at h2
      exact hne rfl (by linarith)
    · change (clear P false 1 - y) / slope false 1 = (clear P true 1 - y) / slope true 1 at h2
      rw [slope_one, slope_one, clear_one_false, clear_one_true] at h2
      linarith
  have h1 : economy.q j y P c = economy.q j y P c' := congrArg Prod.snd hc
  cases c <;> cases c'
  · rfl
  · exact absurd h1 key
  · exact absurd h1.symm key
  · rfl

/-- An ask between the marginal values shows the economy, too. -/
lemma reveal_between {j : Fin 2} {P : market.Posted} {y : ℝ} (h : economy.m j P false < y)
    (h' : y < economy.m j P true) {c c' : Bool}
    (hc : ownC (economy.σ j y P c, economy.q j y P c) =
      ownC (economy.σ j y P c', economy.q j y P c')) : c = c' := by
  have h1 : economy.σ j y P c = economy.σ j y P c' := congrArg Prod.fst hc
  have h2 : economy.σ j y P false = 0 := share_of_gt h
  have h3 : economy.σ j y P true = 1 := share_of_lt h'
  cases c <;> cases c'
  · rfl
  · rw [h2, h3] at h1; norm_num at h1
  · rw [h2, h3] at h1; norm_num at h1
  · rfl

/-- To show a bound for `m`, it is enough to consider values below `m` other than a given one. -/
lemma le_of_forall_lt_ne {m x r : ℝ} (hm : 0 < m) (h : ∀ z, 0 ≤ z → z < m → z ≠ x → z ≤ r) :
    m ≤ r := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : max r 0 < m := max_lt hcon hm
  obtain ⟨z, hz, hzx⟩ := ((Ioo_infinite h1).sdiff (finite_singleton x)).nonempty
  exact absurd (h z ((le_max_right _ _).trans hz.1.le) hz.2 hzx)
    (not_le.2 ((le_max_left _ _).trans_lt hz.1))

lemma σ_mem (j : Fin 2) (y : ℝ) (P : market.Posted) (θ : Bool) :
    0 ≤ economy.σ j y P θ ∧ economy.σ j y P θ ≤ 1 := ⟨share_nonneg _ _ _, share_le_one _ _ _⟩

lemma mul_σ_le {j : Fin 2} {y : ℝ} (hy : 0 ≤ y) (P : market.Posted) (θ : Bool) :
    y * economy.σ j y P θ ≤ y := mul_le_of_le_one_right hy (σ_mem j y P θ).2

/-- Marginal value and asks at uniform prices. -/
lemma m_uni {p : Fin 2 → ℝ} (hp : p ∈ market.A) {θ : Bool} {j : Fin 2}
    (h : p j ≤ clear (market.uni p) θ j) : economy.m j (market.uni p) θ = clear
      (market.uni p) θ j := by
  have h1 := (economy.uniform_sold hp ((economy.Z_nonneg_iff hp).2
    (by rw [Economy.cu, c_eq]; exact h))).2.1
  rw [h1, Economy.cu, c_eq]

/-! ### The argument -/

/-- The trivial signal. -/
abbrev sg : ∀ _ : Fin 2, market.Posted → Bool → Unit := fun _ _ _ ↦ ()

variable {Q : market.PricePath Bool} {j : Fin 2}
  {φ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))}

/-- The ask of a firm. -/
abbrev A (Q : market.PricePath Bool) (j : Fin 2)
    (φ : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) (t : ℕ) (θ : ℕ → Bool) : ℝ :=
  Q.ask economy sg j ownC measurable_ownC φ t θ

/-- The decision problem of a firm. -/
abbrev V (Q : market.PricePath Bool) (j : Fin 2) :
    View (market.good j) (ℕ → Bool) (market.Obs Unit (ℝ × ℝ)) :=
  Q.view economy sg j ownC measurable_ownC

lemma past_real (hΛ : IsLaw α Λ) (e : ℕ → Bool) (c : Bool) :
    Λ.real ({θ | ∀ s < 1, θ s = e s} ∩ {θ | θ 1 = c}) =
      1 / 2 * (if c = e 0 then 1 - α else α) := by
  have h1 := hΛ.chain.given_past 0 e c
  have h2 : {θ : ℕ → Bool | ∀ s < 0 + 1, θ s = e s} = {θ | θ 0 = e 0} := by ext θ; simp
  rw [zero_add] at h1 h2
  rw [h1, h2, hΛ.half, trans_eq]

/-- In period `0`, an ask brings at least the marginal value in `L`. -/
lemma bound_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hΛ : IsLaw α Λ) (h : (V Q j).IsOptimal Λ β φ)
    (e : ℕ → Bool) : economy.m j (Q.P 0 e) false ≤
      1 / 2 * (A Q j φ 0 e * economy.σ j (A Q j φ 0 e) (Q.P 0 e) false) +
        1 / 2 * (A Q j φ 0 e * economy.σ j (A Q j φ 0 e) (Q.P 0 e) true) := by
  have hm : 3 / 4 ≤ economy.m j (Q.P 0 e) false := by
    have h1 : (0 : ℝ) + 3 / 4 ≤ _ := (clear_mem (Q.P 0 e) false j).1
    have h2 := clear_le_m j (Q.P 0 e) false
    linarith
  have hmA : economy.m j (Q.P 0 e) false ≤ 7 / 4 := (m_mem j _ false).2
  refine le_of_forall_lt_ne (x := clear (Q.P 0 e) false 0) (by linarith) fun z h0 hz hne ↦ ?_
  have key := Market.PricePath.one_period (Λ := Λ) hβ0 hβ1 h (T := 0) e (z := z)
    ⟨h0, hz.le.trans hmA⟩ (fun _ _ _ s hs ↦ absurd hs (Nat.not_lt_zero s))
    fun c c' ↦ reveal h0 hz fun _ ↦ hne
  have hset : ∀ c, Λ.real ({θ | ∀ s < 0, θ s = e s} ∩ {θ | θ 0 = c}) = 1 / 2 := fun c ↦ by
    rw [← hΛ.half 0 c]; congr 1; ext θ; simp
  have s1 : economy.σ j z (Q.P 0 e) false = 1 := share_of_lt hz
  have s2 : economy.σ j z (Q.P 0 e) true = 1 := share_of_lt (hz.trans_le (m_L_le_m_H _ _))
  simp only [Fintype.sum_bool, hset, s1, s2] at key
  change 1 / 2 * ((z - 0) * 1) + 1 / 2 * ((z - 0) * 1) ≤
    1 / 2 * ((A Q j φ 0 e - 0) * _) + 1 / 2 * ((A Q j φ 0 e - 0) * _) at key
  rw [sub_zero, sub_zero] at key
  linarith

/-- In period `1`, the ask of a firm of good 2 that knows the first economy brings at least the
marginal value in `L`, and at least what the marginal value in `H` would bring. -/
lemma bound_one (hβ0 : 0 < β) (hβ1 : β < 1) (hΛ : IsLaw α Λ)
    {φ : PricingRule (market.good 1) (market.Obs Unit (ℝ × ℝ))} (h : (V Q 1).IsOptimal Λ β φ)
    (hP : ∀ e, Q.P 0 e = market.uni fun _ ↦ 1) (hA : ∀ e, A Q 1 φ 0 e = 1) (e : ℕ → Bool) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z < economy.m 1 (Q.P 1 e) true) (hne : z ≠ economy.m 1 (Q.P 1 e) false) :
    (if false = e 0 then 1 - α else α) * (z * economy.σ 1 z (Q.P 1 e) false) +
        (if true = e 0 then 1 - α else α) * (z * economy.σ 1 z (Q.P 1 e) true) ≤
      (if false = e 0 then 1 - α else α) *
          (A Q 1 φ 1 e * economy.σ 1 (A Q 1 φ 1 e) (Q.P 1 e) false) +
        (if true = e 0 then 1 - α else α) *
          (A Q 1 φ 1 e * economy.σ 1 (A Q 1 φ 1 e) (Q.P 1 e) true) := by
  have hmA : economy.m 1 (Q.P 1 e) true ≤ 7 / 4 := (m_mem 1 _ true).2
  have m0 : economy.m 1 (market.uni fun _ ↦ 1) false = 1 := by
    rw [m_uni one_mem (clear_one_false _).ge, clear_one_false]
  have m1 : economy.m 1 (market.uni fun _ ↦ 1) true = 3 / 2 := by
    rw [m_uni one_mem (by rw [clear_one_true]; norm_num), clear_one_true]
  have q0 : economy.q 1 1 (market.uni fun _ ↦ 1) false = 0 :=
    (turnedAway_eq_zero_iff _ _ (one_mem 1)).2 m0.le
  have q1 : 0 < economy.q 1 1 (market.uni fun _ ↦ 1) true :=
    (turnedAway_pos_iff _ _ (one_mem 1)).2 (by change _ < economy.m 1 _ true; rw [m1]; norm_num)
  have key := Market.PricePath.one_period (Λ := Λ) hβ0 hβ1 h (T := 1) e (z := z)
    ⟨hz0, hz.le.trans hmA⟩ (fun θ θ' h1 s hs ↦ by
      obtain rfl : s = 0 := by omega
      have h2 := (h1 0 (by norm_num)).2
      have h3 : economy.q 1 (A Q 1 φ 0 θ) (Q.P 0 θ) (θ 0) =
          economy.q 1 (A Q 1 φ 0 θ') (Q.P 0 θ') (θ' 0) := congrArg (fun o ↦ o.2.2.2) h2
      rw [hA, hA, hP, hP] at h3
      cases e1 : θ 0 <;> cases e2 : θ' 0 <;> rw [e1, e2] at h3
      · rw [q0] at h3; exact absurd h3 q1.ne
      · rw [q0] at h3; exact absurd h3 q1.ne')
    fun c c' hc ↦ by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact reveal hz0 h1 (fun h ↦ absurd h (by decide)) hc
      · exact reveal_between h1 hz hc
  simp only [Fintype.sum_bool, past_real hΛ] at key
  change 1 / 2 * _ * ((z - 0) * _) + 1 / 2 * _ * ((z - 0) * _) ≤
    1 / 2 * _ * ((A Q 1 φ 1 e - 0) * _) + 1 / 2 * _ * ((A Q 1 φ 1 e - 0) * _) at key
  rw [sub_zero, sub_zero] at key
  linarith

lemma sup_mem : (3 / 2 : ℝ) ∈ (market.good 1).A := by
  change (0 : ℝ) ≤ 3 / 2 ∧ (3 / 2 : ℝ) ≤ 7 / 4; norm_num

/-- **Proposition OA.6(i).** Under (C) even the almost-everywhere Nash conditions are
inconsistent for `0 < β < 1` and `0 ≤ α ≤ 1/4`. -/
theorem not_isAENash_customers (hβ0 : 0 < β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4)
    (hΛ : IsLaw α Λ) {φ : ∀ j : Fin 2, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))}
    {a : (ℕ → Bool) → ℕ → market.Asks} :
    ¬ economy.IsAENash ownC measurable_ownC noSignal Λ β φ a := by
  intro h
  obtain ⟨Q, hQ, hopt⟩ := Economy.IsAENash.exists_pricePath (E := economy) (sig := sg) hβ0.le hβ1 h
  -- a sequence of economies with a given first economy
  have hrep : ∀ c : Bool, ∃ θ : ℕ → Bool, θ 0 = c ∧ ∀ t, (a θ t).posted = Q.P t θ ∧
      ∀ j, ∀ᵐ i, a θ t j i = A Q j (φ j i) t θ := by
    intro c
    by_contra hcon
    have h1 : Λ {θ : ℕ → Bool | θ 0 = c} = 0 := by
      refine measure_mono_null (t := {θ | ¬ ∀ t, (a θ t).posted = Q.P t θ ∧
        ∀ j, ∀ᵐ i, a θ t j i = A Q j (φ j i) t θ}) (fun θ hθ h2 ↦ ?_) hQ
      exact hcon ⟨θ, hθ, h2⟩
    have h2 := hΛ.half 0 c
    rw [measureReal_def, h1] at h2
    norm_num at h2
  have hP0c : ∀ θ θ', Q.P 0 θ = Q.P 0 θ' := fun θ θ' ↦
    Q.past 0 θ θ' fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  have hA0c : ∀ j ψ θ θ', A Q j ψ 0 θ = A Q j ψ 0 θ' := fun j ψ θ θ' ↦
    Market.PricePath.ask_past 0 θ θ' fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  have hA1c : ∀ j ψ θ θ', θ 0 = θ' 0 → A Q j ψ 1 θ = A Q j ψ 1 θ' := fun j ψ θ θ' h ↦
    Market.PricePath.ask_past 1 θ θ' fun s hs ↦ by obtain rfl : s = 0 := by omega
                                                   exact h
  have hP1c : ∀ θ θ', θ 0 = θ' 0 → Q.P 1 θ = Q.P 1 θ' := fun θ θ' h ↦
    Q.past 1 θ θ' fun s hs ↦ by obtain rfl : s = 0 := by omega
                                exact h
  -- period `0`
  obtain ⟨θ₀, -, hθ₀⟩ := hrep false
  have hzero : ∀ j, 1 ≤ clear (Q.P 0 θ₀) false j →
      ∀ᵐ i, a θ₀ 0 j i = clear (Q.P 0 θ₀) false j := by
    intro j hj
    have h1 := ask_eq_clearing (g := market.good j) rfl (a θ₀ 0 j)
      (v := economy.v j (Q.P 0 θ₀) false) (v' := economy.v j (Q.P 0 θ₀) true)
      (w := 1 / 2) (w' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by
        change 1 / 2 * (7 / 4) < economy.c j (Q.P 0 θ₀) false
        rw [c_eq]; linarith)
      (by
        filter_upwards [hopt j, (hθ₀ 0).2 j] with i hi e1
        have e2 : (a θ₀ 0 j).posted = Q.P 0 θ₀ j := congrFun (hθ₀ 0).1 j
        rw [e2, e1]
        exact bound_zero hβ0 hβ1 hΛ hi θ₀)
    have e3 : (economy.v j (Q.P 0 θ₀) false).clearing = clear (Q.P 0 θ₀) false j := c_eq j _ _
    simpa only [e3] using h1.1
  have h01 : ∀ᵐ i, a θ₀ 0 1 i = 1 := by
    have := hzero 1 (clear_one_false _).ge
    rwa [clear_one_false] at this
  have hP01 : Q.P 0 θ₀ 1 = PostedPrice.uniform 1 (one_mem 1) := by
    rw [← (hθ₀ 0).1]; exact AskProfile.posted_eq_uniform _ _ h01
  have h00 : ∀ᵐ i, a θ₀ 0 0 i = 1 := by
    have h1 := clear_zero_of_uniform (one_mem 1) (by norm_num) hP01 false
    have := hzero 0 h1.ge
    rwa [h1] at this
  have hP0 : ∀ e, Q.P 0 e = market.uni fun _ ↦ 1 := by
    intro e
    rw [hP0c e θ₀, ← (hθ₀ 0).1]
    funext l
    rw [Market.uni_apply (one_mem l)]
    refine AskProfile.posted_eq_uniform _ _ ?_
    fin_cases l
    · exact h00
    · exact h01
  have hA0 : ∀ j, ∀ᵐ i, ∀ e, A Q j (φ j i) 0 e = 1 := by
    intro j
    have h1 : ∀ᵐ i, a θ₀ 0 j i = 1 := by
      fin_cases j
      · exact h00
      · exact h01
    filter_upwards [h1, (hθ₀ 0).2 j] with i e1 e2 e
    rw [hA0c j _ e θ₀, ← e2, e1]
  -- period `1`, good 2
  have hone : ∀ c : Bool, ∀ e : ℕ → Bool, e 0 = c →
      Q.P 1 e 1 = PostedPrice.uniform (if c then 3 / 2 else 1)
        (by split_ifs; exacts [sup_mem, one_mem 1]) := by
    intro c e he
    obtain ⟨θ, hθ0, hθ⟩ := hrep c
    rw [hP1c e θ (he.trans hθ0.symm), ← (hθ 1).1]
    refine AskProfile.posted_eq_uniform _ _ ?_
    have e2 : (a θ 1 1).posted = Q.P 1 θ 1 := congrFun (hθ 1).1 1
    have hm0 : 1 ≤ economy.m 1 (Q.P 1 θ) false := by
      have := clear_le_m 1 (Q.P 1 θ) false; rwa [clear_one_false] at this
    have hm1 : 3 / 2 ≤ economy.m 1 (Q.P 1 θ) true := by
      have := clear_le_m 1 (Q.P 1 θ) true; rwa [clear_one_true] at this
    have hm0' : economy.m 1 (Q.P 1 θ) false ≤ 11 / 10 := by
      have := m_le 1 (Q.P 1 θ) false; rw [clear_one_false, slope_false] at this; linarith
    cases c
    · -- after `L`
      have h1 := ask_eq_clearing (g := market.good 1) rfl (a θ 1 1)
        (v := economy.v 1 (Q.P 1 θ) false) (v' := economy.v 1 (Q.P 1 θ) true)
        (w := 1 - α) (w' := α) (by linarith) hα0 (by ring)
        (by
          change α * (7 / 4) < economy.c 1 (Q.P 1 θ) false
          rw [c_eq, clear_one_false]; linarith)
        (by
          filter_upwards [hopt 1, (hθ 1).2 1, hA0 1] with i hi e1 e3
          rw [e2, e1]
          refine le_of_forall_lt_ne (x := 0) (by change 0 < economy.m 1 _ false; linarith)
            fun z h0 hz _ ↦ ?_
          have hz' : z < economy.m 1 (Q.P 1 θ) false := hz
          have h2 := bound_one hβ0 hβ1 hΛ hi hP0 e3 θ h0
            (hz'.trans_le (m_L_le_m_H _ _)) hz'.ne
          rw [show economy.σ 1 z (Q.P 1 θ) false = 1 from share_of_lt hz',
            show economy.σ 1 z (Q.P 1 θ) true = 1 from
              share_of_lt (hz'.trans_le (m_L_le_m_H _ _)), hθ0] at h2
          simp only [ite_true, Bool.true_eq_false, ite_false] at h2
          refine le_trans (le_of_eq ?_) h2
          ring)
      have e3 : (economy.v 1 (Q.P 1 θ) false).clearing = 1 :=
        (c_eq 1 _ _).trans (clear_one_false _)
      refine h1.1.mono fun i hi ↦ ?_
      rw [hi, e3, ite_eq_right (by decide)]
    · -- after `H`
      have h1 := ask_eq_clearing (g := market.good 1) rfl (a θ 1 1)
        (v := economy.v 1 (Q.P 1 θ) true) (v' := economy.v 1 (Q.P 1 θ) false)
        (w := 1) (w' := 0) one_pos le_rfl (by ring)
        (by
          change 0 * (7 / 4) < economy.c 1 (Q.P 1 θ) true
          rw [c_eq, clear_one_true]; norm_num)
        (by
          filter_upwards [hopt 1, (hθ 1).2 1, hA0 1] with i hi e1 e3
          rw [e2, e1, one_mul, zero_mul, add_zero]
          set y := A Q 1 (φ 1 i) 1 θ with hy
          have hy0 : 0 ≤ y := ((φ 1 i).mem _).1
          have h3 : (1 - α) * economy.m 1 (Q.P 1 θ) true ≤
              α * (y * economy.σ 1 y (Q.P 1 θ) false) +
                (1 - α) * (y * economy.σ 1 y (Q.P 1 θ) true) := by
            have hpos : 0 < 1 - α := by linarith
            rw [← le_div_iff₀' hpos]
            refine le_of_forall_lt_ne (x := economy.m 1 (Q.P 1 θ) false) (by linarith)
              fun z h0 hz hne ↦ ?_
            rw [le_div_iff₀' hpos]
            have h2 := bound_one hβ0 hβ1 hΛ hi hP0 e3 θ h0 hz hne
            rw [show economy.σ 1 z (Q.P 1 θ) true = 1 from share_of_lt hz, hθ0] at h2
            simp only [ite_true, Bool.false_eq_true, ite_false, mul_one] at h2
            have h4 : 0 ≤ α * (z * economy.σ 1 z (Q.P 1 θ) false) :=
              mul_nonneg hα0 (mul_nonneg h0 (σ_mem _ _ _ _).1)
            linarith
          have h5 := mul_σ_le (j := 1) hy0 (Q.P 1 θ) false
          have h6 := mul_σ_le (j := 1) hy0 (Q.P 1 θ) true
          rcases le_or_gt y (economy.m 1 (Q.P 1 θ) false) with h7 | h7
          · exfalso
            have h8 : α * (y * economy.σ 1 y (Q.P 1 θ) false) ≤ α * (11 / 10) :=
              mul_le_mul_of_nonneg_left (by linarith) hα0
            have h9 : (1 - α) * (y * economy.σ 1 y (Q.P 1 θ) true) ≤ (1 - α) * (11 / 10) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            have h10 : (1 - α) * (3 / 2) ≤ (1 - α) * economy.m 1 (Q.P 1 θ) true :=
              mul_le_mul_of_nonneg_left hm1 (by linarith)
            linarith
          · rw [show economy.σ 1 y (Q.P 1 θ) false = 0 from share_of_gt h7, mul_zero, mul_zero,
              zero_add] at h3
            exact le_of_mul_le_mul_left h3 (by linarith))
      have e3 : (economy.v 1 (Q.P 1 θ) true).clearing = 3 / 2 :=
        (c_eq 1 _ _).trans (clear_one_true _)
      refine h1.1.mono fun i hi ↦ ?_
      rw [hi, e3, ite_eq_left rfl]
  have hc1 : ∀ (e : ℕ → Bool) (θ : Bool), clear (Q.P 1 e) θ 0 = if e 0 then 3 / 2 else 1 :=
    fun e θ ↦ clear_zero_of_uniform _ (by split_ifs <;> norm_num) (hone (e 0) e rfl) θ
  -- good 1
  obtain ⟨i, hi, hi0⟩ := ((hopt 0).and (hA0 0)).exists
  set ε : ℝ := β / 80 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 80 := by rw [hε]; linarith
  let y : ℕ → (ℕ → Bool) → ℝ := fun t θ ↦ if t = 0 then 1 - ε else
    if t = 1 then (if θ 0 then 3 / 2 else 1) - ε else A Q 0 (φ 0 i) t θ
  have y0 : ∀ θ, y 0 θ = 1 - ε := fun _ ↦ rfl
  have y1 : ∀ θ, y 1 θ = (if θ 0 then 3 / 2 else 1) - ε := fun _ ↦ rfl
  have y2 : ∀ t, 2 ≤ t → ∀ θ, y t θ = A Q 0 (φ 0 i) t θ := fun t ht θ ↦ by
    simp only [y]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hc0 : clear (market.uni fun _ ↦ 1) false 0 = 1 :=
    clear_zero_of_uniform (one_mem 1) (by norm_num) (Market.uni_apply (one_mem 1)) false
  have hc0' : clear (market.uni fun _ ↦ 1) true 0 = 1 :=
    clear_zero_of_uniform (one_mem 1) (by norm_num) (Market.uni_apply (one_mem 1)) true
  have hm0 : ∀ θ, economy.m 0 (market.uni fun _ ↦ 1) θ = 1 := fun θ ↦ by
    cases θ
    · rw [m_uni one_mem hc0.ge, hc0]
    · rw [m_uni one_mem hc0'.ge, hc0']
  have hm1 : ∀ e θ, (if e 0 then 3 / 2 else 1 : ℝ) ≤ economy.m 0 (Q.P 1 e) θ := fun e θ ↦ by
    rw [← hc1 e θ]; exact clear_le_m _ _ _
  have hpast : ∀ t θ θ', (∀ s < t, θ s = θ' s) → y t θ = y t θ' := by
    intro t θ θ' h1
    rcases lt_or_ge t 2 with ht | ht
    · interval_cases t
      · rfl
      · rw [y1, y1, h1 0 (by norm_num)]
    · rw [y2 t ht, y2 t ht]; exact Market.PricePath.ask_past t θ θ' h1
  -- what the firm learns
  have learn0 : ∀ θ θ' : ℕ → Bool, (V Q 0).see 0 (1 - ε) θ = (V Q 0).see 0 (1 - ε) θ' →
      θ 0 = θ' 0 := by
    intro θ θ' h1
    have h2 := congrArg (fun o ↦ o.2.2) h1
    simp only [Market.PricePath.see, hP0] at h2
    exact reveal (j := 0) (by linarith) (by rw [hm0]; linarith) (fun _ ↦ by rw [hc0]; linarith) h2
  have learn1 : ∀ θ θ' : ℕ → Bool, θ 0 = θ' 0 → (V Q 0).see 1 (y 1 θ) θ =
      (V Q 0).see 1 (y 1 θ') θ' →
      θ 1 = θ' 1 := by
    intro θ θ' h0 h1
    have h2 := congrArg (fun o ↦ o.2.2) h1
    have h3 : y 1 θ = y 1 θ' := by rw [y1, y1, h0]
    simp only [Market.PricePath.see, ← hP1c θ θ' h0, ← h3] at h2
    refine reveal (j := 0) ?_ ?_ (fun _ ↦ ?_) h2
    · rw [y1]; split_ifs <;> linarith
    · refine lt_of_lt_of_le ?_ (hm1 θ false)
      rw [y1]; linarith
    · rw [y1, hc1]; linarith
  have key := Market.PricePath.sum_le (Λ := Λ) hβ0.le hβ1 hi (y := y) (N := 2)
    (fun t θ ↦ by
      rcases lt_or_ge t 2 with ht | ht
      · change (0 : ℝ) ≤ y t θ ∧ y t θ ≤ 7 / 4
        interval_cases t
        · rw [y0]; constructor <;> linarith
        · rw [y1]; split_ifs <;> constructor <;> linarith
      · rw [y2 t ht]; exact Market.PricePath.ask_mem t θ) hpast
    (fun t θ θ' h1 ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rfl
      have h2 : θ 0 = θ' 0 := learn0 θ θ' (h1 0 ht0).2
      rcases lt_or_ge t 2 with ht | ht
      · obtain rfl : t = 1 := by omega
        rw [y1, y1, h2]
      have h3 : θ 1 = θ' 1 := learn1 θ θ' h2 (h1 1 (by omega)).2
      rw [y2 t ht, y2 t ht]
      refine Market.PricePath.ask_congr fun s hs ↦ ?_
      rcases lt_or_ge s 2 with hs2 | hs2
      · have h4 : ∀ r < s + 1, θ r = θ' r := fun r hr ↦ by
          have : r < 2 := by omega
          interval_cases r
          · exact h2
          · exact h3
        have h5 : A Q 0 (φ 0 i) s θ = A Q 0 (φ 0 i) s θ' :=
          Market.PricePath.ask_past s θ θ' fun r hr ↦ h4 r (by omega)
        exact ⟨h5, Market.PricePath.see_congr h5 h4⟩
      · have := h1 s hs
        rwa [y2 s hs2, y2 s hs2] at this)
    (fun t ht ↦ by rw [show y t = A Q 0 (φ 0 i) t from funext (y2 t ht)])
  -- the profits
  have v0 : Market.PricePath.val economy 0 Q Λ (y 0) 0 = 1 - ε := by
    have : ∀ θ : ℕ → Bool, (y 0 θ - market.k 0) * economy.σ 0 (y 0 θ) (Q.P 0 θ) (θ 0) = 1 - ε := by
      intro θ
      rw [y0, hP0, show economy.σ 0 (1 - ε) (market.uni fun _ ↦ 1) (θ 0) = 1 from
        share_of_lt (by change _ < economy.m 0 _ _; rw [hm0]; linarith)]
      change (1 - ε - 0) * 1 = _; ring
    unfold Market.PricePath.val
    simp only [this]; simp
  have v1 : Market.PricePath.val economy 0 Q Λ (y 1) 1 = 5 / 4 - ε := by
    have : ∀ θ : ℕ → Bool, (y 1 θ - market.k 0) * economy.σ 0 (y 1 θ) (Q.P 1 θ) (θ 1) =
        (fun c : Bool ↦ (if c then 3 / 2 else 1) - ε) (θ 0) := by
      intro θ
      rw [show economy.σ 0 (y 1 θ) (Q.P 1 θ) (θ 1) = 1 from
        share_of_lt (lt_of_lt_of_le (by rw [y1]; linarith) (hm1 θ (θ 1)))]
      change (y 1 θ - 0) * 1 = _
      rw [y1]; ring
    unfold Market.PricePath.val
    simp only [this]
    refine (integral_comp_eq_sum (μ := Λ) (g := fun θ ↦ θ 0) (measurable_pi_apply 0)
      (fun c : Bool ↦ (if c then 3 / 2 else 1 : ℝ) - ε)).trans ?_
    rw [Fintype.sum_bool, hΛ.half, hΛ.half]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have w0 : Market.PricePath.val economy 0 Q Λ (A Q 0 (φ 0 i) 0) 0 ≤ 1 := by
    unfold Market.PricePath.val
    refine (integral_mono (Market.PricePath.integrable_profit (Market.PricePath.ask_past 0))
      (integrable_const (1 : ℝ)) fun θ ↦ ?_).trans (by simp)
    have h1 := mul_σ_le (j := 0) (y := 1) zero_le_one (Q.P 0 θ) (θ 0)
    simp only [hi0]
    change (1 - 0) * _ ≤ (1 : ℝ)
    rw [sub_zero]; exact h1
  have w1 : Market.PricePath.val economy 0 Q Λ (A Q 0 (φ 0 i) 1) 1 ≤ 6 / 5 := by
    -- the firm has learned nothing
    have hsame : ∀ θ θ', A Q 0 (φ 0 i) 1 θ = A Q 0 (φ 0 i) 1 θ' := by
      intro θ θ'
      refine Market.PricePath.ask_congr fun s hs ↦ ?_
      obtain rfl : s = 0 := by omega
      have hi0' : ∀ e, Q.ask economy sg 0 ownC measurable_ownC (φ 0 i) 0 e = 1 := hi0
      refine ⟨by rw [hi0', hi0'], ?_⟩
      have hs1 : ∀ c, economy.σ 0 1 (market.uni fun _ ↦ 1) c = 1 := fun c ↦
        (economy.uniform_sold one_mem ((economy.Z_nonneg_iff one_mem).2 (cu_one c 0))).2.2
      have hq1 : ∀ c, economy.q 0 1 (market.uni fun _ ↦ 1) c = 0 := fun c ↦
        (turnedAway_eq_zero_iff _ _ (one_mem 0)).2 (hm0 c).le
      rw [hi0', hi0', Market.PricePath.see, Market.PricePath.see, hP0, hP0, hs1, hs1, hq1, hq1]
    set w := A Q 0 (φ 0 i) 1 θ₀ with hw
    have hw' : ∀ θ, A Q 0 (φ 0 i) 1 θ = w := fun θ ↦ hsame θ θ₀
    have hwA : 0 ≤ w ∧ w ≤ 7 / 4 := (φ 0 i).mem _
    unfold Market.PricePath.val
    rcases le_or_gt w (6 / 5) with h1 | h1
    · refine (integral_mono (Market.PricePath.integrable_profit (Market.PricePath.ask_past 1))
        (integrable_const (6 / 5 : ℝ)) fun θ ↦ ?_).trans (by simp)
      simp only [hw']
      change (w - 0) * _ ≤ (6 / 5 : ℝ)
      rw [sub_zero]
      exact (mul_σ_le hwA.1 _ _).trans h1
    · have hint : ∫ θ, (fun c : Bool ↦ if c then (7 / 4 : ℝ) else 0) (θ 0) ∂Λ = 7 / 8 := by
        refine (integral_comp_eq_sum (μ := Λ) (g := fun θ ↦ θ 0) (measurable_pi_apply 0)
          (fun c : Bool ↦ if c then (7 / 4 : ℝ) else 0)).trans ?_
        rw [Fintype.sum_bool, hΛ.half, hΛ.half]
        simp only [ite_true, Bool.false_eq_true, ite_false]; norm_num
      refine (integral_mono (Market.PricePath.integrable_profit (Market.PricePath.ask_past 1))
        (KnownAt.integrable (Ω₀ := univ) (by simp) (n := 1) fun θ _ θ' _ h2 ↦ ?_)
        fun θ ↦ ?_).trans (hint.le.trans (by norm_num))
      · rw [h2 0 (by norm_num)]
      · simp only [hw']
        change (w - 0) * _ ≤ _
        rw [sub_zero]
        cases e0 : θ 0
        · have h2 : economy.m 0 (Q.P 1 θ) (θ 1) < w := by
            refine (m_le 0 (Q.P 1 θ) (θ 1)).trans_lt (lt_of_le_of_lt ?_ h1)
            have h3 : slope (θ 1) 0 ≤ 1 / 5 := (slope_mem (θ 1) 0).2
            rw [hc1, e0]
            simp only [Bool.false_eq_true, ite_false]; linarith
          rw [show economy.σ 0 w (Q.P 1 θ) (θ 1) = 0 from share_of_gt h2]
          simp
        · simp only [ite_true]
          exact (mul_σ_le hwA.1 _ _).trans hwA.2
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    v0, v1] at key
  simp only [pow_zero, one_mul, pow_one] at key
  have h1 : β * Market.PricePath.val economy 0 Q Λ (A Q 0 (φ 0 i) 1) 1 ≤ β * (6 / 5) :=
    mul_le_mul_of_nonneg_left w1 hβ0.le
  have h2 : 1 - ε + β * (5 / 4 - ε) ≤ 1 + β * (6 / 5) := key.trans (add_le_add w0 h1)
  have h3 : β * ε < 1 * ε := mul_lt_mul_of_pos_right hβ1 hε0
  rw [hε] at h2 h3
  linarith

end LinkedGoods

end PostedPrices
