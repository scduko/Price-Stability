/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.OptimalRules

/-!
# Rare changes that are not worth an experiment (Online Appendix OA.2.3)

This file contains the argument for the optimality of the rules in Theorem OA.1(ii), for general
repeated problems. A person follows a plan that does not depend on what they see. On rare dates
`T 0 < T 1 < …`, something may be gained by another action, but only in some states. On date `T n`,
the person can take a *safe* action, by which they neither gain nor learn anything, or a risky
one, by which they lose at least `ρ n` in expectation. What they can gain on all later dates is
worth at most `ρ n`, since the next date is far away.

* `RepeatedProblem.RareChanges`: these assumptions;
* `RepeatedProblem.RareChanges.isOptimal`: the plan is optimal.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}

/-- The assumptions of the argument. The plan is to take the action `p t` in period `t`, which earns
`π t` in all states. The state `ω` is known to be uninteresting on date `T n` if `N ω ≤ n`. -/
structure RareChanges (D : RepeatedProblem S Ω Obs) (μ : Measure Ω) (β : ℝ) (p : ℕ → A)
    (T : ℕ → ℕ) (N : Ω → ℕ∞) (safe : ℕ → Set A) (π ρ : ℕ → ℝ) (G : ℝ) : Prop where
  /-- The dates are in increasing order. -/
  strictMono : StrictMono T
  measurableSet_le : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) ≤ N ω}
  /-- The plan earns the same in all states. -/
  profit_plan : ∀ t ω, D.profit t (p t) ω = π t
  /-- On other dates, no action earns more than the plan. -/
  profit_off : ∀ t ∉ range T, ∀ y ∈ S, ∀ ω, D.profit t y ω ≤ π t
  /-- On other dates, no action shows anything about the state. -/
  see_off : ∀ t ∉ range T, ∀ y ∈ S, ∀ ω ω', D.see t y ω = D.see t y ω'
  /-- On date `T n`, no action earns more than the plan if `N ω ≤ n`. -/
  profit_of_le : ∀ (n : ℕ) (ω), N ω ≤ n → ∀ y ∈ S, D.profit (T n) y ω ≤ π (T n)
  /-- No action earns more than `G` more than the plan. -/
  profit_le_add : ∀ n, ∀ y ∈ S, ∀ ω, D.profit (T n) y ω ≤ π (T n) + G
  nonneg : 0 ≤ G
  /-- What the plan prescribes is safe. -/
  plan_mem : ∀ n, p (T n) ∈ safe n
  /-- Safe actions do not earn more than the plan. -/
  profit_safe : ∀ n, ∀ y ∈ safe n, ∀ ω, D.profit (T n) y ω ≤ π (T n)
  /-- Safe actions on date `T n` do not tell the states with `n < N ω` apart. -/
  see_safe : ∀ n : ℕ, ∀ y ∈ safe n, ∀ ω ω', n < N ω → n < N ω' →
    D.see (T n) y ω = D.see (T n) y ω'
  /-- Other actions on date `T n` lose at least `ρ n` in expectation. -/
  profit_risky : ∀ n : ℕ, ∀ y ∈ S, y ∉ safe n → ∫ ω in {ω | (n : ℕ∞) ≤ N ω}, D.profit (T n) y ω ∂μ ≤
    (π (T n) - ρ n) * μ.real {ω | (n : ℕ∞) ≤ N ω}
  /-- The next date is far away. -/
  pow_mul_le : ∀ n, β ^ (T (n + 1) - T n) * G ≤ (1 - β) * ρ n

namespace RareChanges

variable {D : RepeatedProblem S Ω Obs} {μ : Measure Ω} {β : ℝ} {p : ℕ → A} {T : ℕ → ℕ}
  {N : Ω → ℕ∞} {safe : ℕ → Set A} {π ρ : ℕ → ℝ} {G : ℝ}

/-- What a person earns if they choose something risky on date `T l` after safe actions. -/
private lemma payoff_le (h : D.RareChanges μ β p T N safe π ρ G) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ψ : Rule S Obs) (H : List (A × Obs)) {l n₀ : ℕ} (hn₀ : H.length + n₀ = T l) (ω : Ω)
    (hsafe : ∀ n < n₀, D.laterProfit ψ H n ω ≤ π (H.length + n))
    (hπ : Summable fun n ↦ β ^ n * π (H.length + n)) :
    D.payoff β ψ H ω ≤ (∑' n, β ^ n * π (H.length + n)) +
      β ^ n₀ * (D.laterProfit ψ H n₀ ω - π (T l) + ρ l) := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  set d := T (l + 1) - T l with hd
  have hd0 : 0 < d := Nat.sub_pos_of_lt (h.strictMono (Nat.lt_succ_self l))
  -- the later gains
  let e : ℕ → ℝ := fun n ↦ if n₀ + d ≤ n then β ^ n * G else 0
  have he : HasSum e (β ^ (n₀ + d) * G * (1 - β)⁻¹) := by
    have h1 : HasSum (fun n ↦ e (n + (n₀ + d))) (β ^ (n₀ + d) * G * (1 - β)⁻¹) := by
      have h2 := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left (β ^ (n₀ + d) * G)
      refine h2.congr_fun fun n ↦ ?_
      simp only [e]
      rw [ite_eq_left (Nat.le_add_left _ _), pow_add β n]; ring
    have h3 := (hasSum_nat_add_iff (n₀ + d)).1 h1
    rwa [Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_le.2 (Finset.mem_range.1 hn)),
      add_zero] at h3
  have hs := hasSum_ite_eq n₀ (β ^ n₀ * (D.laterProfit ψ H n₀ ω - π (T l)))
  have hall := (hπ.hasSum.add hs).add he
  refine (hasSum_le (fun n ↦ ?_) (summable_payoff hβ0 hβ1 ψ H ω).hasSum hall).trans ?_
  · -- period by period
    have hmem : ψ (D.path ψ ω H n) ∈ S := ψ.mem _
    rcases lt_trichotomy n n₀ with hn | rfl | hn
    · simp only [e]
      rw [ite_eq_right hn.ne, ite_eq_right (by omega), add_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hsafe n hn) (pow_nonneg hβ0 n)
    · simp only [e]
      rw [ite_eq_right (show ¬ n + d ≤ n by omega), add_zero, hn₀]
      simp only [ite_true]
      exact le_of_eq (by ring)
    · simp only [e]
      rw [ite_eq_right hn.ne', add_zero]
      split_ifs with hnd
      · rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 n)
        by_cases ht : H.length + n ∈ range T
        · obtain ⟨k, hk⟩ := ht
          unfold laterProfit
          rw [← hk]
          exact h.profit_le_add k _ hmem ω
        · exact (h.profit_off _ ht _ hmem ω).trans (le_add_of_nonneg_right h.nonneg)
      · rw [add_zero]
        refine mul_le_mul_of_nonneg_left (h.profit_off _ ?_ _ hmem ω) (pow_nonneg hβ0 n)
        rintro ⟨k, hk⟩
        have h1 : T l < T k := by omega
        have h2 : T k < T (l + 1) := by omega
        have h3 := h.strictMono.lt_iff_lt.1 h1
        have h4 := h.strictMono.lt_iff_lt.1 h2
        omega
  · have h1 : β ^ (n₀ + d) * G * (1 - β)⁻¹ ≤ β ^ n₀ * ρ l := by
      rw [← div_eq_mul_inv, div_le_iff₀ hβ, pow_add, mul_assoc, mul_assoc, mul_comm (ρ l)]
      exact mul_le_mul_of_nonneg_left (h.pow_mul_le l) (pow_nonneg hβ0 _)
    linarith

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

/-- **The argument in the proof of Theorem OA.1(ii).** It is optimal to follow the plan. -/
theorem isOptimal [IsProbabilityMeasure μ] (h : D.RareChanges μ β p T N safe π ρ G) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp : ∀ t, p t ∈ S) : D.IsOptimal μ β (Rule.timed p hp) := by
  classical
  rw [isOptimal_iff_setIntegral]
  intro H hH ψ
  set φ : Rule S Obs := Rule.timed p hp with hφ
  set E := D.event φ H with hE
  have hEm : MeasurableSet E := measurableSet_event φ H
  obtain ⟨ω₁, hω₁⟩ : E.Nonempty := by
    by_contra hcon
    exact hH (by rw [not_nonempty_iff_eq_empty.1 hcon, measure_empty])
  -- the plan
  have hlater : ∀ n ω, D.laterProfit φ H n ω = π (H.length + n) := fun n ω ↦ by
    unfold laterProfit
    rw [hφ, Rule.timed_apply, length_path]
    exact h.profit_plan _ ω
  have hπ : Summable fun n ↦ β ^ n * π (H.length + n) := by
    simpa only [hlater] using summable_payoff (D := D) hβ0 hβ1 φ H ω₁
  set P₀ := ∑' n, β ^ n * π (H.length + n) with hP₀
  have hpay : ∀ ω, D.payoff β φ H ω = P₀ := fun ω ↦ by
    unfold payoff; simp only [hlater, hP₀]
  -- the first date on which the other rule takes an action that is not safe
  let bad : ℕ → Prop := fun l ↦ H.length ≤ T l ∧
    ∃ ω, (l : ℕ∞) ≤ N ω ∧ ψ (D.path ψ ω H (T l - H.length)) ∉ safe l
  -- without such a choice, the other rule never earns more
  have hterm : ∀ ω n, (∀ l, H.length + n = T l → (l : ℕ∞) ≤ N ω → ¬ bad l) →
      D.laterProfit ψ H n ω ≤ π (H.length + n) := by
    intro ω n hn
    by_cases ht : H.length + n ∈ range T
    · obtain ⟨l, hl⟩ := ht
      unfold laterProfit
      rw [← hl]
      rcases le_or_gt (N ω) l with h1 | h1
      · exact h.profit_of_le l ω h1 _ (ψ.mem _)
      · refine h.profit_safe l _ ?_ ω
        by_contra hcon
        refine hn l hl.symm h1.le ⟨by omega, ω, h1.le, ?_⟩
        rwa [show T l - H.length = n by omega]
    · exact h.profit_off _ ht _ (ψ.mem _) ω
  have hpoint : ∀ ω, (∀ l : ℕ, (l : ℕ∞) ≤ N ω → ¬ bad l) → D.payoff β ψ H ω ≤ P₀ := fun ω hω ↦
    (summable_payoff hβ0 hβ1 ψ H ω).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hterm ω n fun l _ ↦ hω l) (pow_nonneg hβ0 n)) hπ
  simp only [hpay]
  rw [setIntegral_const, smul_eq_mul]
  have hiψ := integrable_payoff (D := D) hβ0 hβ1 μ ψ H
  by_cases hbad : ∃ l, bad l
  · set l := Nat.find hbad with hl
    obtain ⟨hHl, ω₂, hω₂, hrisky⟩ : bad l := Nat.find_spec hbad
    have hmin : ∀ k < l, ¬ bad k := fun k hk ↦ Nat.find_min hbad hk
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, H.length + n₀ = T l := ⟨T l - H.length, by omega⟩
    rw [show T l - H.length = n₀ by omega] at hrisky
    set I := {ω | (l : ℕ∞) ≤ N ω} with hI
    have hIm : MeasurableSet I := h.measurableSet_le l
    -- before date `T l`, all states in `I` look the same
    have hlt : ∀ {k : ℕ}, k < l → ∀ {ω}, ω ∈ I → (k : ℕ∞) < N ω := fun hk ω hω ↦
      (Nat.cast_lt.2 hk).trans_le hω
    have hpath : ∀ n ≤ n₀, ∀ ω ∈ I, ∀ ω' ∈ I, D.path ψ ω H n = D.path ψ ω' H n := by
      intro n
      induction n with
      | zero => exact fun _ _ _ _ _ ↦ rfl
      | succ n ih =>
        intro hn ω hω ω' hω'
        have h1 := ih (by omega) ω hω ω' hω'
        rw [path_succ, path_succ, h1]
        congr 2
        by_cases ht : H.length + n ∈ range T
        · obtain ⟨k, hk⟩ := ht
          have hkl : k < l := h.strictMono.lt_iff_lt.1 (by omega)
          rw [← hk]
          refine h.see_safe k _ ?_ ω ω' (hlt hkl hω) (hlt hkl hω')
          by_contra hcon
          refine hmin k hkl ⟨by omega, ω', (hlt hkl hω').le, ?_⟩
          rwa [show T k - H.length = n by omega]
        · exact h.see_off _ ht _ (ψ.mem _) ω ω'
    have hhist : ∀ t ≤ H.length, ∀ ω ∈ I, ∀ ω' ∈ I, D.hist φ ω t = D.hist φ ω' t := by
      intro t
      induction t with
      | zero => exact fun _ _ _ _ _ ↦ rfl
      | succ t ih =>
        intro ht ω hω ω' hω'
        have h1 := ih (by omega) ω hω ω' hω'
        rw [hist_succ, hist_succ, h1]
        congr 2
        rw [hφ, Rule.timed_apply, length_hist]
        by_cases ht' : t ∈ range T
        · obtain ⟨k, hk⟩ := ht'
          have hkl : k < l := h.strictMono.lt_iff_lt.1 (by omega)
          rw [← hk]
          exact h.see_safe k _ (h.plan_mem k) ω ω' (hlt hkl hω) (hlt hkl hω')
        · exact h.see_off _ ht' _ (hp t) ω ω'
    -- outside of `I`, the other rule never earns more
    have hout : ∀ ω ∉ I, D.payoff β ψ H ω ≤ P₀ := fun ω hω ↦ hpoint ω fun k hk ↦
      hmin k (Nat.cast_lt.1 (hk.trans_lt (not_le.1 hω)))
    rw [← integral_inter_add_sdiff hIm hiψ.integrableOn]
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := E) hIm
    have h1 : ∫ ω in E \ I, D.payoff β ψ H ω ∂μ ≤ μ.real (E \ I) * P₀ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hiψ.integrableOn (integrable_const _).integrableOn (hEm.diff hIm)
        fun ω hω ↦ hout ω hω.2
    have h2 : ∫ ω in E ∩ I, D.payoff β ψ H ω ∂μ ≤ μ.real (E ∩ I) * P₀ := by
      by_cases hEI : (E ∩ I).Nonempty
      · obtain ⟨ω₃, hω₃E, hω₃I⟩ := hEI
        have h3 : E ∩ I = I := inter_eq_right.2 fun ω hω ↦ by
          change D.hist φ ω H.length = H
          rw [hhist _ le_rfl ω hω ω₃ hω₃I]; exact hω₃E
        rw [h3]
        set y := ψ (D.path ψ ω₂ H n₀) with hy
        have h4 : ∀ ω ∈ I, D.payoff β ψ H ω ≤
            P₀ + β ^ n₀ * (D.profit (T l) y ω - π (T l) + ρ l) := fun ω hω ↦ by
          have h5 := payoff_le h hβ0 hβ1 ψ H hn₀ ω (fun n hn ↦ hterm ω n fun k hk _ ↦
            hmin k (h.strictMono.lt_iff_lt.1 (by omega))) hπ
          unfold laterProfit at h5
          rwa [hpath n₀ le_rfl ω hω ω₂ hω₂, hn₀] at h5
        have hiy := integrable_profit (D := D) μ (ψ.mem (D.path ψ ω₂ H n₀)) (T l)
        have hi5 : Integrable (fun ω ↦ D.profit (T l) y ω - π (T l) + ρ l) (μ.restrict I) :=
          ((hiy.sub (integrable_const _)).add (integrable_const _)).restrict
        have h6 : ∫ ω in I, (D.profit (T l) y ω - π (T l) + ρ l) ∂μ ≤ 0 := by
          have h7 : ∫ ω in I, (D.profit (T l) y ω - π (T l) + ρ l) ∂μ =
              (∫ ω in I, D.profit (T l) y ω ∂μ) + ∫ _ in I, (ρ l - π (T l)) ∂μ := by
            rw [← integral_add hiy.restrict (integrable_const _)]
            exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
          rw [h7, setIntegral_const, smul_eq_mul]
          have := h.profit_risky l y (ψ.mem _) hrisky
          linarith
        calc ∫ ω in I, D.payoff β ψ H ω ∂μ
            ≤ ∫ ω in I, (P₀ + β ^ n₀ * (D.profit (T l) y ω - π (T l) + ρ l)) ∂μ :=
              setIntegral_mono_on hiψ.integrableOn
                ((integrable_const _).add (hi5.const_mul _)) hIm h4
          _ = μ.real I * P₀ +
              β ^ n₀ * ∫ ω in I, (D.profit (T l) y ω - π (T l) + ρ l) ∂μ := by
              rw [integral_add (integrable_const _) (hi5.const_mul _), setIntegral_const,
                integral_const_mul, smul_eq_mul]
          _ ≤ _ := by
              have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0 n₀) h6
              linarith
      · rw [not_nonempty_iff_eq_empty.1 hEI]; simp
    calc _ ≤ μ.real (E ∩ I) * P₀ + μ.real (E \ I) * P₀ := add_le_add h2 h1
      _ = _ := by rw [← add_mul, hsplit]
  · rw [← smul_eq_mul, ← setIntegral_const]
    push Not at hbad
    exact setIntegral_mono hiψ.integrableOn (integrable_const _).integrableOn
      fun ω ↦ hpoint ω fun l _ ↦ hbad l

end RareChanges

end RepeatedProblem

end PostedPrices
