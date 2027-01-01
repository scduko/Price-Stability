/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.PublicHistory

/-!
# Rare shocks under public sales information (S⁺)

Theorem 6(ii) concerns sellers who see posted prices, their own sales and total sales for every
good. A rise in demand can leave all these observations unchanged. Even for arbitrarily rare
shocks, the expected share of periods with a pricing error above a fixed threshold can stay
bounded away from zero (`Economy.shocks_unnoticed`).

This file formalizes Steps 2, 4, 5 and 6 of Appendix C. In Step 4 the paper bounds the probability
of the first change after period `t`. Here, for each of the next `n` periods we bound the
probability that the state is `θ₁` and all stock has been sold (`unnoticed`). This changes the
constants in the bound.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

lemma sales_eq_one_iff {g : Good} {P : PostedPrice g} {v : DemandCurve g} :
    sales P v = 1 ↔ P 1 ≤ v.clearing := by
  have h := le_sales_iff (P := P) (v := v) (z := 1) ⟨one_pos, le_rfl⟩
  constructor
  · intro h1; exact h.1 h1.ge
  · intro h1; exact le_antisymm (sales_le_one P v) (h.2 h1)

lemma sum_range_cast (n : ℕ) : ∑ m ∈ Finset.range n, (m : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ)}
  {a : (ℕ → Θ) → ℕ → M.Asks} {α β δ η : ℝ}

/-! ### Everything is sold -/

variable (E φ a) in
/-- Paths with the same public observations as `θ` before date `t` and full sales throughout
`[t,s)`. -/
def soldEvent (t : ℕ) (θ : ℕ → Θ) (s : ℕ) : Set (ℕ → Θ) :=
  {θ' ∈ E.publicEvent φ a t θ | ∀ r, t ≤ r → r < s → ∀ l, E.x l (a θ' r).posted (θ' r) = 1}

omit [Fintype J] in
lemma soldEvent_self (t : ℕ) (θ : ℕ → Θ) : E.soldEvent φ a t θ t = E.publicEvent φ a t θ := by
  ext θ'
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun r h1 h2 ↦ absurd h1 (not_le.2 h2)⟩⟩

omit [Fintype J] in
lemma samePast_of_agree [Finite J] {θ θ' : ℕ → Θ} (hθ : θ ∈ E.paths φ a)
    (hθ' : θ' ∈ E.paths φ a) {t : ℕ}
    (h : ∀ s < t, θ s = θ' s) : E.SamePast a t θ θ' := by
  cases nonempty_fintype J
  intro s hs
  have h1 : (a θ s).posted = (a θ' s).posted := knownAt_posted totalSales_congr s θ hθ θ' hθ'
    fun r hr ↦ h r (hr.trans hs)
  exact ⟨h1, fun l ↦ by rw [h1, h s hs]⟩

variable [Finite Θ]

omit [Fintype J] in
/-- If everything is sold, the public history does not reveal anything else. -/
lemma soldEvent_samePast [Finite J] {t s : ℕ} (hts : t ≤ s) {θ θ' θ'' : ℕ → Θ}
    (h' : θ' ∈ E.soldEvent φ a t θ s) (h'' : θ'' ∈ E.soldEvent φ a t θ s) :
    E.SamePast a s θ' θ'' := by
  cases nonempty_fintype J
  induction s, hts using Nat.le_induction with
  | base => exact h'.1.2.symm.trans h''.1.2
  | succ s hts ih =>
    have h1 := ih ⟨h'.1, fun r h1 h2 ↦ h'.2 r h1 (h2.trans (Nat.lt_succ_self s))⟩
      ⟨h''.1, fun r h1 h2 ↦ h''.2 r h1 (h2.trans (Nat.lt_succ_self s))⟩
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h2 | rfl
    · exact h1 r h2
    · exact ⟨h1.posted_eq h'.1.1 h''.1.1, fun l ↦ by
        rw [h'.2 r hts (Nat.lt_succ_self r) l, h''.2 r hts (Nat.lt_succ_self r) l]⟩

omit [Fintype J] in
lemma publicEvent_eq_soldEvent [Finite J] {t s : ℕ} (hts : t ≤ s) {θ θ' : ℕ → Θ}
    (h' : θ' ∈ E.soldEvent φ a t θ s) : E.publicEvent φ a s θ' = E.soldEvent φ a t θ s := by
  cases nonempty_fintype J
  ext θ''
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h'.1.2.trans (h2.mono hts)⟩, fun r h3 h4 l ↦ ?_⟩
    rw [← (h2 r h4).2 l]; exact h'.2 r h3 h4 l
  · intro h''; exact ⟨h''.1.1, soldEvent_samePast hts h' h''⟩

omit [Fintype J] in
lemma knownAt_soldEvent [Finite J] {t s : ℕ} (hts : t ≤ s) (θ : ℕ → Θ) :
    KnownAt (E.paths φ a) s (· ∈ E.soldEvent φ a t θ s) := by
  cases nonempty_fintype J
  have key : ∀ ω ∈ E.paths φ a, ∀ ω' ∈ E.paths φ a, (∀ r < s, ω r = ω' r) →
      ω ∈ E.soldEvent φ a t θ s → ω' ∈ E.soldEvent φ a t θ s := by
    intro ω hω ω' hω' h h1
    rw [← publicEvent_eq_soldEvent hts h1]
    exact ⟨hω', samePast_of_agree hω hω' h⟩
  exact fun ω hω ω' hω' h ↦ propext ⟨key ω hω ω' hω' h, key ω' hω' ω hω fun r hr ↦ (h r hr).symm⟩

/-! ### Step 4. Delayed detection of an upward shift -/

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  {E : Economy M Θ} {a : (ℕ → Θ) → ℕ → M.Asks} {R : ShockRates Θ} [R.IsIrreducible]
  {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {θ₀ θ₁ : Θ}

variable (E a δ) in
/-- The event that the pricing error is more than `δ` in period `t`. -/
def farEvent (t : ℕ) : Set (ℕ → Θ) := {θ | δ < E.Γ (a θ t).posted (θ t)}

variable (E R α β δ η θ₀ θ₁ Λ φ a) in
/-- The assumptions of Theorem 6(ii) together with the constants of Step 2. -/
structure ShockSetup : Prop where
  β_nonneg : 0 ≤ β
  β_lt_one : β < 1
  α_pos : 0 < α
  α_le : α ≤ η / 8
  η_pos : 0 < η
  η_le : η ≤ 1 / 2
  ηκ : η * M.V ≤ M.κ / 2
  ηδ : Fintype.card J * (η * M.V) ≤ δ
  chain : R.IsChain α Λ
  nash : E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a
  ne : θ₁ ≠ θ₀
  /-- Each clearing price is at least as high in `θ₁` as in `θ₀`. -/
  mono : ∀ P j, E.c j P θ₀ ≤ E.c j P θ₁
  /-- A pricing error at most `δ` in `θ₀` implies an error above `δ` in every other state. -/
  sep : ∀ P, ∀ θ, θ ≠ θ₀ → E.Γ P θ₀ ≤ δ → δ < E.Γ P θ

namespace ShockSetup

variable (H : E.ShockSetup φ α β δ η a R Λ θ₀ θ₁)
include H

omit [R.IsIrreducible] in
/-- The conclusion of Step 3 along the public history in which everything is sold. -/
lemma right {t m : ℕ} {θ : ℕ → Θ} (hm : α * m ≤ η / 2)
    (hpos : 0 < Λ.real (E.publicEvent φ a t θ))
    (hsure : (1 - η / 2) * Λ.real (E.publicEvent φ a t θ) ≤
      Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀}))
    (h : (1 - α * R.out θ₀) ^ m * Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀}) ≤
      Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₀})) :
    ∀ θ' ∈ E.soldEvent φ a t θ (t + m), (∀ j, E.x j (a θ' (t + m)).posted θ₀ = 1) ∧
      E.Γ (a θ' (t + m)).posted θ₀ ≤ δ := by
  intro θ' hθ'
  have hη := H.η_pos
  have hη2 := H.η_le
  have h1 : 1 - η / 2 ≤ (1 - α * R.out θ₀) ^ m := by
    have h2 : α * R.out θ₀ ≤ α := mul_le_of_le_one_right H.α_pos.le (R.out_le_one θ₀)
    have h3 : α ≤ 1 := by linarith [H.α_le]
    have h4 := one_add_mul_le_pow (a := -(α * R.out θ₀)) (by linarith) m
    have h5 : (m : ℝ) * (α * R.out θ₀) ≤ m * α := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
    rw [← sub_eq_add_neg] at h4
    linarith
  have h2 : (1 - η / 2) * ((1 - η / 2) * Λ.real (E.publicEvent φ a t θ)) ≤
      Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₀}) :=
    (mul_le_mul h1 hsure (mul_nonneg (by linarith) hpos.le) (by linarith)).trans h
  have h3 : Λ.real (E.soldEvent φ a t θ (t + m)) ≤ Λ.real (E.publicEvent φ a t θ) :=
    measureReal_mono fun _ h ↦ h.1
  have h4 : Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₀}) ≤
      Λ.real (E.soldEvent φ a t θ (t + m)) := measureReal_mono inter_subset_left
  have h5 : (0 : ℝ) < (1 - η / 2) * ((1 - η / 2) * Λ.real (E.publicEvent φ a t θ)) :=
    mul_pos (by linarith) (mul_pos (by linarith) hpos)
  have heq := publicEvent_eq_soldEvent (Nat.le_add_right t m) hθ'
  refine right_if_sure H.β_nonneg H.β_lt_one hη.le hη2 H.ηκ H.ηδ H.nash hθ'.1.1 ?_ ?_
  · rw [heq]; exact h5.trans_le (h2.trans h4)
  · rw [heq]
    have h6 : (1 - η) * Λ.real (E.soldEvent φ a t θ (t + m)) ≤
        (1 - η) * Λ.real (E.publicEvent φ a t θ) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h7 : (1 - η) * Λ.real (E.publicEvent φ a t θ) ≤
        (1 - η / 2) * ((1 - η / 2) * Λ.real (E.publicEvent φ a t θ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hpos.le
    linarith

omit [R.IsIrreducible] in
/-- Step 4: if firms are nearly sure of `θ₀` in period `t`, then `m` periods later, it is still
quite likely that everything has been sold and that the economy is `θ₀`, and the probability that
everything has been sold and that the economy is `θ₁` has grown by about `α ℓ(θ₀, θ₁)` in every
period. -/
lemma drift {t : ℕ} {θ : ℕ → Θ} (hpos : 0 < Λ.real (E.publicEvent φ a t θ))
    (hsure : (1 - η / 2) * Λ.real (E.publicEvent φ a t θ) ≤
      Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀})) (m : ℕ) (hm : α * m ≤ η / 2) :
    (1 - α * R.out θ₀) ^ m * Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀}) ≤
        Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₀}) ∧
      m * (α * R.ℓ θ₀ θ₁) * ((1 - η / 2) * Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀})) *
          (1 - α * R.out θ₁) ^ m ≤
        Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₁}) := by
  have hα := H.α_pos
  have hη := H.η_pos
  have hα1 : α ≤ 1 := by linarith [H.α_le, H.η_le]
  set A := Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀}) with hA
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hs : ∀ c, 0 ≤ 1 - α * R.out c ∧ 1 - α * R.out c ≤ 1 := fun c ↦ by
    have h1 : α * R.out c ≤ α := mul_le_of_le_one_right hα.le (R.out_le_one c)
    have h2 := mul_nonneg hα.le (R.out_nonneg c)
    constructor <;> linarith
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero, one_mul, add_zero, soldEvent_self]
    · rw [Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact measureReal_nonneg
  | succ m ih =>
    have hm' : α * m ≤ η / 2 := by push_cast at hm; linarith
    obtain ⟨ih0, ih1⟩ := ih hm'
    have hright := H.right hm' hpos hsure ih0
    set r := t + m with hr
    set D := E.soldEvent φ a t θ r with hD
    set D' := E.soldEvent φ a t θ (r + 1) with hD'
    have hstep := fun c d ↦ H.chain.step (n := r) H.nash.follows
      ((knownAt_soldEvent (E := E) (φ := φ) (a := a) (Nat.le_add_right t m) θ).mono
        (Nat.le_succ r)) c d
    -- everything is sold in `θ₀` and in `θ₁`
    have hsold : ∀ θ' ∈ D, θ' r = θ₀ ∨ θ' r = θ₁ → θ' ∈ D' := by
      intro θ' hθ' hc
      refine ⟨hθ'.1, fun s h1 h2 l ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
      · exact hθ'.2 s h1 h3 l
      · have h4 := (hright θ' hθ').1 l
        rcases hc with hc | hc
        · rw [hc]; exact h4
        · rw [hc]
          exact sales_eq_one_iff.2 ((sales_eq_one_iff.1 h4).trans (H.mono _ l))
    have hsub : ∀ c, c = θ₀ ∨ c = θ₁ → ∀ d,
        Λ.real (D ∩ {θ' | θ' r = c}) * R.trans α c d ≤
          Λ.real (D' ∩ {θ' | θ' (r + 1) = d} ∩ {θ' | θ' r = c}) := by
      intro c hc d
      rw [← hstep c d]
      refine measureReal_mono ?_
      rintro θ' ⟨h1, h2, h3⟩
      exact ⟨⟨hsold θ' h1 (by rw [h2]; exact hc), h3⟩, h2⟩
    have htotal : ∀ d, Λ.real (D ∩ {θ' | θ' r = θ₀}) * R.trans α θ₀ d +
        Λ.real (D ∩ {θ' | θ' r = θ₁}) * R.trans α θ₁ d ≤
          Λ.real (D' ∩ {θ' | θ' (r + 1) = d}) := by
      intro d
      have ht : Measurable fun θ' : ℕ → Θ ↦ θ' r := measurable_pi_apply r
      rw [measureReal_eq_sum_fiber Λ ht (D' ∩ _)]
      refine (add_le_add (hsub θ₀ (Or.inl rfl) d) (hsub θ₁ (Or.inr rfl) d)).trans ?_
      rw [← Finset.sum_pair H.ne.symm (f := fun c ↦
        Λ.real (D' ∩ {θ' | θ' (r + 1) = d} ∩ {θ' | θ' r = c}))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        measureReal_nonneg
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (htotal θ₀)
      rw [R.trans_self, pow_succ]
      have h1 := mul_le_mul_of_nonneg_right ih0 (hs θ₀).1
      have h2 : 0 ≤ Λ.real (D ∩ {θ' | θ' r = θ₁}) * R.trans α θ₁ θ₀ :=
        mul_nonneg measureReal_nonneg (R.trans_nonneg hα.le hα1 _ _)
      linarith
    · refine le_trans ?_ (htotal θ₁)
      rw [R.trans_self, R.trans_of_ne H.ne]
      set B := (1 - η / 2) * A with hB
      have hB0 : 0 ≤ B := mul_nonneg (by linarith [H.η_le]) hA0
      have hℓ : 0 ≤ α * R.ℓ θ₀ θ₁ := mul_nonneg hα.le (R.nonneg _ _)
      -- the economy is still `θ₀` with a probability of at least `B`
      have h1 : B ≤ Λ.real (D ∩ {θ' | θ' r = θ₀}) := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hA0) ih0
        have h2 : α * R.out θ₀ ≤ α := mul_le_of_le_one_right hα.le (R.out_le_one θ₀)
        have h4 := one_add_mul_le_pow (a := -(α * R.out θ₀)) (by linarith) m
        have h5 : (m : ℝ) * (α * R.out θ₀) ≤ m * α :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
        rw [← sub_eq_add_neg] at h4
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hℓ
      have h3 := mul_le_mul_of_nonneg_right ih1 (hs θ₁).1
      have h4 : (1 - α * R.out θ₁) ^ (m + 1) ≤ 1 := pow_le_one₀ (hs θ₁).1 (hs θ₁).2
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hℓ hB0)
      push_cast
      calc _ = α * R.ℓ θ₀ θ₁ * B * (1 - α * R.out θ₁) ^ (m + 1) +
            m * (α * R.ℓ θ₀ θ₁) * B * (1 - α * R.out θ₁) ^ m * (1 - α * R.out θ₁) := by ring
        _ ≤ _ := by linarith

omit [R.IsIrreducible] in
/-- **Step 4.** If the public history in period `t` gives `θ₀` probability at least `1 - η/2`, the
conditional expected share of the next `n` periods, starting at `t`, with pricing error above `δ`
is at least `η ℓ(θ₀, θ₁) / 20` for the stated range of `n`. -/
lemma unnoticed {t n : ℕ} {θ : ℕ → Θ} (hn : α * n ≤ η / 2) (hn' : 3 * η / 8 ≤ α * n) (hn4 : 4 ≤ n)
    (hpos : 0 < Λ.real (E.publicEvent φ a t θ))
    (hsure : (1 - η / 2) * Λ.real (E.publicEvent φ a t θ) ≤
      Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀})) :
    η * R.ℓ θ₀ θ₁ / 20 * n * Λ.real (E.publicEvent φ a t θ) ≤
      ∑ m ∈ Finset.range n, Λ.real (E.publicEvent φ a t θ ∩ E.farEvent δ a (t + m)) := by
  have hα := H.α_pos
  have hη := H.η_pos
  have hη2 := H.η_le
  have hα1 : α ≤ 1 := by linarith [H.α_le]
  set D := E.publicEvent φ a t θ with hD
  set q := 1 - η / 2 with hq
  have hq34 : 3 / 4 ≤ q := by linarith
  have hℓ := R.nonneg θ₀ θ₁
  have h1 : ∀ m ∈ Finset.range n, (m : ℝ) * (α * R.ℓ θ₀ θ₁ * (27 / 64) * Λ.real D) ≤
      Λ.real (D ∩ E.farEvent δ a (t + m)) := by
    intro m hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hm).le
    have hm' : α * m ≤ η / 2 := (mul_le_mul_of_nonneg_left hmn hα.le).trans hn
    obtain ⟨h2, h3⟩ := H.drift hpos hsure m hm'
    have hright := H.right hm' hpos hsure h2
    have h4 : Λ.real (E.soldEvent φ a t θ (t + m) ∩ {θ' | θ' (t + m) = θ₁}) ≤
        Λ.real (D ∩ E.farEvent δ a (t + m)) := by
      refine measureReal_mono ?_
      rintro θ' ⟨h5, h6⟩
      refine ⟨h5.1, ?_⟩
      change δ < E.Γ _ (θ' (t + m))
      rw [show θ' (t + m) = θ₁ from h6]
      exact H.sep _ θ₁ H.ne (hright θ' h5).2
    refine le_trans ?_ (h3.trans h4)
    have h5 : q ≤ (1 - α * R.out θ₁) ^ m := by
      have h2 : α * R.out θ₁ ≤ α := mul_le_of_le_one_right hα.le (R.out_le_one θ₁)
      have h4 := one_add_mul_le_pow (a := -(α * R.out θ₁)) (by linarith) m
      have h5 : (m : ℝ) * (α * R.out θ₁) ≤ m * α :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
      rw [← sub_eq_add_neg] at h4
      linarith
    have h6 : 27 / 64 * Λ.real D ≤ q * Λ.real (D ∩ {θ' | θ' t = θ₀}) *
        (1 - α * R.out θ₁) ^ m := by
      calc 27 / 64 * Λ.real D ≤ q * (q * Λ.real D) * q := by
            have h7 : 27 / 64 ≤ q * q * q := by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hq34 3
              nlinarith
            have := mul_le_mul_of_nonneg_right h7 hpos.le
            linarith
        _ ≤ _ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsure (by linarith)) h5 (by linarith) ?_
            exact mul_nonneg (by linarith) measureReal_nonneg
    have h7 : 0 ≤ (m : ℝ) * (α * R.ℓ θ₀ θ₁) := by positivity
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    rw [← hD, ← hq]
    linarith
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul, sum_range_cast]
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h2 : (9 : ℝ) * η / 64 * n ≤ α * (n * (n - 1) / 2) := by
    have h3 : 3 / 8 * (n : ℝ) ≤ (n - 1) / 2 := by linarith
    have h4 := mul_le_mul hn' h3 (by positivity) (by positivity)
    nlinarith
  have h3 : 0 ≤ R.ℓ θ₀ θ₁ * (27 / 64) * Λ.real D := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : 0 ≤ η * R.ℓ θ₀ θ₁ * n * Λ.real D := by positivity
  calc η * R.ℓ θ₀ θ₁ / 20 * n * Λ.real D
      ≤ 9 * η / 64 * n * (R.ℓ θ₀ θ₁ * (27 / 64) * Λ.real D) := by linarith
    _ ≤ _ := h4
    _ = _ := by ring

/-! ### Step 5. Posterior concentration on `θ₀` when aggregate mispricing is infrequent -/

omit [R.IsIrreducible] in
/-- Steps 4 and 5 conditional on the public record preceding date `t`. -/
lemma class_bound {t n : ℕ} {θ : ℕ → Θ} (hθ : θ ∈ E.paths φ a) (hn : α * n ≤ η / 2)
    (hn' : 3 * η / 8 ≤ α * n) (hn4 : 4 ≤ n) :
    η * R.ℓ θ₀ θ₁ / 20 * n * (Λ.real (E.publicEvent φ a t θ ∩ {θ' | θ' t = θ₀}) -
        (1 + 2 / η) * Λ.real (E.publicEvent φ a t θ ∩ E.farEvent δ a t)) ≤
      ∑ m ∈ Finset.range n, Λ.real (E.publicEvent φ a t θ ∩ E.farEvent δ a (t + m)) := by
  have hη := H.η_pos
  set D := E.publicEvent φ a t θ with hD
  set A := Λ.real (D ∩ {θ' | θ' t = θ₀}) with hA
  set r := Λ.real (D ∩ E.farEvent δ a t) with hr
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hAD : A ≤ Λ.real D := measureReal_mono inter_subset_left
  have hζ : 0 ≤ η * R.ℓ θ₀ θ₁ / 20 * n := by
    have := R.nonneg θ₀ θ₁; positivity
  have hsum : 0 ≤ ∑ m ∈ Finset.range n, Λ.real (D ∩ E.farEvent δ a (t + m)) :=
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hr1 : 0 ≤ (1 + 2 / η) * r := by positivity
  by_cases hsure : (1 - η / 2) * Λ.real D ≤ A ∧ 0 < Λ.real D
  · have h1 := H.unnoticed hn hn' hn4 hsure.2 hsure.1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hζ) h1
    linarith
  · -- if firms are not nearly sure of `θ₀`, prices are often wrong
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hζ (sub_nonpos.2 ?_)) hsum
    rcases (measureReal_nonneg (μ := Λ) (s := D)).eq_or_lt with h0 | h0
    · linarith
    have h1 : A < (1 - η / 2) * Λ.real D := not_le.1 fun h ↦ hsure ⟨h, h0⟩
    have hP : ∀ θ' ∈ D, (a θ' t).posted = (a θ t).posted := fun θ' hθ' ↦
      (hθ'.2.posted_eq hθ hθ'.1).symm
    rcases lt_or_ge δ (E.Γ (a θ t).posted θ₀) with h2 | h2
    · have h3 : A ≤ r := by
        refine measureReal_mono ?_
        rintro θ' ⟨h4, h5⟩
        refine ⟨h4, ?_⟩
        change δ < E.Γ _ (θ' t)
        rw [hP θ' h4, show θ' t = θ₀ from h5]; exact h2
      have : 0 ≤ 2 / η * r := by positivity
      linarith
    · have h3 : Λ.real D ≤ A + r := by
        refine le_trans (measureReal_mono fun θ' h4 ↦ ?_) (measureReal_union_le _ _)
        by_cases h5 : θ' t = θ₀
        · exact Or.inl ⟨h4, h5⟩
        · refine Or.inr ⟨h4, ?_⟩
          change δ < E.Γ _ (θ' t)
          rw [hP θ' h4]; exact H.sep _ _ h5 h2
      have h4 : η / 2 * Λ.real D ≤ r := by linarith
      have h5 : Λ.real D ≤ 2 / η * r := by
        have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 / η)
        calc Λ.real D = 2 / η * (η / 2 * Λ.real D) := by field_simp
          _ ≤ _ := this
      linarith

omit H in
omit [DecidableEq Θ] [IsProbabilityMeasure Λ] [Fintype J] [Fintype Θ] in
/-- The public history is a random variable with finitely many values. -/
lemma _root_.PostedPrices.Economy.exists_label [Finite J] [Finite Θ] [Nonempty Θ] (E : Economy M Θ)
    (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ))
    (a : (ℕ → Θ) → ℕ → M.Asks) (t : ℕ) :
    ∃ g : (ℕ → Θ) → (Fin t → Θ), Measurable g ∧ ∀ θ ∈ E.paths φ a, ∀ θ' ∈ E.paths φ a,
      (g θ = g θ' ↔ E.SamePast a t θ θ') := by
  cases nonempty_fintype J
  cases nonempty_fintype Θ
  let f : (ℕ → Θ) → (Fin t → M.Posted × (J → ℝ)) := fun θ s ↦
    ((a θ s).posted, fun l ↦ E.x l (a θ s).posted (θ s))
  have hf : ∀ θ θ', f θ = f θ' ↔ E.SamePast a t θ θ' := by
    intro θ θ'
    constructor
    · intro h s hs
      have h1 := congrFun h ⟨s, hs⟩
      exact ⟨congrArg Prod.fst h1, fun l ↦ congrFun (congrArg Prod.snd h1) l⟩
    · intro h
      funext s
      exact Prod.ext (h s s.2).1 (funext fun l ↦ (h s s.2).2 l)
  have hk : KnownAt (E.paths φ a) t f := fun ω hω ω' hω' h ↦
    (hf ω ω').2 (samePast_of_agree hω hω' h)
  have : Nonempty (Fin t → M.Posted × (J → ℝ)) := ⟨f fun _ ↦ Classical.arbitrary Θ⟩
  obtain ⟨G, hG⟩ := hk.exists_eq
  have : Nonempty (Fin t → Θ) := ⟨fun _ ↦ Classical.arbitrary Θ⟩
  refine ⟨fun θ ↦ Function.invFun G (G (pre t θ)),
    (measurable_of_countable fun z ↦ Function.invFun G (G z)).comp (measurable_pre t),
    fun θ hθ θ' hθ' ↦ ?_⟩
  rw [← hf, hG θ hθ, hG θ' hθ']
  constructor
  · intro h
    have h1 := congrArg G h
    have h2 : ∀ w, G (Function.invFun G (G w)) = G w := fun w ↦ Function.invFun_eq ⟨w, rfl⟩
    rwa [h2, h2] at h1
  · intro h; dsimp only; rw [h]

omit [R.IsIrreducible] in
/-- Steps 4 and 5: add up over public histories. -/
lemma period_bound {t n : ℕ} (hn : α * n ≤ η / 2) (hn' : 3 * η / 8 ≤ α * n) (hn4 : 4 ≤ n) :
    η * R.ℓ θ₀ θ₁ / 20 * n * (Λ.real {θ | θ t = θ₀} -
        (1 + 2 / η) * Λ.real (E.farEvent δ a t)) ≤
      ∑ m ∈ Finset.range n, Λ.real (E.farEvent δ a (t + m)) := by
  have : Nonempty Θ := ⟨θ₀⟩
  obtain ⟨g, hg, hgE⟩ := E.exists_label φ a t
  have hsplit := fun s : Set (ℕ → Θ) ↦ measureReal_eq_sum_fiber Λ hg s
  rw [hsplit {θ | θ t = θ₀}, hsplit (E.farEvent δ a t),
    Finset.sum_congr rfl fun m _ ↦ hsplit (E.farEvent δ a (t + m)), Finset.sum_comm,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : ∃ θ ∈ E.paths φ a, g θ = z
  · obtain ⟨θ, hθ, rfl⟩ := hz
    have h1 : ∀ s : Set (ℕ → Θ), Λ.real (s ∩ {ω | g ω = g θ}) =
        Λ.real (E.publicEvent φ a t θ ∩ s) := by
      intro s
      refine measureReal_congr (eventuallyEqSet_iff.2 (H.nash.follows.mono fun ω hω ↦ ?_))
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨⟨hω, (hgE θ hθ ω hω).1 (Eq.symm h3)⟩, h2⟩
      · rintro ⟨h2, h3⟩; exact ⟨h3, ((hgE θ hθ ω hω).2 h2.2).symm⟩
    simp only [h1]
    exact H.class_bound hθ hn hn' hn4
  · have h1 : ∀ s : Set (ℕ → Θ), Λ.real (s ∩ {ω | g ω = z}) = 0 := by
      intro s
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 H.nash.follows)
      exact fun h2 ↦ hz ⟨ω, h2, hω.2⟩
    simp only [h1]; simp

/-! ### Step 6: summing the bounds over dates -/

omit [R.IsIrreducible] in
/-- Step 6 before the limit. -/
lemma count_bound {n : ℕ} (hn : α * n ≤ η / 2) (hn' : 3 * η / 8 ≤ α * n) (hn4 : 4 ≤ n) (T : ℕ) :
    η * R.ℓ θ₀ θ₁ / 20 * ∑ t ∈ Finset.range T, Λ.real {θ | θ t = θ₀} - n ≤
      (1 + η * R.ℓ θ₀ θ₁ / 20 * (1 + 2 / η)) *
        ∑ t ∈ Finset.range T, Λ.real (E.farEvent δ a t) := by
  set ζ := η * R.ℓ θ₀ θ₁ / 20 with hζ
  set r : ℕ → ℝ := fun t ↦ Λ.real (E.farEvent δ a t) with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t ↦ measureReal_nonneg
  have hr1 : ∀ t, r t ≤ 1 := fun t ↦ measureReal_le_one
  have h1 := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ H.period_bound (t := t) hn hn' hn4
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm] at h1
  have h2 : ∀ m ∈ Finset.range n, ∑ t ∈ Finset.range T, r (t + m) ≤
      ∑ t ∈ Finset.range T, r t + n := by
    intro m hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hm).le
    have h3 : ∑ t ∈ Finset.range T, r (t + m) ≤ ∑ t ∈ Finset.range (T + m), r t := by
      rw [add_comm T m, Finset.sum_range_add]
      have : 0 ≤ ∑ t ∈ Finset.range m, r t := Finset.sum_nonneg fun t _ ↦ hr0 t
      simp only [add_comm _ m]; linarith
    have h4 : ∑ x ∈ Finset.range m, r (T + x) ≤ m := by
      refine (Finset.sum_le_sum fun t _ ↦ hr1 (T + t)).trans (by simp)
    rw [Finset.sum_range_add] at h3
    linarith
  have h3 := h1.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h4 : (n : ℝ) * (ζ * (∑ t ∈ Finset.range T, Λ.real {θ | θ t = θ₀} -
      (1 + 2 / η) * ∑ t ∈ Finset.range T, r t)) ≤ n * (∑ t ∈ Finset.range T, r t + n) := by
    refine le_trans (le_of_eq ?_) h3
    ring
  have h5 := le_of_mul_le_mul_left h4 hn0
  change _ ≤ (1 + ζ * (1 + 2 / η)) * ∑ t ∈ Finset.range T, r t
  linarith

end ShockSetup

/-! ### Step 2 and the theorem -/

omit [DecidableEq Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype Θ] in
/-- **Step 2.** If the equilibrium set of `θ₀` is disjoint from every other equilibrium set,
continuity and finiteness give a common `δ > 0`. A pricing error at most `δ` in `θ₀` implies a
pricing error above `δ` in every other state. -/
lemma exists_sep [Finite Θ] (hcont : ∀ θ, E.ContinuousClearing θ)
    (hW : ∀ θ, θ ≠ θ₀ → Disjoint (E.W θ₀) (E.W θ)) :
    ∃ δ > 0, ∀ P, ∀ θ, θ ≠ θ₀ → E.Γ P θ₀ ≤ δ → δ < E.Γ P θ := by
  cases nonempty_fintype Θ
  have h1 : ∀ θ, ∃ δ > 0, θ ≠ θ₀ → ∀ P, E.Γ P θ₀ ≤ δ → δ < E.Γ P θ := by
    intro θ
    by_cases hθ : θ = θ₀
    · exact ⟨1, one_pos, fun h ↦ absurd hθ h⟩
    have hc : Continuous fun P ↦ max (E.Γ P θ₀) (E.Γ P θ) :=
      (hcont θ₀).continuous_Γ.max (hcont θ).continuous_Γ
    obtain ⟨P₀, -, hmin⟩ := (isCompact_univ (X := M.Posted)).exists_isMinOn
      ⟨M.uni M.k, mem_univ _⟩ hc.continuousOn
    have hpos : 0 < max (E.Γ P₀ θ₀) (E.Γ P₀ θ) := by
      refine lt_of_le_of_ne (le_max_of_le_left (E.Γ_nonneg _ _)) fun h0 ↦ ?_
      have h2 : E.Γ P₀ θ₀ = 0 := le_antisymm (h0 ▸ le_max_left _ _) (E.Γ_nonneg _ _)
      have h3 : E.Γ P₀ θ = 0 := le_antisymm (h0 ▸ le_max_right _ _) (E.Γ_nonneg _ _)
      obtain ⟨p, hp, hpP⟩ := (E.Γ_eq_zero_iff P₀ θ₀).1 h2
      obtain ⟨p', hp', hpP'⟩ := (E.Γ_eq_zero_iff P₀ θ).1 h3
      have h4 : p = p' := Market.uni_injOn hp.1 hp'.1 (hpP.trans hpP'.symm)
      exact disjoint_left.1 (hW θ hθ) hp (h4 ▸ hp')
    refine ⟨_, half_pos hpos, fun _ P h2 ↦ ?_⟩
    have h3 : max (E.Γ P₀ θ₀) (E.Γ P₀ θ) ≤ max (E.Γ P θ₀) (E.Γ P θ) := hmin (mem_univ P)
    rcases le_max_iff.1 h3 with h4 | h4 <;> linarith
  choose δ hδ h2 using h1
  have : Nonempty Θ := ⟨θ₀⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun θ _ ↦ hδ θ,
    fun P θ hθ h3 ↦ ?_⟩
  have h4 : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ θ := Finset.inf'_le _ (Finset.mem_univ θ)
  exact h4.trans_lt (h2 θ hθ P (h3.trans h4))

/-- **Theorem 6(ii).** Sellers see posted prices, total sales of each good and their own sales
(S⁺). Assume irreducible shock rates and continuous clearing prices. Suppose the transition from
`θ₀` to a distinct state `θ₁` has positive rate and weakly raises every clearing price at every
posted price profile. No equilibrium of `θ₀` is an equilibrium of any other state.

There are `δ, ν, α₀ > 0` such that for every `β ∈ [0,1)`, every `0 < α ≤ α₀` and every Nash
equilibrium, the lower limit of the expected share of periods with pricing error `Γ > δ` is at
least `ν`. -/
theorem shocks_unnoticed (E : Economy M Θ) (R : ShockRates Θ) [R.IsIrreducible]
    (hcont : ∀ θ, E.ContinuousClearing θ) (hne : θ₁ ≠ θ₀) (hℓ : 0 < R.ℓ θ₀ θ₁)
    (hmono : ∀ P j, E.c j P θ₀ ≤ E.c j P θ₁)
    (hW : ∀ θ, θ ≠ θ₀ → Disjoint (E.W θ₀) (E.W θ)) :
    ∃ δ > 0, ∃ ν > 0, ∃ α₀ > 0, ∀ β, 0 ≤ β → β < 1 → ∀ α, 0 < α → α ≤ α₀ →
      ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ], R.IsChain α Λ →
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ))
        (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a →
        ν ≤ liminf (fun T : ℕ ↦ 1 / (T : ℝ) * ∑ t ∈ Finset.range T,
          Λ.real {θ | δ < E.Γ (a θ t).posted (θ t)}) atTop := by
  obtain ⟨δ, hδ, hsep⟩ := E.exists_sep (θ₀ := θ₀) hcont hW
  obtain ⟨π₀, hπ₀, hocc⟩ := R.exists_occupation θ₀
  -- the number `η`
  have hκ := M.κ_pos
  have hV := M.V_nonneg
  obtain ⟨η, hη, hη2, hηκ, hηδ⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ η * M.V ≤ M.κ / 2 ∧
      Fintype.card J * (η * M.V) ≤ δ := by
    set N : ℝ := (Fintype.card J : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    refine ⟨min (1 / 2) (min (M.κ / 2) (δ / (N + 1)) / (M.V + 1)), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · have h1 : min (1 / 2) (min (M.κ / 2) (δ / (N + 1)) / (M.V + 1)) * M.V ≤
          min (M.κ / 2) (δ / (N + 1)) := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hV).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1.trans (min_le_left _ _)
    · have h1 : min (1 / 2) (min (M.κ / 2) (δ / (N + 1)) / (M.V + 1)) * M.V ≤
          min (M.κ / 2) (δ / (N + 1)) := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hV).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine (mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) hN0).trans ?_
      calc N * (δ / (N + 1)) ≤ (N + 1) * (δ / (N + 1)) :=
             mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ := by field_simp
  set ζ := η * R.ℓ θ₀ θ₁ / 20 with hζ
  have hζ0 : 0 < ζ := by positivity
  set C := 1 + ζ * (1 + 2 / η) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨δ, hδ, ζ * π₀ / 2 / C, by positivity, η / 8, by positivity,
    fun β hβ0 hβ1 α hα hα8 Λ _ hΛ φ a hN ↦ ?_⟩
  have H : E.ShockSetup φ α β δ η a R Λ θ₀ θ₁ :=
    { β_nonneg := hβ0, β_lt_one := hβ1, α_pos := hα, α_le := hα8, η_pos := hη, η_le := hη2
      ηκ := hηκ, ηδ := hηδ, chain := hΛ, nash := hN, ne := hne, mono := hmono, sep := hsep }
  -- the length of the time for which a change goes unnoticed
  set n := ⌊η / (2 * α)⌋₊ with hn
  have hn1 : (n : ℝ) ≤ η / (2 * α) := Nat.floor_le (by positivity)
  have hn2 : η / (2 * α) < n + 1 := Nat.lt_floor_add_one _
  have hbig : 4 ≤ η / (2 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hn4 : 4 ≤ n := Nat.le_floor (by exact_mod_cast hbig)
  have e1 : α * (η / (2 * α)) = η / 2 := by field_simp
  have hna : α * n ≤ η / 2 := by rw [← e1]; exact mul_le_mul_of_nonneg_left hn1 hα.le
  have hnb : 3 * η / 8 ≤ α * n := by
    have := mul_lt_mul_of_pos_left hn2 hα
    rw [e1] at this; linarith
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := 1) fun T ↦ ?_) ?_
  · -- the share of the time is at most one
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    rw [one_div, inv_mul_le_iff₀ hT', mul_one]
    exact (Finset.sum_le_sum fun t _ ↦ measureReal_le_one).trans (by simp)
  have hsmall : ∀ᶠ T : ℕ in atTop, (n : ℝ) / T < ζ * π₀ / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).eventually_lt_const (by positivity)
  filter_upwards [hocc α hα (by linarith) Λ hΛ, hsmall, eventually_gt_atTop 0] with T h1 h2 hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h3 := H.count_bound hna hnb hn4 T
  change ζ * _ - (n : ℝ) ≤ C * ∑ t ∈ Finset.range T, Λ.real {θ | δ < E.Γ (a θ t).posted (θ t)} at h3
  rw [div_le_iff₀ hC0]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (T : ℝ)⁻¹)
  have h5 := mul_lt_mul_of_pos_left h1 hζ0
  have h6 : (T : ℝ)⁻¹ * n = n / T := by rw [div_eq_inv_mul]
  rw [one_div]
  linarith [mul_sub (T : ℝ)⁻¹ (ζ * ∑ t ∈ Finset.range T, Λ.real {ω | ω t = θ₀}) n]

end Economy

end PostedPrices
