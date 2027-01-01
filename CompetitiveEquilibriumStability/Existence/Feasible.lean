/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.Optimality

/-!
# Asks that a firm can carry out

To describe a deviation, it is convenient to say what the firm asks in each state of the world.
`View.exists_rule` shows that a firm has a pricing rule that yields these asks if, in each period,
they depend only on what it has done and seen before.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] {V : View g Ω Obs}
  {β : ℝ}

variable (V) in
/-- What a firm has done and seen before period `t` if it asks `y s ω` in each period `s`. -/
def record (y : ℕ → Ω → ℝ) (ω : Ω) : ℕ → List (ℝ × Obs)
  | 0 => []
  | t + 1 => (y t ω, V.see t (y t ω) ω) :: record y ω t

@[simp] lemma length_record (y : ℕ → Ω → ℝ) (ω : Ω) (t : ℕ) : (V.record y ω t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [record, ih]

lemma record_congr {y y' : ℕ → Ω → ℝ} {ω ω' : Ω} {t : ℕ} (hy : ∀ s < t, y s ω = y' s ω')
    (hs : ∀ s < t, V.see s (y s ω) ω = V.see s (y' s ω') ω') :
    V.record y ω t = V.record y' ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [record]
    rw [ih (fun s h ↦ hy s (by omega)) fun s h ↦ hs s (by omega), hs t (Nat.lt_succ_self t),
      hy t (Nat.lt_succ_self t)]

/-- Records of the same length are equal if and only if the asks and what was seen are equal in each
period. -/
lemma record_eq_iff {y : ℕ → Ω → ℝ} {ω ω' : Ω} {t : ℕ} : V.record y ω t = V.record y ω' t ↔
    ∀ s < t, y s ω = y s ω' ∧ V.see s (y s ω) ω = V.see s (y s ω') ω' := by
  induction t with
  | zero => simp [record]
  | succ t ih =>
    simp only [record, List.cons.injEq, Prod.mk.injEq, ih]
    constructor
    · rintro ⟨h1, h2⟩ s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h3 | rfl
      · exact h2 s h3
      · exact h1
    · intro h
      exact ⟨h t (Nat.lt_succ_self t), fun s hs ↦ h s (by omega)⟩

/-- The asks of a rule are those of its histories. -/
lemma hist_eq_record (φ : PricingRule g Obs) (ω : Ω) (t : ℕ) :
    V.hist φ ω t = V.record (fun s ω ↦ φ (V.hist φ ω s)) ω t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ, record, ← ih]

/-- If the asks `y t ω` depend in each period only on what the firm has done and seen before, then
there is a pricing rule that yields them. -/
theorem exists_rule [MeasurableSingletonClass Obs] (y : ℕ → Ω → ℝ) (hA : ∀ t ω, y t ω ∈ g.A)
    (hc : ∀ t, (range fun ω ↦ V.record y ω t).Countable)
    (hk : ∀ t ω ω', V.record y ω t = V.record y ω' t → y t ω = y t ω') :
    ∃ ψ : PricingRule g Obs, ∀ ω t, ψ (V.hist ψ ω t) = y t ω := by
  classical
  let f : List (ℝ × Obs) → ℝ := fun h ↦
    if hex : ∃ ω, V.record y ω h.length = h then y h.length hex.choose else g.k
  have hf : ∀ ω t, f (V.record y ω t) = y t ω := by
    intro ω t
    have hex : ∃ ω', V.record y ω' (V.record y ω t).length = V.record y ω t :=
      ⟨ω, by rw [length_record]⟩
    have h1 := hex.choose_spec
    simp only [f, dite_eq_left hex]
    generalize hex.choose = ω₁ at h1 ⊢
    rw [length_record] at h1 ⊢
    exact hk t _ _ h1
  let ψ : PricingRule g Obs :=
    { toFun := f
      mem' := fun h ↦ by
        simp only [f]
        split_ifs
        · exact hA _ _
        · exact g.k_mem
      measurable' := fun n ↦ by
        refine Measurable.measurable_of_countable_ne (measurable_const (a := g.k)) ?_
        refine ((hc n).preimage (f := fun l : Fin n → ℝ × Obs ↦ List.ofFn l)
          List.ofFn_injective).mono fun l hl ↦ ?_
        simp only [f, List.length_ofFn, mem_ofPred_eq] at hl
        split_ifs at hl with hex
        · obtain ⟨ω, h⟩ := hex
          exact ⟨ω, h⟩
        · exact absurd rfl hl }
  have hψ : ∀ ω t, V.hist ψ ω t = V.record y ω t := by
    intro ω t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hist_succ, ih, record]
      have : ψ (V.record y ω t) = y t ω := hf ω t
      rw [this]
  exact ⟨ψ, fun ω t ↦ by rw [hψ]; exact hf ω t⟩

end View

end PostedPrices
