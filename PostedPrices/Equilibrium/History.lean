/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Data.Nat.Basic

/-!
# Histories under fixed rules

A rule chooses actions from past records, with the most recent record first. The record
can contain all actions and any observations. Equality of records along one path suffices to
show that a change of the economy leaves the entire history unchanged.
-/

@[expose] public section

namespace PostedPrices.History

variable {A R Θ : Type*} (record : A → Θ → R) (rule : List R → A)

/-- The record of period `t` is available at the start of period `t + 1`. -/
def run (θ : ℕ → Θ) : ℕ → List R
  | 0 => []
  | t + 1 => record (rule (run θ t)) (θ t) :: run θ t

/-- The economies follow `η` before date `T` and remain at `z` afterwards. -/
def switch (η : ℕ → Θ) (T : ℕ) (z : Θ) (s : ℕ) : Θ := if s < T then η s else z

/-- Check records only at actions taken along the reference path `y`. -/
lemma run_eq_of_record_eq {x y : ℕ → Θ} {T t : ℕ} (ht : T ≤ t)
    (hT : run record rule x T = run record rule y T)
    (h : ∀ s ≥ T, s < t → record (rule (run record rule y s)) (x s) =
      record (rule (run record rule y s)) (y s)) :
    run record rule x t = run record rule y t := by
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t ht ih =>
    have hprev := ih fun s hs hs' ↦ h s hs (Nat.lt_trans hs' (Nat.lt_succ_self t))
    rw [run, run, hprev, h t ht (Nat.lt_succ_self t)]

/-- Future states do not affect the observed history. -/
lemma run_congr {x y : ℕ → Θ} {t : ℕ} (h : ∀ s < t, x s = y s) :
    run record rule x t = run record rule y t :=
  run_eq_of_record_eq record rule (Nat.zero_le t) rfl fun s _ hs ↦
    congrArg (record (rule (run record rule y s))) (h s hs)

/-- If a permanent change leaves every record on the old path unchanged, it cannot change
the choices made by the rule. -/
lemma run_switch_eq (η : ℕ → Θ) (T : ℕ) (z z₀ : Θ)
    (h : ∀ s ≥ T, record (rule (run record rule (switch η T z₀) s)) z =
      record (rule (run record rule (switch η T z₀) s)) z₀) {t : ℕ} (ht : T ≤ t) :
    run record rule (switch η T z) t = run record rule (switch η T z₀) t := by
  refine run_eq_of_record_eq record rule ht (run_congr record rule ?_) ?_
  · intro s hs
    simp [switch, hs]
  · intro s hs _
    simpa only [switch, ite_eq_right (not_lt.2 hs)] using h s hs

end PostedPrices.History
