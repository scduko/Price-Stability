/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Learning.OptimalRules

/-!
# Existence of near-optimal rules

A seller's profit can jump as the ask crosses marginal value, so an optimal rule need
not exist. For a nonempty action set and `0 ≤ β < 1`, `RepeatedProblem.exists_isNearOptimal`
constructs a rule for any strictly positive sequence of tolerances.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

namespace RepeatedProblem

variable {A Ω Obs : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Obs] {S : Set A}
  {D : RepeatedProblem S Ω Obs} {β : ℝ}

lemma path_congr {φ ψ : Rule S Obs} {n : ℕ} (h : ∀ l, l.length < n → φ l = ψ l) (ω : Ω)
    (l : List (A × Obs)) : ∀ m, l.length + m ≤ n → D.path φ ω l m = D.path ψ ω l m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [path_succ, path_succ, ih (by omega), h _ (by rw [length_path]; omega)]

lemma hist_congr {φ ψ : Rule S Obs} {n : ℕ} (h : ∀ l, l.length < n → φ l = ψ l) (ω : Ω) {t : ℕ}
    (ht : t ≤ n) : D.hist φ ω t = D.hist ψ ω t := path_congr h ω [] t (by simpa using ht)

lemma event_congr {φ ψ : Rule S Obs} {n : ℕ} (h : ∀ l, l.length < n → φ l = ψ l)
    {l : List (A × Obs)} (hl : l.length ≤ n) : D.event φ l = D.event ψ l := by
  ext ω
  change D.hist φ ω l.length = l ↔ D.hist ψ ω l.length = l
  rw [hist_congr h ω hl]

/-- Discounted profit after the history `h` is that of the next `s` periods and what comes later. -/
lemma payoff_split (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ : Rule S Obs) (h : List (A × Obs))
    (ω : Ω) (s : ℕ) :
    D.payoff β φ h ω = ∑ t ∈ Finset.range s, β ^ t * D.laterProfit φ h t ω +
      β ^ s * D.payoff β φ (D.path φ ω h s) ω := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ih, payoff_eq_add hβ0 hβ1 φ (D.path φ ω h s), Finset.sum_range_succ, ← path_add,
      length_path]
    unfold laterProfit
    ring

/-- Two rules that agree up to period `n` differ only by what comes later. -/
lemma payoff_sub_of_agree (hβ0 : 0 ≤ β) (hβ1 : β < 1) {φ ψ : Rule S Obs} {n : ℕ}
    (h : ∀ l, l.length < n → φ l = ψ l) {l : List (A × Obs)} {s : ℕ}
    (hl : l.length + s = n) (ω : Ω) :
    D.payoff β ψ l ω - D.payoff β φ l ω =
      β ^ s * (D.payoff β ψ (D.path φ ω l s) ω - D.payoff β φ (D.path φ ω l s) ω) := by
  rw [payoff_split hβ0 hβ1 φ l ω s, payoff_split hβ0 hβ1 ψ l ω s, path_congr h ω l s hl.le]
  have : ∀ t ∈ Finset.range s, β ^ t * D.laterProfit ψ l t ω = β ^ t * D.laterProfit φ l t ω := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    unfold laterProfit
    rw [← path_congr h ω l t (by omega), h _ (by rw [length_path]; omega)]
  rw [Finset.sum_congr rfl this]
  ring

variable [MeasurableSingletonClass A] [MeasurableSingletonClass Obs]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
lemma payoff_congr_of_suffix {φ ψ : Rule S Obs} {h : List (A × Obs)} (hφ : ∀ l, h <:+ l → φ l = ψ l)
    (ω : Ω) : D.payoff β φ h ω = D.payoff β ψ h ω := by
  have h1 : ∀ m, h <:+ D.path φ ω h m ∧ D.path φ ω h m = D.path ψ ω h m := by
    intro m
    induction m with
    | zero => exact ⟨List.suffix_rfl, rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [path_succ]; exact ih.1.trans (List.suffix_cons _ _)
      · rw [path_succ, path_succ, hφ _ ih.1, ih.2]
  unfold payoff laterProfit
  exact tsum_congr fun m ↦ by rw [hφ _ (h1 m).1, (h1 m).2]

open Classical in
/-- Follow `φ` until period `n`. After each history `h` in the countable set `H` of histories of
length `n`, follow `ψ h`. -/
def spliceAll (φ : Rule S Obs) (n : ℕ) (H : Set (List (A × Obs))) (hS : H.Countable)
    (ψ : List (A × Obs) → Rule S Obs) : Rule S Obs where
  toFun l := if l.drop (l.length - n) ∈ H then ψ (l.drop (l.length - n)) l else φ l
  mem' l := by split_ifs <;> exact Rule.mem _ _
  measurable' m := by
    have hid : HistMeas m fun f : Fin m → A × Obs ↦ List.ofFn f :=
      ⟨fun f ↦ f, measurable_id, fun _ ↦ rfl⟩
    have hd := histMeas_drop hid (m - n)
    have hset : ∀ h, MeasurableSet {f : Fin m → A × Obs | (List.ofFn f).drop (m - n) = h} :=
      hd.measurableSet_eq
    intro B hB
    have : (fun f : Fin m → A × Obs ↦ if (List.ofFn f).drop ((List.ofFn f).length - n) ∈ H then
          ψ ((List.ofFn f).drop ((List.ofFn f).length - n)) (List.ofFn f) else
            φ (List.ofFn f)) ⁻¹' B =
        (⋃ h ∈ H, {f | (List.ofFn f).drop (m - n) = h} ∩ {f | ψ h (List.ofFn f) ∈ B}) ∪
          ((⋃ h ∈ H, {f | (List.ofFn f).drop (m - n) = h})ᶜ ∩ {f | φ (List.ofFn f) ∈ B}) := by
      ext f
      simp only [mem_preimage, List.length_ofFn, mem_union, mem_iUnion, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, exists_prop]
      by_cases h : (List.ofFn f).drop (m - n) ∈ H
      · rw [ite_eq_left h]
        constructor
        · exact fun h1 ↦ Or.inl ⟨_, h, rfl, h1⟩
        · rintro (⟨h', -, h2, h3⟩ | ⟨h1, -⟩)
          · rwa [h2]
          · exact absurd ⟨_, h, rfl⟩ h1
      · rw [ite_eq_right h]
        constructor
        · refine fun h1 ↦ Or.inr ⟨?_, h1⟩
          rintro ⟨h', h2, h3⟩
          exact h (h3 ▸ h2)
        · rintro (⟨h', h1, h2, -⟩ | ⟨-, h1⟩)
          · exact absurd (h2 ▸ h1) h
          · exact h1
    rw [this]
    exact (MeasurableSet.biUnion hS fun h _ ↦ (hset h).inter ((ψ h).measurable' m hB)).union
      ((MeasurableSet.biUnion hS fun h _ ↦ hset h).compl.inter (φ.measurable' m hB))

lemma spliceAll_of_mem {φ : Rule S Obs} {n : ℕ} {H : Set (List (A × Obs))} {hS : H.Countable}
    {ψ : List (A × Obs) → Rule S Obs} {l : List (A × Obs)} (hl : l.drop (l.length - n) ∈ H) :
    spliceAll φ n H hS ψ l = ψ (l.drop (l.length - n)) l := ite_eq_left hl

lemma spliceAll_of_notMem {φ : Rule S Obs} {n : ℕ} {H : Set (List (A × Obs))} {hS : H.Countable}
    {ψ : List (A × Obs) → Rule S Obs} {l : List (A × Obs)} (hl : l.drop (l.length - n) ∉ H) :
    spliceAll φ n H hS ψ l = φ l := ite_eq_right hl

/-- There are countably many histories of positive probability. -/
lemma countable_events (μ : Measure Ω) [IsFiniteMeasure μ] (φ : Rule S Obs) (n : ℕ) :
    {h : List (A × Obs) | h.length = n ∧ μ (D.event φ h) ≠ 0}.Countable := by
  have hd :
      Pairwise (Function.onFun Disjoint fun h : {h : List (A × Obs) // h.length = n} ↦
        D.event φ h) := by
    rintro ⟨h, hh⟩ ⟨h', hh'⟩ hne
    refine disjoint_left.2 fun ω (h1 : D.hist φ ω h.length = h) (h2 : D.hist φ ω h'.length = h') ↦
      hne ?_
    exact Subtype.ext ((h1.symm.trans (by rw [hh, hh'])).trans h2)
  have h1 := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun h : {h : List (A × Obs) // h.length = n} ↦ measurableSet_event φ h.1) hd
  refine (h1.image Subtype.val).mono fun h hh ↦
    (mem_image _ _ _).2 ⟨⟨h, hh.1⟩, pos_iff_ne_zero.2 hh.2, rfl⟩

omit [MeasurableSingletonClass A] [MeasurableSingletonClass Obs] in
/-- A rule that nearly attains the supremum of expected profit on a given event and does at
least as well there as `φ`. -/
lemma exists_near_best (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : Rule S Obs)
    (h : List (A × Obs)) (G : Set Ω) {ε : ℝ} (hε : 0 < ε) : ∃ ψ : Rule S Obs,
      (∀ ψ' : Rule S Obs, ∫ ω in G, D.payoff β ψ' h ω ∂μ ≤ ∫ ω in G, D.payoff β ψ h ω ∂μ + ε) ∧
      ∫ ω in G, D.payoff β φ h ω ∂μ ≤ ∫ ω in G, D.payoff β ψ h ω ∂μ := by
  have : Nonempty (Rule S Obs) := ⟨φ⟩
  have hbdd : BddAbove (range fun ψ : Rule S Obs ↦ ∫ ω in G, D.payoff β ψ h ω ∂μ) := by
    refine ⟨μ.real G * ((D.low + D.spread) / (1 - β)), ?_⟩
    rintro _ ⟨ψ, rfl⟩
    refine (integral_mono (integrable_payoff hβ0 hβ1 _ ψ h)
      (integrable_const ((D.low + D.spread) / (1 - β)))
      fun ω ↦ payoff_le hβ0 hβ1 ψ h ω).trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul]
  obtain ⟨ψ, hψ⟩ :=
    exists_lt_of_lt_ciSup (sub_lt_self (⨆ ψ : Rule S Obs, ∫ ω in G, D.payoff β ψ h ω ∂μ) hε)
  have h1 : ∀ ψ' : Rule S Obs, ∫ ω in G, D.payoff β ψ' h ω ∂μ ≤ ∫ ω in G, D.payoff β ψ h ω ∂μ + ε :=
    fun ψ' ↦ by linarith [le_ciSup hbdd ψ']
  by_cases h2 : ∫ ω in G, D.payoff β φ h ω ∂μ ≤ ∫ ω in G, D.payoff β ψ h ω ∂μ
  · exact ⟨ψ, h1, h2⟩
  · exact ⟨φ, fun ψ' ↦ (h1 ψ').trans (by linarith), le_rfl⟩

/-- **One step of the construction.** For every rule there is another one that agrees with it before
period `n`, that comes within `ε` of the highest profit after every history of length `n` that has
positive probability, and that is not worse after any earlier history. -/
lemma exists_improve (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Rule S Obs) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ χ : Rule S Obs, (∀ l, l.length < n → φ l = χ l) ∧
      (∀ h, h.length = n → μ (D.event φ h) ≠ 0 → ∀ ψ : Rule S Obs, ∫ ω in D.event φ h,
      D.payoff β ψ h ω ∂μ ≤
        ∫ ω in D.event φ h, D.payoff β χ h ω ∂μ + ε * μ.real (D.event φ h)) ∧
      ∀ h, h.length ≤ n → ∫ ω in D.event φ h, D.payoff β φ h ω ∂μ ≤ ∫ ω in D.event φ h,
        D.payoff β χ h ω ∂μ := by
  classical
  set H := {h : List (A × Obs) | h.length = n ∧ μ (D.event φ h) ≠ 0} with hSd
  have hS : H.Countable := countable_events μ φ n
  have hex : ∀ h : List (A × Obs), ∃ ψ : Rule S Obs, h ∈ H → (∀ ψ' : Rule S Obs,
      ∫ ω in D.event φ h, D.payoff β ψ' h ω ∂μ ≤ ∫ ω in D.event φ h, D.payoff β ψ h ω ∂μ +
        ε * μ.real (D.event φ h)) ∧
      ∫ ω in D.event φ h, D.payoff β φ h ω ∂μ ≤ ∫ ω in D.event φ h, D.payoff β ψ h ω ∂μ := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨ψ, h1⟩ := exists_near_best (D := D) hβ0 hβ1 μ φ h (D.event φ h)
        (mul_pos hε (ENNReal.toReal_pos hh.2 (measure_ne_top _ _)))
      exact ⟨ψ, fun _ ↦ h1⟩
    · exact ⟨φ, fun h1 ↦ absurd h1 hh⟩
  choose ψ hψ using hex
  set χ := spliceAll φ n H hS ψ with hχ
  have hχS : ∀ h ∈ H, ∀ l, h <:+ l → χ l = ψ h l := by
    intro h hh l hl
    have h1 : l.drop (l.length - n) = h := by rw [← hh.1]; exact (List.suffix_iff_eq_drop.1 hl).symm
    rw [hχ, spliceAll_of_mem (by rw [h1]; exact hh), h1]
  have hχn : ∀ l, l.drop (l.length - n) ∉ H → χ l = φ l := fun l hl ↦ spliceAll_of_notMem hl
  have hagree : ∀ l, l.length < n → φ l = χ l := fun l hl ↦ (hχn l fun h1 ↦ by
    have := h1.1
    rw [List.length_drop] at this; omega).symm
  refine ⟨χ, hagree, fun h hl hh ψ' ↦ ?_, fun h hl ↦ ?_⟩
  · refine ((hψ h ⟨hl, hh⟩).1 ψ').trans (le_of_eq ?_)
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      (payoff_congr_of_suffix (hχS h ⟨hl, hh⟩) ω).symm)
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl
    set F : Ω → ℝ := fun ω ↦ D.payoff β χ h ω - D.payoff β φ h ω with hF
    have hFi : Integrable F μ :=
      (integrable_payoff hβ0 hβ1 μ χ h).sub (integrable_payoff hβ0 hβ1 μ φ h)
    rw [← sub_nonneg,
      ← integral_sub (integrable_payoff hβ0 hβ1 _ χ h) (integrable_payoff hβ0 hβ1 _ φ h)]
    change 0 ≤ ∫ ω in D.event φ h, F ω ∂μ
    -- the gain comes after histories of length `n`
    have hgain : ∀ ω ∈ D.event φ h, F ω = β ^ s *
        (D.payoff β χ (D.hist φ ω n) ω - D.payoff β φ (D.hist φ ω n) ω) := by
      intro ω hω
      have h1 : D.path φ ω h s = D.hist φ ω n := by
        rw [hs, hist_add]
        exact congrArg (fun l ↦ D.path φ ω l s) (show D.hist φ ω h.length = h from hω).symm
      rw [← h1]
      exact payoff_sub_of_agree hβ0 hβ1 hagree hs.symm ω
    set H' := {h' ∈ H | h <:+ h'} with hS'
    have hS'c : H'.Countable := hS.mono (sep_subset _ _)
    have hsub : ∀ h' ∈ H', D.event φ h' ⊆ D.event φ h := by
      intro h' hh' ω (hω : D.hist φ ω h'.length = h')
      have h1 : h <:+ D.hist φ ω h'.length := by rw [hω]; exact hh'.2
      exact ((suffix_hist_iff φ ω h _).1 h1).2
    have hU : ⋃ h' ∈ H', D.event φ h' ⊆ D.event φ h := iUnion₂_subset hsub
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_event φ h) hU]
    · have := hS'c.to_subtype
      rw [biUnion_eq_iUnion,
        integral_iUnion (fun h' : H' ↦ measurableSet_event φ (h' : List (A × Obs))) ?_
          hFi.integrableOn]
      · refine tsum_nonneg fun h' ↦ ?_
        have hh' := h'.2
        have e1 : ∫ ω in D.event φ h', F ω ∂μ =
            β ^ s * (∫ ω in D.event φ h', D.payoff β χ h' ω ∂μ - ∫ ω in D.event φ h',
            D.payoff β φ h' ω ∂μ) := by
          rw [← integral_sub (integrable_payoff hβ0 hβ1 _ χ _) (integrable_payoff hβ0 hβ1 _ φ _),
            ← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_event φ _) fun ω hω ↦ ?_
          have h1 : D.hist φ ω n = h' := by rw [← hh'.1.1]; exact hω
          change F ω = _
          rw [hgain ω (hsub _ hh' hω), h1]
        rw [e1]
        refine mul_nonneg (pow_nonneg hβ0 _) (sub_nonneg.2 (((hψ _ hh'.1).2).trans (le_of_eq ?_)))
        exact integral_congr_ae (Eventually.of_forall fun ω ↦
          (payoff_congr_of_suffix (hχS _ hh'.1) ω).symm)
      · rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hne
        refine disjoint_left.2 fun ω (h1 : D.hist φ ω h₁.length = h₁) (h2 : D.hist φ ω h₂.length =
          h₂) ↦ hne ?_
        exact Subtype.ext ((h1.symm.trans (by rw [hh₁.1.1, hh₂.1.1])).trans h2)
    · rintro ω ⟨hω, hω'⟩
      rw [hgain ω hω]
      have h1 : D.hist φ ω n ∉ H := fun h1 ↦ hω' (mem_iUnion₂.2 ⟨D.hist φ ω n, ⟨h1, by
        have : h <:+ D.hist φ ω n := (suffix_hist_iff φ ω h n).2 ⟨hl, hω⟩
        exact this⟩, by
          change D.hist φ ω (D.hist φ ω n).length = _
          rw [length_hist]⟩)
      have h2 : ∀ l, D.hist φ ω n <:+ l → χ l = φ l := fun l hl ↦ hχn l (by
        have := (List.suffix_iff_eq_drop.1 hl).symm
        rw [length_hist] at this
        rwa [this])
      rw [payoff_congr_of_suffix h2 ω, sub_self, mul_zero]

/-- With a nonempty action space and `0 ≤ β < 1`, one rule achieves the prescribed positive
tolerance at each date, conditional on every history of positive probability under that rule. -/
theorem exists_isNearOptimal (D : RepeatedProblem S Ω Obs) (hS : S.Nonempty) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ : ℕ → ℝ} (hδ : ∀ t, 0 < δ t) : ∃ φ : Rule S Obs, D.IsNearOptimal μ β δ φ := by
  have := Rule.nonempty (Obs := Obs) hS
  choose imp himp using fun (φ : Rule S Obs) (n : ℕ) ↦ exists_improve (D := D) hβ0 hβ1 μ φ n (hδ n)
  let R : ℕ → Rule S Obs := fun n ↦ Nat.rec (Classical.arbitrary _) (fun n φ ↦ imp φ n) n
  have hR : ∀ n, R (n + 1) = imp (R n) n := fun n ↦ rfl
  have hag : ∀ n k l, l.length < n → R n l = R (n + k) l := by
    intro n k l hl
    induction k with
    | zero => rfl
    | succ k ih => rw [ih, ← add_assoc, hR]; exact (himp (R (n + k)) (n + k)).1 l (by omega)
  let φ : Rule S Obs :=
    { toFun := fun l ↦ R (l.length + 1) l
      mem' := fun l ↦ (R (l.length + 1)).mem l
      measurable' := fun n ↦ by simpa only [List.length_ofFn] using (R (n + 1)).measurable' n }
  have hφ : ∀ n l, l.length < n → R n l = φ l := by
    intro n l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
    exact (hag (l.length + 1) k l (by omega)).symm
  refine ⟨φ, fun h hh ψ ↦ ?_⟩
  set G := D.event φ h with hA
  have hev : ∀ n, h.length ≤ n → D.event (R n) h = G := fun n hn ↦ event_congr (hφ n) hn
  have hAm : 0 < μ.real G := ENNReal.toReal_pos hh (measure_ne_top _ _)
  -- the rule of step `t + 1` is nearly optimal after `h`, and later rules are not worse
  have h1 : ∀ k, ∫ ω in G, D.payoff β ψ h ω ∂μ ≤
      ∫ ω in G, D.payoff β (R (h.length + 1 + k)) h ω ∂μ + δ h.length * μ.real G := by
    intro k
    induction k with
    | zero =>
      have := (himp (R h.length) h.length).2.1 h rfl (by rw [hev _ le_rfl]; exact hh) ψ
      rwa [hev _ le_rfl] at this
    | succ k ih =>
      have := (himp (R (h.length + 1 + k)) (h.length + 1 + k)).2.2 h (by omega)
      rw [hev _ (by omega)] at this
      exact ih.trans (add_le_add_left this _)
  -- in the limit
  have h2 : ∀ k, ∫ ω in G, D.payoff β (R (h.length + 1 + k)) h ω ∂μ ≤
      ∫ ω in G, D.payoff β φ h ω ∂μ + β ^ (1 + k) * (D.spread / (1 - β)) * μ.real G := by
    intro k
    have h3 : ∀ ω, D.payoff β (R (h.length + 1 + k)) h ω ≤
        D.payoff β φ h ω + β ^ (1 + k) * (D.spread / (1 - β)) := by
      intro ω
      have h4 :=
        payoff_sub_of_agree (D := D) hβ0 hβ1 (hφ (h.length + 1 + k)) (l := h) (s := 1 + k)
          (by omega) ω
      have h5 := payoff_sub_payoff_le (D := D) hβ0 hβ1 (R (h.length + 1 + k)) φ
        (D.path (R (h.length + 1 + k)) ω h (1 + k)) (D.path (R (h.length + 1 + k)) ω h (1 + k)) ω ω
      have h7 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hβ0 (1 + k))
      linarith
    refine (integral_mono (integrable_payoff hβ0 hβ1 _ _ h)
      ((integrable_payoff hβ0 hβ1 _ φ h).add (integrable_const _)) h3).trans (le_of_eq ?_)
    change ∫ ω in G, (D.payoff β φ h ω + β ^ (1 + k) * (D.spread / (1 - β))) ∂μ = _
    rw [integral_add (integrable_payoff hβ0 hβ1 _ φ h) (integrable_const _), setIntegral_const,
      smul_eq_mul, mul_comm (μ.real G)]
  have h3 : ∫ ω in G, D.payoff β ψ h ω ∂μ ≤ ∫ ω in G,
      D.payoff β φ h ω ∂μ + δ h.length * μ.real G := by
    have hlim : Tendsto (fun k : ℕ ↦ ∫ ω in G, D.payoff β φ h ω ∂μ +
        β ^ (1 + k) * (D.spread / (1 - β)) * μ.real G + δ h.length * μ.real G) atTop
        (𝓝 (∫ ω in G, D.payoff β φ h ω ∂μ + 0 * (D.spread / (1 - β)) * μ.real G +
          δ h.length * μ.real G)) := by
      refine (tendsto_const_nhds.add
        (((?_ : Tendsto (fun k : ℕ ↦ β ^ (1 + k)) atTop (𝓝 0)).mul_const _).mul_const
        _)).add_const _
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).comp
        (tendsto_add_atTop_nat 1 |>.congr fun k ↦ add_comm _ _)
    have := ge_of_tendsto' hlim fun k ↦ (h1 k).trans (add_le_add_left (h2 k) _)
    simpa using this
  -- conditional expectations
  have hval : ∀ χ : Rule S Obs, D.value μ β φ χ h = (μ.real G)⁻¹ * ∫ ω in G, D.payoff β χ h ω ∂μ :=
    fun χ ↦ by
    unfold value ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hval, hval, inv_mul_le_iff₀ hAm, mul_add, mul_inv_cancel_left₀ hAm.ne', mul_comm (μ.real G)]
  exact h3

end RepeatedProblem

end PostedPrices
