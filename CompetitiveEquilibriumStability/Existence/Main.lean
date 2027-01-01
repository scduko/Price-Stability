/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.Existence.ExistencePath
public import PostedPrices.Equilibrium.Plans
public import CompetitiveEquilibriumStability.Existence.PublicHistory

/-!
# Nash equilibria with either full or zero sales (Lemma OA.2)

Let the set of economies be finite, let all firms know the law of the stochastic process of
economies, and let demand curves be continuous in posted prices. In each case below there is a
Nash equilibrium in which every seller sells either zero or one unit.

* `Economy.exists_isNash_myopic`: firms are myopic (`β = 0`), and at the end of each period they see
  the posted schedules and the outcomes of sellers in their own market;
  `Economy.exists_isNash_myopic_sales` is the version for firms that see posted prices, total sales
  and their own sales (S⁺);
* `Economy.exists_isNash_demandCurve`: at the end of each period firms see posted schedules and
  their own market's demand curve. Either specification admits an additional good-specific signal
  determined by posted prices and the economy.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace Existence

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [Fintype Θ] {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Posted → Θ → X j}
  {P : ℕ → (ℕ → Θ) → M.Posted}

/-- The asks that lead to the posted prices `P`. -/
def asks (P : ℕ → (ℕ → Θ) → M.Posted) (θ : ℕ → Θ) (t : ℕ) : M.Asks :=
  fun j ↦ AskProfile.ofPosted (P t θ j)

omit [Finite J] [Fintype Θ] in
@[simp] lemma posted_asks (θ : ℕ → Θ) (t : ℕ) : (asks P θ t).posted = P t θ :=
  funext fun _ ↦ AskProfile.posted_ofPosted _

/-- Signals as functions of asks. -/
def askSig (sig : ∀ j, M.Posted → Θ → X j) : ∀ j, M.Asks → Θ → X j := fun j a c ↦ sig j a.posted c

variable (own sig) in
omit [Finite J] [Fintype Θ] in
lemma see_eq (j : J) (t : ℕ) (y : ℝ) (θ : ℕ → Θ) :
    (M.view own hown j).see t y (E.truth j (askSig sig j) (asks P θ) θ) =
      (P t θ, sig j (P t θ) (θ t), own (E.σ j y (P t θ) (θ t), E.q j y (P t θ) (θ t))) := by
  simp only [Market.view, Economy.truth, askSig, posted_asks]
  rfl

variable (own sig) in
omit [Finite J] [Fintype Θ] in
lemma profit_eq (j : J) (t : ℕ) (y : ℝ) (θ : ℕ → Θ) :
    (M.view own hown j).profit t y (E.truth j (askSig sig j) (asks P θ) θ) =
      (y - M.k j) * E.σ j y (P t θ) (θ t) := by
  simp only [View.profit, Market.view, Economy.truth, askSig, posted_asks]
  rfl

omit [Finite J] [Fintype Θ] in
/-- What a firm that follows the plan has seen includes what all firms of its good see. -/
lemma same_of_planned {j : J} {i : Firm} {θ θ' : ℕ → Θ} {t : ℕ}
    (h : E.planned own hown (askSig sig) (asks P) j i θ t =
      E.planned own hown (askSig sig) (asks P) j i θ' t) : Same sig P j t θ θ' := by
  induction t with
  | zero => exact fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  | succ t ih =>
    simp only [Economy.planned, List.cons.injEq, Prod.mk.injEq, see_eq] at h
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h1 | rfl
    · exact ih h.2 s h1
    · exact ⟨h.1.2.1, h.1.2.2.1⟩

variable [MeasurableSpace Θ] {Λ : Measure (ℕ → Θ)}

omit [(j : J) → MeasurableSpace (X j)] in
omit [Finite J] [Fintype Θ] in
lemma dependsOnPast (hP : ∀ t, IsStep E sig Λ P t (P t)) : Economy.DependsOnPast (asks P) :=
  fun θ θ' t h ↦ by unfold asks; rw [(hP t).past θ θ' h]

omit [(j : J) → MeasurableSpace (X j)] in
omit [Finite J] [Fintype Θ] in
lemma asks_eq (hP : ∀ t, IsStep E sig Λ P t (P t)) {j : J} {t : ℕ} {θ θ' : ℕ → Θ}
    (h : Same sig P j t θ θ') : asks P θ t j = asks P θ' t j := by
  unfold asks; rw [(hP t).known j θ θ' h]

omit [Finite J] [Fintype Θ] in
/-- If the common signal shows what happens to all firms of a good, then what a firm that follows
the plan has seen is known to all firms of its good. -/
lemma planned_of_same (hP : ∀ t, IsStep E sig Λ P t (P t))
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → ∀ x ∈ Ioc (0 : ℝ) 1,
      own (E.σ j (Q j x) Q c, E.q j (Q j x) Q c) = own (E.σ j (Q j x) Q c', E.q j (Q j x) Q c'))
    {j : J} {i : Firm} {θ θ' : ℕ → Θ} {t : ℕ} (h : Same sig P j t θ θ') :
    E.planned own hown (askSig sig) (asks P) j i θ t =
      E.planned own hown (askSig sig) (asks P) j i θ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : Same sig P j t θ θ' := fun s hs ↦ h s (by omega)
    obtain ⟨h2, h3⟩ := h t (Nat.lt_succ_self t)
    obtain ⟨x, hx, hxP⟩ := AskProfile.exists_ofPosted_eq (g := M.good j) i
    simp only [Economy.planned, ih h1, asks_eq hP h1, see_eq]
    have h4 : asks P θ' t j i = P t θ' j x := hxP _
    rw [h4, ← h2, hsee j (P t θ) (θ t) (θ' t) (by rw [h3, h2]) x hx, h3, h2]

omit [Finite J] [Fintype Θ] in
omit [MeasurableSpace Θ] in
/-- What a firm sees depends on what the signals of its good show alone if these determine the
demand curve for the good. -/
lemma hist_of_same
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → E.v j Q c = E.v j Q c')
    {j : J} (ψ : PricingRule (M.good j) (M.Obs (X j) Y)) {θ θ' : ℕ → Θ} {t : ℕ}
    (h : Same sig P j t θ θ') :
    (M.view own hown j).hist ψ (E.truth j (askSig sig j) (asks P θ) θ) t =
      (M.view own hown j).hist ψ (E.truth j (askSig sig j) (asks P θ') θ') t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h2, h3⟩ := h t (Nat.lt_succ_self t)
    have h4 : E.v j (P t θ) (θ t) = E.v j (P t θ') (θ' t) := by
      rw [← h2]; exact hsee j _ _ _ (by rw [h3, h2])
    rw [View.hist_succ, View.hist_succ, ih fun s hs ↦ h s (by omega), see_eq, see_eq]
    rw [h2] at h3 h4
    simp only [Economy.σ, Economy.q, h2, h3, h4]

end Existence

open Existence

namespace Economy

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} [Fintype Θ] {E : Economy M Θ}
  {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Posted → Θ → X j}
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

omit [Finite J] in
omit [Fintype Θ] [∀ (j : J), MeasurableSingletonClass (X j)] [MeasurableSingletonClass Θ] in
omit [∀ j, MeasurableSpace (X j)] in
/-- Almost surely, every sale has size zero or one. -/
lemma whole_of_isStep {P : ℕ → (ℕ → Θ) → M.Posted} {Λ : Measure (ℕ → Θ)}
    (hP : ∀ t, IsStep E sig Λ P t (P t)) : ∀ᵐ θ ∂Λ, ∀ t j i,
      E.σ j (asks P θ t j i) (asks P θ t).posted (θ t) = 0 ∨
        E.σ j (asks P θ t j i) (asks P θ t).posted (θ t) = 1 := by
  filter_upwards [ae_all_iff.2 fun t ↦ (hP t).whole] with θ hθ t j i
  obtain ⟨x, hx, hxP⟩ := AskProfile.exists_ofPosted_eq (g := M.good j) i
  have h4 : asks P θ t j i = P t θ j x := hxP _
  rw [h4, posted_asks]
  exact hθ t j x hx

omit [Fintype Θ] in
/-- **Lemma OA.2(i): existence with myopic firms.** The set of economies is finite, the law `Λ` of
the sequence of economies is arbitrary and known to all firms, and demand curves are continuous in
posted prices. At the end of each period, all firms of good `j` see the posted prices `Q` and a
signal `sig j Q c`. If these show what happens to all firms of good `j`, and firms are myopic, then
some Nash equilibrium has only full sales and zero sales. -/
theorem exists_isNash_myopic [Finite Θ] (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → ∀ x ∈ Ioc (0 : ℝ) 1,
      own (E.σ j (Q j x) Q c, E.q j (Q j x) Q c) = own (E.σ j (Q j x) Q c', E.q j (Q j x) Q c'))
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash own hown (fun j a c ↦ sig j a.posted c) Λ 0 φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 := by
  cases nonempty_fintype Θ
  obtain ⟨P, hP⟩ := exists_path (sig := sig) hcont Λ
  have ha := dependsOnPast hP
  obtain ⟨φ, hφ⟩ := exists_rules (E := E) (own := own) (hown := hown) (sig := askSig sig)
    (Ω₀ := univ) ha fun j i θ _ θ' _ t h ↦ by rw [asks_eq hP (same_of_planned h)]
  refine ⟨φ, asks P, ?_, whole_of_isStep hP⟩
  have hid : Λ.map id = Λ := Measure.map_id
  have hmeas := fun j ↦ ha.measurable_truth (E := E) (sig := askSig sig) j
  have key := isNash_of_state (E := E) (own := own) (hown := hown) (sig := askSig sig) (ν := Λ)
    (θ := id) (a := asks P) (φ := φ) le_rfl zero_lt_one measurable_id
    (fun j ↦ (hmeas j).aemeasurable) hmeas
    (Eventually.of_forall fun θ ↦ (hφ θ (mem_univ θ)).1) ?_
  · rwa [hid] at key
  intro j i
  refine View.isOptimal_iff_setIntegral.2 fun h hh ψ ↦ ?_
  obtain ⟨θ₀, hθ₀⟩ : (((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j)
      (asks P (id ω)) (id ω)) (hmeas j)).event (φ j i) h).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    rw [h0, measure_empty] at hh
    exact hh rfl
  have hev : ((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j)
      (asks P (id ω)) (id ω)) (hmeas j)).event (φ j i) h = {θ | Same sig P j h.length θ₀ θ} := by
    have h1 : ∀ θ, θ ∈ ((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j)
        (asks P (id ω)) (id ω)) (hmeas j)).event (φ j i) h ↔
        E.planned own hown (askSig sig) (asks P) j i θ h.length = h := fun θ ↦ by
      simp only [View.event_eq, mem_ofPred_eq, View.comap_hist, id, ((hφ θ (mem_univ θ)).2 j i _).1]
    ext θ
    rw [h1]
    rw [h1] at hθ₀
    exact ⟨fun h2 ↦ same_of_planned (hθ₀.trans h2.symm), fun h2 ↦
      (planned_of_same hP hsee h2).symm.trans hθ₀⟩
  have hask : φ j i h = asks P θ₀ h.length j i := by
    rw [← ((hφ θ₀ (mem_univ θ₀)).2 j i h.length).2, ← ((hφ θ₀ (mem_univ θ₀)).2 j i h.length).1]
    congr 1
    exact hθ₀.symm
  obtain ⟨x, hx, hxP⟩ := AskProfile.exists_ofPosted_eq (g := M.good j) i
  have hpay : ∀ ψ : PricingRule (M.good j) (M.Obs (X j) Y), ∀ θ,
      ((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j) (asks P (id ω)) (id ω))
        (hmeas j)).payoff 0 ψ h θ =
      (ψ h - M.k j) * E.σ j (ψ h) (P h.length θ) (θ h.length) := fun ψ θ ↦ by
    rw [View.payoff_eq_add le_rfl zero_lt_one, zero_mul, add_zero]
    exact profit_eq (hown := hown) own sig j h.length (ψ h) θ
  simp only [hpay]
  rw [hev, hask, show asks P θ₀ h.length j i = P h.length θ₀ j x from hxP _]
  exact (hP h.length).best j θ₀ x hx (ψ h) (ψ.mem h)

omit [Finite J] [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- Given posted prices and total sales of a good, one knows what each firm sells that asks a posted
price. -/
lemma sigma_eq_of_sales {j : J} {Q : M.Posted} {c c' : Θ} (h : E.x j Q c = E.x j Q c') {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : E.σ j (Q j x) Q c = E.σ j (Q j x) Q c' := by
  have hreg : (Q j).Regular (Q j x) := by
    have h1 : x ≤ (Q j).supply (Q j x) := ((Q j).le_supply_iff hx).2 le_rfl
    have h2 : (Q j).supply (Q j x) ∈ Ioc (0 : ℝ) 1 := ⟨hx.1.trans_le h1, (Q j).supply_le_one _⟩
    exact ⟨le_antisymm (((Q j).le_supply_iff h2).1 le_rfl) ((Q j).mono h1), h2.1⟩
  unfold σ
  rw [share_eq_saleShare hreg, share_eq_saleShare hreg]
  exact congrArg _ h

omit [Fintype Θ] in
/-- **Lemma OA.2(i) if firms see posted prices and total sales** (S⁺): with myopic firms some Nash
equilibrium has only full sales and zero sales. -/
theorem exists_isNash_myopic_sales [Finite Θ]
    (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ))
      (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash ownS measurable_ownS E.totalSales Λ 0 φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 := by
  cases nonempty_fintype Θ
  exact exists_isNash_myopic (sig := fun _ Q c l ↦ E.x l Q c) hcont
      (fun j _ _ _ h _ hx ↦ sigma_eq_of_sales (congrFun h j) hx) Λ

omit [Fintype Θ] in
/-- **Lemma OA.2(ii): existence if firms see the demand curve for their good.** As in
`Economy.exists_isNash_myopic`, but firms can be patient, and what they see at the end of each
period shows the demand curve for their good. -/
theorem exists_isNash_demandCurve [Finite Θ] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcont : ∀ j c x, 0 < x → Continuous fun Q ↦ E.v j Q c x)
    (hsee : ∀ j Q c c', sig j Q c = sig j Q c' → E.v j Q c = E.v j Q c')
    (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ] :
    ∃ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)) (a : (ℕ → Θ) → ℕ → M.Asks),
      E.IsNash own hown (fun j a c ↦ sig j a.posted c) Λ β φ a ∧
      ∀ᵐ θ ∂Λ, ∀ t j i, E.σ j (a θ t j i) (a θ t).posted (θ t) = 0 ∨
        E.σ j (a θ t j i) (a θ t).posted (θ t) = 1 := by
  cases nonempty_fintype Θ
  classical
  obtain ⟨P, hP⟩ := exists_path (sig := sig) hcont Λ
  have ha := dependsOnPast hP
  obtain ⟨φ, hφ⟩ := exists_rules (E := E) (own := own) (hown := hown) (sig := askSig sig)
    (Ω₀ := univ) ha fun j i θ _ θ' _ t h ↦ by rw [asks_eq hP (same_of_planned h)]
  refine ⟨φ, asks P, ?_, whole_of_isStep hP⟩
  have hid : Λ.map id = Λ := Measure.map_id
  have hmeas := fun j ↦ ha.measurable_truth (E := E) (sig := askSig sig) j
  have key := isNash_of_state (E := E) (own := own) (hown := hown) (sig := askSig sig) (ν := Λ)
    (θ := id) (a := asks P) (φ := φ) hβ0 hβ1 measurable_id
    (fun j ↦ (hmeas j).aemeasurable) hmeas
    (Eventually.of_forall fun θ ↦ (hφ θ (mem_univ θ)).1) ?_
  · rwa [hid] at key
  intro j i
  -- what the firms of good `j` know
  let I : ∀ t, (ℕ → Θ) → Set (Fin t → Θ) := fun t θ ↦ pre t '' {θ' | Same sig P j t θ θ'}
  have hpast : ∀ t, ∀ s < t, ∀ θ θ', (∀ r < s, θ r = θ' r) → P s θ = P s θ' :=
    fun t s _ ↦ (hP s).past
  have hI : ∀ t θ θ', I t θ = I t θ' ↔ Same sig P j t θ θ' := by
    refine fun t θ θ' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : pre t θ ∈ I t θ' := by rw [← h]; exact ⟨θ, Same.refl _ _ _ _, rfl⟩
      obtain ⟨θ'', h2, h3⟩ := h1
      exact (h2.trans (same_of_eq (hpast t) (pre_eq_iff.1 h3))).symm
    · have : {θ'' | Same sig P j t θ θ''} = {θ'' | Same sig P j t θ' θ''} := by
        ext θ''; exact ⟨fun h1 ↦ h.symm.trans h1, fun h1 ↦ h.trans h1⟩
      simp only [I, this]
  have hfib : ∀ t θ₀, I t ⁻¹' {I t θ₀} = {θ | Same sig P j t θ₀ θ} := fun t θ₀ ↦ by
    ext θ
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, hI]
    exact ⟨Same.symm, Same.symm⟩
  refine View.isOptimal_of_fibers hβ0 hβ1 I (fun t κ ↦ ?_) ?_ ?_
  · have h1 : I t ⁻¹' {κ} = pre t ⁻¹' (pre t '' (I t ⁻¹' {κ})) := by
      refine Set.Subset.antisymm (subset_preimage_image _ _) ?_
      rintro θ ⟨θ', h1, h2⟩
      rw [mem_preimage, mem_singleton_iff] at h1 ⊢
      rw [← h1, hI]
      exact (same_of_eq (hpast t) (pre_eq_iff.1 h2)).symm
    rw [h1]
    exact measurable_pre t (Set.toFinite _).measurableSet
  · intro ψ t θ θ' h
    rw [View.comap_hist, View.comap_hist]
    exact hist_of_same hsee ψ ((hI t θ θ').1 h)
  · intro t θ₀ y hy
    obtain ⟨x, hx, hxP⟩ := AskProfile.exists_ofPosted_eq (g := M.good j) i
    have hask : φ j i (((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j)
        (asks P (id ω)) (id ω)) (hmeas j)).hist (φ j i) θ₀ t) = P t θ₀ j x := by
      rw [View.comap_hist]
      simp only [id]
      rw [((hφ θ₀ (mem_univ θ₀)).2 j i t).1, ((hφ θ₀ (mem_univ θ₀)).2 j i t).2]
      exact hxP _
    rw [hfib, hask]
    have hpr : ∀ z θ, ((M.view own hown j).comap (fun ω ↦ E.truth j (askSig sig j)
        (asks P (id ω)) (id ω)) (hmeas j)).profit t z θ = (z - M.k j) * E.σ j z (P t θ) (θ t) :=
      fun z θ ↦ profit_eq (hown := hown) own sig j t z θ
    simp only [hpr]
    exact (hP t).best j θ₀ x hx y hy

end Economy

end PostedPrices
