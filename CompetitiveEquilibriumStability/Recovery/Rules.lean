/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import PostedPrices.Equilibrium.ConstantAsks
public import PostedPrices.Equilibrium.History

/-!
# Recovery with prices and sales

A `RuleProfile` can use the entire record of asks and sales across markets. No optimality
condition is imposed. The recursion `Economy.asks` computes the resulting ask profile from the
past states of the economy.

## Main results

* `Economy.stays_of_settled` (Theorem 1(i)). If every market still sells out at the old
  equilibrium after a permanent change, firms receive precisely the same sales records.
  The rules therefore keep all asks unchanged.
* `Economy.IsRegularOrUnique.exists_excessDemand` (Theorem 1(ii)). Strict shortages in all
  markets occur on open sets arbitrarily close to a regular equilibrium. Continuity of clearing
  prices and uniqueness of equilibrium give the same conclusion.
* `Economy.not_guaranteesRecovery`: Corollary 1. If equilibria at which prices can settle are dense
  near such an equilibrium, the rules do not guarantee its recovery.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- What pricing rules can use about a period if firms see only prices and sales: the asks of all
firms, which determine posted prices, and the share of its unit that each firm sold. -/
abbrev Market.Record {J : Type*} (M : Market J) : Type _ :=
  ∀ j, AskProfile (M.good j) × (Firm → ℝ)

/-- Pricing rules for all firms: an ask for every firm after every history, which is a list of
records with the latest period first. -/
abbrev RuleProfile {J : Type*} (M : Market J) : Type _ := List M.Record → M.Asks

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-- The record of a period in which firms ask `a` and the economy is `θ`. -/
def record (a : M.Asks) (θ : Θ) : M.Record := fun j ↦ (a j, fun i ↦ E.σ j (a j i) a.posted θ)

/-- The history at the start of period `t` if the economies are `θ 0, θ 1, …`. -/
def run (Φ : RuleProfile M) (θ : ℕ → Θ) : ℕ → List M.Record :=
  History.run E.record Φ θ

lemma run_zero (Φ : RuleProfile M) (θ : ℕ → Θ) : E.run Φ θ 0 = [] := rfl

lemma run_succ (Φ : RuleProfile M) (θ : ℕ → Θ) (t : ℕ) :
    E.run Φ θ (t + 1) = E.record (Φ (E.run Φ θ t)) (θ t) :: E.run Φ θ t := by
  unfold run
  rw [History.run]

attribute [eqns run_zero run_succ] run

/-- The asks in period `t` if the economies are `θ 0, θ 1, …`. -/
def asks (Φ : RuleProfile M) (θ : ℕ → Θ) (t : ℕ) : M.Asks := Φ (E.run Φ θ t)

/-- The economies are `η` before period `T` and `θ` from period `T` on. -/
def switch (η : ℕ → Θ) (T : ℕ) (θ : Θ) : ℕ → Θ := History.switch η T θ

lemma switch_apply (η : ℕ → Θ) (T : ℕ) (θ : Θ) (t : ℕ) :
    switch η T θ t = if t < T then η t else θ := rfl

attribute [eqns switch_apply] switch

/-- Under the continuation that keeps the economy at `θ₀` after the given past, all asks coincide
with `p` from date `T` onwards. This compares individual asks, including those of sellers in null
sets. -/
def Settled (Φ : RuleProfile M) (η : ℕ → Θ) (T : ℕ) (θ₀ : Θ) (p : J → ℝ) : Prop :=
  ∀ t ≥ T, ∀ j i, E.asks Φ (switch η T θ₀) t j i = p j

/-- Prices *can settle* at the equilibrium `p` of the economy `θ⁰`. -/
def CanSettle (Φ : RuleProfile M) (θ₀ : Θ) (p : J → ℝ) : Prop :=
  p ∈ E.W θ₀ ∧ ∃ η T, E.Settled Φ η T θ₀ p

/-- Local recovery of the target `p'`. Starting from any settlement at a sufficiently close
competitive price of an old economy, switching permanently to `θ` must make the posted schedules
converge to `M.uni p'`. The neighbourhood is relative to the feasible price set. -/
def GuaranteesRecovery (Φ : RuleProfile M) (θ : Θ) (p' : J → ℝ) : Prop :=
  p' ∈ E.W θ ∧ ∃ N ∈ 𝓝[M.A] p', N ⊆ M.A ∧ ∀ θ₀, ∀ p ∈ E.W θ₀ ∩ N, ∀ η T,
    E.Settled Φ η T θ₀ p →
      Tendsto (fun t ↦ (E.asks Φ (switch η T θ) t).posted) atTop (𝓝 (M.uni p'))

/-- **Definition 2.** At an interior competitive price `p'`, regularity requires a local C¹ map
`ψ` fixing `p'` with invertible residual derivative `Dψ(p') - I`. Agreement with the clearing map
is required only where `p ≤ ψ p` coordinatewise. -/
def IsRegular [Fintype J] (θ : Θ) (p' : J → ℝ) : Prop :=
  p' ∈ E.W θ ∧ p' ∈ interior M.A ∧ ∃ N, IsOpen N ∧ p' ∈ N ∧ N ⊆ M.A ∧
    ∃ ψ : (J → ℝ) → (J → ℝ), ContDiffOn ℝ 1 ψ N ∧ ψ p' = p' ∧
      (∃ L : (J → ℝ) ≃L[ℝ] (J → ℝ),
        (L : (J → ℝ) →L[ℝ] (J → ℝ)) = fderiv ℝ ψ p' - ContinuousLinearMap.id ℝ (J → ℝ)) ∧
      ∀ p ∈ N, p ≤ ψ p → E.cu p θ = ψ p

/-- The two conditions of Theorem 1(ii): the equilibrium `p'` of `θ` is regular, or clearing prices
are continuous on `A` and `p'` is the only equilibrium of `θ`. -/
def IsRegularOrUnique [Fintype J] (θ : Θ) (p' : J → ℝ) : Prop :=
  E.IsRegular θ p' ∨ ContinuousOn (fun p ↦ E.cu p θ) M.A ∧ E.W θ = {p'}

variable {E} {Φ : RuleProfile M}

lemma run_congr {θ θ' : ℕ → Θ} {t : ℕ} (h : ∀ s < t, θ s = θ' s) :
    E.run Φ θ t = E.run Φ θ' t :=
  History.run_congr E.record Φ h

/-- What firms have seen is the same whether the economy changes or not. -/
lemma run_switch_eq {η : ℕ → Θ} {T : ℕ} {θ₀ θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ₀)
    (hs : E.Settled Φ η T θ₀ p) (hZ : ∀ j, 0 ≤ E.Z j p θ) {t : ℕ} (ht : T ≤ t) :
    E.run Φ (switch η T θ) t = E.run Φ (switch η T θ₀) t := by
  refine History.run_switch_eq E.record Φ η T θ θ₀ ?_ ht
  intro s hsT
  change E.record (E.asks Φ (switch η T θ₀) s) θ =
    E.record (E.asks Φ (switch η T θ₀) s) θ₀
  have ha := hs s hsT
  have hu := (posted_eq_uni ha).2
  funext j
  simp only [record, ha, hu, (E.uniform_sold hp.1 (hZ j)).2.2,
    (E.uniform_sold hp.1 ((E.mem_W_iff_Z hp.1).1 hp j).ge).2.2]

/-- **Theorem 1(i).** Once asks have settled at a competitive price of `θ₀`, the switch to `θ`
leaves each ask unchanged if all markets still sell out at that price. -/
theorem stays_of_settled {η : ℕ → Θ} {T : ℕ} {θ₀ θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ₀)
    (hs : E.Settled Φ η T θ₀ p) (hZ : ∀ j, 0 ≤ E.Z j p θ) :
    ∀ t ≥ T, ∀ j i, E.asks Φ (switch η T θ) t j i = p j := by
  intro t ht j i
  rw [asks, run_switch_eq hp hs hZ ht]
  exact hs t ht j i

section Regular

variable [Fintype J]

/-- If clearing prices are continuously differentiable near an equilibrium in the interior of `A`
and `D_p c - I` is invertible, the equilibrium is regular. -/
theorem isRegular_of_contDiffOn {θ : Θ} {p' : J → ℝ} (hp : p' ∈ E.W θ) {N : Set (J → ℝ)}
    (hN : IsOpen N) (hpN : p' ∈ N) (hNA : N ⊆ M.A) (hc : ContDiffOn ℝ 1 (fun p ↦ E.cu p θ) N)
    (hinv : ∃ L : (J → ℝ) ≃L[ℝ] (J → ℝ), (L : (J → ℝ) →L[ℝ] (J → ℝ)) =
      fderiv ℝ (fun p ↦ E.cu p θ) p' - ContinuousLinearMap.id ℝ (J → ℝ)) : E.IsRegular θ p' :=
  ⟨hp, mem_interior.2 ⟨N, hNA, hN, hpN⟩, N, hN, hpN, hNA, _, hc, (E.mem_W_iff.1 hp).2, hinv,
    fun _ _ _ ↦ rfl⟩

omit [Fintype J] in
lemma isOpen_inter_forall_lt [Finite J] {S : Set (J → ℝ)} (hS : IsOpen S)
    {f h : (J → ℝ) → (J → ℝ)} (hf : ContinuousOn f S) (hh : ContinuousOn h S) :
    IsOpen (S ∩ {q | ∀ j, f q j < h q j}) := by
  have h1 : IsOpen {z : (J → ℝ) × (J → ℝ) | ∀ j, z.1 j < z.2 j} := by
    rw [show {z : (J → ℝ) × (J → ℝ) | ∀ j, z.1 j < z.2 j} =
      ⋂ j, {z : (J → ℝ) × (J → ℝ) | z.1 j < z.2 j} by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt
      ((continuous_apply j).comp continuous_fst) ((continuous_apply j).comp continuous_snd)
  exact (hf.prodMk hh).isOpen_inter_preimage hS h1

/-- Close to a regular equilibrium, there is a nonempty open set of prices at which the function `ψ`
of Definition 2 exceeds the price of every good. -/
lemma exists_open_lt {p' : J → ℝ} {N U : Set (J → ℝ)} (hN : IsOpen N) (hpN : p' ∈ N)
    {ψ : (J → ℝ) → (J → ℝ)} (hψ : ContDiffOn ℝ 1 ψ N) (hfix : ψ p' = p')
    (hinv : ∃ L : (J → ℝ) ≃L[ℝ] (J → ℝ), (L : (J → ℝ) →L[ℝ] (J → ℝ)) =
      fderiv ℝ ψ p' - ContinuousLinearMap.id ℝ (J → ℝ)) (hU : U ∈ 𝓝 p') :
    ∃ O ⊆ U ∩ N, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, ∀ j, p j < ψ p j := by
  obtain ⟨L, hL⟩ := hinv
  obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  have hat : ContDiffAt ℝ 1 ψ p' := hψ.contDiffAt (hN.mem_nhds hpN)
  have hd : HasStrictFDerivAt (fun p ↦ ψ p - p) (L : (J → ℝ) →L[ℝ] (J → ℝ)) p' := by
    rw [hL]
    exact (hat.hasStrictFDerivAt (hat.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero).sub
      (hasStrictFDerivAt_id p')
  have hmap := hd.map_nhds_eq_of_equiv
  have hV : U' ∩ N ∈ 𝓝 p' := (hU'o.inter hN).mem_nhds ⟨hpU', hpN⟩
  have himg : (fun p ↦ ψ p - p) '' (U' ∩ N) ∈ 𝓝 (0 : J → ℝ) := by
    have := image_mem_map (f := (𝓝 p')) (m := fun p ↦ ψ p - p) hV
    rwa [hmap, hfix, sub_self] at this
  -- a small vector with positive entries is a value of `ψ - id`
  have hlim : Tendsto (fun ε : ℝ ↦ (fun _ : J ↦ ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ ↦ (fun _ : J ↦ ε) := continuous_pi fun _ ↦ continuous_id
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨p, hpV, hpε⟩, hε⟩ := ((hlim.eventually himg).and self_mem_nhdsWithin).exists
  refine ⟨(U' ∩ N) ∩ {p | ∀ j, p j < ψ p j}, ?_, ?_, ⟨p, hpV, fun j ↦ ?_⟩, fun p hp ↦ hp.2⟩
  · exact fun p hp ↦ ⟨hU'U hp.1.1, hp.1.2⟩
  · exact isOpen_inter_forall_lt (hU'o.inter hN) continuousOn_id
      (hψ.continuousOn.mono inter_subset_right)
  · have := congrFun hpε j
    simp only [Pi.sub_apply] at this
    linarith [show (0 : ℝ) < ε from hε]

omit [Fintype J] in
/-- Uniform prices below the clearing prices by the same small amount `η` for all goods exist next
to the only equilibrium if clearing prices are continuous. They are a fixed point of
`c(·, θ) - η`. -/
lemma exists_uniform_gap [Finite J] {θ : Θ} {p' : J → ℝ} (hc : ContinuousOn (fun p ↦ E.cu p θ) M.A)
    (hW : E.W θ = {p'}) {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∃ p ∈ interior U ∩ interior M.A, ∀ j, E.cu p θ j = p j + η := by
  cases nonempty_fintype J
  -- away from the equilibrium, clearing prices differ from prices by a positive amount
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ p ∈ M.A \ interior U, m ≤ ‖E.cu p θ - p‖ := by
    have hK : IsCompact (M.A \ interior U) := M.isCompact_A.diff isOpen_interior
    rcases (M.A \ interior U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne
      ((hc.sub continuousOn_id).norm.mono sdiff_subset)
    refine ⟨‖E.cu p₀ θ - p₀‖, norm_pos_iff.2 fun h0 ↦ ?_, fun p hp ↦ hmin hp⟩
    have h1 : p₀ ∈ E.W θ := E.mem_W_iff.2 ⟨hp₀.1, sub_eq_zero.1 h0⟩
    rw [hW, mem_singleton_iff] at h1
    exact hp₀.2 (h1 ▸ mem_interior_iff_mem_nhds.2 hU)
  refine ⟨min m M.κ, lt_min hm M.κ_pos, fun η hη0 hη ↦ ?_⟩
  have hηm := hη.trans_le (min_le_left _ _)
  have hηκ := hη.trans_le (min_le_right _ _)
  obtain ⟨p, hpA, hfix⟩ := (hc.sub (continuousOn_const (c := fun _ : J ↦ η))
    ).exists_fixedPt_of_isConvex_isCompact M.isCompact_A M.convex_A ⟨_, M.k_mem_A⟩ (by
      intro p _ j
      have h1 : M.k j + M.κ ≤ E.cu p θ j := E.margin_le_c j _ θ
      have h2 : E.cu p θ j ≤ M.abar j := (E.cu_mem_A p θ j).2
      change M.k j ≤ E.cu p θ j - η ∧ E.cu p θ j - η ≤ M.abar j
      constructor <;> linarith)
  have hgap : ∀ j, E.cu p θ j = p j + η := fun j ↦ by
    have : E.cu p θ j - η = p j := congrFun hfix j
    linarith
  refine ⟨p, ⟨?_, ?_⟩, hgap⟩
  · by_contra hpU
    have h1 := hmK p ⟨hpA, hpU⟩
    have h2 : ‖E.cu p θ - p‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun j ↦ ?_
      rw [Pi.sub_apply, hgap j, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hη0]
    linarith
  · refine mem_interior.2 ⟨univ.pi fun j ↦ Ioo (M.k j) (M.abar j), fun q hq j ↦ ?_,
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo, fun j _ ↦ ?_⟩
    · exact ⟨(hq j (mem_univ j)).1.le, (hq j (mem_univ j)).2.le⟩
    · have h1 : M.k j + M.κ ≤ E.cu p θ j := E.margin_le_c j _ θ
      have h2 : E.cu p θ j ≤ M.abar j := (E.cu_mem_A p θ j).2
      have h3 := hgap j
      constructor <;> linarith

lemma IsRegularOrUnique.mem_W {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p') : p' ∈ E.W θ := by
  rcases h with h | h
  · exact h.1
  · rw [h.2]; exact mem_singleton _

/-- Every neighbourhood of an equilibrium that satisfies one of the two conditions contains a
nonempty open set of prices at which there is excess demand for every good and the gap between
clearing prices and prices is as small as we want compared with margins. -/
lemma IsRegularOrUnique.exists_small_gap {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') {r : ℝ} (hr : 0 < r) :
    ∃ O ⊆ U ∩ M.A, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, ∀ j,
      0 < E.Z j p θ ∧ E.cu p θ j - p j < r * (p j - M.k j) := by
  rcases h with ⟨hW, -, N, hN, hpN, hNA, ψ, hψ, hfix, hinv, hc⟩ | ⟨hc, hW⟩
  · have hU' : {p | ∀ j, ψ p j - p j < r * (p j - M.k j)} ∈ 𝓝 p' := by
      rw [show {p | ∀ j, ψ p j - p j < r * (p j - M.k j)} =
        ⋂ j, {p | ψ p j - p j < r * (p j - M.k j)} by ext; simp]
      refine (Filter.iInter_mem).2 fun j ↦ ?_
      have hψc : ContinuousAt ψ p' := (hψ.contDiffAt (hN.mem_nhds hpN)).continuousAt
      have h1 : ContinuousAt (fun p ↦ ψ p j) p' := continuousAt_pi.1 hψc j
      have h1' : ContinuousAt (fun p : J → ℝ ↦ p j) p' := (continuous_apply j).continuousAt
      have h2 : ContinuousAt (fun p : J → ℝ ↦ r * (p j - M.k j)) p' :=
        (h1'.sub continuousAt_const).const_mul r
      have h3 : M.k j + M.κ ≤ p' j := by rw [← hW.2 j]; exact E.margin_le_c _ _ _
      have h4 : ψ p' j - p' j < r * (p' j - M.k j) := by
        rw [hfix, sub_self]; exact mul_pos hr (by linarith [M.κ_pos])
      exact (h1.sub h1').eventually_lt h2 h4
    obtain ⟨O, hO, hOo, hOne, hlt⟩ := exists_open_lt hN hpN hψ hfix hinv (inter_mem hU hU')
    refine ⟨O, fun p hp ↦ ⟨(hO hp).1.1, hNA (hO hp).2⟩, hOo, hOne, fun p hp j ↦ ?_⟩
    have hcp : E.cu p θ = ψ p := hc p (hO hp).2 fun j ↦ (hlt p hp j).le
    rw [E.Z_pos_iff (hNA (hO hp).2), hcp]
    exact ⟨hlt p hp j, (hO hp).1.2 j⟩
  · obtain ⟨η₀, hη₀, hgap⟩ := exists_uniform_gap hc hW hU
    -- a gap `η` that is small compared with `r (κ - η)`
    set η := min (η₀ / 2) (min (M.κ / 2) (r * M.κ / 4)) with hη
    have hκ := M.κ_pos
    have hrκ := mul_pos hr hκ
    have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hη1 : η ≤ η₀ / 2 := min_le_left _ _
    have hη2 : η ≤ M.κ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ r * M.κ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨p, ⟨hpU, hpA⟩, hp⟩ := hgap η hη0 (by linarith)
    have hci : ContinuousOn (fun q ↦ E.cu q θ) (interior M.A) := hc.mono interior_subset
    have hci1 : ContinuousOn (fun q ↦ E.cu q θ - q) (interior M.A) := hci.sub continuousOn_id
    have hci2 : ContinuousOn (fun q j ↦ r * (q j - M.k j)) (interior M.A) :=
      Continuous.continuousOn (by fun_prop)
    have ho1 := isOpen_inter_forall_lt isOpen_interior continuousOn_id hci
    have ho2 := isOpen_inter_forall_lt isOpen_interior hci1 hci2
    refine ⟨interior U ∩ ((interior M.A ∩ {q | ∀ j, q j < E.cu q θ j}) ∩
      (interior M.A ∩ {q | ∀ j, (E.cu q θ - q) j < r * (q j - M.k j)})), ?_, ?_, ⟨p, ?_, ⟨hpA, ?_⟩,
      hpA, ?_⟩, ?_⟩
    · exact fun q hq ↦ ⟨interior_subset hq.1, interior_subset hq.2.1.1⟩
    · exact isOpen_interior.inter (ho1.inter ho2)
    · exact hpU
    · intro j; rw [hp j]; linarith
    · intro j
      have h1 : M.k j + M.κ ≤ E.cu p θ j := E.margin_le_c j _ θ
      have h2 : r * (M.κ / 2) ≤ r * (p j - M.k j) :=
        mul_le_mul_of_nonneg_left (by linarith [hp j]) hr.le
      rw [Pi.sub_apply, hp j, add_sub_cancel_left]
      linarith
    · intro q hq j
      exact ⟨(E.Z_pos_iff (interior_subset hq.2.1.1)).2 (hq.2.1.2 j), hq.2.2.2 j⟩

/-- **Theorem 1(ii).** Under either branch of `IsRegularOrUnique`, prices with strict excess
demand in all markets have interior points arbitrarily close to the equilibrium. -/
theorem IsRegularOrUnique.exists_excessDemand {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') :
    ∃ O ⊆ U ∩ M.A, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, ∀ j, 0 < E.Z j p θ := by
  obtain ⟨O, hO, hOo, hOne, hZ⟩ := h.exists_small_gap hU one_pos
  exact ⟨O, hO, hOo, hOne, fun p hp j ↦ (hZ p hp j).1⟩

omit [Fintype J] in
/-- The footnote to Corollary 1: the rules do not guarantee recovery of an equilibrium if,
arbitrarily close to it, prices can settle at another equilibrium at which there is no excess
supply. -/
theorem not_guaranteesRecovery_of_frequently {θ : Θ} {p' : J → ℝ}
    (h : ∀ U ∈ 𝓝 p', ∃ p ∈ U, p ≠ p' ∧ (∃ θ₀, E.CanSettle Φ θ₀ p) ∧ ∀ j, 0 ≤ E.Z j p θ) :
    ¬ E.GuaranteesRecovery Φ θ p' := by
  rintro ⟨hp', N, hN, -, hconv⟩
  obtain ⟨U, hU, hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨p, hpU, hne, ⟨θ₀, hpW, η, T, hs⟩, hZ⟩ := h U hU
  have h1 := hconv θ₀ p ⟨hpW, hUN ⟨hpU, hpW.1⟩⟩ η T hs
  have h2 : (fun t ↦ (E.asks Φ (switch η T θ) t).posted) =ᶠ[atTop] fun _ ↦ M.uni p := by
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (posted_eq_uni (stays_of_settled hpW hs hZ t ht)).2
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  exact hne (Market.uni_injOn hpW.1 hp'.1 h3.symm)

/-- **Corollary 1**. Let `p'` be an equilibrium of `θ` that satisfies one of the conditions of
Theorem 1(ii), and suppose that the equilibria attainable by settled paths form a dense subset of a
relative neighbourhood of `p'` in the feasible price set. Pricing rules based only on prices and
sales do not guarantee recovery, including when a price is at its upper bound. -/
theorem not_guaranteesRecovery_of_denseWithin [Nonempty J] {θ : Θ} {p' : J → ℝ}
    (h : E.IsRegularOrUnique θ p')
    (hdense : ∃ N₀ ∈ 𝓝[M.A] p', N₀ ⊆ closure {p | ∃ θ₀, E.CanSettle Φ θ₀ p}) :
    ¬ E.GuaranteesRecovery Φ θ p' := by
  obtain ⟨N₀, hN₀, hd⟩ := hdense
  obtain ⟨V, hV, hVN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN₀
  refine not_guaranteesRecovery_of_frequently fun U hU ↦ ?_
  obtain ⟨O, hO, hOo, ⟨p₀, hp₀⟩, hZ⟩ := h.exists_excessDemand (inter_mem hU hV)
  have hpN : p₀ ∈ N₀ := hVN ⟨(hO hp₀).1.2, (hO hp₀).2⟩
  obtain ⟨p, hpO, hset⟩ := mem_closure_iff.1 (hd hpN) O hOo hp₀
  refine ⟨p, (hO hpO).1.1, ?_, hset, fun j ↦ (hZ p hpO j).le⟩
  rintro rfl
  obtain ⟨j⟩ := ‹Nonempty J›
  exact absurd ((E.mem_W_iff_Z h.mem_W.1).1 h.mem_W j) (hZ p hpO j).ne'

/-- Corollary 1 also applies to density on an ambient neighbourhood. -/
theorem not_guaranteesRecovery [Nonempty J] {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    (hdense : ∃ N₀ ∈ 𝓝 p', N₀ ⊆ closure {p | ∃ θ₀, E.CanSettle Φ θ₀ p}) :
    ¬ E.GuaranteesRecovery Φ θ p' := by
  obtain ⟨N₀, hN₀, hd⟩ := hdense
  exact not_guaranteesRecovery_of_denseWithin h ⟨N₀, mem_nhdsWithin_of_mem_nhds hN₀, hd⟩

end Regular

end Economy

end PostedPrices
