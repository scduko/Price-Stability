/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.GrainOfTruth

/-!
# A continuum of goods

The paper supposes that there are finitely many goods, except in Section OA.7 of its Online
Appendix. Here, the set `J` of goods is arbitrary. It may be infinite, and in particular a
continuum, `J = [0,1]`. The constants `κ`, `b` and `B` are the same for all goods. The lengths `V_j`
of the intervals `A_j` may depend on the good.

For an uncountable product of nontrivial price spaces, singleton profiles need not be
measurable in the product σ-algebra. We use each seller's own market schedule, sales and
turnaway volume, together with a signal `sg j P θ`. The signal can convey, for instance,
schedules in countably many markets or an aggregate price index.

## Main results

* `Economy.nonempty_W_of_continuous`: a competitive equilibrium exists if every clearing price is a
  continuous function of all prices (in the product topology). This follows from the case of
  finitely many goods, since `A` is compact. See
  `CompetitiveEquilibriumStability.OnlineAppendix.PriceIndex` for clearing prices that depend on
  averages;
* `Economy.sum_Γat_le`: Theorem 3(ii) for a single good among arbitrarily many;
* `Economy.sum_lintegral_Γat_le_lintegral`, `Economy.sum_lintegral_Γat_le`: Theorem 3(ii) for a
  measure space of goods: the pricing error, added up over goods and time, is at most
  the surprise of all firms, added up with the weights `K_j`;
* `Economy.tendsto_Γat` and `Economy.tendsto_lintegral_Γat` give convergence of the pricing error
  for a single good and of its integral over goods when sellers' doubts tend to zero.
* `Economy.tendsto_W_of_Γat`: posted prices converge to the set of competitive equilibria in the
  product topology;
* `Economy.IsNashOver.tsum_lintegral_Γat_le_lintegral`, `Economy.IsNashOver.tsum_lintegral_Γat_le`,
  `Economy.IsNashOver.ae_tendsto_Γat`, `Economy.IsNashOver.tendsto_lintegral_Γat`: Corollary 2(iii)
  for a measure space of goods.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace PostedPrices

/-- Functions that go to zero almost everywhere and have an integrable bound have integrals that go
to zero. The functions do not have to be measurable, since `∫⁻` is the lower integral. -/
lemma tendsto_lintegral_zero_of_dominated {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ≥0∞} {C : α → ℝ≥0∞} (hC : ∫⁻ x, C x ∂ν ≠ ⊤) (hf : ∀ t x, f t x ≤ C x)
    (h : ∀ᵐ x ∂ν, Tendsto (fun t ↦ f t x) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫⁻ x, f t x ∂ν) atTop (𝓝 0) := by
  choose g hgm hgf hg using fun t ↦ exists_measurable_le_lintegral_eq ν (f t)
  simp only [hg]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂ν by simp]
  refine tendsto_lintegral_of_dominated_convergence C hgm
    (fun t ↦ Eventually.of_forall fun x ↦ (hgf t x).trans (hf t x)) hC ?_
  filter_upwards [h] with x hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ ↦ zero_le)
    fun t ↦ hgf t x

/-- Bounded functions that go to zero almost everywhere have integrals that go to zero. The
functions do not have to be measurable. -/
lemma tendsto_lintegral_zero_of_bounded {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : ℕ → α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hf : ∀ t x, f t x ≤ C)
    (h : ∀ᵐ x ∂ν, Tendsto (fun t ↦ f t x) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫⁻ x, f t x ∂ν) atTop (𝓝 0) :=
  tendsto_lintegral_zero_of_dominated (C := fun _ ↦ C)
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top hC (measure_ne_top _ _)) hf h

namespace Economy

variable {J : Type*} {M : Market J} {Θ : Type*} (E : Economy M Θ)

/-! ### Existence of an equilibrium -/

/-- **Existence with arbitrarily many goods.** If, for every good, the clearing price is a
continuous function of the uniform prices of all goods in the product topology, a competitive
equilibrium exists. -/
theorem nonempty_W_of_continuous (θ : Θ) (hc : ∀ j, ContinuousOn (fun p ↦ E.cu p θ j) M.A) :
    (E.W θ).Nonempty := by
  classical
  -- prices that clear the markets for finitely many goods
  let S : Finset J → Set (J → ℝ) := fun F ↦ {p | p ∈ M.A ∧ ∀ j ∈ F, E.cu p θ j = p j}
  have hSne : ∀ F, (S F).Nonempty := fun F ↦ by
    let e : (F → ℝ) → J → ℝ := fun x j ↦ if h : j ∈ F then x ⟨j, h⟩ else M.k j
    let K : Set (F → ℝ) := Icc (fun j ↦ M.k j) fun j ↦ M.abar j
    have he : ∀ x ∈ K, e x ∈ M.A := fun x hx j ↦ by
      by_cases h : j ∈ F
      · simp only [e, h, dite_true]; exact ⟨hx.1 ⟨j, h⟩, hx.2 ⟨j, h⟩⟩
      · simp only [e, h, dite_false]; exact (M.good j).k_mem
    have hecont : Continuous e := continuous_pi fun j ↦ by
      by_cases h : j ∈ F
      · simp only [e, h, dite_true]; exact continuous_apply _
      · simp only [e, h, dite_false]; exact continuous_const
    have hg : ContinuousOn (fun x (j : F) ↦ E.cu (e x) θ j) K :=
      continuousOn_pi.2 fun j ↦ (hc j).comp hecont.continuousOn he
    have hK1 : IsCompact K := isCompact_Icc
    have hK2 : Convex ℝ K := convex_Icc _ _
    have hK3 : (fun j : F ↦ M.k j) ∈ K :=
      ⟨le_rfl, fun j ↦ (M.good (j : J)).k_lt_abar.le⟩
    obtain ⟨x, hx, hfix⟩ := hg.exists_fixedPt_of_isConvex_isCompact hK1 hK2 ⟨_, hK3⟩
      fun x _ ↦ ⟨fun j ↦ (E.cu_mem_A _ θ j).1, fun j ↦ (E.cu_mem_A _ θ j).2⟩
    refine ⟨e x, he x hx, fun j hj ↦ ?_⟩
    have h1 := congrFun hfix ⟨j, hj⟩
    simp only [e, hj, dite_true] at h1 ⊢
    exact h1
  have hSclosed : ∀ F, IsClosed (S F) := fun F ↦ by
    have : S F = M.A ∩ ⋂ j ∈ F, {p | p ∈ M.A ∧ E.cu p θ j = p j} := by
      ext p
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h ↦ ⟨h.1, fun j hj ↦ ⟨h.1, h.2 j hj⟩⟩, fun h ↦ ⟨h.1, fun j hj ↦ (h.2 j hj).2⟩⟩
    rw [this]
    refine M.isCompact_A.isClosed.inter (isClosed_biInter fun j _ ↦ ?_)
    have h1 : ContinuousOn (fun p ↦ E.cu p θ j - p j) M.A :=
      (hc j).sub (continuous_apply j).continuousOn
    have h2 :=
      h1.preimage_isClosed_of_isClosed M.isCompact_A.isClosed (isClosed_singleton (x := (0 : ℝ)))
    convert h2 using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]
  have hdir : Directed (· ⊇ ·) S := fun F F' ↦ ⟨F ∪ F',
    fun p hp ↦ ⟨hp.1, fun j hj ↦ hp.2 j (Finset.mem_union_left _ hj)⟩,
    fun p hp ↦ ⟨hp.1, fun j hj ↦ hp.2 j (Finset.mem_union_right _ hj)⟩⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hSne
    (fun F ↦ M.isCompact_A.of_isClosed_subset (hSclosed F) fun p hp ↦ hp.1) hSclosed
  have hp' := mem_iInter.1 hp
  exact ⟨p, (hp' ∅).1, fun j ↦ (hp' {j}).2 j (Finset.mem_singleton_self j)⟩

/-! ### Convergence for individual goods -/

/-- If clearing prices are continuous in the product topology and the pricing error goes
to zero for every good, then posted prices converge to the set of competitive equilibria in the
product topology. -/
theorem tendsto_W_of_Γat {θ : Θ} (h : E.ContinuousClearing θ) {P : ℕ → M.Posted}
    (hP : ∀ j, Tendsto (fun t ↦ E.Γat j (P t) θ) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝ˢ (M.uni '' E.W θ)) := by
  intro U hU
  obtain ⟨O, hO, hWO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU
  change ∀ᶠ t in atTop, P t ∈ U
  by_contra hcon
  have hfreq : ∃ᶠ t in atTop, P t ∈ Oᶜ := fun h1 ↦ hcon (h1.mono fun t ht ↦ hOU (by
    by_contra h2; exact ht h2))
  obtain ⟨P₀, hP₀, hclus⟩ := hO.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently hfreq
  refine hP₀ (hWO ((E.Γat_eq_zero_iff P₀ θ).1 fun j ↦ ?_))
  have h1 : MapClusterPt (E.Γat j P₀ θ) atTop fun t ↦ E.Γat j (P t) θ :=
    hclus.continuousAt_comp (f := fun P ↦ E.Γat j P θ) (E.continuous_Γat h j).continuousAt
  have : NeBot (𝓝 (E.Γat j P₀ θ) ⊓ 𝓝 0) := NeBot.mono h1 (inf_le_inf_left _ (hP j))
  exact eq_of_nhds_neBot this

/-- If there is a single competitive equilibrium, posted prices converge to it. -/
theorem tendsto_uni_of_Γat {θ : Θ} (h : E.ContinuousClearing θ) {P : ℕ → M.Posted}
    (hP : ∀ j, Tendsto (fun t ↦ E.Γat j (P t) θ) atTop (𝓝 0)) {p : J → ℝ} (hW : E.W θ = {p}) :
    Tendsto P atTop (𝓝 (M.uni p)) := by
  have := E.tendsto_W_of_Γat h hP
  rwa [hW, image_singleton, nhdsSet_singleton] at this

/-! ### What firms see -/

/-- The market for a single good. -/
def _root_.PostedPrices.Market.single (M : Market J) (j : J) : Market Unit where
  k _ := M.k j
  abar _ := M.abar j
  κ := M.κ
  b := M.b
  B := M.B
  k_nonneg _ := M.k_nonneg j
  κ_pos := M.κ_pos
  b_pos := M.b_pos
  b_le_B := M.b_le_B
  le_abar _ := M.le_abar j

/-- The economy with a single good `j`. Everything that happens in other markets is part of the
state. -/
def single (j : J) : Economy (M.single j) (M.Posted × Θ) where
  v _ _ s := E.v j s.1 s.2

variable {X : J → Type*} [∀ j, MeasurableSpace (X j)]

/-- A seller in market `j` observes that market's schedule, its own sales, the volume of
turnaways at its ask and a signal. -/
abbrev _root_.PostedPrices.Market.viewAt (M : Market J) (j : J) (X : Type*) [MeasurableSpace X] :
    View (M.good j) (ℕ → (M.single j).Cond () X) ((M.single j).Obs X (ℝ × ℝ)) :=
  (M.single j).view ownC measurable_ownC ()

/-- The actual market conditions for good `j`. -/
def truthAt (sg : ∀ j, M.Posted → Θ → X j) (a : ℕ → M.Asks) (θ : ℕ → Θ) (j : J) :
    ℕ → (M.single j).Cond () (X j) :=
  fun t ↦ (fun _ ↦ (a t j).posted, E.v j (a t).posted (θ t), sg j (a t).posted (θ t))

/-- The firms of good `j` follow their pricing rules. -/
def FollowsAt (sg : ∀ j, M.Posted → Θ → X j)
    (φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))) (a : ℕ → M.Asks)
    (θ : ℕ → Θ) (j : J) : Prop :=
  ∀ t, ∀ᵐ i : Firm, a t j i = φ j i ((M.viewAt j (X j)).hist (φ j i) (E.truthAt sg a θ j) t)

variable {E} [∀ j, MeasurableSingletonClass (X j)] {sg : ∀ j, M.Posted → Θ → X j}
  {φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ))} {a : ℕ → M.Asks}
  {θ : ℕ → Θ} {β : ℝ}

omit [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)] in
lemma Γ_single (E : Economy M Θ) (j : J) (a : M.Asks) (θ : Θ) :
    (E.single j).Γ (fun _ ↦ (a j).posted) (a.posted, θ) = E.Γat j a.posted θ := by
  unfold Γ; rw [Finset.univ_unique, Finset.sum_singleton]; rfl

omit [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)] in
lemma V_single (M : Market J) (j : J) : (M.single j).V = (M.good j).V := by
  unfold Market.V; rw [ciSup_unique]; rfl

/-- **Theorem 3(ii) for one good among arbitrarily many.** The pricing error of good
`j`, added up over time, is at most a constant times the surprise of the firms of good `j`. -/
theorem sum_Γat_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {j : J}
    {Q : Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ i, IsProbabilityMeasure (Q i)]
    (hfol : E.FollowsAt sg φ a θ j) (hopt : ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q i) β (φ j i))
    (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ≤
      ENNReal.ofReal ((M.single j).K β) *
        ∫⁻ i, (M.viewAt j (X j)).surprise (Q i) (φ j i) (E.truthAt sg a θ j) T := by
  have h := sum_Γ_le (E := E.single j) (X := fun _ ↦ X j) (sig := fun _ _ s ↦ sg j s.1 s.2)
    (φ := fun _ ↦ φ j) (Q := fun _ ↦ Q) (a := fun t _ ↦ a t j) (θ := fun t ↦ ((a t).posted, θ t))
    hβ0 hβ1 (fun t _ ↦ hfol t) (fun _ ↦ hopt) T
  rw [Finset.univ_unique, Finset.sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ (E.Γ_single j (a t) (θ t)).symm)

/-- **Convergence for one good among arbitrarily many**, if the firms of good `j` end up sure of
what they will see. Nothing is supposed about the firms of other goods. -/
theorem tendsto_Γat (hβ0 : 0 ≤ β) (hβ1 : β < 1) {j : J}
    {Q : Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ i, IsProbabilityMeasure (Q i)]
    (hfol : E.FollowsAt sg φ a θ j) (hopt : ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q i) β (φ j i))
    (hfore : ∀ᵐ i, (M.viewAt j (X j)).Foresees (Q i) (φ j i) (E.truthAt sg a θ j)) :
    Tendsto (fun t ↦ E.Γat j (a t).posted (θ t)) atTop (𝓝 0) := by
  have h := tendsto_Γ_of_foresees (E := E.single j) (X := fun _ ↦ X j)
    (sig := fun _ _ s ↦ sg j s.1 s.2)
    (φ := fun _ ↦ φ j) (Q := fun _ ↦ Q) (a := fun t _ ↦ a t j) (θ := fun t ↦ ((a t).posted, θ t))
    hβ0 hβ1 (fun t _ ↦ hfol t) (fun _ ↦ hopt) (fun _ ↦ hfore)
  exact h.congr fun t ↦ E.Γ_single j (a t) (θ t)

/-! ### A measure space of goods -/

section MeasureSpace

variable [MeasurableSpace J] {ν : Measure J}
  {Q : ∀ j, Firm → Measure (ℕ → (M.single j).Cond () (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- The constant `V / (1-β) · max {B/b, (V+B)/κ}`, where `V` is a bound for all `V_j`. -/
def _root_.PostedPrices.Market.Kbar (M : Market J) (β V : ℝ) : ℝ :=
  V / (1 - β) * max (M.B / M.b) ((V + M.B) / M.κ)

omit [MeasurableSpace J] in
lemma K_single_le (hβ1 : β < 1) {V : ℝ} {j : J} (hV : (M.good j).V ≤ V) :
    (M.single j).K β ≤ M.Kbar β V := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  unfold Market.K Market.Kbar Market.C
  rw [V_single]
  have h0 := (M.good j).V_pos
  refine mul_le_mul (div_le_div_of_nonneg_right hV hβ.le) (max_le_max le_rfl
    (div_le_div_of_nonneg_right (add_le_add_left hV _) M.κ_pos.le))
    (le_max_of_le_left (div_nonneg M.B_pos.le M.b_pos.le)) (div_nonneg (h0.le.trans hV) hβ.le)

/-- **Theorem 3(ii) for a continuum of goods**, the per-good bound of OA.7.2 integrated over
goods. Let `ν` be a measure on the set of goods. The pricing error,
added up over all goods and periods, is at most the surprise of firms, added up over all goods with
the weights `K_j = V_j / (1 - β) · max {B / b, (V_j + B) / κ}`. The bound also holds if the
right-hand side is infinite. -/
theorem sum_lintegral_Γat_le_lintegral (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν ≤
      ∫⁻ j, ENNReal.ofReal ((M.single j).K β) *
        (∫⁻ i, (M.viewAt j (X j)).surprise (Q j i) (φ j i) (E.truthAt sg a θ j) T) ∂ν := by
  have h1 : ∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν ≤
      ∫⁻ j, ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γat j (a t).posted (θ t)) ∂ν := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans ((le_lintegral_add _ _).trans (lintegral_mono fun j ↦ ?_))
      rw [Finset.sum_range_succ, ENNReal.ofReal_add (Finset.sum_nonneg fun t _ ↦ E.Γat_nonneg _ _ _)
        (E.Γat_nonneg _ _ _)]
  refine h1.trans (lintegral_mono_ae ?_)
  filter_upwards [hfol, hopt] with j h2 h3
  exact sum_Γat_le hβ0 hβ1 h2 h3 T

/-- **Theorem 3(ii) for a continuum of goods with bounded price ranges.** Let all `V_j` be at most
`V`. The pricing error, added up over all goods and periods, is at most a constant times
the surprise of firms, added up over all goods. -/
theorem sum_lintegral_Γat_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ} (hV : ∀ j, (M.good j).V ≤ V)
    (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν ≤
      ENNReal.ofReal (M.Kbar β V) *
        ∫⁻ j, (∫⁻ i, (M.viewAt j (X j)).surprise (Q j i) (φ j i) (E.truthAt sg a θ j) T) ∂ν := by
  refine (sum_lintegral_Γat_le_lintegral hβ0 hβ1 hfol hopt T).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun j ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (K_single_le hβ1 (hV j))) _

/-- **Corollary 2(i) for a continuum of goods.** Suppose the lengths `V_j` of the price ranges are
integrable. If almost every seller of almost every good prices optimally and its doubt tends to
zero, aggregate pricing error tends to zero. -/
theorem tendsto_lintegral_Γat_of_integrable (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤) (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).Foresees (Q j i) (φ j i) (E.truthAt sg a θ j)) :
    Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν) atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_dominated hV
    (fun t j ↦ ENNReal.ofReal_le_ofReal (E.Γat_le j _ _)) ?_
  filter_upwards [hfol, hopt, hfore] with j h1 h2 h3
  have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_Γat hβ0 hβ1 h1 h2 h3)
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using this

omit [∀ j i, IsProbabilityMeasure (Q j i)] in
/-- If the lengths `V_j` are at most `V` and `ν` is finite, they are integrable. -/
lemma lintegral_V_ne_top [IsFiniteMeasure ν] {V : ℝ} (hV : ∀ j, (M.good j).V ≤ V) :
    ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤ := by
  refine ((lintegral_mono fun j ↦ ENNReal.ofReal_le_ofReal (hV j)).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **Corollary 2(i) with bounded price ranges.** Suppose the measure of goods is finite and the
lengths of the price ranges are uniformly bounded. If almost every seller of almost every good
prices optimally and its doubt tends to zero, aggregate pricing error tends to zero. -/
theorem tendsto_lintegral_Γat [IsFiniteMeasure ν] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ}
    (hV : ∀ j, (M.good j).V ≤ V) (hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ a θ j)
    (hopt : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (Q j i) β (φ j i))
    (hfore : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).Foresees (Q j i) (φ j i) (E.truthAt sg a θ j)) :
    Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal (E.Γat j (a t).posted (θ t)) ∂ν) atTop (𝓝 0) := by
  exact tendsto_lintegral_Γat_of_integrable hβ0 hβ1 (lintegral_V_ne_top hV) hfol hopt hfore

variable [MeasurableSpace Θ]

/-- The belief of a firm of good `j` in a Nash equilibrium: the distribution of the market
conditions for its good if economies are drawn from `Λ` and asks are `a`. -/
def beliefAt (E : Economy M Θ) (sg : ∀ j, M.Posted → Θ → X j) (Λ : Measure (ℕ → Θ))
    (a : (ℕ → Θ) → ℕ → M.Asks) (j : J) : Measure (ℕ → (M.single j).Cond () (X j)) :=
  Λ.map fun θ ↦ E.truthAt sg (a θ) θ j

/-- A **Nash equilibrium with a measure space of goods**, for a common prior `Λ` on sequences of
economies: almost all firms of almost all goods follow pricing rules that are optimal for their
beliefs. -/
structure IsNashOver (E : Economy M Θ) (ν : Measure J) (sg : ∀ j, M.Posted → Θ → X j)
    (Λ : Measure (ℕ → Θ)) (β : ℝ)
    (φ : ∀ j, Firm → PricingRule (M.good j) ((M.single j).Obs (X j) (ℝ × ℝ)))
    (a : (ℕ → Θ) → ℕ → M.Asks) : Prop where
  /-- Market conditions are random variables. -/
  aemeasurable : ∀ j, AEMeasurable (fun θ ↦ E.truthAt sg (a θ) θ j) Λ
  /-- Asks are those that the pricing rules prescribe. -/
  follows : ∀ᵐ θ ∂Λ, ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j
  /-- Pricing rules are optimal. -/
  optimal : ∀ᵐ j ∂ν, ∀ᵐ i, (M.viewAt j (X j)).IsOptimal (E.beliefAt sg Λ a j) β (φ j i)

omit [∀ (j : J), MeasurableSingletonClass (X j)] in
/-- In a Nash equilibrium, the surprise of the firms of good `j` in a sequence of economies `θ` with
a positive probability is at most `ln (1/Λ(θ))`. -/
lemma IsNashOver.lintegral_surprise_le {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (h : E.IsNashOver ν sg Λ β φ a) {θ : ℕ → Θ} (hθ : Λ {θ} ≠ 0)
    (j : J) (T : ℕ) :
    ∫⁻ i, (M.viewAt j (X j)).surprise (E.beliefAt sg Λ a j) (φ j i) (E.truthAt sg (a θ) θ j) T ≤
      ENNReal.ofReal (Real.log (1 / Λ.real {θ})) := by
  have : IsProbabilityMeasure (E.beliefAt sg Λ a j) :=
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance
  have h1 : Λ.real {θ} ≤ (E.beliefAt sg Λ a j).real {E.truthAt sg (a θ) θ j} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact (measure_mono fun θ' hθ' ↦ by rw [mem_singleton_iff.1 hθ']; rfl).trans
      (Measure.le_map_apply (h.aemeasurable j) _)
  calc _ ≤ ∫⁻ _ : Firm, ENNReal.ofReal (Real.log (1 / Λ.real {θ})) := lintegral_mono fun i ↦
        View.surprise_le_log _ (ENNReal.toReal_pos hθ (measure_ne_top _ _)) h1 T
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Corollary 2(iii) for a continuum of goods**, as applied in OA.7.2. In a Nash equilibrium, in
every sequence of economies `θ` that has a positive probability,
the pricing error, added up over all goods and periods, is at most
`ln (1/Λ(θ)) ∫ K_j dν(j)`. -/
theorem IsNashOver.tsum_lintegral_Γat_le_lintegral {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsNashOver ν sg Λ β φ a) {θ : ℕ → Θ} (hθ : Λ {θ} ≠ 0) :
    ∑' t, ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν ≤
      ENNReal.ofReal (Real.log (1 / Λ.real {θ})) * ∫⁻ j, ENNReal.ofReal ((M.single j).K β) ∂ν := by
  have : ∀ j, IsProbabilityMeasure (E.beliefAt sg Λ a j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance
  have hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j := of_ae_of_singleton h.follows hθ
  refine ENNReal.tsum_le_of_sum_range_le fun T ↦ ?_
  refine (sum_lintegral_Γat_le_lintegral (Q := fun j _ ↦ E.beliefAt sg Λ a j) hβ0 hβ1 hfol h.optimal
    T).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun j ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_left (h.lintegral_surprise_le hθ j T) _

/-- In a Nash equilibrium, in every sequence of economies that has a positive probability, the
pricing error of almost every good goes to zero. Nothing is supposed about the integrals of `V_j`
and `K_j`. -/
theorem IsNashOver.ae_tendsto_Γat {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : E.IsNashOver ν sg Λ β φ a) {θ : ℕ → Θ} (hθ : Λ {θ} ≠ 0) :
    ∀ᵐ j ∂ν, Tendsto (fun t ↦ E.Γat j (a θ t).posted (θ t)) atTop (𝓝 0) := by
  have : ∀ j, IsProbabilityMeasure (E.beliefAt sg Λ a j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable j)).2 inferInstance
  have hfol : ∀ᵐ j ∂ν, E.FollowsAt sg φ (a θ) θ j := of_ae_of_singleton h.follows hθ
  filter_upwards [hfol, h.optimal] with j h1 h2
  set C : ℝ≥0∞ :=
    ENNReal.ofReal ((M.single j).K β) * ENNReal.ofReal (Real.log (1 / Λ.real {θ})) with hC
  have hC' : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h3 : ∀ T, ∑ t ∈ Finset.range T, E.Γat j (a θ t).posted (θ t) ≤ C.toReal := fun T ↦ by
    refine (ENNReal.ofReal_le_iff_le_toReal hC').1 ?_
    exact (sum_Γat_le (Q := fun _ ↦ E.beliefAt sg Λ a j) hβ0 hβ1 h1 h2 T).trans
      (mul_le_mul_right (h.lintegral_surprise_le hθ j T) _)
  exact (summable_of_sum_range_le (fun t ↦ E.Γat_nonneg j _ _) h3).tendsto_atTop_zero

/-- In a Nash equilibrium with integrable price range lengths `V_j`, aggregate pricing error tends
to zero along every path with positive probability. -/
theorem IsNashOver.tendsto_lintegral_Γat {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hV : ∫⁻ j, ENNReal.ofReal (M.good j).V ∂ν ≠ ⊤)
    (h : E.IsNashOver ν sg Λ β φ a) {θ : ℕ → Θ} (hθ : Λ {θ} ≠ 0) :
    Tendsto (fun t ↦ ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν) atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_dominated hV
    (fun t j ↦ ENNReal.ofReal_le_ofReal (E.Γat_le j _ _)) ?_
  filter_upwards [h.ae_tendsto_Γat hβ0 hβ1 hθ] with j h1
  have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using this

/-- **Corollary 2(iii) for a continuum of goods with bounded price ranges.** In a Nash equilibrium,
in every sequence of economies `θ` that has a positive probability, the pricing error,
added up over all goods and periods, is at most a constant times `ν(J) ln (1/Λ(θ))`. -/
theorem IsNashOver.tsum_lintegral_Γat_le {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {a : (ℕ → Θ) → ℕ → M.Asks} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {V : ℝ} (hV : ∀ j, (M.good j).V ≤ V)
    (h : E.IsNashOver ν sg Λ β φ a) {θ : ℕ → Θ} (hθ : Λ {θ} ≠ 0) :
    ∑' t, ∫⁻ j, ENNReal.ofReal (E.Γat j (a θ t).posted (θ t)) ∂ν ≤
      ENNReal.ofReal (M.Kbar β V) * (ENNReal.ofReal (Real.log (1 / Λ.real {θ})) * ν univ) := by
  refine (h.tsum_lintegral_Γat_le_lintegral hβ0 hβ1 hθ).trans ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (M.Kbar β V)), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const]
  exact lintegral_mono fun j ↦ ENNReal.ofReal_le_ofReal (K_single_le hβ1 (hV j))

end MeasureSpace

end Economy

end PostedPrices
