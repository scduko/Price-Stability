/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Boxes
public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import CompetitiveEquilibriumStability.DiffusePriors.Posterior
public import CompetitiveEquilibriumStability.Existence.Unnoticed
public import CompetitiveEquilibriumStability.Learning.FiniteSupport
public import CompetitiveEquilibriumStability.Learning.Path
public import CompetitiveEquilibriumStability.Recovery.HiddenDemand
public import CompetitiveEquilibriumStability.Reports.Bit
public import CompetitiveEquilibriumStability.Reports.SafeIncrease
public import CompetitiveEquilibriumStability.Textbook.Scarf
public import PostedPrices.Equilibrium.GrainOfTruth

/-!
# Numbered results of the main text

The statements follow the main text in paper order. They use the subject modules listed above.
For example, `theorem3_i` and `theorem3_ii` state the individual and market bounds of Theorem 3.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open PostedPrices PostedPrices.Economy

@[expose] public noncomputable section

namespace CompetitiveEquilibriumStability.MainResults

/-! ### Section 2: a competitive equilibrium -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}

/-- **Lemma 1(i).** Unsold stock bounds the gap between marginal value and the clearing price on
both sides. -/
theorem lemma1_i_unsold (P : M.Posted) (θ : Θ) (j : J) :
    E.c j P θ ≤ E.m j P θ ∧ E.m j P θ ≤ M.abar j ∧
      M.b * (1 - E.x j P θ) ≤ E.m j P θ - E.c j P θ ∧
      E.m j P θ - E.c j P θ ≤ M.B * (1 - E.x j P θ) :=
  ⟨clearing_le_marginalValue (P j) (E.v j P θ), marginalValue_le_abar (P j) (E.v j P θ),
    le_marginalValue_sub_clearing (P j) (E.v j P θ),
    marginalValue_sub_clearing_le (P j) (E.v j P θ)⟩

/-- **Lemma 1(i)**: sales lie between the amounts on offer below and up to the marginal value, so
that the share `ρ_j` is well defined. -/
theorem lemma1_i_supply (a : M.Asks) (θ : Θ) (j : J) :
    volume.real {i : Firm | a j i < E.m j a.posted θ} ≤ E.x j a.posted θ ∧
      E.x j a.posted θ ≤ volume.real {i : Firm | a j i ≤ E.m j a.posted θ} ∧
      tieShare (a.posted j) (E.v j a.posted θ) ∈ Icc (0 : ℝ) 1 :=
  ⟨((a j).supplyBelow_posted _).symm.trans_le (supplyBelow_marginalValue_le _ _),
    (sales_le_supply_marginalValue _ _).trans_eq ((a j).supply_posted _), tieShare_mem _ _⟩

/-- **Lemma 1(ii)**: a firm turns customers away if and only if it asks less than the marginal
value. -/
theorem lemma1_ii (P : M.Posted) (θ : Θ) (j : J) {y : ℝ} (hy : y ∈ (M.good j).A) :
    0 < E.q j y P θ ↔ y < E.m j P θ :=
  turnedAway_pos_iff _ _ hy

/-- **Lemma 1(iii)**: what a firm sells and turns away at uniform prices. -/
theorem lemma1_iii {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) (j : J) :
    E.σ j (p j) (M.uni p) θ = 1 + min (E.Z j p θ) 0 ∧
      E.q j (p j) (M.uni p) θ = max (E.Z j p θ) 0 :=
  E.uniform_outcome hp θ j

/-- **Lemma 1(iv).** Competitive schedules are characterised by full sales and zero turnaways
almost everywhere in each market. -/
theorem lemma1_iv (a : ∀ j, AskProfile (M.good j)) (θ : Θ) :
    (∀ j, ∀ᵐ i : Firm, E.σ j (a j i) (fun j ↦ (a j).posted) θ = 1 ∧
      E.q j (a j i) (fun j ↦ (a j).posted) θ = 0) ↔
      (fun j ↦ (a j).posted) ∈ M.uni '' E.W θ :=
  E.clears_iff a θ

end

/-! ### Section 3: rules that use prices and sales -/

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
variable {Φ : RuleProfile M}

omit [Fintype J] in
/-- **Theorem 1(i)**: without excess supply, prices stay where they have settled. -/
theorem theorem1_i {η : ℕ → Θ} {T : ℕ} {θ₀ θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ₀)
    (hs : E.Settled Φ η T θ₀ p) (hZ : ∀ j, 0 ≤ E.Z j p θ) :
    ∀ t ≥ T, ∀ j i, E.asks Φ (switch η T θ) t j i = p j :=
  stays_of_settled hp hs hZ

/-- **Theorem 1(ii)**: close to the equilibrium there are prices with excess demand for every
good. -/
theorem theorem1_ii {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') :
    ∃ O ⊆ U ∩ M.A, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, ∀ j, 0 < E.Z j p θ :=
  IsRegularOrUnique.exists_excessDemand h hU

/-- **Corollary 1**: sales-based pricing rules can fail to recover a competitive price. -/
theorem corollary1 [Nonempty J] {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    (hdense : ∃ N₀ ∈ 𝓝[M.A] p', N₀ ⊆ closure {p | ∃ θ₀, E.CanSettle Φ θ₀ p}) :
    ¬ E.GuaranteesRecovery Φ θ p' :=
  not_guaranteesRecovery_of_denseWithin h hdense

/-- **Theorem 2(iii).** Nearby prices can satisfy both the incentive inequalities and strict
shortages. A Nash interpretation also needs an old economy clearing at the chosen prices. -/
theorem theorem2_iii {θ : Θ} {p' : J → ℝ} (h : E.IsRegularOrUnique θ p')
    (hβ1 : β < 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {U : Set (J → ℝ)} (hU : U ∈ 𝓝 p') :
    ∃ O ⊆ U ∩ M.A, IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, E.Rest β ε p θ ∧ ∀ j, 0 < E.Z j p θ :=
  IsRegularOrUnique.exists_rest h hβ1 hε hU

end

/-! ### Section 3: what a deviation can gain -/

section

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  [MeasurableSingletonClass Obs] {V : View g Ω Obs} {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {φ : PricingRule g Obs}

/-- **Lemma 2**: if a firm expects the observation `o` with the probability `1 - e`, no other ask
raises its expected current profit by more than `β V e / (1 - β)`. -/
theorem lemma2 (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ) {h : List (ℝ × Obs)}
    (hh : μ (V.event φ h) ≠ 0) (o : Obs) {e : ℝ}
    (he : (μ[|V.event φ h]).real {ω | V.see h.length (φ h) ω = o} = 1 - e) {z : ℝ} (hz : z ∈ g.A) :
    ∫ ω, (z - g.k) * V.sold h.length z ω ∂(μ[|V.event φ h]) ≤
      ∫ ω, (φ h - g.k) * V.sold h.length (φ h) ω ∂(μ[|V.event φ h]) +
        β * g.V / (1 - β) * e := by
  simpa using View.deviation hβ0 hβ1 hφ.isNearOptimal hh o he hz

/-- **Lemma 3**: a firm that is left with unsold goods cannot have been certain of what it saw. -/
theorem lemma3
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : V.IsOptimal μ β φ) (hS : V.SeesSales) {ω₀ : Ω} {t : ℕ}
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) :
    g.κ * (1 - V.sold t (φ (V.hist φ ω₀ t)) ω₀) ≤ g.V / (1 - β) * V.doubt μ φ ω₀ t := by
  simpa using View.unsold hβ0 hβ1 hφ.isNearOptimal hS le_rfl hh

end

/-! ### Section 3: optimal rules if firms see their sales -/

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
variable {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
  [∀ j, MeasurableSingletonClass (X j)] [MeasurableSingletonClass Y]
  {own : ℝ × ℝ → Y} {hown : Measurable own} {sig : ∀ j, M.Asks → Θ → X j}
  {a : ℕ → M.Asks} {θ : ℕ → Θ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

/-- **Theorem 2(i)**: surprise bounds the amount of unsold goods. -/
theorem theorem2_i_unsold (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : ∀ j, (M.view (X := X j) own hown j).SeesSales)
    (hfol : E.Follows own hown sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∑ j, (1 - E.x j (a t).posted (θ t))) ≤
      ENNReal.ofReal (M.V / ((1 - β) * M.κ)) *
        ∑ j, ∫⁻ i, (M.view own hown j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T :=
  sum_unsold_le hβ0 hβ1 hS hfol hopt T

/-- **Theorem 2(i)**: the amounts by which asks exceed clearing prices. -/
theorem theorem2_i_high_asks (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hS : ∀ j, (M.view (X := X j) own hown j).SeesSales)
    (hfol : E.Follows own hown sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, ∑ j,
        ∫ i : Firm, max (a t j i - E.c j (a t).posted (θ t)) 0) ≤
      ENNReal.ofReal (M.V + M.B) * (ENNReal.ofReal (M.V / ((1 - β) * M.κ)) *
        ∑ j, ∫⁻ i, (M.view own hown j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T) :=
  sum_highAsks_le hβ0 hβ1 hS hfol hopt T

end

/-! ### Section 3: shortages in a Nash equilibrium -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}

/-- **Theorem 2(ii)**: when firms stay at prices with a shortage. -/
theorem theorem2_ii [Finite J] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {θ₀ θ : Θ} {p : J → ℝ} (hpW : p ∈ E.W θ₀)
    (hZ : ∀ j, 0 ≤ E.Z j p θ) {F : Filter Firm} [F.NeBot] :
    E.IsNashAlong F ownS measurable_ownS noSignal
      (twoPoint ε (fun _ ↦ θ) (fun _ ↦ θ₀)) β (constRules p hpW.1)
      (fun _ _ ↦ M.constAsks p hpW.1) ↔ E.Rest β ε p θ :=
  isNash_const_iff hβ0 hβ1 hε hpW hZ

end

/-! ### Section 4.1: price increases that a firm knows to be safe -/

section

variable {g : Good}

/-- **Lemma 4**: how the largest safe increase `L(y)` is related to the error `m - y`. -/
theorem lemma4 {y : ℝ} (hy : y ∈ g.A) (P : PostedPrice g) (v : DemandCurve g) :
    g.b / g.B * max (marginalValue P v - y) 0 ≤ safeIncrease y P v ∧
      safeIncrease y P v ≤ max (marginalValue P v - y) 0 ∧
      ∀ r, 0 < r → r < safeIncrease y P v → share (y + r) P v = 1 :=
  ⟨mul_sub_le_safeIncrease hy, safeIncrease_le hy, fun _ ↦ share_add_eq_one hy⟩

/-- **Lemma 5.** For a seller that sells out, the probability assigned to other reports bounds
the gap below marginal value. -/
theorem lemma5
    {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs] [MeasurableSingletonClass Obs]
    {V : View g Ω Obs} {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : PricingRule g Obs}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hφ : V.IsOptimal μ β φ) (hP : V.SeesPrices) (hQ : V.SeesAway) {ω₀ : Ω} {t : ℕ}
    (hh : μ (V.event φ (V.hist φ ω₀ t)) ≠ 0) (hs : V.sold t (φ (V.hist φ ω₀ t)) ω₀ = 1) :
    0 ≤ V.marginal t ω₀ - φ (V.hist φ ω₀ t) ∧
      V.marginal t ω₀ - φ (V.hist φ ω₀ t) ≤
        g.B / g.b * (g.V / (1 - β) * V.doubt μ φ ω₀ t) := by
  simpa using View.turned hβ0 hβ1 hφ.isNearOptimal hP hQ le_rfl hh hs

end

/-! ### Section 4: firms observe turnaway volumes -/

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
variable {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {a : ℕ → M.Asks} {θ : ℕ → Θ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

omit [Fintype J] in
/-- **Theorem 3(i)**: surprise bounds the errors of a single firm, whatever the other firms do. -/
theorem theorem3_i [Finite J]
    {j : J} {i : Firm} {φ : PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    {Q : Measure (ℕ → M.Cond j (X j))} [IsProbabilityMeasure Q] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hi : ∀ t, a t j i =
      φ ((M.view ownC measurable_ownC j).hist φ (E.truth j (sig j) a θ) t))
    (hopt : (M.view ownC measurable_ownC j).IsOptimal Q β φ) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, |a t j i - E.m j (a t).posted (θ t)|) ≤
      ENNReal.ofReal (M.V / (1 - β) * max (M.B / M.b) (M.V / M.κ)) *
        (M.view ownC measurable_ownC j).surprise Q φ (E.truth j (sig j) a θ) T := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hV := M.V_le j
  have hκ := M.κ_pos
  simp only [hi]
  refine (View.sum_abs_ask_sub_le hβ0 hβ1 hopt Market.view_ownC_seesSales Market.view_seesPrices
    Market.view_ownC_seesAway _ T).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul (div_le_div_of_nonneg_right hV hβ.le)
    (max_le_max le_rfl (div_le_div_of_nonneg_right hV hκ.le))
    (le_max_of_le_left (div_pos M.B_pos M.b_pos).le) (div_nonneg M.V_nonneg hβ.le)

/-- **Theorem 3(ii)**: surprise bounds the pricing error. -/
theorem theorem3_ii (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range T, E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i,
        (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i) (E.truth j (sig j) a θ) T :=
  sum_Γ_le hβ0 hβ1 hfol hopt T

omit [Fintype J] in
/-- **The probability `π_i`** in Corollary 2(i), which a firm gives to its entire history: it is the
probability of the states that the firm never tells apart from the truth, and the limit of the
probabilities that it gives to what it has seen before period `T`. -/
theorem corollary2_i_history_probability [Finite J]
    {j : J} {φ : PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    {Q : Measure (ℕ → M.Cond j (X j))} [IsProbabilityMeasure Q] (ω : ℕ → M.Cond j (X j)) :
    Tendsto (fun T ↦ Q ((M.view ownC measurable_ownC j).event φ
        ((M.view ownC measurable_ownC j).hist φ ω T))) atTop
      (𝓝 (Q ((M.view ownC measurable_ownC j).alike φ ω))) ∧
      Q {ω} ≤ Q ((M.view ownC measurable_ownC j).alike φ ω) :=
  ⟨View.tendsto_measure_event Q φ ω,
    measure_mono (singleton_subset_iff.2 (View.mem_alike_self φ ω))⟩

/-- **Corollary 2(i)**: if `π_i > 0` for almost every firm, the pricing error goes to zero. -/
theorem corollary2_i_convergence (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hπ : ∀ j, ∀ᵐ i,
      Q j i ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)) ≠ 0) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) :=
  tendsto_Γ_of_alike hβ0 hβ1 hfol hopt hπ

/-- **Corollary 2(i)**: the sum of pricing errors and the count of large errors. -/
theorem corollary2_i_cumulative (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (hπ : ∀ j, ∀ᵐ i,
      Q j i ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)) ≠ 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hLeq : ENNReal.ofReal (M.K β) * ∑ j, ∫⁻ i, ENNReal.ofReal (Real.log (1 / (Q j i).real
      ((M.view ownC measurable_ownC j).alike (φ j i) (E.truth j (sig j) a θ)))) =
        ENNReal.ofReal L) :
    Summable (fun t ↦ E.Γ (a t).posted (θ t)) ∧ ∑' t, E.Γ (a t).posted (θ t) ≤ L ∧
      ∀ δ > 0, {t | δ < E.Γ (a t).posted (θ t)}.Finite ∧
        ({t | δ < E.Γ (a t).posted (θ t)}.ncard : ℝ) ≤ L / δ :=
  card_periods_le_of_alike hβ0 hβ1 hfol hopt hπ hL hLeq

/-- **Corollary 2(ii).** It suffices that, for each good, almost every seller's doubt `e_i^t`
tends to zero. Doubt is one after a history of probability zero, so this requires positive
probability for every finite prefix of the realised history. -/
theorem corollary2_ii_error (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownC measurable_ownC sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (he : ∀ j, ∀ᵐ i, Tendsto ((M.view ownC measurable_ownC j).doubt (Q j i) (φ j i)
      (E.truth j (sig j) a θ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0) :=
  tendsto_Γ_of_foresees hβ0 hβ1 hfol hopt he

omit [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)] in
/-- **Corollary 2(ii).** If pricing error tends to zero and the state is eventually constant with
continuous clearing prices, posted prices converge to the set of competitive equilibria. If the
equilibrium is unique, posted prices converge to it. -/
theorem corollary2_ii_prices (hΓ : Tendsto (fun t ↦ E.Γ (a t).posted (θ t)) atTop (𝓝 0)) {θ' : Θ}
    (hθ : ∀ᶠ t in atTop, θ t = θ') (hc : E.ContinuousClearing θ') :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝ˢ (M.uni '' E.W θ')) ∧
      Tendsto (fun t ↦ Metric.infDist (a t).posted (M.uni '' E.W θ')) atTop (𝓝 0) ∧
      ∀ p, E.W θ' = {p} → Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) := by
  have h : Tendsto (fun t ↦ E.Γ (a t).posted θ') atTop (𝓝 0) :=
    hΓ.congr' (hθ.mono fun t ht ↦ by simp only [ht])
  refine ⟨tendsto_W_of_tendsto_Γ hc h, tendsto_infDist_W hc h, fun p hp ↦ ?_⟩
  have h1 := tendsto_W_of_tendsto_Γ hc h
  rwa [hp, image_singleton, nhdsSet_singleton] at h1

/-- **Corollary 2(iii)**: the bound in a Nash equilibrium. -/
theorem corollary2_iii [MeasurableSpace Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ : Measure Θ}
    [IsProbabilityMeasure μ] {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    {a : (ℕ → Θ) → ℕ → M.Asks}
    (h : E.IsAENash ownC measurable_ownC sig (μ.map fun θ _ ↦ θ) β φ a) {θ : Θ}
    (hθ : 0 < μ.real {θ}) :
    Summable (fun t ↦ E.Γ (a (fun _ ↦ θ) t).posted θ) ∧
      ∑' t, E.Γ (a (fun _ ↦ θ) t).posted θ ≤
        M.K β * Fintype.card J * Real.log (1 / μ.real {θ}) :=
  tsum_Γ_le_of_prior hβ0 hβ1 h hθ

end

/-! ### Section 4: what is needed for convergence -/

section

variable {J : Type*} [Finite J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {X : J → Type*}
  {Y : Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSpace Y] {sig : ∀ j, M.Asks → Θ → X j} {θ : ℕ → Θ} {a : ℕ → M.Asks}

/-- **Proposition 1**: beliefs that never rule out what has happened are not enough. -/
theorem proposition1 [MeasurableSingletonClass Y] (own : ℝ × ℝ → Y) (hown : Measurable own)
    (h : E.Sustainable θ a) : ∃ (Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j)))
      (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y)),
      (∀ j i, IsProbabilityMeasure (Q j i)) ∧ E.Follows own hown sig φ ⊤ a θ ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i, (M.view own hown j).IsOptimal (Q j i) β (φ j i)) ∧
      (∀ j i T, Q j i {ω | ∀ t < T, ω t = E.truth j (sig j) a θ t} ≠ 0) ∧
      ∀ j i, {t | a t j i ≠ E.m j (a t).posted (θ t)}.Finite →
        Q j i {E.truth j (sig j) a θ} ≠ 0 :=
  exists_belief_path sig own hown h

/-- **Proposition 1**, uniform prices, with the doubts and the surprise of equation (17). -/
theorem proposition1_uniform {p : ℕ → J → ℝ} (hp : ∀ t, p t ∈ M.A) (h1 : ∀ t j, M.k j + M.κ ≤ p t j)
    (h2 : ∀ t j, p t j ≤ E.cu (p t) (θ t) j) :
    ∃ (Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j)))
      (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))),
      (∀ j i, IsProbabilityMeasure (Q j i)) ∧
      E.Follows ownC measurable_ownC sig φ ⊤ (fun t ↦ M.constAsks (p t) (hp t)) θ ∧
      (∀ β, 0 ≤ β → β < 1 → ∀ j i, (M.view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i)) ∧
      (∀ j i T, Q j i {ω | ∀ t < T,
        ω t = E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ t} ≠ 0) ∧
      (∀ j i t, (M.view ownC measurable_ownC j).doubt (Q j i) (φ j i)
        (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) t =
          (E.cu (p t) (θ t) j - p t j) / (E.cu (p t) (θ t) j - M.k j)) ∧
      ∀ j i T, (M.view ownC measurable_ownC j).surprise (Q j i) (φ j i)
        (E.truth j (sig j) (fun t ↦ M.constAsks (p t) (hp t)) θ) T =
          ENNReal.ofReal (∑ t ∈ Finset.range T,
            Real.log ((E.cu (p t) (θ t) j - M.k j) / (p t j - M.k j))) :=
  exists_belief_uniform_path sig hp h1 h2

end

/-! ### Section 4.3: firms see only whether they turn customers away -/

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
variable {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {a : ℕ → M.Asks} {θ : ℕ → Θ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × Prop))}
  {Q : ∀ j, Firm → Measure (ℕ → M.Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]

omit [Fintype J] in
/-- **Theorem 4(i)**: a firm that holds `n` paths possible sells in full at marginal value except
in at most `n - 1` periods. -/
theorem theorem4_i_seller [Finite J]
    {j : J} {i : Firm} {φ : PricingRule (M.good j) (M.Obs (X j) (ℝ × Prop))}
    {Q : Measure (ℕ → M.Cond j (X j))} [IsProbabilityMeasure Q] (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hi : ∀ t, a t j i =
      φ ((M.view ownCminus measurable_ownCminus j).hist φ (E.truth j (sig j) a θ) t))
    (hopt : (M.view ownCminus measurable_ownCminus j).IsOptimal Q β φ)
    (htruth : Q {E.truth j (sig j) a θ} ≠ 0) {s : Finset (ℕ → M.Cond j (X j))}
    (hs : Q (↑s : Set (ℕ → M.Cond j (X j)))ᶜ = 0) :
    {t | ¬ (a t j i = E.m j (a t).posted (θ t) ∧
        E.σ j (a t j i) (a t).posted (θ t) = 1)}.Finite ∧
      {t | ¬ (a t j i = E.m j (a t).posted (θ t) ∧
        E.σ j (a t j i) (a t).posted (θ t) = 1)}.ncard ≤ s.card - 1 := by
  simp only [hi]
  exact View.bad_periods_le hβ0 hβ1 hopt Market.view_ownCminus_seesSales
    Market.view_ownCminus_seesWhetherAway hs htruth

/-- **Theorem 4(i)**: the sum of pricing errors if firms hold finitely many paths possible. -/
theorem theorem4_i_market (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : E.Follows ownCminus measurable_ownCminus sig φ (ae volume) a θ)
    (hopt : ∀ j, ∀ᵐ i, (M.view ownCminus measurable_ownCminus j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {E.truth j (sig j) a θ} ≠ 0)
    {s : ∀ j, Firm → Finset (ℕ → M.Cond j (X j))}
    (hs : ∀ j, ∀ᵐ i, Q j i (↑(s j i) : Set (ℕ → M.Cond j (X j)))ᶜ = 0) :
    ∑' t, ENNReal.ofReal (E.Γ (a t).posted (θ t)) ≤
      ENNReal.ofReal (M.V + M.B) * ∑ j, ∫⁻ i, (((s j i).card - 1 : ℕ) : ℝ≥0∞) :=
  tsum_Γ_le_of_finite hβ0 hβ1 hfol hopt htruth hs

end

/-! ### Section 4.3: one bit is not enough, and finite support -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}
variable {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j}

/-- **Theorem 4(ii)**: there are beliefs on countably many paths, with positive probability for the
truth, for which a shortage lasts for ever. Firms turn customers away in every period and are
certain that their price is below the clearing price. -/
theorem theorem4_ii [Finite J] (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ : Θ} {p : J → ℝ} (hp : p ∈ M.A)
    (hpκ : ∀ j, M.k j + M.κ ≤ p j) (hZ : ∀ j, 0 < E.Z j p θ) :
    ∃ Q : ∀ j, Measure (ℕ → M.Cond j Unit), (∀ j, IsProbabilityMeasure (Q j)) ∧
      E.Follows ownCminus measurable_ownCminus noSignal (constRules p hp) ⊤
        (fun _ ↦ M.constAsks p hp) (fun _ ↦ θ) ∧
      (∀ j, Q j {E.truth j (noSignal j) (fun _ ↦ M.constAsks p hp) fun _ ↦ θ} ≠ 0) ∧
      (∀ j i, (M.view ownCminus measurable_ownCminus j).IsOptimal (Q j) β
        (constRules (X := fun _ ↦ Unit) p hp j i)) ∧
      (∀ j, 0 < E.q j (p j) (M.uni p) θ) ∧
      (∀ j, ∃ S : Set (ℕ → M.Cond j Unit), S.Countable ∧ Q j Sᶜ = 0 ∧
        ∀ ω ∈ S, ∀ t, (ω t).1 = M.uni p ∧ p j < (ω t).2.1.clearing) :=
  exists_belief_stuck hβ0 hβ1 hp hpκ hZ

/-- **Theorem 4(ii).** A countable prior on permanent states can sustain persistent shortages in
Nash equilibrium under (C⁻). -/
theorem theorem4_ii_common_prior
    [Finite J] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ : Θ} {p : J → ℝ} (hp : p ∈ M.A) (hpκ : ∀ j, M.k j + M.κ ≤ p j)
    (hZ : ∀ j, 0 < E.Z j p θ) :
    ∃ (E₁ : Economy M ℕ) (μ : Measure (Θ ⊕ ℕ)), IsProbabilityMeasure μ ∧ μ {Sum.inl θ} ≠ 0 ∧
      μ (insert (Sum.inl θ) (range Sum.inr))ᶜ = 0 ∧
      (∀ θ' ∈ insert (Sum.inl θ) (range Sum.inr), ∀ j, 0 < (E.sum E₁).Z j p θ') ∧
      (E.sum E₁).IsNash ownCminus measurable_ownCminus noSignal (μ.map fun θ' _ ↦ θ') β
        (constRules p hp) (fun _ _ ↦ M.constAsks p hp) :=
  exists_prior_stuck hβ0 hβ1 hp hpκ hZ

/-- **Corollary 3** under (C⁻): with a prior of finite support, prices are competitive from some
date on. -/
theorem corollary3_turnaway_indicator [Finite J] [MeasurableSpace Θ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {S : Finset (ℕ → Θ)} (hS : Λ (↑S : Set (ℕ → Θ))ᶜ = 0) {a : (ℕ → Θ) → ℕ → M.Asks}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × Prop))}
    (h : E.IsAENash ownCminus measurable_ownCminus sig Λ β φ a) :
    ∃ T, ∀ η, Λ {η} ≠ 0 → ∀ t ≥ T, (a η t).posted ∈ M.uni '' E.W (η t) :=
  exists_date_of_finite_ownCminus hβ0 hβ1 hS h

/-- **Corollary 3** under (C). -/
theorem corollary3_turnaway_volume [Finite J] [MeasurableSpace Θ]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
    {S : Finset (ℕ → Θ)} (hS : Λ (↑S : Set (ℕ → Θ))ᶜ = 0) {a : (ℕ → Θ) → ℕ → M.Asks}
    {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) :
    ∃ T, ∀ η, Λ {η} ≠ 0 → ∀ t ≥ T, (a η t).posted ∈ M.uni '' E.W (η t) :=
  exists_date_of_finite_ownC hβ0 hβ1 hS h

end

/-! ### Section 4.4: economies of probability zero, two goods -/

section

open PostedPrices.TwoGoods

/-- **Proposition 2(i)**: with a uniform prior on an interval there is an equilibrium in which the
average pricing error tends to 1/4, and another one in which prices are right from period 1 on. -/
theorem proposition2_i {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ E : Economy market OpenUnit,
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ j x, Continuous fun z : market.Posted × OpenUnit ↦ E.v j z.1 z.2 x) ∧
      (∃ p, ∀ θ, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ ∧
          Concentrates volume κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ θ) t).posted θ) / T) atTop (𝓝 (1 / 4))) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ θ : OpenUnit, ∀ t, 1 ≤ t → E.Γ (a (fun _ ↦ θ) t).posted θ = 0) :=
  exists_diffuse_prior hβ0 hβ1

/-- **Proposition 2(ii)**: the logarithm in Corollary 2(iii) is of the right order. -/
theorem proposition2_ii {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∃ E : Economy market (Fin (2 ^ n + 1)),
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ θ, E.ContinuousClearing θ) ∧
      (∀ θ, ∃ p, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → Fin (2 ^ n + 1)) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal ((uniformOn univ).map fun θ _ ↦ θ) β
          (fun j _ ↦ φ j) a ∧
        ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) =
          2 ^ n / (2 ^ n + 1) * (n / 4) ∧
        (∀ θ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧ E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        IsGreatest (range fun θ ↦ ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ) (n / 2) ∧
        ∀ θ, E.Γ (a (fun _ ↦ θ) 0).posted θ ≤ 1 / 2 ∧
          ∀ t > n, E.Γ (a (fun _ ↦ θ) t).posted θ = 0 :=
  exists_finite_prior hβ0 hβ1 n

end

/-! ### Section 4.4: economies of probability zero, three goods -/

section

open PostedPrices.ThreeGoods

/-- **Proposition 2(iii)**, for part (i): demand for a good does not depend on its own posted
prices. -/
theorem proposition2_iii_diffuse {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ E : Economy market OpenUnit,
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ j x, Continuous fun z : market.Posted × OpenUnit ↦ E.v j z.1 z.2 x) ∧
      (∀ j θ (P : market.Posted) Q, E.v j (Function.update P j Q) θ = E.v j P θ) ∧
      (∃ p, ∀ θ, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ ∧
          Concentrates volume κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ᵐ θ : OpenUnit, Tendsto (fun T : ℕ ↦
          (∑ t ∈ Finset.range T, E.Γ (a (fun _ ↦ θ) t).posted θ) / T) atTop (𝓝 (1 / 4))) ∧
      (∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → OpenUnit) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal (volume.map fun θ _ ↦ θ) β (fun j _ ↦ φ j) a ∧
        (∀ j, ∃ κ, E.IsSequentiallyOptimal ownC measurable_ownC noSignal volume β a j (φ j) κ) ∧
        (∀ θ : OpenUnit, ∀ j i, a (fun _ ↦ θ) 0 j i = 1) ∧
        (∀ θ : OpenUnit, ∀ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧
          E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        ∀ θ : OpenUnit, ∀ t, 1 ≤ t → E.Γ (a (fun _ ↦ θ) t).posted θ = 0) :=
  exists_three_goods hβ0 hβ1

/-- **Proposition 2(iii)**, for part (ii). -/
theorem proposition2_iii_finite {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∃ E : Economy market (Fin (2 ^ n + 1)),
      (∀ j P θ, E.c j P θ ∈ Icc 1 2 ∧ ∀ x, 0 < x → E.v j P θ x = E.c j P θ + 1 - x) ∧
      (∀ θ, E.ContinuousClearing θ) ∧
      (∀ j θ (P : market.Posted) Q, E.v j (Function.update P j Q) θ = E.v j P θ) ∧
      (∀ θ, ∃ p, E.W θ = {p} ∧ E.IsRegular θ p) ∧
      ∃ (φ : ∀ j, PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (a : (ℕ → Fin (2 ^ n + 1)) → ℕ → market.Asks),
        E.IsNash ownC measurable_ownC noSignal ((uniformOn univ).map fun θ _ ↦ θ) β
          (fun j _ ↦ φ j) a ∧
        ∫ θ, ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ ∂(uniformOn univ) =
          2 ^ n / (2 ^ n + 1) * (n / 4) ∧
        (∀ θ t j, ∃ p, ∀ i, a (fun _ ↦ θ) t j i = p ∧ E.σ j p (a (fun _ ↦ θ) t).posted θ = 1) ∧
        IsGreatest (range fun θ ↦ ∑ t ∈ Finset.Icc 1 n, E.Γ (a (fun _ ↦ θ) t).posted θ) (n / 2) ∧
        ∀ θ, E.Γ (a (fun _ ↦ θ) 0).posted θ < 1 ∧
          ∀ t > n, E.Γ (a (fun _ ↦ θ) t).posted θ = 0 :=
  exists_finite_prior hβ0 hβ1 n

end

/-! ### Section 4.5: every seller keeps testing -/

section

variable {J : Type*} {M : Market J} {X : Type*} [MeasurableSpace X] {j : J} {β : ℝ}
  {μ : Measure (ℕ → M.Cond j X)} [IsProbabilityMeasure μ]
  {φ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ))}

/-- **Lemma 6(i).** A lower ask, possibly chosen as a function of the history, cannot increase
expected current profit on any measurable set of histories `G`. -/
theorem lemma6_i_lower_ask (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G)
    (ζ : PricingRule (M.good j) (M.Obs X (ℝ × ℝ)))
    (h : ∀ ω, ζ ((M.viewC j X).hist φ ω n) ≤ φ ((M.viewC j X).hist φ ω n)) :
    ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (ζ ((M.viewC j X).hist φ ω n)) ω ∂μ ≤
      ∫ ω in {ω | (M.viewC j X).hist φ ω n ∈ G},
        (M.viewC j X).profit n (φ ((M.viewC j X).hist φ ω n)) ω ∂μ :=
  lower_ask_no_gain hβ0 hβ1 hφ hid hG ζ h

/-- **Lemma 6(i)**: a firm almost surely never sells only a part of its unit. -/
theorem lemma6_i_no_partial_sales (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) (n : ℕ) :
    ∀ᵐ ω ∂μ, (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 0 ∨
      (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1 :=
  ae_sold_zero_or_one hβ0 hβ1 hφ hid n

/-- **Lemma 6(i).** Conditional on any measurable set of histories of positive probability, the
seller sells its whole unit with probability at least `κ / V_j`. -/
theorem lemma6_i_full_sales (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))} (hG : MeasHist n G) :
    M.κ / (M.good j).V * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
      μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (M.viewC j X).sold n (φ ((M.viewC j X).hist φ ω n)) ω = 1}) :=
  sold_chance hβ0 hβ1 hφ hid hG

/-- **Lemma 6(ii).** Conditional on any measurable set of histories of positive probability,
demand at the seller's ask is below `1 + η` with probability at least `min 1 (b η (1 - β) / V_j)`.
-/
theorem lemma6_ii (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : (M.viewC j X).IsOptimalAE μ β φ)
    (hid : Identified μ β) {n : ℕ} {G : Set (List (ℝ × M.Obs X (ℝ × ℝ)))}
    (hG : MeasHist n G) {η : ℝ} (hη : 0 < η) :
    min 1 (M.b * η / ((M.good j).V / (1 - β))) * μ.real {ω | (M.viewC j X).hist φ ω n ∈ G} ≤
      μ.real ({ω | (M.viewC j X).hist φ ω n ∈ G} ∩
        {ω | (ω n).2.1.demand (φ ((M.viewC j X).hist φ ω n)) < 1 + η}) :=
  demand_chance hβ0 hβ1 hφ hid hG hη

end

/-! ### Section 4.5: two goods -/

section

variable {Θ : Type*} {M : Market (Fin 2)} {E : Economy M Θ} {X : Fin 2 → Type*}
  [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)] [MeasurableSpace Θ]
  {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ] {β : ℝ}
  {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))} {a : (ℕ → Θ) → ℕ → M.Asks}
  {p : (ℕ → Θ) → ℕ → Fin 2 → ℝ}

/-- **Proposition 3.** With uniform prices for two goods, suppose the state settles, clearing
prices are continuous, conditional clearing prices are unique and there is a unique equilibrium.
Almost surely, eventual full sales imply convergence to that equilibrium and vanishing pricing
error. -/
theorem proposition3_convergence
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j))
    (hp : ∀ᵐ θ ∂Λ, ∀ t, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t)) :
    ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
      ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ r, E.IsRoot θ₀ r → ∀ p₀, E.W θ₀ = {p₀} →
        (∀ᶠ t in atTop, ∀ j, E.x j (a θ t).posted (θ t) = 1) →
          Tendsto (p θ) atTop (𝓝 p₀) ∧
            Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) :=
  (h.uniformPricing hβ1 hid hopt hφ hp).tendsto_two_goods hβ0 hβ1

/-- **Proposition 3.** With uniform prices, all stock sells in every period almost surely if
demand for each good is positive at every feasible ask strictly below its upper bound. -/
theorem proposition3_full_sales
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j))
    (hp : ∀ᵐ θ ∂Λ, ∀ t, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t))
    (hfirst : ∀ j P θ, ∀ y ∈ (M.good j).A, y < M.abar j → 0 < E.D j y P θ) :
    ∀ᵐ θ ∂Λ, ∀ j t, E.x j (a θ t).posted (θ t) = 1 :=
  ae_all_iff.2 fun j ↦
    ((h.uniformPricing hβ1 hid hopt hφ hp).ae_le_clearing hβ0 hβ1 (hfirst j)).mono
      fun _ h1 t ↦ (h1 t).2

omit [MeasurableSpace Θ] in
/-- **Proposition 3**: this is so in particular if `ā_j - k_j ≤ κ + b`. -/
theorem proposition3_ask_bound
    {j : Fin 2} (h : M.abar j - M.k j ≤ M.κ + M.b) (P : M.Posted) (θ : Θ) :
    ∀ y ∈ (M.good j).A, y < M.abar j → 0 < E.D j y P θ :=
  fun _ hy ↦ demand_pos_of_narrow (by linarith) P θ hy

end

/-! ### Section 4.5: conditional clearing -/

section

variable {J : Type*} [Fintype J] [DecidableEq J] {M : Market J} {Θ : Type*} {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  [MeasurableSpace Θ] {sig : ∀ j, M.Asks → Θ → X j} {Λ : Measure (ℕ → Θ)} [IsProbabilityMeasure Λ]
  {β : ℝ} {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → Θ) → ℕ → M.Asks} {θ₀ : Θ} {r : (J → ℝ) → J → ℝ}

/-- **Theorem 5** with myopic sellers. The posterior may vary by market and by seller.
No extra demand identification condition is needed. -/
theorem theorem5_myopic (h : E.IsAENash ownC measurable_ownC sig Λ 0 φ a)
    (hseq : ∀ j, ∀ᵐ i, ∃ κ, (M.viewC j (X j)).IsSequentiallyOptimal
      (E.belief sig Λ a j) 0 (φ j i) κ)
    (hφ : ∀ j, JointlyMeasurable (φ j)) :
    ∀ᵐ θ ∂Λ, ∀ z, (∀ᶠ t in atTop, θ t = z) →
      E.ContinuousClearing z → E.DispersedComparison z → ∀ r, E.IsRoot z r →
        ∀ p₀, (⋂ n, boxes M r n) = {p₀} →
          p₀ ∈ E.W z ∧ Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p₀)) ∧
            Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) ∧
            ∀ j, ∀ᵐ i : Firm, Tendsto (fun t ↦ a θ t j i) atTop (𝓝 (p₀ j)) := by
  refine DispersedPricing.tendsto_of_boxes le_rfl one_pos
    (IsNashAlong.dispersedPricing one_pos h (fun _ ↦ Or.inl rfl) (Or.inr ?_) hφ)
  intro j
  have : IsFiniteMeasure (E.belief sig Λ a j) := Measure.isFiniteMeasure_map Λ _
  filter_upwards [hseq j] with i hi
  obtain ⟨κ, hk⟩ := hi
  exact hk.isOptimalAE le_rfl one_pos

/-- **Theorem 5, uniform prices.** With the stated information and optimality hypotheses, apply
the shrinking boxes test to the eventual state. Continuity on uniform profiles suffices here. -/
theorem theorem5_uniform
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) {p : (ℕ → Θ) → ℕ → J → ℝ}
    (hp : ∀ᵐ θ ∂Λ, ∀ t, p θ t ∈ M.A ∧ (a θ t).posted = M.uni (p θ t)) :
    ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
      ContinuousOn (fun p ↦ E.cu p θ₀) M.A → ∀ r, E.IsRoot θ₀ r →
        ∀ p₀, (⋂ n, boxes M r n) = {p₀} →
          Tendsto (p θ) atTop (𝓝 p₀) ∧ Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) :=
  (h.uniformPricing hβ1 hid hopt hφ hp).tendsto_of_boxes hβ0 hβ1

/-- **Theorem 5, dispersed prices.** In the eventual state, use continuity on all schedules and
the comparison in (22) alongside shrinking boxes. The conclusion covers both posted schedules and
almost every seller's ask. -/
theorem theorem5_dispersed
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : E.IsAENash ownC measurable_ownC sig Λ β φ a)
    (hid : ∀ j, β = 0 ∨ E.DemandIdentified j)
    (hopt : 0 < β ∨ ∀ j, ∀ᵐ i, (M.viewC j (X j)).IsOptimalAE (E.belief sig Λ a j) β (φ j i))
    (hφ : ∀ j, JointlyMeasurable (φ j)) :
    ∀ᵐ θ ∂Λ, ∀ θ₀, (∀ᶠ t in atTop, θ t = θ₀) →
      E.ContinuousClearing θ₀ → E.DispersedComparison θ₀ → ∀ r, E.IsRoot θ₀ r →
        ∀ p₀, (⋂ n, boxes M r n) = {p₀} →
          p₀ ∈ E.W θ₀ ∧ Tendsto (fun t ↦ (a θ t).posted) atTop (𝓝 (M.uni p₀)) ∧
            Tendsto (fun t ↦ E.Γ (a θ t).posted (θ t)) atTop (𝓝 0) ∧
            ∀ j, ∀ᵐ i : Firm, Tendsto (fun t ↦ a θ t j i) atTop (𝓝 (p₀ j)) :=
  DispersedPricing.tendsto_of_boxes hβ0 hβ1
    (IsNashAlong.dispersedPricing hβ1 h hid hopt hφ)

omit [Fintype J] [DecidableEq J] [MeasurableSpace Θ] in
/-- A sufficient condition for (22) is monotonicity of the clearing map in all schedules. The box
conclusion of Corollary 4 below uses monotonicity of conditional clearing prices. -/
theorem equation22_of_monotone
    (hmono : ∀ P P' : M.Posted, (∀ l, ∀ x ∈ Ioc (0 : ℝ) 1, P l x ≤ P' l x) →
      ∀ j, E.c j P θ₀ ≤ E.c j P' θ₀) : E.DispersedComparison θ₀ :=
  dispersedComparison_of_monotone hmono

omit [Fintype J] [MeasurableSpace Θ] in
/-- **Corollary 4.** Under monotonicity and uniqueness, the intersection of the boxes is the
singleton consisting of the competitive equilibrium. -/
theorem corollary4 [Finite J] (hr : E.IsRoot θ₀ r) (hc : ContinuousOn (fun p ↦ E.cu p θ₀) M.A)
    (hm : ∀ p ∈ M.A, ∀ q ∈ M.A, p ≤ q → r p ≤ r q) {p₀ : J → ℝ}
    (hu : E.W θ₀ = {p₀}) : (⋂ n, boxes M r n) = {p₀} :=
  hr.boxes_eq_of_monotone hc hm hu

end

/-! ### Section 5: an economy that changes -/

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {E : Economy M Θ}
  {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  {sig : ∀ j, M.Asks → Θ → X j} {β α : ℝ} {R : ShockRates Θ} {Λ : Measure (ℕ → Θ)}
  [IsProbabilityMeasure Λ] {φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))}
  {a : (ℕ → Θ) → ℕ → M.Asks} {θ₀ θ₁ : Θ}

/-- **Theorem 6(i)**: the mean pricing error if shocks are rare. -/
theorem theorem6_i [Nontrivial Θ] (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h0 : 0 < α) (h1 : α ≤ 1)
    (hΛ : R.IsChain α Λ) (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ)
    (h : E.IsAENash ownC measurable_ownC sig Λ β φ a) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun θ ↦ ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t)) Λ ∧
    1 / T * ∫ θ, ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t) ∂Λ ≤
      M.K β * Fintype.card J * (Real.log (Fintype.card Θ) / T +
        α * (1 + Real.log ((Fintype.card Θ - 1) / α))) :=
  average_Γ_le hβ0 hβ1 h0 h1 hΛ hsig h hT

/-- **Theorem 6(i)**: for fixed `β`, the mean pricing error in the long run tends to zero as shocks
become rare. -/
theorem theorem6_i_limit
    [Nontrivial Θ] (E : Economy M Θ) (R : ShockRates Θ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsig : ∀ j a a' θ, a.posted = a'.posted → sig j a θ = sig j a' θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ > 0, ∀ α, 0 < α → α ≤ α₀ → α ≤ 1 → ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ],
      R.IsChain α Λ →
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) (ℝ × ℝ))) (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownC measurable_ownC sig Λ β φ a →
        ∀ᶠ T : ℕ in atTop,
          1 / T * ∫ θ, ∑ t ∈ Finset.range T, E.Γ (a θ t).posted (θ t) ∂Λ < ε :=
  eventually_average_Γ_lt E R hβ0 hβ1 hsig hε
/-- **Theorem 6(ii).** Under (S⁺) sellers observe posted prices, their own sales and total sales
of each good. The lower limit of the expected share of periods with pricing error above `δ` is at
least `ν`, uniformly in the discount factor and sufficiently small positive shock rates. -/
theorem theorem6_ii (E : Economy M Θ) (R : ShockRates Θ) [R.IsIrreducible]
    (hcont : ∀ θ, E.ContinuousClearing θ) (hne : θ₁ ≠ θ₀) (hℓ : 0 < R.ℓ θ₀ θ₁)
    (hmono : ∀ P j, E.c j P θ₀ ≤ E.c j P θ₁)
    (hW : ∀ θ, θ ≠ θ₀ → Disjoint (E.W θ₀) (E.W θ)) :
    ∃ δ > 0, ∃ ν > 0, ∃ α₀ > 0, ∀ β, 0 ≤ β → β < 1 → ∀ α, 0 < α → α ≤ α₀ →
      ∀ (Λ : Measure (ℕ → Θ)) [IsProbabilityMeasure Λ], R.IsChain α Λ →
      ∀ (φ : ∀ j, Firm → PricingRule (M.good j) (M.Obs ((fun _ : J ↦ J → ℝ) j) ℝ))
        (a : (ℕ → Θ) → ℕ → M.Asks),
        E.IsAENash ownS measurable_ownS E.totalSales Λ β φ a →
        ν ≤ liminf (fun T : ℕ ↦ 1 / (T : ℝ) * ∑ t ∈ Finset.range T,
          Λ.real {θ | δ < E.Γ (a θ t).posted (θ t)}) atTop :=
  shocks_unnoticed E R hcont hne hℓ hmono hW

end

/-! ### Section 6: pricing against last period’s demand -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ}

/-- **Proposition 4.** Almost all sellers in each market post the previous clearing price. -/
theorem proposition4_asks
    {θ : ℕ → Θ} {a : ℕ → M.Asks} (h : E.IsAdjustmentPath θ a) (t : ℕ) (j : J) :
    ∀ᵐ i : Firm, a (t + 1) j i = E.c j (a t).posted (θ t) :=
  h.ae_eq t j

/-- **Proposition 4.** With a fixed economy, the first adjustment removes dispersion. Later
prices iterate the map in (23). -/
theorem proposition4_iterates {θ : Θ} {a : ℕ → M.Asks} (h : E.IsAdjustmentPath (fun _ ↦ θ) a) :
    ∃ p : ℕ → J → ℝ, (∀ t, 1 ≤ t → (a t).posted = M.uni (p t)) ∧
      ∀ t, 1 ≤ t → p (t + 1) = E.cu (p t) θ := by
  refine ⟨fun t ↦ (fun p ↦ E.cu p θ)^[t - 1] fun j ↦ E.c j (a 0).posted θ, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · have := h.posted_eq (t - 1)
    rwa [Nat.sub_add_cancel ht] at this
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact Function.iterate_succ_apply' _ _ _

/-- **Proposition 4(i)**: the sign and the size of a price change. -/
theorem proposition4_i {p : J → ℝ} (hp : p ∈ M.A) (θ : Θ) (j : J) :
    SignType.sign (E.cu p θ j - p j) = SignType.sign (E.Z j p θ) ∧
      M.b * |E.Z j p θ| ≤ |E.cu p θ j - p j| :=
  sign_adjustment E hp θ j

end

section

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} {β : ℝ}
variable [DecidableEq J]

/-- **Proposition 4(ii)**, stability. -/
theorem proposition4_ii_stability (E : Economy M Θ) {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ)
    (hd : DifferentiableAt ℝ (fun p ↦ E.cu p θ) p)
    (h : ∀ μ ∈ spectrum ℂ (cmatrix (fderiv ℝ (fun p ↦ E.cu p θ) p)), ‖μ‖ < 1) :
    IsAsymptoticallyStableAt (fun p ↦ E.cu p θ) p :=
  isAsymptoticallyStableAt_adjustment E hp hd h

/-- **Proposition 4(ii)**, instability. -/
theorem proposition4_ii_instability (E : Economy M Θ) {θ : Θ} {p : J → ℝ} (hp : p ∈ E.W θ)
    (hd : DifferentiableAt ℝ (fun p ↦ E.cu p θ) p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (cmatrix (fderiv ℝ (fun p ↦ E.cu p θ) p))) (hμ1 : 1 < ‖μ‖) :
    ¬ IsStableAt (fun p ↦ E.cu p θ) p :=
  not_isStableAt_adjustment E hp hd hμ hμ1

end

/-! ### Section 6: gross substitutes -/

section

variable {J : Type*} {M : Market J} {Θ : Type*} {E : Economy M Θ} {β : ℝ}

/-- **Proposition 4(iii)**: convergence from everywhere. -/
theorem proposition4_iii [Finite J] {θ : Θ} {a : ℕ → M.Asks}
    (h : E.IsAdjustmentPath (fun _ ↦ θ) a) (hc : ContinuousOn (fun p ↦ E.cu p θ) M.A)
    (hmono : MonotoneOn (fun p ↦ E.cu p θ) M.A) {p : J → ℝ} (hW : E.W θ = {p}) :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝 (M.uni p)) :=
  IsAdjustmentPath.tendsto_of_monotone h hc hmono hW

end

/-! ### Section 6: neither implies the other -/

section

open PostedPrices.Scarf

variable {π : Params}

/-- **Corollary 5(i)**: the bounded Scarf economy has a unique equilibrium. -/
theorem corollary5_i_equilibrium : (economy π).W () = {fun _ ↦ 1} := Scarf.W_eq

/-- **Corollary 5(i)**: the equilibrium of the Scarf economy is unstable. -/
theorem corollary5_i_instability : ¬ IsStableAt (fun p ↦ (economy π).cu p ()) (fun _ ↦ 1) :=
  not_isStableAt

/-- **Corollary 5(i)**: in the same economy, profit-maximising firms that learn reach it. -/
theorem corollary5_i_recovery {X : Fin 2 → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)]
    {sig : ∀ j, (market π).Asks → Unit → X j} {β : ℝ} {a : ℕ → (market π).Asks}
    {φ : ∀ j, Firm → PricingRule ((market π).good j) ((market π).Obs (X j) (ℝ × ℝ))}
    {Q : ∀ j, Firm → Measure (ℕ → (market π).Cond j (X j))} [∀ j i, IsProbabilityMeasure (Q j i)]
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfol : (economy π).Follows ownC measurable_ownC sig φ (ae volume) a fun _ ↦ ())
    (hopt : ∀ j, ∀ᵐ i, ((market π).view ownC measurable_ownC j).IsOptimal (Q j i) β (φ j i))
    (htruth : ∀ j, ∀ᵐ i, Q j i {(economy π).truth j (sig j) a fun _ ↦ ()} ≠ 0) :
    Tendsto (fun t ↦ (a t).posted) atTop (𝓝 ((market π).uni fun _ ↦ 1)) :=
  tendsto hβ0 hβ1 hfol hopt htruth

end

/-! ### Section 6: one step without recovery -/

section

open PostedPrices.OneGood

/-- **Corollary 5(ii).** One-step adjustment coexists with failure of recovery for sales-based
rules that admit settlement at each state's competitive price. -/
theorem corollary5_ii {M : Market Unit} {Θ : Set ℝ} {lo hi : ℝ} (hlo : M.k () + M.κ ≤ lo)
    (hhi : hi ≤ M.abar ()) (hΘ : Θ ⊆ Ioo lo hi) (hdense : Ioo lo hi ⊆ closure Θ) :
    let E := meanEconomy M _ (feasible hlo hhi hΘ)
    (∀ θ : Θ, E.W θ = {fun _ ↦ (θ : ℝ)}) ∧
      (∀ (θ : Θ) (a : ℕ → M.Asks), E.IsAdjustmentPath (fun _ ↦ θ) a →
        ∀ t, 1 ≤ t → (a t).posted = M.uni fun _ ↦ (θ : ℝ)) ∧
      ∀ Φ : RuleProfile M, (∀ θ₀ : Θ, E.CanSettle Φ θ₀ fun _ ↦ (θ₀ : ℝ)) →
        ∀ θ : Θ, ¬ E.GuaranteesRecovery Φ θ fun _ ↦ (θ : ℝ) :=
  one_step_and_no_recovery hlo hhi hΘ hdense

end

end CompetitiveEquilibriumStability.MainResults
