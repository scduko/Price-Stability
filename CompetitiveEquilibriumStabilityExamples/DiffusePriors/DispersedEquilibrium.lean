/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import CompetitiveEquilibriumStability.DiffusePriors.Boxes
public import CompetitiveEquilibriumStability.DiffusePriors.Disclosure
public import CompetitiveEquilibriumStability.DiffusePriors.DispersedPrices
public import CompetitiveEquilibriumStabilityExamples.Examples.DispersedAsks

/-!
# Price dispersion in a two-good Nash equilibrium (Online Appendix OA.6)

The last example of Online Appendix OA.6 shows that Theorem 5 covers Nash equilibria in which the
asks for the same good differ. There are two goods. One of the two markets, drawn with equal
probabilities, is low, and an independent number `U` is uniform on `(3, 4)`. The clearing price is
`1` in the low market and `U + (p - 9/4) / 4` in the high market, where `p` is the mean ask in the
low market.

In period `0`, half of the firms of each good ask `3/2` and the others ask `3`. Both asks maximise
expected profit. From period `1` on, all firms ask the competitive prices `1` and `U - 5/16`, which
they infer from their initial turnaway volumes.

* `DispersedEquilibrium.exists_dispersed_equilibrium` shows that the rules form a Nash equilibrium
  for every `β ∈ [0,1)` and the assumptions of Theorem 5 hold.
* `expected_profit`: the expected profit of every ask in period `0`.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

namespace DispersedEquilibrium

/-- The market with two goods, asks in `[0,5]`, `k_j = 0` and `b = B = κ = 1`. -/
abbrev market : Market (Fin 2) := unitMarket (Fin 2) 5 (by norm_num)

/-- A state consists of the good whose market is low and of the number `u = U - 3`. -/
abbrev State : Type := Fin 2 × OpenUnit

/-- The clearing price of the high market at the mean ask `9/4` for the other good. -/
def value (s : State) : ℝ := 3 + (s.2 : ℝ)

lemma value_mem (s : State) : 3 < value s ∧ value s < 4 := by
  have := s.2.2
  unfold value; constructor <;> linarith [this.1, this.2]

/-- Clearing prices as a function of mean asks. -/
def clear (p : Fin 2 → ℝ) (s : State) (j : Fin 2) : ℝ :=
  if j = s.1 then 1 else value s + (p s.1 - 9 / 4) / 4

lemma mem_A {p : Fin 2 → ℝ} : p ∈ market.A ↔ ∀ j, 0 ≤ p j ∧ p j ≤ 5 := Iff.rfl

lemma clear_mem {p : Fin 2 → ℝ} (hp : p ∈ market.A) (s : State) (j : Fin 2) :
    1 ≤ clear p s j ∧ clear p s j ≤ 5 := by
  have h1 := mem_A.1 hp s.1
  have h2 := value_mem s
  unfold clear
  split_ifs <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma feasible : market.Feasible clear := fun p hp s j ↦ by
  change 0 + 1 ≤ _ ∧ _ ≤ (5 : ℝ)
  rw [zero_add]; exact clear_mem hp s j

/-- The economies of the example. -/
def economy : Economy market State := meanEconomy market clear feasible

lemma cu_eq {p : Fin 2 → ℝ} (hp : p ∈ market.A) (s : State) : economy.cu p s = clear p s :=
  cu_meanEconomy hp s

/-! ### The assumptions of Theorem 5 -/

/-- The competitive prices. -/
def target (s : State) (j : Fin 2) : ℝ := if j = s.1 then 1 else value s - 5 / 16

lemma target_mem_Icc (s : State) (j : Fin 2) : 1 ≤ target s j ∧ target s j ≤ 5 := by
  have h2 := value_mem s
  unfold target
  split_ifs <;> constructor <;> linarith [h2.1, h2.2]

lemma target_mem (s : State) : target s ∈ market.A :=
  mem_A.2 fun j ↦ ⟨by linarith [(target_mem_Icc s j).1], (target_mem_Icc s j).2⟩

lemma clear_target (s : State) : clear (target s) s = target s := by
  funext j
  unfold clear target
  split_ifs with h h'
  · rfl
  · ring
  · exact absurd rfl h'

lemma continuous_clear (s : State) : Continuous fun p ↦ clear p s := by
  refine continuous_pi fun j ↦ ?_
  unfold clear
  split_ifs
  · exact continuous_const
  · exact continuous_const.add (((continuous_apply s.1).sub continuous_const).div_const 4)

/-- The clearing price of a good does not depend on the asks for the same good. -/
lemma clear_update (p : Fin 2 → ℝ) (s : State) (j : Fin 2) (y : ℝ) :
    clear (Function.update p j y) s j = clear p s j := by
  unfold clear
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne (Ne.symm h)]

/-- The clearing prices are also the conditional clearing prices. -/
lemma isRoot (s : State) : economy.IsRoot s fun p ↦ clear p s := fun p hp j ↦ by
  refine ⟨⟨zero_le_one.trans (clear_mem hp s j).1, (clear_mem hp s j).2⟩, fun y hy ↦ ?_⟩
  rw [cu_eq (Economy.update_mem_A hp hy), clear_update]
  exact eq_comm

/-- The boxes shrink to the competitive prices in two rounds. -/
lemma boxes_eq (s : State) : ⋂ n, Economy.boxes market (fun p ↦ clear p s) n = {target s} := by
  refine Subset.antisymm (fun p hp ↦ ?_) (singleton_subset_iff.2 (mem_iInter.2 fun n ↦ ?_))
  · have h1 : ∀ q ∈ Economy.boxes market (fun p ↦ clear p s) 1, q s.1 = 1 := fun q hq ↦ by
      obtain ⟨a, -, b, -, h1, h2⟩ := hq s.1
      simp only [clear, ite_true] at h1 h2
      exact le_antisymm h2 h1
    have h2 : p ∈ Economy.boxes market (fun p ↦ clear p s) 2 := mem_iInter.1 hp 2
    rw [mem_singleton_iff]
    funext j
    obtain ⟨a, ha, b, hb, h3, h4⟩ := h2 j
    replace h3 : clear a s j ≤ p j := h3
    replace h4 : p j ≤ clear b s j := h4
    unfold clear at h3 h4
    unfold target
    split_ifs at h3 h4 ⊢ with h
    · exact le_antisymm h4 h3
    · rw [h1 a ha] at h3; rw [h1 b hb] at h4; linarith
  · refine Economy.W_subset_boxes (isRoot s) n ?_
    exact mem_W_meanEconomy.2 ⟨target_mem s, clear_target s⟩

/-- There is one competitive equilibrium. -/
lemma W_eq (s : State) : economy.W s = {target s} :=
  (isRoot s).W_eq_of_boxes (continuousClearing_meanEconomy (continuous_clear s)) (boxes_eq s)

/-- The comparison (22) of dispersed with uniform prices holds. -/
lemma dispersedComparison (s : State) : economy.DispersedComparison s :=
  Economy.dispersedComparison_of_means (C := fun p ↦ clear p s) (fun P j ↦ c_meanEconomy j P s)
    fun p _ j y _ y' _ _ ↦ by rw [clear_update, clear_update]

/-- Demand readings identify demand curves. -/
lemma demandIdentified (j : Fin 2) : economy.DemandIdentified j :=
  Economy.demandIdentified_linear (s := 1) ⟨le_rfl, le_rfl⟩ fun P s _ hx ↦ by
    unfold economy
    rw [v_meanEconomy_apply j P s hx, c_meanEconomy]; rfl

/-! ### Period `0` -/

/-- The point that divides the firms into two halves. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- In period `0`, half of the firms ask `3/2` and the others ask `3`. -/
def start : market.Asks := fun _ ↦ TwoAsks.profile (3 / 2) 3
  (show (3 / 2 : ℝ) ∈ Icc (0 : ℝ) 5 by norm_num) (show (3 : ℝ) ∈ Icc (0 : ℝ) 5 by norm_num) half

lemma start_apply (j : Fin 2) (i : Firm) : start j i = if i ≤ half then 3 / 2 else 3 := rfl

lemma start_posted (j : Fin 2) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    start.posted j x = if x ≤ 1 / 2 then 3 / 2 else 3 :=
  TwoAsks.posted_apply (g := market.good j) (by norm_num) hx

lemma start_mean : market.means start.posted = fun _ ↦ 9 / 4 := by
  funext j
  change ∫ x in Ioc (0 : ℝ) 1, start.posted j x = 9 / 4
  have h1 : ∀ x ∈ Ioc (0 : ℝ) 1, start.posted j x =
      3 - (Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (3 / 2 : ℝ)) x := fun x hx ↦ by
    rw [start_posted j hx]
    by_cases h : x ≤ 1 / 2
    · rw [ite_eq_left h, indicator_of_mem h]; norm_num
    · rw [ite_eq_right h, indicator_of_notMem h]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioc h1, integral_sub (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iic), setIntegral_indicator measurableSet_Iic]
  have h2 : Ioc (0 : ℝ) 1 ∩ Iic (1 / 2) = Ioc 0 (1 / 2) := by
    rw [Ioc_inter_Iic]; norm_num
  rw [h2, setIntegral_const, setIntegral_const]
  simp [measureReal_def]; norm_num

lemma supply_low (j : Fin 2) : (start.posted j).supply (3 / 2) = 1 / 2 := by
  change (AskProfile.posted (start j)).supply _ = _
  rw [AskProfile.supply_posted]
  exact TwoAsks.supply_of_mem (g := market.good j) le_rfl (by norm_num)

lemma supply_high (j : Fin 2) : (start.posted j).supply 3 = 1 := by
  change (AskProfile.posted (start j)).supply _ = _
  rw [AskProfile.supply_posted]
  exact TwoAsks.supply_of_le (g := market.good j) (by norm_num) le_rfl

lemma c_start (s : State) (j : Fin 2) :
    economy.c j start.posted s = if j = s.1 then 1 else value s := by
  unfold economy
  rw [c_meanEconomy, start_mean]
  unfold clear; norm_num

lemma v_start (s : State) (j : Fin 2) {x : ℝ} (hx : 0 < x) :
    economy.v j start.posted s x = (if j = s.1 then 1 else value s) + 1 - x := by
  rw [← c_start]
  unfold economy
  rw [v_meanEconomy_apply j _ s hx, c_meanEconomy]
  change _ + 1 * (1 - x) = _
  ring

/-- In the low market, only the cheaper half of the firms sell, and the marginal value is `3/2`. -/
lemma low_market (s : State) :
    sales (start.posted s.1) (economy.v s.1 start.posted s) = 1 / 2 ∧
      marginalValue (start.posted s.1) (economy.v s.1 start.posted s) = 3 / 2 := by
  have hsales : sales (start.posted s.1) (economy.v s.1 start.posted s) = 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ≤ sales (start.posted s.1) (economy.v s.1 start.posted s) := by
      rw [le_sales_iff ⟨by norm_num, by norm_num⟩, start_posted _ ⟨by norm_num, by norm_num⟩,
        v_start s _ (by norm_num), ite_eq_left le_rfl, ite_eq_left rfl]
      norm_num
    refine le_antisymm (not_lt.1 fun h ↦ ?_) h1
    have h2 : sales (start.posted s.1) (economy.v s.1 start.posted s) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by linarith, sales_le_one _ _⟩
    have h3 := (le_sales_iff h2).1 le_rfl
    rw [start_posted _ h2, v_start s _ h2.1, ite_eq_right (not_le.2 h), ite_eq_left rfl] at h3
    linarith
  refine ⟨hsales, ?_⟩
  rw [marginalValue_eq_of_pos (by rw [hsales]; norm_num), hsales, v_start s _ (by norm_num),
    ite_eq_left rfl]
  norm_num

/-- What a firm sells in period `0` in the low market. -/
lemma share_low (s : State) (y : ℝ) :
    economy.σ s.1 y start.posted s = if y ≤ 3 / 2 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := low_market s
  change share y (start.posted s.1) (economy.v s.1 start.posted s) = _
  rcases lt_trichotomy y (3 / 2) with h | h | h
  · rw [share_of_lt (by rwa [h2]), ite_eq_left h.le]
  · rw [share_of_eq (by rw [h2, h]), ite_eq_left h.le]
    have h3 : (start.posted s.1).supplyBelow (3 / 2) = 0 := by
      refine le_antisymm ((start.posted s.1).supplyBelow_le le_rfl fun x hx ↦ ?_)
        (PostedPrice.supplyBelow_nonneg _ _)
      rw [start_posted _ hx]; split_ifs <;> norm_num
    unfold tieShare
    rw [h2, supply_low, h3, h1]; norm_num
  · rw [share_of_gt (by rwa [h2]), ite_eq_right (not_le.2 h)]

/-- In the high market, all units are sold, and the marginal value is `U`. -/
lemma high_market {s : State} {j : Fin 2} (hj : j ≠ s.1) :
    sales (start.posted j) (economy.v j start.posted s) = 1 ∧
      marginalValue (start.posted j) (economy.v j start.posted s) = value s := by
  have hsales : sales (start.posted j) (economy.v j start.posted s) = 1 := by
    refine le_antisymm (sales_le_one _ _) ?_
    rw [le_sales_iff ⟨one_pos, le_rfl⟩, start_posted _ ⟨one_pos, le_rfl⟩, v_start s _ one_pos,
      ite_eq_right (by norm_num), ite_eq_right hj]
    linarith [(value_mem s).1]
  refine ⟨hsales, ?_⟩
  rw [marginalValue_eq_one hsales, v_start s _ one_pos, ite_eq_right hj]; ring

/-- What a firm sells in period `0` in the high market. -/
lemma share_high {s : State} {j : Fin 2} (hj : j ≠ s.1) (y : ℝ) :
    economy.σ j y start.posted s = if y ≤ value s then 1 else 0 := by
  obtain ⟨h1, h2⟩ := high_market hj
  change share y (start.posted j) (economy.v j start.posted s) = _
  rw [share_of_sales_eq_one _ _ h1, ← marginalValue_eq_clearing h1, h2]

/-- What a firm that asks `y` sells in period `0`. -/
lemma share_start (s : State) (j : Fin 2) (y : ℝ) :
    economy.σ j y start.posted s =
      if j = s.1 then (if y ≤ 3 / 2 then 1 else 0) else if y ≤ value s then 1 else 0 := by
  split_ifs with h <;> first | (subst h; rw [share_low]; simp [*]) | (rw [share_high h]; simp [*])

/-- What a firm turns away in period `0` if it follows its rule: nothing in the low market, and in
the high market `U - 1` if it is one of the cheaper firms and `U - 3` otherwise. -/
def shift (i : Firm) : ℝ := if i ≤ half then 1 else 3

lemma away_start (s : State) (j : Fin 2) (i : Firm) :
    economy.q j (start j i) start.posted s = if j = s.1 then 0 else value s - shift i := by
  change turnedAway (start j i) (start.posted j) (economy.v j start.posted s) = _
  split_ifs with h
  · subst h
    refine (turnedAway_eq_zero_iff _ _ ((start s.1).mem i)).2 ?_
    rw [(low_market s).2, start_apply]; split_ifs <;> norm_num
  · have h1 : ∀ y : ℝ, 0 ≤ y → y < value s + 1 →
        (economy.v j start.posted s).demand y = value s + 1 - y := fun y h0 hy ↦ by
      have hc : clear (market.means start.posted) s j = value s := by
        rw [start_mean]; unfold clear; rw [ite_eq_right h]; norm_num
      have h2 :=
        DemandCurve.demand_linear (g := market.good j) (c := clear (market.means start.posted) s j)
        (s := market.b) (hc := feasible _ (market.means_mem start.posted) s j)
          (hs := ⟨le_rfl, market.b_le_B⟩)
        (y := y) h0 (by rw [hc]; exact hy)
      refine Eq.trans h2 ?_
      rw [hc]; change 1 + (value s - y) / 1 = _; ring
    have h3 := value_mem s
    unfold turnedAway shift
    rw [start_apply]
    split_ifs
    · rw [h1 _ (by norm_num) (by linarith [h3.1]), supply_low, max_eq_left (by linarith [h3.1])]
      ring
    · rw [h1 _ (by norm_num) (by linarith [h3.1]), supply_high, max_eq_left (by linarith [h3.1])]
      ring

/-! ### The prior and expected profits in period `0` -/

/-- Each market is low with probability `1/2`, and `U` is independent and uniform on `(3, 4)`. -/
abbrev prior : Measure State := (uniformOn (univ : Set (Fin 2))).prod volume

instance : IsProbabilityMeasure (uniformOn (univ : Set (Fin 2))) :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

/-- The expected value of a number that is `a` if market `j` is low and `f U` otherwise. -/
lemma integral_prior (j : Fin 2) (a : ℝ) {f : OpenUnit → ℝ} (hf : Integrable f) :
    ∫ s, (if j = s.1 then a else f s.2) ∂prior = (a + ∫ u, f u) / 2 := by
  have h1 : ∀ i : Fin 2, (uniformOn (univ : Set (Fin 2))).real {i} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
  have hset : MeasurableSet {s : State | j = s.1} := by
    have : MeasurableSet (Prod.fst ⁻¹' {j} : Set State) :=
      measurable_fst (measurableSet_singleton j)
    simpa [eq_comm, preimage] using this
  have hint : Integrable (fun s : State ↦ if j = s.1 then a else f s.2) prior :=
    Integrable.piecewise hset.nullMeasurableSet (integrable_const a).integrableOn
      (Integrable.comp_snd hf (uniformOn univ)).integrableOn
  rw [integral_prod _ hint, integral_fintype Integrable.of_finite, Fin.sum_univ_two, h1, h1]
  clear hint hset
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp; ring
  · simp; ring

/-- **Expected profits in period `0`**, as in Online Appendix OA.6. -/
theorem expected_profit (j : Fin 2) (y : ℝ) :
    ∫ s, (y - market.k j) * economy.σ j y start.posted s ∂prior =
      if y ≤ 3 / 2 then y else if y ≤ 3 then y / 2 else if y ≤ 4 then y * (4 - y) / 2 else 0 := by
  have hset : MeasurableSet {u : OpenUnit | y - 3 ≤ (u : ℝ)} :=
    measurableSet_le measurable_const measurable_subtype_coe
  have h1 : ∀ s : State, (y - market.k j) * economy.σ j y start.posted s =
      if j = s.1 then (if y ≤ 3 / 2 then y else 0) else
        ({u : OpenUnit | y - 3 ≤ (u : ℝ)}.indicator (fun _ ↦ y) s.2) := fun s ↦ by
    rw [share_start, show market.k j = 0 from rfl, sub_zero]
    unfold value
    have : y ≤ 3 + (s.2 : ℝ) ↔ y - 3 ≤ (s.2 : ℝ) := by constructor <;> intro h <;> linarith
    simp only [this, indicator, mem_ofPred_eq]
    split_ifs <;> simp
  simp only [h1]
  rw [integral_prior j _ ((integrable_const y).indicator hset), integral_indicator hset,
    setIntegral_const, smul_eq_mul]
  have hall : y ≤ 3 → volume.real {u : OpenUnit | y - 3 ≤ (u : ℝ)} = 1 := fun h ↦ by
    have : {u : OpenUnit | y - 3 ≤ (u : ℝ)} = univ := by
      ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [u.2.1]
    rw [this, probReal_univ]
  rcases le_or_gt y 3 with h3 | h3
  · rw [hall h3]
    split_ifs <;> ring
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.2 h3)]
  rcases le_or_gt y 4 with h4 | h4
  · rw [volume_openUnit_ge (by linarith) (by linarith), ite_eq_left h4]; ring
  · have : {u : OpenUnit | y - 3 ≤ (u : ℝ)} = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by
      have h5 : y - 3 ≤ (u : ℝ) := hu
      linarith [u.2.2]
    rw [this, ite_eq_right (not_le.2 h4)]; simp

/-- Both asks of period `0` maximise expected profit, which is `3/2`. -/
lemma start_best (j : Fin 2) (i : Firm) (y : ℝ) :
    ∫ s, (y - market.k j) * economy.σ j y start.posted s ∂prior ≤
      ∫ s, (start j i - market.k j) * economy.σ j (start j i) start.posted s ∂prior := by
  have h1 : ∫ s, (start j i - market.k j) * economy.σ j (start j i) start.posted s ∂prior =
      3 / 2 := by
    rw [start_apply]
    split_ifs
    · rw [expected_profit, ite_eq_left le_rfl]
    · rw [expected_profit, ite_eq_right (by norm_num), ite_eq_left le_rfl]
  rw [h1, expected_profit]
  split_ifs <;> nlinarith

/-! ### The equilibrium -/

/-- The plan of firm `i`: a firm that has turned nobody away asks one, and otherwise it infers
`U`. -/
def follow (i : Firm) : Plan market where
  p0 j := start j i
  p0_mem j := (start j).mem i
  F _ _ q := if q ≤ 0 then 1 else min 5 (max 0 (q + shift i - 5 / 16))
  F_mem j t q := by
    change 0 ≤ _ ∧ _ ≤ (5 : ℝ)
    split_ifs
    · norm_num
    · exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  measurable_F _ _ := Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- The asks on the path. -/
def asks (η : ℕ → State) (t : ℕ) : market.Asks :=
  if t = 0 then start else market.constAsks (target (η 0)) (target_mem _)

lemma asks_zero (η : ℕ → State) : asks η 0 = start := ite_eq_left rfl

lemma asks_of_pos (η : ℕ → State) {t : ℕ} (ht : 1 ≤ t) :
    asks η t = market.constAsks (target (η 0)) (target_mem _) := ite_eq_right (by omega)

lemma posted_of_pos (η : ℕ → State) {t : ℕ} (ht : 1 ≤ t) :
    (asks η t).posted = market.uni (target (η 0)) := by
  rw [asks_of_pos η ht, Market.posted_constAsks]

/-- Firms that follow their plans ask these prices. -/
lemma rule_hist (j : Fin 2) (i : Firm) (η : ℕ → State) (t : ℕ) :
    (follow i).rule j ((market.view ownC measurable_ownC j).hist ((follow i).rule j)
      (economy.truth j (noSignal j) (asks η) η) t) = asks η t j i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [asks_zero]; rfl
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [(follow i).rule_of_getLast j (View.getLast?_hist _ _ _), asks_of_pos η ht]
    change (follow i).F j _ (economy.q j (start j i) (asks η 0).posted (η 0)) = target (η 0) j
    rw [asks_zero, away_start]
    have h3 := value_mem (η 0)
    have hs : shift i ≤ 3 := by unfold shift; split_ifs <;> norm_num
    change (if _ ≤ (0 : ℝ) then (1 : ℝ) else _) = _
    unfold target
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd le_rfl h2
    · linarith [h3.1]
    · rw [sub_add_cancel, max_eq_right (by linarith [h3.1]), min_eq_right (by linarith [h3.2])]

lemma measurable_value : Measurable value :=
  measurable_const.add (measurable_subtype_coe.comp measurable_snd)

lemma measurable_target : Measurable target := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  exact Measurable.ite (measurable_fst (measurableSet_singleton j) |> fun h ↦ by
    simpa [eq_comm, preimage] using h) measurable_const (measurable_value.sub_const _)

lemma measurable_clear (j : Fin 2) : Measurable fun z : (Fin 2 → ℝ) × State ↦ clear z.1 z.2 j := by
  have h1 : MeasurableSet {z : (Fin 2 → ℝ) × State | j = z.2.1} := by
    have : MeasurableSet ((fun z : (Fin 2 → ℝ) × State ↦ z.2.1) ⁻¹' {j}) :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton j)
    simpa [eq_comm, preimage] using this
  have h2 : Measurable fun z : (Fin 2 → ℝ) × State ↦ z.1 z.2.1 := by
    have : (fun z : (Fin 2 → ℝ) × State ↦ z.1 z.2.1) = fun z ↦ if (0 : Fin 2) = z.2.1 then
        z.1 0 else z.1 1 := by
      funext z
      have : ∀ i : Fin 2, z.1 i = if (0 : Fin 2) = i then z.1 0 else z.1 1 :=
        Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      exact this _
    rw [this]
    refine Measurable.ite ?_ ((measurable_pi_apply 0).comp measurable_fst)
      ((measurable_pi_apply 1).comp measurable_fst)
    have : MeasurableSet ((fun z : (Fin 2 → ℝ) × State ↦ z.2.1) ⁻¹' {0}) :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton 0)
    simpa [eq_comm, preimage] using this
  exact Measurable.ite h1 measurable_const
    ((measurable_value.comp measurable_snd).add ((h2.sub_const _).div_const _))

lemma measurable_truth (j : Fin 2) : Measurable fun η : ℕ → State ↦
    economy.truth j (noSignal j) (asks η) η := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  have key : ∀ {p : (ℕ → State) → Fin 2 → ℝ}, Measurable p → (∀ η, p η ∈ market.A) →
      Measurable fun η : ℕ → State ↦ economy.v j (market.uni (p η)) (η t) := fun hp hpA ↦
    measurable_v_meanEconomy (measurable_clear j) hp hpA (measurable_pi_apply t)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h0 : ∀ η : ℕ → State, economy.v j start.posted (η 0) =
        economy.v j (market.uni (market.means start.posted)) (η 0) := fun η ↦
      v_meanEconomy_congr (by rw [Market.means_uni (market.means_mem _)])
    simp only [Economy.truth, asks_zero, h0]
    exact measurable_const.prodMk ((key measurable_const fun _ ↦ market.means_mem _).prodMk
      measurable_const)
  · simp only [Economy.truth, posted_of_pos _ ht]
    have h1 : Measurable fun η : ℕ → State ↦ target (η 0) :=
      measurable_target.comp (measurable_pi_apply 0)
    exact (Market.continuous_uni.measurable.comp h1).prodMk
      ((key h1 fun _ ↦ target_mem _).prodMk measurable_const)

/-- What a firm sells from period `1` on. -/
lemma share_later (s : State) (j : Fin 2) (y : ℝ) :
    economy.σ j y (market.uni (target s)) s = if y ≤ target s j then 1 else 0 := by
  have hp := target_mem s
  have hc : economy.cu (target s) s = target s := (cu_eq hp s).trans (clear_target s)
  rw [Economy.sales_uni_of_Z_nonneg _ hp, hc]
  rw [Economy.Z_nonneg_iff _ hp, hc]

lemma jointlyMeasurable (j : Fin 2) : JointlyMeasurable fun i ↦
    ((follow i).rule j : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ))) := fun n ↦ by
  have hs : MeasurableSet {x : Firm × (Fin n → ℝ × market.Obs Unit (ℝ × ℝ)) | x.1 ≤ half} :=
    measurable_fst measurableSet_Iic
  have e : (fun x : Firm × (Fin n → ℝ × market.Obs Unit (ℝ × ℝ)) ↦
      ((follow x.1).rule j : PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
        (List.ofFn x.2)) =
      fun x ↦ if x.1 ≤ half then (follow 0).rule j (List.ofFn x.2)
        else (follow 1).rule j (List.ofFn x.2) := by
    have h0 : (0 : Firm) ≤ half := half.2.1
    have h1 : ¬ (1 : Firm) ≤ half := fun h ↦ by
      have : (1 : ℝ) ≤ 1 / 2 := h
      norm_num at this
    have key : ∀ i i' : Firm, (i ≤ half ↔ i' ≤ half) → follow i = follow i' := fun i i' h ↦ by
      have e1 : ∀ j, start j i = start j i' := fun j ↦ by
        rw [start_apply, start_apply]; simp only [h]
      have e2 : shift i = shift i' := by unfold shift; simp only [h]
      unfold follow; congr 1
      · funext j; exact e1 j
      · rw [e2]
    funext x
    split_ifs with h
    · rw [key x.1 0 (by simp [h, h0])]
    · rw [key x.1 1 (by simp [h, h1])]
  rw [e]
  exact Measurable.ite hs (((follow 0).rule j).measurable' n |>.comp measurable_snd)
    (((follow 1).rule j).measurable' n |>.comp measurable_snd)

/-- **Price dispersion in equilibrium** (Online Appendix OA.6). There are economies with two
goods, `k_j = 0`, `A_j = [0,5]` and `b = B = κ = 1` and a prior with a continuum of permanent states
for which the assumptions of Theorem 5 on demand hold: clearing prices are continuous, the
comparison (22) holds, each market has one conditional clearing price, the boxes shrink to one
point, and demand readings identify demand curves. For every discount factor, there is a Nash
equilibrium under (C) in which half of the firms of each good ask `3/2` in period `0` and the others
`3`. From period `1` on, all firms ask the competitive prices. -/
theorem exists_dispersed_equilibrium {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ s, economy.ContinuousClearing s ∧ economy.DispersedComparison s ∧
      ∃ r, economy.IsRoot s r ∧ ⋂ n, Economy.boxes market r n = {target s}) ∧
    (∀ j, economy.DemandIdentified j) ∧
    ∃ (φ : ∀ j, Firm → PricingRule (market.good j) (market.Obs Unit (ℝ × ℝ)))
      (a : (ℕ → State) → ℕ → market.Asks),
      economy.IsNash ownC measurable_ownC noSignal (prior.map fun s _ ↦ s) β φ a ∧
      (∀ j, JointlyMeasurable (φ j)) ∧
      (∀ η j i, a η 0 j i = if i ≤ half then 3 / 2 else 3) ∧
      ∀ η, ∀ t, 1 ≤ t → ∀ j i, a η t j i = target (η 0) j := by
  have hconst : Measurable fun (s : State) (_ : ℕ) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  refine ⟨fun s ↦ ⟨continuousClearing_meanEconomy (continuous_clear s), dispersedComparison s, _,
    isRoot s, boxes_eq s⟩, demandIdentified, fun j i ↦ (follow i).rule j, asks, ?_,
      jointlyMeasurable,
    fun η j i ↦ by rw [asks_zero, start_apply], fun η t ht j i ↦ by rw [asks_of_pos η ht]; rfl⟩
  have hf : ∀ j, Measurable fun s : State ↦
      economy.truth j (noSignal j) (asks fun _ ↦ s) fun _ ↦ s :=
        fun j ↦ (measurable_truth j).comp hconst
  refine Economy.isNash_of_state hβ0 hβ1 hconst (fun j ↦ (measurable_truth j).aemeasurable) hf
    (Eventually.of_forall fun η t j ↦
      Eventually.of_forall fun i ↦ (rule_hist j i η t).symm) fun j i ↦ ?_
  have hprofit : ∀ t y (s : State),
      ((market.view ownC measurable_ownC j).comap _ (hf j)).profit t y s =
        (y - market.k j) * economy.σ j y (asks (fun _ ↦ s) t).posted s := fun t y s ↦ rfl
  refine View.isOptimal_of_first_period hβ0 hβ1 (fun y hy ↦ ?_)
    (Eventually.of_forall fun s t ht y hy ↦ ?_)
  · simp only [hprofit, asks_zero]
    exact start_best j i _
  · have h1 :
        (follow i).rule j (((market.view ownC measurable_ownC j).comap _ (hf j)).hist
          ((follow i).rule j) s t) = target s j := by
      rw [View.comap_hist]
      refine (rule_hist j i (fun _ ↦ s) t).trans ?_
      rw [asks_of_pos _ ht]; rfl
    have hy0 : 0 ≤ y := hy.1
    have h2 := (target_mem_Icc s j).1
    rw [h1, hprofit, hprofit, posted_of_pos _ ht, share_later, share_later, ite_eq_left le_rfl,
      show market.k j = 0 from rfl]
    split_ifs <;> linarith

end DispersedEquilibrium

end PostedPrices
