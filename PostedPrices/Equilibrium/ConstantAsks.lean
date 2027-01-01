/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import PostedPrices.Equilibrium.Information
public import PostedPrices.Learning.Optimality
public import PostedPrices.Learning.TwoStates

/-!
# Constant asks under two possible permanent economies

Under (S), sellers observe posted prices and their own sales. Suppose `p` is a competitive
equilibrium of `θ₀` and no good is in excess supply at `p` in `θ`. The prior mixes the constant
paths at `θ` and `θ₀` with weights `ε` and `1 - ε`.

`View.isOptimal_const_iff` compares asking the same price with testing a higher price.
`Economy.isNash_const_iff` gives the condition under which the constant rules are a Nash
equilibrium (Theorem 2(ii)).

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*. The numbers of sections, results and equations refer to the first circulating version
  of this paper, dated 1 January 2027.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public noncomputable section

namespace PostedPrices

/-! ### A seller that considers two states possible -/

namespace View

variable {g : Good} {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
  {V : View g Ω Obs} {β : ℝ} [MeasurableSingletonClass Obs]

/-- Ask `c` first. Ask `c` for ever if the first observation is `o`, and `p` if it is not. -/
def testRule (c p : ℝ) (hc : c ∈ g.A) (hp : p ∈ g.A) (o : Obs) : PricingRule g Obs where
  toFun l := by
    classical
    exact match l.getLast? with
      | none => c
      | some e => if e.2 = o then c else p
  mem' l := by
    rcases l.getLast? with _ | e
    · exact hc
    · dsimp only; split_ifs; exacts [hc, hp]
  measurable' n := by
    classical
    rcases n with _ | n
    · simp
    · have : ∀ f : Fin (n + 1) → ℝ × Obs, (List.ofFn f).getLast? = some (f (Fin.last n)) := by
        intro f
        rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn]
        simp [Fin.last]
      simp only [this]
      exact Measurable.ite ((measurable_snd.comp (measurable_pi_apply (Fin.last n)))
        (measurableSet_singleton o)) measurable_const measurable_const

lemma testRule_of_eq {c p : ℝ} {hc : c ∈ g.A} {hp : p ∈ g.A} {o : Obs} {l : List (ℝ × Obs)}
    {y : ℝ} (h : l.getLast? = some (y, o)) : testRule c p hc hp o l = c := by
  simp [testRule, h]

lemma testRule_of_ne {c p : ℝ} {hc : c ∈ g.A} {hp : p ∈ g.A} {o o' : Obs} {l : List (ℝ × Obs)}
    {y : ℝ} (h : l.getLast? = some (y, o')) (hne : o' ≠ o) : testRule c p hc hp o l = p := by
  simp [testRule, h, hne]

omit [MeasurableSingletonClass Obs] in
lemma laterProfit_nil (φ : PricingRule g Obs) (t : ℕ) (ω : Ω) :
    V.laterProfit φ [] t ω = V.profit t (φ (V.hist φ ω t)) ω := by
  simp only [laterProfit_eq]
  simp only [List.length_nil, zero_add]; rfl

omit [MeasurableSingletonClass Obs] in
lemma profit_eq (t : ℕ) (y : ℝ) (ω : Ω) : V.profit t y ω = (y - g.k) * V.sold t y ω := rfl

/-- The decision problem in Theorem 2(ii) mixes states `x` and `y` with weights `ε ∈ (0, 1)` and
`1 - ε`. The seller sells in full at asks up to `c` in `x` and up to `p ≤ c` in `y`, and
sells nothing above these thresholds. At any given ask and date, observations distinguish
the states exactly when sales differ. Always asking `p` is optimal exactly when `c - p ≤ (1
- β) ((1 - ε) / ε) (p - k)`. -/
theorem isOptimal_const_iff (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {x y : Ω}
    {c p : ℝ} (hc : c ∈ g.A) (hp : p ∈ g.A) (hpc : p ≤ c)
    (hx : ∀ t, ∀ z ∈ g.A, V.sold t z x = if z ≤ c then 1 else 0)
    (hy : ∀ t, ∀ z ∈ g.A, V.sold t z y = if z ≤ p then 1 else 0)
    (hsee : ∀ t, ∀ z ∈ g.A, V.see t z x = V.see t z y ↔ V.sold t z x = V.sold t z y) :
    V.IsOptimal (twoPoint ε x y) β (PricingRule.const p hp) ↔
      c - p ≤ (1 - β) * ((1 - ε) / ε) * (p - g.k) := by
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
  have hε0 := hε.1
  have hε1 : 0 < 1 - ε := sub_pos.2 hε.2
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hpk : 0 ≤ p - g.k := sub_nonneg.2 hp.1
  have hck : 0 ≤ c - g.k := sub_nonneg.2 hc.1
  have := isProbabilityMeasure_twoPoint hε' x y
  have hiff : c - p ≤ (1 - β) * ((1 - ε) / ε) * (p - g.k) ↔
      ε * (c - g.k) + β * (1 - ε) * (p - g.k) ≤ p - g.k := by
    rw [show (1 - β) * ((1 - ε) / ε) * (p - g.k) = ((1 - β) * (1 - ε) * (p - g.k)) / ε by ring,
      le_div_iff₀ hε0]
    constructor <;> intro h <;> linarith
  rw [hiff]
  -- the expected payoff of a rule
  have hval : ∀ (ψ : PricingRule g Obs) h, ∫ ω, V.payoff β ψ h ω ∂(twoPoint ε x y) =
      ∑' n, β ^ n * (ε * V.laterProfit ψ h n x + (1 - ε) * V.laterProfit ψ h n y) := by
    intro ψ h
    rw [integral_twoPoint hε' x y (measurable_payoff hβ0 hβ1 ψ h), payoff_eq, payoff_eq,
      ← tsum_mul_left,
      ← tsum_mul_left, ← ((summable_payoff hβ0 hβ1 ψ h x).mul_left ε).tsum_add
        ((summable_payoff hβ0 hβ1 ψ h y).mul_left (1 - ε))]
    exact tsum_congr fun n ↦ by ring
  have hconst : ∀ h, ∫ ω, V.payoff β (PricingRule.const p hp) h ω ∂(twoPoint ε x y) =
      (p - g.k) / (1 - β) := by
    intro h
    rw [hval]
    have : ∀ n, β ^ n * (ε * V.laterProfit (PricingRule.const p hp) h n x +
        (1 - ε) * V.laterProfit (PricingRule.const p hp) h n y) = β ^ n * (p - g.k) := by
      intro n
      simp only [laterProfit_eq]
      rw [PricingRule.const_apply, PricingRule.const_apply, profit_eq, profit_eq, hx _ _ hp,
        hy _ _ hp, ite_eq_left hpc, ite_eq_left le_rfl]
      ring
    simp only [this]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]
  constructor
  · -- if the condition fails, it is better to test the price `c`
    intro hopt
    rcases hpc.eq_or_lt with rfl | hpc'
    · have := mul_nonneg (mul_nonneg hβ.le hε1.le) hpk
      linarith
    set χ := testRule c p hc hp (V.see 0 c x) with hχ
    have h1 := (isOptimal_iff_setIntegral.1 hopt) [] (by simp) χ
    rw [event_nil, Measure.restrict_univ, hconst, hval] at h1
    have hχ0 : χ [] = c := rfl
    have hxask : ∀ t, χ (V.hist χ x t) = c := by
      intro t
      rcases t with _ | t
      · rfl
      · have := getLast?_hist (V := V) χ x t
        rw [hχ0] at this
        exact testRule_of_eq this
    have hne : V.see 0 c y ≠ V.see 0 c x := by
      intro h
      have := (hsee 0 c hc).1 h.symm
      rw [hx _ _ hc, hy _ _ hc, ite_eq_left le_rfl, ite_eq_right (not_le.2 hpc')] at this
      exact one_ne_zero this
    have hyask : ∀ t, χ (V.hist χ y (t + 1)) = p := by
      intro t
      have := getLast?_hist (V := V) χ y t
      rw [hχ0] at this
      exact testRule_of_ne this hne
    have hs : ∀ n, ε * V.laterProfit χ [] (n + 1) x + (1 - ε) * V.laterProfit χ [] (n + 1) y =
        ε * (c - g.k) + (1 - ε) * (p - g.k) := by
      intro n
      rw [laterProfit_nil, laterProfit_nil, hxask, hyask, profit_eq, profit_eq, hx _ _ hc,
        hy _ _ hp, ite_eq_left le_rfl, ite_eq_left le_rfl]
      ring
    have hs0 : ε * V.laterProfit χ [] 0 x + (1 - ε) * V.laterProfit χ [] 0 y = ε * (c - g.k) := by
      rw [laterProfit_nil, laterProfit_nil]
      simp only [hist_zero, hχ0]
      rw [profit_eq, profit_eq, hx _ _ hc, hy _ _ hc, ite_eq_left le_rfl,
        ite_eq_right (not_le.2 hpc')]
      ring
    have hsumm : Summable fun n ↦ β ^ n * (ε * V.laterProfit χ [] n x +
        (1 - ε) * V.laterProfit χ [] n y) := by
      refine (((summable_payoff hβ0 hβ1 χ [] x).mul_left ε).add
        ((summable_payoff hβ0 hβ1 χ [] y).mul_left (1 - ε))).congr fun n ↦ by ring
    rw [hsumm.tsum_eq_zero_add, hs0] at h1
    simp only [hs, pow_succ] at h1
    rw [show (fun n : ℕ ↦ β ^ n * β * (ε * (c - g.k) + (1 - ε) * (p - g.k))) =
      fun n ↦ β ^ n * (β * (ε * (c - g.k) + (1 - ε) * (p - g.k))) by funext n; ring,
      tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1] at h1
    rw [le_div_iff₀ hβ] at h1
    have h2 : (1 - β)⁻¹ * (β * (ε * (c - g.k) + (1 - ε) * (p - g.k))) * (1 - β) =
        β * (ε * (c - g.k) + (1 - ε) * (p - g.k)) := by field_simp
    linarith
  · intro hrest
    rw [isOptimal_iff_setIntegral]
    intro h hh ψ
    -- the seller sees the same in both states if it always asks `p`
    have hhist : ∀ t, V.hist (PricingRule.const p hp) x t =
        V.hist (PricingRule.const p hp) y t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h1 : V.see t p x = V.see t p y := (hsee t p hp).2 (by
          rw [hx _ _ hp, hy _ _ hp, ite_eq_left hpc, ite_eq_left le_rfl])
        rw [hist_succ, hist_succ, ih, PricingRule.const_apply, h1]
    have hmem : x ∈ V.event (PricingRule.const p hp) h ∧
        y ∈ V.event (PricingRule.const p hp) h := by
      have hxy : x ∈ V.event (PricingRule.const p hp) h ↔
          y ∈ V.event (PricingRule.const p hp) h := by
        simp only [event_eq, mem_ofPred_eq, hhist]
      by_contra hcon
      have hx' : x ∉ V.event (PricingRule.const p hp) h := fun h1 ↦ hcon ⟨h1, hxy.1 h1⟩
      have hy' : y ∉ V.event (PricingRule.const p hp) h := fun h1 ↦ hx' (hxy.2 h1)
      refine hh ?_
      have hm := measurableSet_event (V := V) (PricingRule.const p hp) h
      simp [twoPoint, Measure.dirac_apply' _ hm, hx', hy']
    have hres : (twoPoint ε x y).restrict (V.event (PricingRule.const p hp) h) =
        twoPoint ε x y := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hm := (measurableSet_event (V := V) (PricingRule.const p hp) h).compl
      change twoPoint ε x y (V.event (PricingRule.const p hp) h)ᶜ = 0
      simp [twoPoint, Measure.dirac_apply' _ hm, hmem.1, hmem.2]
    rw [hres, hconst, hval]
    -- a bound for the value of the future
    let Wne : ℝ := (ε * (c - g.k) + (1 - ε) * (p - g.k)) / (1 - β)
    let Weq : ℝ := (p - g.k) / (1 - β)
    have hWle : Weq ≤ Wne := by
      refine div_le_div_of_nonneg_right ?_ hβ.le
      have := mul_nonneg hε0.le (sub_nonneg.2 hpc); linarith
    have hWeq0 : 0 ≤ Weq := div_nonneg hpk hβ.le
    have hWne : Wne * (1 - β) = ε * (c - g.k) + (1 - ε) * (p - g.k) := div_mul_cancel₀ _ hβ.ne'
    have hWeq : Weq * (1 - β) = p - g.k := div_mul_cancel₀ _ hβ.ne'
    classical
    let W : ℕ → ℝ := fun n ↦ if V.path ψ x h n = V.path ψ y h n then Weq else Wne
    have hW0 : W 0 = Weq := by simp [W]
    have hWle' : ∀ n, W n ≤ Wne := fun n ↦ by simp only [W]; split_ifs; exacts [hWle, le_rfl]
    rw [← show Weq = (p - g.k) / (1 - β) from rfl, ← hW0]
    refine tsum_le_of_potential hβ0 (fun n ↦ add_nonneg
      (mul_nonneg hε0.le (laterProfit_nonneg _ _ _ _))
      (mul_nonneg hε1.le (laterProfit_nonneg _ _ _ _)))
      (fun n ↦ by simp only [W]; split_ifs; exacts [hWeq0, hWeq0.trans hWle]) fun n ↦ ?_
    set yx := ψ (V.path ψ x h n) with hyx
    set yy := ψ (V.path ψ y h n) with hyy
    have hyxA : yx ∈ g.A := ψ.mem _
    have hyyA : yy ∈ g.A := ψ.mem _
    have px : V.laterProfit ψ h n x = (yx - g.k) * (if yx ≤ c then 1 else 0) := by
      simp only [laterProfit_eq]; rw [profit_eq, hx _ _ (ψ.mem _)]
    have py : V.laterProfit ψ h n y = (yy - g.k) * (if yy ≤ p then 1 else 0) := by
      simp only [laterProfit_eq]; rw [profit_eq, hy _ _ (ψ.mem _)]
    have hβW : β * W (n + 1) ≤ β * Wne := mul_le_mul_of_nonneg_left (hWle' _) hβ0
    have bx : V.laterProfit ψ h n x ≤ c - g.k := by
      rw [px]; split_ifs with h1 <;> linarith
    have by' : V.laterProfit ψ h n y ≤ p - g.k := by
      rw [py]; split_ifs with h1 <;> linarith
    by_cases heq : V.path ψ x h n = V.path ψ y h n
    · have hWn : W n = Weq := by simp [W, heq]
      have hyxy : yy = yx := by rw [hyx, hyy, heq]
      rw [hWn]
      by_cases hin : p < yx ∧ yx ≤ c
      · -- a test
        have py0 : V.laterProfit ψ h n y = 0 := by
          rw [py, hyxy, ite_eq_right (not_le.2 hin.1), mul_zero]
        have h1 := mul_le_mul_of_nonneg_left bx hε0.le
        rw [py0, mul_zero, add_zero]
        have h2 : ε * (c - g.k) + β * Wne ≤ Weq := by
          have h3 : (ε * (c - g.k) + β * Wne) * (1 - β) =
              ε * (c - g.k) + β * (1 - ε) * (p - g.k) := by
            rw [add_mul, mul_assoc β, hWne]; ring
          exact le_of_mul_le_mul_right (by rw [h3, hWeq]; exact hrest) hβ
        linarith
      · -- the seller learns nothing
        have hsold : V.sold (h.length + n) yx x = V.sold (h.length + n) yx y := by
          rw [hx _ _ hyxA, hy _ _ hyxA]
          by_cases h1 : yx ≤ p
          · rw [ite_eq_left (h1.trans hpc), ite_eq_left h1]
          · rw [ite_eq_right (fun h2 ↦ hin ⟨not_le.1 h1, h2⟩), ite_eq_right h1]
        have hnext : V.path ψ x h (n + 1) = V.path ψ y h (n + 1) := by
          rw [path_succ, path_succ, ← hyx, ← hyy, hyxy, (hsee _ _ hyxA).2 hsold, heq]
        have hWn1 : W (n + 1) = Weq := by simp [W, hnext]
        have bx' : V.laterProfit ψ h n x ≤ p - g.k := by
          have e1 : V.laterProfit ψ h n x = (yx - g.k) * V.sold (h.length + n) yx y := by
            simp only [laterProfit_eq]; rw [profit_eq, ← hyx, hsold]
          rw [e1, hy _ _ hyxA]; split_ifs with h1 <;> linarith
        have h1 := mul_le_mul_of_nonneg_left bx' hε0.le
        have h2 := mul_le_mul_of_nonneg_left by' hε1.le
        rw [hWn1]
        linarith
    · have hWn : W n = Wne := by simp [W, heq]
      have h1 := mul_le_mul_of_nonneg_left bx hε0.le
      have h2 := mul_le_mul_of_nonneg_left by' hε1.le
      rw [hWn]
      linarith

end View

/-! ### Theorem 2 -/

namespace Economy

variable {J : Type*} [Fintype J] {M : Market J} {Θ : Type*} (E : Economy M Θ) {β : ℝ}

omit [Fintype J] in
/-- If all sellers ask the uniform prices `p`, posted prices are uniform. -/
lemma posted_eq_uni {a : M.Asks} {p : J → ℝ} (h : ∀ j i, a j i = p j) :
    p ∈ M.A ∧ a.posted = M.uni p := by
  have hp : p ∈ M.A := fun j ↦ by rw [← h j 0]; exact (a j).mem 0
  refine ⟨hp, funext fun j ↦ ?_⟩
  rw [Market.uni_apply (hp j)]
  exact (a j).posted_eq_uniform (hp j) (Eventually.of_forall (h j))

/-- Condition (13), under which it does not pay to test a higher price. -/
def Rest (β ε : ℝ) (p : J → ℝ) (θ : Θ) : Prop :=
  ∀ j, E.cu p θ j - p j ≤ (1 - β) * ((1 - ε) / ε) * (p j - M.k j)

/-- All sellers ask the uniform prices `p`. -/
def _root_.PostedPrices.Market.constAsks (M : Market J) (p : J → ℝ) (hp : p ∈ M.A) : M.Asks :=
  fun j ↦ AskProfile.const (p j) (hp j)

omit [Fintype J] in
@[simp] lemma _root_.PostedPrices.Market.posted_constAsks {p : J → ℝ} (hp : p ∈ M.A) :
    (M.constAsks p hp).posted = M.uni p := (posted_eq_uni fun _ _ ↦ rfl).2

/-- History-independent pricing rules with the common ask `p j` in market `j`. -/
def constRules {X : J → Type*} {Y : Type*} [∀ j, MeasurableSpace (X j)] [MeasurableSpace Y]
    (p : J → ℝ) (hp : p ∈ M.A) : ∀ j, Firm → PricingRule (M.good j) (M.Obs (X j) Y) :=
  fun j _ ↦ PricingRule.const (p j) (hp j)

omit [Fintype J] in
lemma sales_uni_of_Z_nonneg {p : J → ℝ} (hp : p ∈ M.A) {θ : Θ} {j : J} (hZ : 0 ≤ E.Z j p θ)
    (y : ℝ) : E.σ j y (M.uni p) θ = if y ≤ E.cu p θ j then 1 else 0 :=
  share_of_sales_eq_one _ _ (E.uniform_sold hp hZ).1

variable {E}

omit [Fintype J] in
/-- **Theorem 2(ii).** Suppose `p` clears in `θ₀` and all stock sells at `p` in `θ`. Under (S),
always posting `p` is a Nash equilibrium for the two-state prior exactly when the incentive
inequality `Rest` holds in every market. The weight of `θ` is `ε`. -/
theorem isNash_const_iff [Finite J] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {θ₀ θ : Θ} {p : J → ℝ} (hpW : p ∈ E.W θ₀)
    (hZ : ∀ j, 0 ≤ E.Z j p θ) {F : Filter Firm} [F.NeBot] :
    E.IsNashAlong F ownS measurable_ownS noSignal
      (twoPoint ε (fun _ ↦ θ) (fun _ ↦ θ₀)) β (constRules p hpW.1)
      (fun _ _ ↦ M.constAsks p hpW.1) ↔ E.Rest β ε p θ := by
  cases nonempty_fintype J
  have hp := hpW.1
  set Λ : Measure (ℕ → Θ) := twoPoint ε (fun _ ↦ θ) (fun _ ↦ θ₀) with hΛ
  -- market conditions
  let f : ∀ j, (ℕ → Θ) → ℕ → M.Cond j Unit := fun j η ↦
    E.truth j (noSignal j) (fun _ ↦ M.constAsks p hp) η
  have hmeas : ∀ j, AEMeasurable (f j) Λ := fun j ↦ by
    refine AEMeasurable.add_measure ?_ ?_ <;>
      exact (aemeasurable_dirac).smul_measure _
  have hbelief : ∀ j, E.belief noSignal Λ (fun _ _ ↦ M.constAsks p hp) j =
      twoPoint ε (f j fun _ ↦ θ) (f j fun _ ↦ θ₀) := by
    intro j
    have hdir : ∀ η : ℕ → Θ, (Measure.dirac η).map (f j) = Measure.dirac (f j η) := fun η ↦ by
      have h1 : f j =ᵐ[Measure.dirac η] fun _ ↦ f j η := by
        rw [ae_dirac_eq]; exact rfl
      rw [Measure.map_congr h1, Measure.map_const]; simp
    have h1 := AEMeasurable.map_add₀
      (aemeasurable_dirac.smul_measure (ENNReal.ofReal ε) : AEMeasurable (f j)
        (ENNReal.ofReal ε • Measure.dirac (fun _ ↦ θ)))
      (aemeasurable_dirac.smul_measure (ENNReal.ofReal (1 - ε)) : AEMeasurable (f j)
        (ENNReal.ofReal (1 - ε) • Measure.dirac (fun _ ↦ θ₀)))
    change Measure.map (f j) Λ = _
    rw [hΛ, twoPoint, h1, Measure.map_smul _ aemeasurable_dirac,
      Measure.map_smul _ aemeasurable_dirac, hdir, hdir]; rfl
  have hZ₀ : ∀ j, E.Z j p θ₀ = 0 := (E.mem_W_iff_Z hp).1 hpW
  have hiff : ∀ j, (M.view (X := Unit) ownS measurable_ownS j).IsOptimal
      (E.belief noSignal Λ (fun _ _ ↦ M.constAsks p hp) j) β (PricingRule.const (p j) (hp j)) ↔
      E.cu p θ j - p j ≤ (1 - β) * ((1 - ε) / ε) * (p j - M.k j) := by
    intro j
    rw [hbelief]
    have hsold : ∀ (η : Θ) t z, (M.view (X := Unit) ownS measurable_ownS j).sold t z
        (f j fun _ ↦ η) = E.σ j z (M.uni p) η := fun η t z ↦ by
      simp only [View.sold, Market.view, f, truth, Market.posted_constAsks]; rfl
    refine View.isOptimal_const_iff hβ0 hβ1 hε (E.cu_mem_A p θ j) (hp j)
      ((E.Z_nonneg_iff hp).1 (hZ j)) (fun t z _ ↦ ?_) (fun t z _ ↦ ?_) (fun t z hz ↦ ?_)
    · rw [hsold, E.sales_uni_of_Z_nonneg hp (hZ j)]
    · rw [hsold, E.sales_uni_of_Z_nonneg hp (hZ₀ j).ge, (E.Z_eq_zero_iff hp).1 (hZ₀ j)]
    · refine ⟨fun h ↦ Market.view_ownS_seesSales t z hz _ _ h, fun h ↦ ?_⟩
      simp only [View.sold, Market.view, f, truth] at h
      simp only [Market.view, f, truth, ownS, h, noSignal]
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := (h.optimal j).exists
    exact (hiff j).1 hi
  · intro h
    refine ⟨fun j t ↦ ((measurable_pi_apply t).comp_aemeasurable (hmeas j)),
      Eventually.of_forall fun η t j ↦ Eventually.of_forall fun i ↦ rfl, fun j ↦
      Eventually.of_forall fun i ↦ (hiff j).2 (h j)⟩

end Economy

end PostedPrices
