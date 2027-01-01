/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Linearised stability for maps

Let `p` be a fixed point of a map `f` of a finite-dimensional real space that is differentiable at
`p`.

* `isAsymptoticallyStableAt_of_spectrum`: if all eigenvalues of the derivative are smaller than one
  in modulus, `p` is asymptotically stable;
* `not_isStableAt_of_spectrum`: if one of them is larger than one in modulus, `p` is unstable.

Mathlib does not contain these standard facts. The proof of the second one splits the complexified
space into the generalised eigenspaces for eigenvalues outside and inside the closed unit disc, and
shows that a cone around the first part is invariant.

## References

* Joshua S. Gans ⓡ Scott Duke Kominers, *Stability of an Equilibrium for a Competitive
  Economy*.
-/

open Set Filter Topology

@[expose] public noncomputable section

namespace PostedPrices

/-- A fixed point is stable if orbits stay close to it if they start close to it. -/
def IsStableAt {E : Type*} [TopologicalSpace E] (f : E → E) (p : E) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ t : ℕ, f^[t] x ∈ U

/-- A fixed point is asymptotically stable if it is stable and attracts nearby orbits. -/
def IsAsymptoticallyStableAt {E : Type*} [TopologicalSpace E] (f : E → E) (p : E) : Prop :=
  IsStableAt f p ∧ ∀ᶠ x in 𝓝 p, Tendsto (fun t : ℕ ↦ f^[t] x) atTop (𝓝 p)

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {p : E} {D : E →L[ℝ] E}

/-- A fixed point is asymptotically stable if some power of the derivative is a contraction. -/
theorem isAsymptoticallyStableAt_of_pow (hp : f p = p) (hD : HasFDerivAt f D p) {n : ℕ} (hn : 1 ≤ n)
    (h : ‖D ^ n‖ < 1) : IsAsymptoticallyStableAt f p := by
  set r := (‖D ^ n‖ + 1) / 2 with hr
  have hr0 : 0 < r := by have := norm_nonneg (D ^ n); positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hfix : ∀ k, f^[k] p = p := fun k ↦ Function.iterate_fixed hp k
  -- the `n`-th iterate is a contraction towards `p` near `p`
  have hF : ∀ᶠ x in 𝓝 p, ‖f^[n] x - p‖ ≤ r * ‖x - p‖ := by
    have h1 := (hD.iterate hp n).isLittleO.def (c := (1 - ‖D ^ n‖) / 2) (by linarith)
    filter_upwards [h1] with x hx
    rw [hfix] at hx
    calc ‖f^[n] x - p‖ = ‖(f^[n] x - p - (D ^ n) (x - p)) + (D ^ n) (x - p)‖ := by congr 1; abel
      _ ≤ (1 - ‖D ^ n‖) / 2 * ‖x - p‖ + ‖D ^ n‖ * ‖x - p‖ :=
        (norm_add_le _ _).trans (add_le_add hx ((D ^ n).le_opNorm _))
      _ = r * ‖x - p‖ := by rw [hr]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hF
  have hit : ∀ x, dist x p < δ → ∀ q : ℕ, dist (f^[n * q] x) p ≤ r ^ q * dist x p := by
    intro x hx q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : r ^ q * dist x p ≤ dist x p :=
        mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hr0.le hr1.le)
      have h2 := hball (ih.trans_lt (h1.trans_lt hx))
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, dist_eq_norm]
      refine h2.trans ?_
      rw [← dist_eq_norm, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hr0.le
  -- the first `n` iterates are continuous at `p`
  have hcont : ∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ k ∈ Finset.range n, f^[k] x ∈ U := by
    intro U hU
    refine (eventually_all_finset _).2 fun k _ ↦ ?_
    have := (hD.iterate hp k).continuousAt
    rw [ContinuousAt, hfix] at this
    exact this hU
  have hmod : ∀ x (t : ℕ), f^[t] x = f^[t % n] (f^[n * (t / n)] x) := fun x t ↦ by
    rw [← Function.iterate_add_apply, Nat.mod_add_div]
  have hδ' : ∀ᶠ x in 𝓝 p, dist x p < δ := Metric.ball_mem_nhds p hδ
  constructor
  · intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 (hcont U hU)
    filter_upwards [hδ', Metric.ball_mem_nhds p hε] with x hx (hx' : dist x p < ε) t
    rw [hmod]
    refine hεU ?_ _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
    exact ((hit x hx _).trans
      (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hr0.le hr1.le))).trans_lt hx'
  · filter_upwards [hδ'] with x hx
    rw [tendsto_def]
    intro U hU
    have h1 : Tendsto (fun q : ℕ ↦ f^[n * q] x) atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (dist x p)
      rw [zero_mul] at h2
      exact squeeze_zero (fun _ ↦ dist_nonneg) (hit x hx) h2
    have h3 := (h1.comp (Nat.tendsto_div_const_atTop (by omega : n ≠ 0))).eventually (hcont U hU)
    filter_upwards [h3] with t ht
    rw [mem_preimage, hmod]
    exact ht _ (Finset.mem_range.2 (Nat.mod_lt _ hn))

end Contraction

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma eventually_norm_pow_le (T : E →L[ℂ] E) {r : ℝ} (hr : 0 < r)
    (h : ∀ μ ∈ spectrum ℂ T, ‖μ‖ < r) :
    ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ≤ r ^ n := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  rcases subsingleton_or_nontrivial (E →L[ℂ] E) with hs | hs
  · refine Eventually.of_forall fun n ↦ ?_
    rw [Subsingleton.elim (T ^ n) 0, norm_zero]; positivity
  · have h1 : spectralRadius ℂ T < ENNReal.ofReal r := by
      have := spectrum.spectralRadius_lt_of_forall_lt T (r := ⟨r, hr.le⟩) fun z hz ↦ h z hz
      rwa [ENNReal.ofReal, Real.toNNReal_of_nonneg hr.le]
    have h2 := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T).eventually_lt_const h1
    filter_upwards [h2, eventually_gt_atTop 0] with n hn hn0
    have h3 := (ENNReal.ofReal_lt_ofReal_iff hr).1 hn
    calc ‖T ^ n‖ = (‖T ^ n‖ ^ (1 / n : ℝ)) ^ n := by
          rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne']
      _ ≤ r ^ n := pow_le_pow_left₀ (by positivity) h3.le n

lemma mem_spectrum_iff (T : E →L[ℂ] E) (μ : ℂ) :
    μ ∈ spectrum ℂ T ↔ ∃ x, x ≠ 0 ∧ T x = μ • x := by
  have h1 : spectrum ℂ T = spectrum ℂ (T : Module.End ℂ E) :=
    AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) E) (T : Module.End ℂ E)
  rw [h1, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨Module.End.mem_eigenspace_iff.2 h,
      hx⟩

/-- **A dominated splitting.** If `T` has an eigenvalue outside the closed unit disc, there is a
nonzero projection `P` that commutes with `T` such that some power of `T` expands the range of `P`,
and expands it more than the kernel. -/
theorem exists_splitting (T : E →L[ℂ] E) {l : ℂ} (hl : l ∈ spectrum ℂ T) (hl1 : 1 < ‖l‖) :
    ∃ P : E →L[ℂ] E, P ≠ 0 ∧ (∀ x, P (T x) = T (P x)) ∧ ∃ n : ℕ, 1 ≤ n ∧ ∃ m M : ℝ, 1 < m ∧ 0 ≤ M ∧
      M < m ∧ ∀ x, m * ‖P x‖ ≤ ‖(T ^ n) (P x)‖ ∧ ‖(T ^ n) (x - P x)‖ ≤ M * ‖x - P x‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  set S : Module.End ℂ E := (T : E →ₗ[ℂ] E) with hS
  set U : Submodule ℂ E := ⨆ μ ∈ {μ : ℂ | 1 < ‖μ‖}, S.maxGenEigenspace μ with hU
  set V : Submodule ℂ E := ⨆ μ ∈ {μ : ℂ | ‖μ‖ ≤ 1}, S.maxGenEigenspace μ with hV
  have hUV : IsCompl U V := by
    refine ⟨S.independent_maxGenEigenspace.disjoint_biSup_biSup ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro μ (h1 : 1 < ‖μ‖) (h2 : ‖μ‖ ≤ 1); linarith
    · rw [codisjoint_iff, eq_top_iff, ← S.iSup_maxGenEigenspace_eq_top]
      refine iSup_le fun μ ↦ ?_
      rcases lt_or_ge 1 ‖μ‖ with h | h
      · exact (le_biSup (fun μ ↦ S.maxGenEigenspace μ) (show μ ∈ {μ : ℂ | 1 < ‖μ‖} from h)).trans
          le_sup_left
      · exact (le_biSup (fun μ ↦ S.maxGenEigenspace μ) (show μ ∈ {μ : ℂ | ‖μ‖ ≤ 1} from h)).trans
          le_sup_right
  have hinv : ∀ s : Set ℂ, ∀ x ∈ ⨆ μ ∈ s, S.maxGenEigenspace μ, T x ∈ ⨆ μ ∈ s,
      S.maxGenEigenspace μ := by
    intro s x hx
    have : (⨆ μ ∈ s, S.maxGenEigenspace μ) ≤ (⨆ μ ∈ s, S.maxGenEigenspace μ).comap S :=
      iSup₂_le fun μ hμ y hy ↦ (le_biSup (fun μ ↦ S.maxGenEigenspace μ) hμ)
        (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl S) μ hy)
    exact this hx
  have hUT : ∀ x ∈ U, T x ∈ U := hinv _
  have hVT : ∀ x ∈ V, T x ∈ V := hinv _
  have heig : ∀ (μ : ℂ) (x : E), T x = μ • x → x ∈ S.maxGenEigenspace μ := fun μ x h ↦
    Module.End.mem_maxGenEigenspace S μ x |>.2 ⟨1, by
      rw [pow_one, LinearMap.sub_apply, sub_eq_zero]; exact h⟩
  -- the two restrictions
  set TU : U →L[ℂ] U := T.restrict hUT with hTU
  set TV : V →L[ℂ] V := T.restrict hVT with hTV
  have hspecU : ∀ μ ∈ spectrum ℂ TU, 1 < ‖μ‖ := by
    intro μ hμ
    obtain ⟨x, hx, h⟩ := (mem_spectrum_iff TU μ).1 hμ
    by_contra hcon
    have h1 : T x = μ • (x : E) := congrArg Subtype.val h
    have h2 : (x : E) ∈ V := (le_biSup (fun μ ↦ S.maxGenEigenspace μ)
      (show μ ∈ {μ : ℂ | ‖μ‖ ≤ 1} from not_lt.1 hcon)) (heig μ x h1)
    exact hx (Subtype.ext (Submodule.disjoint_def.1 hUV.disjoint x x.2 h2))
  have hspecV : ∀ μ ∈ spectrum ℂ TV, ‖μ‖ ≤ 1 := by
    intro μ hμ
    obtain ⟨x, hx, h⟩ := (mem_spectrum_iff TV μ).1 hμ
    by_contra hcon
    have h1 : T x = μ • (x : E) := congrArg Subtype.val h
    have h2 : (x : E) ∈ U := (le_biSup (fun μ ↦ S.maxGenEigenspace μ)
      (show μ ∈ {μ : ℂ | 1 < ‖μ‖} from not_le.1 hcon)) (heig μ x h1)
    exact hx (Subtype.ext (Submodule.disjoint_def.1 hUV.disjoint x h2 x.2))
  -- `T` is invertible on `U`, and the inverse is a contraction in the limit
  have hunit : IsUnit TU := by
    by_contra h
    have := hspecU 0 ((spectrum.zero_mem_iff ℂ).2 h)
    rw [norm_zero] at this; linarith
  obtain ⟨u, hu⟩ := hunit
  have hspecR : ∀ μ ∈ spectrum ℂ (↑u⁻¹ : U →L[ℂ] U), ‖μ‖ < 1 := by
    intro μ hμ
    have h1 := hspecU _ (hu ▸ spectrum.inv₀_mem_iff.2 hμ)
    rw [norm_inv] at h1
    by_contra hcon
    exact absurd (inv_le_one_of_one_le₀ (not_lt.1 hcon)) (not_le.2 h1)
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ ∈ spectrum ℂ (↑u⁻¹ : U →L[ℂ] U),
      ‖μ‖ < r := by
    rcases (spectrum ℂ (↑u⁻¹ : U →L[ℂ] U)).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [h]⟩
    · obtain ⟨z, hz, hmax⟩ := (spectrum.isCompact (𝕜 := ℂ) (↑u⁻¹ : U →L[ℂ] U)).exists_isMaxOn h
        continuous_norm.continuousOn
      have h1 := hspecR z hz
      refine ⟨(‖z‖ + 1) / 2, by positivity, by linarith, fun μ hμ ↦ ?_⟩
      have h2 : ‖μ‖ ≤ ‖z‖ := hmax hμ
      linarith
  set r' := (1 + r⁻¹) / 2 with hr'
  have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hr'1 : 1 < r' := by rw [hr']; linarith
  have hr'2 : r' < r⁻¹ := by rw [hr']; linarith
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := (((eventually_norm_pow_le _ hr0 hr).and
    (eventually_norm_pow_le TV (zero_lt_one.trans hr'1) fun μ hμ ↦ (hspecV μ hμ).trans_lt hr'1)).and
      (eventually_ge_atTop 1)).exists
  have hpow : ∀ (W : Submodule ℂ E) (hW : ∀ x ∈ W, T x ∈ W) (n : ℕ) (x : W),
      (((T.restrict hW) ^ n) x : E) = (T ^ n) x := by
    intro W hW n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ]; exact ih _
  set P : E →L[ℂ] E := LinearMap.toContinuousLinearMap (U.projection V hUV) with hP
  have hPU : ∀ x, P x ∈ U := fun x ↦ Submodule.projection_apply_mem hUV x
  have hPV : ∀ x, x - P x ∈ V := fun x ↦ by
    rw [← Submodule.ker_projection hUV, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (Submodule.projection_apply_of_mem_left hUV (hPU x)).symm
  have hPof : ∀ x ∈ U, P x = x := fun x hx ↦ Submodule.projection_apply_of_mem_left hUV hx
  have hPof' : ∀ x ∈ V, P x = 0 := fun x hx ↦ (Submodule.projection_apply_eq_zero_iff hUV).2 hx
  refine ⟨P, ?_, fun x ↦ ?_, n, hn, (r ^ n)⁻¹, r' ^ n, ?_, by positivity, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · -- `P` does not vanish on the eigenvectors of `l`
    intro h0
    obtain ⟨x, hx, h⟩ := (mem_spectrum_iff T l).1 hl
    have h2 : x ∈ U := (le_biSup (fun μ ↦ S.maxGenEigenspace μ)
      (show l ∈ {μ : ℂ | 1 < ‖μ‖} from hl1)) (heig l x h)
    exact hx (by rw [← hPof x h2, h0]; rfl)
  · conv_lhs => rw [show x = P x + (x - P x) by abel, map_add, map_add]
    rw [hPof _ (hUT _ (hPU x)), hPof' _ (hVT _ (hPV x)), add_zero]
  · exact (one_lt_inv₀ (by positivity)).2 (pow_lt_one₀ hr0.le hr1 (by omega))
  · rw [← inv_pow]; exact pow_lt_pow_left₀ hr'2 (by linarith) (by omega)
  · rw [inv_mul_le_iff₀ (by positivity)]
    have h3 : (↑u⁻¹ : U →L[ℂ] U) ^ n * TU ^ n = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul]
    have h4 : (⟨P x, hPU x⟩ : U) = ((↑u⁻¹ : U →L[ℂ] U) ^ n) ((TU ^ n) ⟨P x, hPU x⟩) := by
      rw [← mul_apply_eq_comp, h3]; rfl
    have h5 := ((↑u⁻¹ : U →L[ℂ] U) ^ n).le_of_opNorm_le h1 ((TU ^ n) ⟨P x, hPU x⟩)
    rw [← h4] at h5
    have h6 : ‖(TU ^ n) ⟨P x, hPU x⟩‖ = ‖(T ^ n) (P x)‖ := by
      rw [← hpow U hUT n ⟨P x, hPU x⟩]; rfl
    rw [h6] at h5
    exact h5
  · have h5 := (TV ^ n).le_of_opNorm_le h2 ⟨x - P x, hPV x⟩
    have h6 : ‖(TV ^ n) ⟨x - P x, hPV x⟩‖ = ‖(T ^ n) (x - P x)‖ := by
      rw [← hpow V hVT n ⟨x - P x, hPV x⟩]; rfl
    rw [h6] at h5
    exact h5

omit [FiniteDimensional ℂ E] in
/-- **The cone argument.** Suppose that `A` expands the range of a projection, and expands it more
than the kernel. Then sequences that nearly follow `A` and start in the direction of a point outside
the kernel are unbounded. -/
theorem unbounded_of_splitting {A P : E →L[ℂ] E} (hcomm : ∀ x, P (A x) = A (P x)) {m M : ℝ}
    (hm : 1 < m) (hM : 0 ≤ M) (hMm : M < m)
    (hAP : ∀ x, m * ‖P x‖ ≤ ‖A (P x)‖ ∧ ‖A (x - P x)‖ ≤ M * ‖x - P x‖) {x₀ : E} (hx₀ : P x₀ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ y : ℕ → E, (∃ s : ℂ, s ≠ 0 ∧ y 0 = s • x₀) →
      (∀ t, ‖y (t + 1) - A (y t)‖ ≤ η * ‖y t‖) → ¬ ∃ C, ∀ t, ‖y t‖ ≤ C := by
  set w₀ := ‖P x₀‖ with hw₀
  have hw₀0 : 0 < w₀ := norm_pos_iff.2 hx₀
  set z₀ := ‖x₀ - P x₀‖ with hz₀
  have hz₀0 : 0 ≤ z₀ := norm_nonneg _
  -- the opening of the cone
  set c := w₀ / (z₀ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcz : c * z₀ ≤ w₀ := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set K := 1 + ‖P‖ with hK
  have hP0 : 0 ≤ ‖P‖ := norm_nonneg P
  have hK0 : 0 < K := by positivity
  have hPK : ∀ e, ‖P e‖ ≤ K * ‖e‖ := fun e ↦
    (P.le_opNorm e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hQK : ∀ e, ‖e - P e‖ ≤ K * ‖e‖ := fun e ↦
    (norm_sub_le _ _).trans (by have := P.le_opNorm e; rw [hK, add_mul, one_mul]; linarith)
  set ε := min ((m - M) / (1 + c)) ((m - 1) / 2) with hε
  have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by linarith)
  have hε1 : ε * (1 + c) ≤ m - M := by
    have := min_le_left ((m - M) / (1 + c)) ((m - 1) / 2)
    rwa [← hε, le_div_iff₀ (by linarith)] at this
  have hε2 : ε ≤ (m - 1) / 2 := min_le_right _ _
  refine ⟨ε / (K * (1 + c⁻¹)), by positivity, fun y hy0 hy ↦ ?_⟩
  -- one step
  have hstep : ∀ t, c * ‖y t - P (y t)‖ ≤ ‖P (y t)‖ →
      (m - ε) * ‖P (y t)‖ ≤ ‖P (y (t + 1))‖ ∧
        c * ‖y (t + 1) - P (y (t + 1))‖ ≤ ‖P (y (t + 1))‖ := by
    intro t ht
    set w := ‖P (y t)‖ with hw
    set z := ‖y t - P (y t)‖ with hz
    have hw0 : 0 ≤ w := norm_nonneg _
    set e := y (t + 1) - A (y t) with he
    have hye : y (t + 1) = A (y t) + e := by rw [he]; abel
    have hyn : ‖y t‖ ≤ (1 + c⁻¹) * w := by
      have h1 : ‖y t‖ ≤ w + z := by
        calc ‖y t‖ = ‖P (y t) + (y t - P (y t))‖ := by congr 1; abel
          _ ≤ w + z := norm_add_le _ _
      have h2 : z ≤ c⁻¹ * w := by rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]; exact ht
      linarith
    have hen : K * ‖e‖ ≤ ε * w := by
      calc K * ‖e‖ ≤ K * (ε / (K * (1 + c⁻¹)) * ((1 + c⁻¹) * w)) :=
            mul_le_mul_of_nonneg_left ((hy t).trans (mul_le_mul_of_nonneg_left hyn (by positivity)))
              hK0.le
        _ = ε * w := by field_simp
    have h1 : (m - ε) * w ≤ ‖P (y (t + 1))‖ := by
      have h2 : m * w ≤ ‖A (P (y t))‖ := (hAP (y t)).1
      have h3 : ‖A (P (y t))‖ ≤ ‖P (y (t + 1))‖ + ‖P e‖ := by
        have : A (P (y t)) = P (y (t + 1)) - P e := by rw [hye, map_add, hcomm]; abel
        rw [this]; exact norm_sub_le _ _
      have := hPK e
      linarith
    refine ⟨h1, ?_⟩
    have h2 : ‖y (t + 1) - P (y (t + 1))‖ ≤ M * z + ε * w := by
      have : y (t + 1) - P (y (t + 1)) = A (y t - P (y t)) + (e - P e) := by
        have h3 : P (y (t + 1)) = A (P (y t)) + P e := by rw [hye, map_add, hcomm]
        calc y (t + 1) - P (y (t + 1)) = (A (y t) + e) - (A (P (y t)) + P e) := by rw [h3, ← hye]
          _ = _ := by rw [map_sub A]; abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (hAP (y t)).2 ((hQK e).trans hen))
    calc c * ‖y (t + 1) - P (y (t + 1))‖ ≤ c * (M * z + ε * w) :=
           mul_le_mul_of_nonneg_left h2 hc0.le
      _ = M * (c * z) + c * ε * w := by ring
      _ ≤ M * w + c * ε * w := by gcongr
      _ ≤ (m - ε) * w := by nlinarith
      _ ≤ _ := h1
  obtain ⟨s, hs, hs0⟩ := hy0
  have hs1 : 0 < ‖s‖ := norm_pos_iff.2 hs
  have h0 : c * ‖y 0 - P (y 0)‖ ≤ ‖P (y 0)‖ := by
    rw [hs0, map_smul, ← smul_sub, norm_smul, norm_smul]
    nlinarith
  have hall : ∀ t, ((1 + m) / 2) ^ t * (‖s‖ * w₀) ≤ ‖P (y t)‖ ∧ c * ‖y t - P (y t)‖ ≤
      ‖P (y t)‖ := by
    intro t
    induction t with
    | zero => refine ⟨?_, h0⟩; rw [pow_zero, one_mul, hs0, map_smul, norm_smul]
    | succ t ih =>
      have h1 := hstep t ih.2
      refine ⟨?_, h1.2⟩
      calc ((1 + m) / 2) ^ (t + 1) * (‖s‖ * w₀) =
             (1 + m) / 2 * (((1 + m) / 2) ^ t * (‖s‖ * w₀)) := by ring
        _ ≤ (1 + m) / 2 * ‖P (y t)‖ := mul_le_mul_of_nonneg_left ih.1 (by linarith)
        _ ≤ (m - ε) * ‖P (y t)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ _ := h1.1
  rintro ⟨C, hC⟩
  have hgrow : Tendsto (fun t : ℕ ↦ ((1 + m) / 2) ^ t * (‖s‖ * w₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by positivity)
  obtain ⟨t, ht⟩ := (hgrow.eventually_gt_atTop (K * C)).exists
  have h1 := (hall t).1.trans (hPK (y t))
  have h2 := mul_le_mul_of_nonneg_left (hC t) hK0.le
  linarith

end Spectrum

section Real

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A real vector as a complex vector. -/
def cvec (x : J → ℝ) : J → ℂ := fun j ↦ (x j : ℂ)

omit [DecidableEq J] in
lemma norm_cvec (x : J → ℝ) : ‖cvec x‖ = ‖x‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 2
  funext j
  exact NNReal.eq (Complex.norm_real _)

/-- The matrix of a real linear map, with complex entries. -/
def cmatrix (D : (J → ℝ) →L[ℝ] (J → ℝ)) : Matrix J J ℂ :=
  (LinearMap.toMatrix' (D : (J → ℝ) →ₗ[ℝ] (J → ℝ))).map (algebraMap ℝ ℂ)

/-- The complexification of a real linear map. -/
def cmap (D : (J → ℝ) →L[ℝ] (J → ℝ)) : (J → ℂ) →L[ℂ] (J → ℂ) :=
  Module.End.toContinuousLinearMap (𝕜 := ℂ) (J → ℂ) (Matrix.toLinAlgEquiv' (cmatrix D))

lemma spectrum_cmap (D : (J → ℝ) →L[ℝ] (J → ℝ)) : spectrum ℂ (cmap D) = spectrum ℂ (cmatrix D) := by
  unfold cmap
  rw [AlgEquiv.spectrum_eq, AlgEquiv.spectrum_eq]

lemma cmap_cvec (D : (J → ℝ) →L[ℝ] (J → ℝ)) (x : J → ℝ) : cmap D (cvec x) = cvec (D x) := by
  have h : D x = (LinearMap.toMatrix' (D : (J → ℝ) →ₗ[ℝ] (J → ℝ))).mulVec x := by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  change (cmatrix D).mulVec (cvec x) = cvec (D x)
  rw [h]
  funext j
  simp [cmatrix, cvec, Matrix.mulVec, dotProduct]

lemma cmap_pow_cvec (D : (J → ℝ) →L[ℝ] (J → ℝ)) (n : ℕ) (x : J → ℝ) :
    (cmap D ^ n) (cvec x) = cvec ((D ^ n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, cmap_cvec, ih]; rfl

variable {f : (J → ℝ) → (J → ℝ)} {p : J → ℝ} {D : (J → ℝ) →L[ℝ] (J → ℝ)}

/-- **Linearised stability.** A fixed point is asymptotically stable if all eigenvalues of the
derivative are smaller than one in modulus. -/
theorem isAsymptoticallyStableAt_of_spectrum (hp : f p = p) (hD : HasFDerivAt f D p)
    (h : ∀ μ ∈ spectrum ℂ (cmatrix D), ‖μ‖ < 1) : IsAsymptoticallyStableAt f p := by
  have h1 : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ ∈ spectrum ℂ (cmap D), ‖μ‖ < r := by
    rw [← spectrum_cmap] at h
    rcases (spectrum ℂ (cmap D)).eq_empty_or_nonempty with h' | h'
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [h']⟩
    · obtain ⟨z, hz, hmax⟩ := (spectrum.isCompact (𝕜 := ℂ) (cmap D)).exists_isMaxOn h'
        continuous_norm.continuousOn
      have h1 := h z hz
      refine ⟨(‖z‖ + 1) / 2, by positivity, by linarith, fun μ hμ ↦ ?_⟩
      have h2 : ‖μ‖ ≤ ‖z‖ := hmax hμ
      linarith
  obtain ⟨r, hr0, hr1, hr⟩ := h1
  obtain ⟨n, h1, hn⟩ := ((eventually_norm_pow_le _ hr0 hr).and (eventually_ge_atTop 1)).exists
  refine isAsymptoticallyStableAt_of_pow hp hD hn (lt_of_le_of_lt ?_
    (pow_lt_one₀ hr0.le hr1 (Nat.one_le_iff_ne_zero.1 hn) : r ^ n < 1))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← norm_cvec, ← norm_cvec x, ← cmap_pow_cvec]
  exact (cmap D ^ n).le_of_opNorm_le h1 _

/-- **Linearised instability.** A fixed point is unstable if an eigenvalue of the derivative is
larger than one in modulus. -/
theorem not_isStableAt_of_spectrum (hp : f p = p) (hD : HasFDerivAt f D p) {l : ℂ}
    (hl : l ∈ spectrum ℂ (cmatrix D)) (hl1 : 1 < ‖l‖) : ¬ IsStableAt f p := by
  intro hst
  rw [← spectrum_cmap] at hl
  obtain ⟨P, hP0, hcomm, n, hn, m, M, hm, hM, hMm, hAP⟩ := exists_splitting (cmap D) hl hl1
  -- a real direction that `P` does not annihilate
  obtain ⟨x₀, hx₀⟩ : ∃ x : J → ℝ, P (cvec x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hP0 (ContinuousLinearMap.coe_injective ?_)
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have h1 := hcon (Pi.single j 1)
    have h2 : cvec (Pi.single j 1 : J → ℝ) = Pi.single j 1 := by
      funext l
      unfold cvec
      by_cases h : l = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [h2] at h1
    simpa using h1
  have hcommn : ∀ x, P ((cmap D ^ n) x) = (cmap D ^ n) (P x) := by
    have : ∀ k x, P ((cmap D ^ k) x) = (cmap D ^ k) (P x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ, mul_apply_eq_comp, ih, mul_apply_eq_comp, hcomm]
    exact this n
  obtain ⟨η, hη, hunb⟩ := unbounded_of_splitting hcommn hm hM hMm hAP hx₀
  have hfix : f^[n] p = p := Function.iterate_fixed hp n
  -- near `p`, the error of the linear approximation is small
  have h1 := (hD.iterate hp n).isLittleO.def hη
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  -- a point near `p` in the direction `x₀`
  have h2 := hst _ (Metric.ball_mem_nhds p hε)
  have h3 : Tendsto (fun s : ℝ ↦ p + s • x₀) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ ↦ p + s • x₀ := by fun_prop
    have h4 := this.tendsto 0
    rw [zero_smul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h3.eventually h2).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  refine hunb (fun t ↦ cvec (f^[n * t] (p + s • x₀) - p)) ⟨(s : ℂ), by exact_mod_cast hs0.ne', ?_⟩
    (fun t ↦ ?_) ⟨ε, fun t ↦ ?_⟩
  · funext j
    simp [cvec]
  · have h4 := hball (hs (n * t))
    rw [hfix] at h4
    have h5 :
        cvec (f^[n * (t + 1)] (p + s • x₀) - p) - (cmap D ^ n) (cvec (f^[n * t] (p + s • x₀) - p)) =
        cvec (f^[n] (f^[n * t] (p + s • x₀)) - p - (D ^ n) (f^[n * t] (p + s • x₀) - p)) := by
      rw [cmap_pow_cvec, Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
      funext j
      simp [cvec]
    rw [h5, norm_cvec, norm_cvec]
    exact h4
  · rw [norm_cvec, ← dist_eq_norm]
    exact (hs (n * t)).le

end Real

end PostedPrices
