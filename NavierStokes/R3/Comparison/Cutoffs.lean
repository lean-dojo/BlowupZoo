/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth spatial cutoffs for whole-space comparison

The fixed bump is one on the unit ball and supported in the ball of radius two.
All scaled cutoffs are obtained from this same bump by dilation.  In particular,
the constants in their derivative estimates do not depend on the radius.

## Main definitions

* `cutoff`: the cutoff at spatial radius `R`.
* `weight`: the weight in the localized energy.
* `derivativeConstant`: a bound for the `n`th derivative of the unscaled bump.

## Main results

* `cutoff_iteratedFDeriv_le`: each derivative of the cutoff gains one inverse power of `R`.
* `cutoff_tendsto_one`: the cutoffs tend to one pointwise as `R → ∞`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the cutoffs `φ_R` and `χ_R = φ_R⁸`.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.ComparisonCutoffs

open ProblemStatement PDE
open NavierStokes.ProblemStatement (coordinateVector)

/-- The fixed bump with inner radius one and outer radius two. -/
noncomputable def baseBump : ContDiffBump (0 : ℝ^3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The unscaled cutoff. -/
def baseCutoff (x : ℝ^3) : ℝ := baseBump x

/-- The cutoff at spatial radius `R`; its estimates are stated for `0 < R`. -/
def cutoff (R : ℝ) (x : ℝ^3) : ℝ := baseCutoff (R⁻¹ • x)

/-- The weight in the localized energy. -/
def weight (R : ℝ) (x : ℝ^3) : ℝ := cutoff R x ^ 8

/-- The multiplier used to commute the pressure operator. -/
def multiplier (R : ℝ) (x : ℝ^3) : ℝ := cutoff R x ^ 2

/-- The base cutoff is smooth. -/
theorem baseCutoff_smooth : ContDiff ℝ ∞ baseCutoff := baseBump.contDiff

/-- The base cutoff has compact support. -/
theorem baseCutoff_hasCompactSupport : HasCompactSupport baseCutoff :=
  baseBump.hasCompactSupport

/-- Each scaled cutoff is smooth. -/
theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoff R) :=
  baseCutoff_smooth.comp (by fun_prop)

/-- Each scaled cutoff is nonnegative. -/
theorem cutoff_nonneg (R : ℝ) (x : ℝ^3) : 0 ≤ cutoff R x :=
  baseBump.nonneg

/-- Each scaled cutoff is at most one. -/
theorem cutoff_le_one (R : ℝ) (x : ℝ^3) : cutoff R x ≤ 1 :=
  baseBump.le_one

/-- Each scaled cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (R : ℝ) (x : ℝ^3) : cutoff R x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoff_nonneg R x, cutoff_le_one R x⟩

/-- `‖R⁻¹ x‖ = ‖x‖ / R` for `R > 0`. -/
theorem norm_scaled {R : ℝ} (hR : 0 < R) (x : ℝ^3) :
    ‖R⁻¹ • x‖ = ‖x‖ / R := by
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, div_eq_inv_mul]

/-- The cutoff at radius `R` equals one on the ball of radius `R`. -/
theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : ℝ^3} (hx : ‖x‖ ≤ R) :
    cutoff R x = 1 := by
  apply baseBump.one_of_mem_closedBall
  simpa [baseBump, norm_scaled hR, div_le_one hR] using hx

/-- The cutoff at radius `R` vanishes for `‖x‖ ≥ 2R`. -/
theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : ℝ^3} (hx : 2 * R ≤ ‖x‖) :
    cutoff R x = 0 := by
  apply baseBump.zero_of_le_dist
  simpa [baseBump, norm_scaled hR, le_div_iff₀ hR] using hx

/-- The cutoff at radius `R` has compact support. -/
theorem cutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff R) :=
  .intro (isCompact_closedBall (0 : ℝ^3) (2 * R)) fun _ hx ↦
    cutoff_eq_zero hR (by simpa using (not_le.1 (by simpa using hx)).le)

/-- The energy weight is smooth. -/
theorem weight_smooth (R : ℝ) : ContDiff ℝ ∞ (weight R) :=
  (cutoff_smooth R).pow 8

/-- The energy weight is nonnegative. -/
theorem weight_nonneg (R : ℝ) (x : ℝ^3) : 0 ≤ weight R x :=
  pow_nonneg (cutoff_nonneg R x) 8

/-- The energy weight is at most one. -/
theorem weight_le_one (R : ℝ) (x : ℝ^3) : weight R x ≤ 1 := by
  exact pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x)

/-- The energy weight has compact support. -/
theorem weight_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (weight R) := by
  change HasCompactSupport ((fun a : ℝ ↦ a ^ 8) ∘ cutoff R)
  exact (cutoff_hasCompactSupport hR).comp_left (by norm_num)

/-- The energy weight equals one on the ball of radius `R`. -/
theorem weight_eq_one {R : ℝ} (hR : 0 < R) {x : ℝ^3} (hx : ‖x‖ ≤ R) :
    weight R x = 1 := by simp [weight, cutoff_eq_one hR hx]

/-- Each derivative of the base cutoff is bounded by a positive constant. -/
private theorem exists_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^3, ‖iteratedFDeriv ℝ n baseCutoff x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (baseCutoff_hasCompactSupport.iteratedFDeriv n).exists_bound_of_continuous
    (ContDiff.continuous_iteratedFDeriv le_rfl (contDiff_infty.1 baseCutoff_smooth n))
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x ↦ (hC x).trans (le_max_right _ _)⟩

/-- A fixed positive bound for the `n`th derivative of the unscaled bump. -/
def derivativeConstant (n : ℕ) : ℝ := Classical.choose (exists_derivative_bound n)

/-- The derivative constants are positive. -/
theorem derivativeConstant_pos (n : ℕ) : 0 < derivativeConstant n :=
  (Classical.choose_spec (exists_derivative_bound n)).1

/-- The dilation `x ↦ R⁻¹ x`. -/
private def dilation (R : ℝ) : ℝ^3 →L[ℝ] ℝ^3 :=
  R⁻¹ • ContinuousLinearMap.id ℝ ℝ^3

/-- Each spatial derivative contributes precisely one inverse power of the radius. -/
private theorem cutoff_iteratedFDeriv_le {R : ℝ} (hR : 0 < R) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (cutoff R) x‖ ≤ derivativeConstant n / R ^ n := by
  change ‖iteratedFDeriv ℝ n (baseCutoff ∘ dilation R) x‖ ≤ _
  rw [(dilation R).iteratedFDeriv_comp_right (contDiff_infty.1 baseCutoff_smooth n) x le_rfl]
  calc
    ‖(iteratedFDeriv ℝ n baseCutoff (dilation R x)).compContinuousLinearMap
        (fun _ ↦ dilation R)‖
        ≤ ‖iteratedFDeriv ℝ n baseCutoff (dilation R x)‖ *
          ∏ _ : Fin n, ‖dilation R‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n baseCutoff (dilation R x)‖ * (R⁻¹) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ∏ _ : Fin n, ‖dilation R‖ ≤ ∏ _ : Fin n, R⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
            ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun x ↦
              (norm_scaled hR x).trans_le (div_eq_inv_mul _ _).le
        _ = (R⁻¹) ^ n := by simp
    _ ≤ derivativeConstant n * (R⁻¹) ^ n :=
      mul_le_mul_of_nonneg_right
        ((Classical.choose_spec (exists_derivative_bound n)).2 _) (by positivity)
    _ = derivativeConstant n / R ^ n := by simp [div_eq_mul_inv]

/-- The first derivative of the cutoff at radius `R` is at most `derivativeConstant 1 / R`. -/
theorem cutoff_fderiv_le {R : ℝ} (hR : 0 < R) (x : ℝ^3) :
    ‖fderiv ℝ (cutoff R) x‖ ≤ derivativeConstant 1 / R := by
  have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := cutoff R) (x := x) (n := 0)
  simp only [norm_iteratedFDeriv_zero] at hn
  rw [hn]
  simpa only [pow_one] using cutoff_iteratedFDeriv_le hR 1 x

/-- The second derivative of the cutoff at radius `R` is at most `derivativeConstant 2 / R²`. -/
theorem cutoff_second_fderiv_le {R : ℝ} (hR : 0 < R) (x : ℝ^3) :
    ‖fderiv ℝ (fderiv ℝ (cutoff R)) x‖ ≤ derivativeConstant 2 / R ^ 2 := by
  have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ (cutoff R))
    (x := x) (n := 0)
  simp only [norm_iteratedFDeriv_zero] at hn
  rw [hn, norm_iteratedFDeriv_fderiv]
  exact cutoff_iteratedFDeriv_le hR 2 x

/-- A second coordinate partial is bounded by the norm of the second derivative. -/
theorem norm_partial_partial_le {f : ℝ^3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : ℝ^3) :
    ‖∂[i] ∂[j] f x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [secondPartialDeriv_eq_fderiv i j hd]
  have hv (k : Fin 3) : ‖(EuclideanSpace.single k 1 : ℝ^3)‖ ≤ 1 := by simp
  exact ((fderiv ℝ (fderiv ℝ f) x _).unit_le_opNorm _ (hv j)).trans
    ((fderiv ℝ (fderiv ℝ f) x).unit_le_opNorm _ (hv i))

/-- The cutoffs tend to one pointwise as `R → ∞`. -/
theorem cutoff_tendsto_one (x : ℝ^3) :
    Tendsto (fun R : ℝ ↦ cutoff R x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (max ‖x‖ 1)] with R hR
  exact (cutoff_eq_one (one_pos.trans_le ((le_max_right _ _).trans hR))
    ((le_max_left _ _).trans hR)).symm

end NavierStokesR3.ComparisonCutoffs
