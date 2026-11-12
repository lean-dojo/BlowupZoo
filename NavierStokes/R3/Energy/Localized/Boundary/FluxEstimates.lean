/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.Localized.Difference
import NavierStokes.R3.Sobolev.Weighted.Basic
import NavierStokes.R3.Comparison.Cutoffs
import PDE.FDeriv.Laplacian.Continuity
import CAS.CEGA

/-!
# Non-pressure terms in the localized difference energy balance

In the localized energy balance of Lemma 10.5 the weight `φ⁸` has compact support while
the velocity difference need not. The cutoff terms other than the
pressure flux are bounded by the weighted `L⁶` norm and the `L²` norm of the difference, using
`‖∇²(φ_R⁸)‖ ≤ C R⁻²` (inside `weight_laplacian_flux_bound`).

## Main results

* `neg_coupling_le_weightedEnergy`: the coupling term is controlled by the weighted energy.
* `transport_flux_bound`: the transport flux through the cutoff.
* `weight_laplacian_flux_bound`: the Laplacian term is of order `R⁻² M²`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the coupling, transport and Laplacian terms of the difference energy.
-/

noncomputable section

open PDE (laplacian)
open Set Filter MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace NavierStokesR3.LocalizedFluxEstimates

open ProblemStatement Comparison
open NavierStokes.ProblemStatement (spatialDerivative coordinateVector)

/-- The indefinite coupling is controlled by the gradient of the reference
velocity and the compactly weighted energy. -/
theorem neg_coupling_le_weightedEnergy {χ : ℝ^3 → ℝ} {u w : VelocityField} {t G : ℝ}
    (hχ : Continuous χ) (hs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (hu : ContDiff ℝ 1 (fun x ↦ u (t, x)))
    (hw : Continuous (fun x ↦ w (t, x)))
    (hG : ∀ x, ‖spatialDerivative u t x‖ ≤ G) :
    -(∫ x, χ x * ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ) ≤
      G * weightedEnergy χ w t := by
  have hi : Integrable (fun x ↦ χ x * ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ) :=
    LocalizedDifferenceEnergy.integrable_cutoff_mul hχ hs
      (hw.inner ((hu.continuous_fderiv (by simp)).clm_apply hw))
  have he := LocalizedDifferenceEnergy.integrable_cutoff_mul hχ hs (hw.norm.pow 2)
  rw [← integral_neg]
  change (∫ x, -(χ x * ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ)) ≤
    G * (∫ x, χ x * ‖w (t, x)‖ ^ 2)
  rw [← integral_const_mul]
  apply integral_mono hi.neg (he.const_mul G)
  intro x
  change -(χ x * ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ) ≤
    G * (χ x * ‖w (t, x)‖ ^ 2)
  have h := NavierStokes.PeriodicUniqueness.nonlinear_energy_bound
    (spatialDerivative u t x) (w (t, x)) (hG x)
  nlinarith [mul_le_mul_of_nonneg_left h (hχ0 x)]

/-- The reference velocity vanishes in the cutoff derivative, leaving only
the difference velocity in the transport flux. -/
theorem transport_flux_bound {φ : ℝ^3 → ℝ} {u v : VelocityField} {t : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hu : Continuous (fun x ↦ u (t, x))) (hv : Continuous (fun x ↦ v (t, x)))
    (hw2 : MemLp (fun x ↦ (u - v) (t, x)) 2 volume)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L)
    (hvanish : ∀ x, fderiv ℝ (fun y ↦ φ y ^ 8) x (u (t, x)) = 0) :
    Integrable (fun x ↦ ‖(u - v) (t, x)‖ ^ 2 *
      fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x))) volume ∧
    |∫ x, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x))| ≤
      (8 * L) * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
        cutoffL6 φ (u - v) t ^ (3 / 2 : ℝ) := by
  have hw : Continuous (fun x ↦ (u - v) (t, x)) := hu.sub hv
  have hweighted := WeightedSobolev.memLp_cutoff_pow_smul hφ.continuous hs hw
    (by norm_num : (4 : ℕ) ≠ 0) 6
  obtain ⟨hT, hTb⟩ := WeightedInterpolation.cutoff_transport_bound
    hφ.continuous.aestronglyMeasurable hφ0 hw2 hweighted
  have hswitch (x : ℝ^3) : fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x)) =
      -fderiv ℝ (fun y ↦ φ y ^ 8) x ((u - v) (t, x)) := by cas
  -- `D(φ⁸) = 8φ⁷ Dφ`, and one power of `φ ∈ [0, 1]` is dropped.
  have hcut (x z : ℝ^3) : ‖fderiv ℝ (fun y ↦ φ y ^ 8) x z‖ ≤ (8 * L) * φ x ^ 6 * ‖z‖ := by
    have hφx := hφ.differentiable (by simp) x
    have h8 : fderiv ℝ (fun y ↦ φ y ^ 8) x = (8 * φ x ^ 7) • fderiv ℝ φ x := by
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_pow 8 (φ x)).comp_hasFDerivAt x hφx.hasFDerivAt).fderiv
    have h76 : φ x ^ 7 ≤ φ x ^ 6 := pow_le_pow_of_le_one (hφ0 x) (hφ1 x) (by norm_num)
    have hd : ‖fderiv ℝ φ x z‖ ≤ L * ‖z‖ :=
      ((fderiv ℝ φ x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg z))
    have h0 := hφ0 x
    rw [h8, _root_.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 8 * φ x ^ 7)]
    calc
      (8 * φ x ^ 7) * ‖fderiv ℝ φ x z‖ ≤ (8 * φ x ^ 7) * (L * ‖z‖) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = φ x ^ 7 * ((8 * L) * ‖z‖) := by ring
      _ ≤ φ x ^ 6 * ((8 * L) * ‖z‖) := mul_le_mul_of_nonneg_right h76 (by positivity)
      _ = (8 * L) * φ x ^ 6 * ‖z‖ := by ring
  have hbound (x : ℝ^3) :
      ‖‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x))‖ ≤
        (8 * L) * (φ x ^ 6 * ‖(u - v) (t, x)‖ ^ 3) := by
    rw [norm_mul, norm_pow, norm_norm, hswitch, norm_neg]
    calc
      ‖(u - v) (t, x)‖ ^ 2 *
          ‖fderiv ℝ (fun y ↦ φ y ^ 8) x ((u - v) (t, x))‖ ≤
          ‖(u - v) (t, x)‖ ^ 2 * ((8 * L) * φ x ^ 6 * ‖(u - v) (t, x)‖) :=
        mul_le_mul_of_nonneg_left (hcut x _) (sq_nonneg _)
      _ = _ := by ring
  have hmajor := hT.const_mul (8 * L)
  have hflux : Continuous (fun x ↦ ‖(u - v) (t, x)‖ ^ 2 *
      fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x))) :=
    (hw.norm.pow 2).mul (((hφ.pow 8).continuous_fderiv (by simp)).clm_apply hv)
  refine ⟨hmajor.mono' hflux.aestronglyMeasurable (Eventually.of_forall hbound), ?_⟩
  calc
    |∫ x, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (fun y ↦ φ y ^ 8) x (v (t, x))| ≤
        ∫ x, (8 * L) * (φ x ^ 6 * ‖(u - v) (t, x)‖ ^ 3) :=
      norm_integral_le_of_norm_le hmajor (Eventually.of_forall hbound)
    _ = (8 * L) * (∫ x, φ x ^ 6 * ‖(u - v) (t, x)‖ ^ 3) := integral_const_mul _ _
    _ ≤ (8 * L) * (comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
        cutoffL6 φ (u - v) t ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hTb (by positivity)
    _ = _ := by ring

/-- The unscaled energy weight `φ⁸`. -/
private def baseWeight (x : ℝ^3) : ℝ := ComparisonCutoffs.baseCutoff x ^ 8

/-- The unscaled weight is smooth. -/
private theorem baseWeight_smooth : ContDiff ℝ ∞ baseWeight :=
  ComparisonCutoffs.baseCutoff_smooth.pow 8

/-- The unscaled weight has compact support. -/
private theorem baseWeight_hasCompactSupport : HasCompactSupport baseWeight :=
  ComparisonCutoffs.baseCutoff_hasCompactSupport.comp_left
    (g := fun r : ℝ ↦ r ^ 8) (by norm_num)

/-- The second derivative of the unscaled weight is bounded by a positive constant. -/
private theorem exists_weight_second_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^3, ‖iteratedFDeriv ℝ 2 baseWeight x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (baseWeight_hasCompactSupport.iteratedFDeriv 2).exists_bound_of_continuous
    (ContDiff.continuous_iteratedFDeriv le_rfl (contDiff_infty.1 baseWeight_smooth 2))
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x ↦ (hC x).trans (le_max_right _ _)⟩

/-- A fixed derivative bound for the unscaled energy weight. -/
def weightSecondDerivativeConstant : ℝ := Classical.choose exists_weight_second_derivative_bound

/-- The dilation `x ↦ R⁻¹ x`. -/
private def weightDilation (R : ℝ) : ℝ^3 →L[ℝ] ℝ^3 :=
  R⁻¹ • ContinuousLinearMap.id ℝ ℝ^3

/-- The fixed constant in the inverse-square Laplacian estimate. -/
def weightLaplacianConstant : ℝ := 3 * weightSecondDerivativeConstant

/-- The Laplacian constant is positive. -/
theorem weightLaplacianConstant_pos : 0 < weightLaplacianConstant :=
  mul_pos (by norm_num) (Classical.choose_spec exists_weight_second_derivative_bound).1

/-- The Laplacian term in the energy identity is of order `R⁻² M²`, where `M` is the `L²`
norm of the velocity. The weight at radius `R` is the fixed weight `φ⁸` composed with the
dilation `x ↦ R⁻¹ x`, so each second derivative picks up a factor `R⁻²`. -/
theorem weight_laplacian_flux_bound {R : ℝ} (hR : 0 < R) {w : VelocityField} {t : ℝ}
    (hw2 : MemLp (fun x ↦ w (t, x)) 2 volume) :
    Integrable (fun x ↦ ‖w (t, x)‖ ^ 2 *
      ∑ i : Fin 3, ∂[i] ∂[i] (ComparisonCutoffs.weight R) x) volume ∧
      |∫ x, ‖w (t, x)‖ ^ 2 *
        ∑ i : Fin 3, ∂[i] ∂[i] (ComparisonCutoffs.weight R) x| ≤
          (weightLaplacianConstant / R ^ 2) * comparisonLpNorm 2 (fun x ↦ w (t, x)) ^ 2 := by
  have hdil : ‖weightDilation R‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun y ↦ ?_
    change ‖R⁻¹ • y‖ ≤ R⁻¹ * ‖y‖
    rw [ComparisonCutoffs.norm_scaled hR, div_eq_inv_mul]
  have hsecond (x : ℝ^3) : ‖fderiv ℝ (fderiv ℝ (ComparisonCutoffs.weight R)) x‖ ≤
      weightSecondDerivativeConstant / R ^ 2 := by
    have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
      (f := fderiv ℝ (ComparisonCutoffs.weight R)) (x := x) (n := 0)
    simp only [norm_iteratedFDeriv_zero] at hn
    rw [hn, norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ 2 (baseWeight ∘ weightDilation R) x‖ ≤ _
    rw [(weightDilation R).iteratedFDeriv_comp_right
      (contDiff_infty.1 baseWeight_smooth 2) x le_rfl]
    calc
      ‖(iteratedFDeriv ℝ 2 baseWeight (weightDilation R x)).compContinuousLinearMap
          (fun _ ↦ weightDilation R)‖ ≤
          ‖iteratedFDeriv ℝ 2 baseWeight (weightDilation R x)‖ *
            ∏ _ : Fin 2, ‖weightDilation R‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ 2 baseWeight (weightDilation R x)‖ * (R⁻¹) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc
          ∏ _ : Fin 2, ‖weightDilation R‖ ≤ ∏ _ : Fin 2, R⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hdil)
          _ = (R⁻¹) ^ 2 := by simp
      _ ≤ weightSecondDerivativeConstant * (R⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((Classical.choose_spec exists_weight_second_derivative_bound).2 _) (by positivity)
      _ = weightSecondDerivativeConstant / R ^ 2 := by simp [div_eq_mul_inv]
  have hK (x : ℝ^3) : ‖laplacian (ComparisonCutoffs.weight R) x‖ ≤
      weightLaplacianConstant / R ^ 2 := by
    calc
      ‖laplacian (ComparisonCutoffs.weight R) x‖ ≤
          ∑ i : Fin 3, ‖∂[i] ∂[i] (ComparisonCutoffs.weight R) x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, weightSecondDerivativeConstant / R ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          (ComparisonCutoffs.norm_partial_partial_le (ComparisonCutoffs.weight_smooth R)
            i i x).trans (hsecond x)
      _ = weightLaplacianConstant / R ^ 2 := by cas
  have hχ := ComparisonCutoffs.weight_smooth R
  have hlap : Continuous (laplacian (ComparisonCutoffs.weight R)) :=
    (hχ.of_le (by simp)).continuous_coordinate_laplacian
  have hsquare : Integrable (fun x ↦ ‖w (t, x)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).mp hw2
  have hmajor := hsquare.const_mul (weightLaplacianConstant / R ^ 2)
  have hbound (x : ℝ^3) :
      ‖‖w (t, x)‖ ^ 2 * laplacian (ComparisonCutoffs.weight R) x‖ ≤
        weightLaplacianConstant / R ^ 2 * ‖w (t, x)‖ ^ 2 := by
    rw [norm_mul, norm_pow, norm_norm]
    exact (mul_le_mul_of_nonneg_left (hK x) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ‖w (t, x)‖ ^ 2 * laplacian (ComparisonCutoffs.weight R) x)
      volume := (hw2.aestronglyMeasurable.norm.pow 2).mul hlap.aestronglyMeasurable
  refine ⟨hmajor.mono' hmeas (Eventually.of_forall hbound), ?_⟩
  calc
    |∫ x, ‖w (t, x)‖ ^ 2 * laplacian (ComparisonCutoffs.weight R) x| ≤
        ∫ x, weightLaplacianConstant / R ^ 2 * ‖w (t, x)‖ ^ 2 :=
      norm_integral_le_of_norm_le hmajor (Eventually.of_forall hbound)
    _ = weightLaplacianConstant / R ^ 2 * l2Sq (fun x ↦ w (t, x)) := integral_const_mul _ _
    _ = _ := by rw [← LpNormTools.lpNorm_two_sq_eq_l2Sq hw2.aestronglyMeasurable]

end NavierStokesR3.LocalizedFluxEstimates
