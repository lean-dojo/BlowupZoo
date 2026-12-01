/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.GradientDecay
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialTail

/-!
# Cubic decay of the actual eigenfunction gradient

Endpoint cancellation improves both terms of the Cartesian product rule.
The resulting inverse-cube derivative bound makes the dilation drift
square integrable, once local Lipschitz regularity handles the origin.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial Metric NormedSpace PDE.Analysis.Radial
open scoped Topology BigOperators
open PDE.Analysis.Radial (exists_norm_comp_normalize_le)

/-- A radial factor of either branch times a continuously differentiable field of the
normalized point has an inverse-cube Cartesian derivative bound away from zero. -/
theorem exists_inv_radius_cube_bound_physicalAngular {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (l : ℕ) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ physicalRadialMode scale l c ‖y‖ • H (normalize y)) x‖ ≤
        C / ‖x‖ ^ 3 := by
  obtain ⟨A, hA, hAbound⟩ := exists_norm_comp_normalize_le hH.continuous
  obtain ⟨D, hD, hDbound⟩ := exists_norm_comp_normalize_le
    (hH.continuous_fderiv (by norm_num))
  let C := 2 * scale ^ 2 * radialCoefficientBudget c 1 * (D + A)
  have hbudget := radialCoefficientBudget_nonneg c 1
  refine ⟨C, by dsimp [C]; positivity, fun x hx ↦ ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (norm_fderiv_radial_smul_normalize_le hx
    (hasDerivAt_physicalRadialMode scale l c ‖x‖).differentiableAt
    ((hH.differentiable (by norm_num)) (normalize x))).trans ?_
  calc
    _ ≤ (scale ^ 2 * radialCoefficientBudget c 1 / ‖x‖ ^ 2) * D * (2 / ‖x‖) +
        (2 * scale ^ 2 * radialCoefficientBudget c 1 / ‖x‖ ^ 3) * A :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_physicalRadialMode_le_inv_radius_sq hscale hr l c) (hDbound x)
            (norm_nonneg _) (by positivity)) (by positivity))
        (mul_le_mul (abs_deriv_physicalRadialMode_le_inv_radius_cube hscale hr l c)
          (hAbound x) (norm_nonneg _) (by positivity))
    _ = C / ‖x‖ ^ 3 := by dsimp [C]; field_simp

/-- Each meridional mode retains the cubic decay of its actual Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_cube_bound_fderiv_cartesianMeridionalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianMeridionalMode l) x‖ ≤ C / ‖x‖ ^ 3 := by
  rw [show B.cartesianMeridionalMode l = _ from funext (cartesianMeridionalMode_split B l)]
  exact exists_inv_radius_pow_bound_fderiv_add 3
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale l (fun m ↦ B.radial m l) _).differentiableAt
      ((contDiff_radialAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale l
        (polarCoefficients (fun m ↦ B.radial m l) l) _).differentiableAt
      ((contDiff_polarAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (exists_inv_radius_cube_bound_physicalAngular hscale l (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel (angularPolynomial L l)))
    (exists_inv_radius_cube_bound_physicalAngular hscale l
      (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel (angularPolynomial L l)))

/-- Each swirl mode retains the cubic decay of its actual Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_cube_bound_fderiv_cartesianAzimuthalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianAzimuthalMode l) x‖ ≤ C / ‖x‖ ^ 3 := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (cartesianAzimuthalMode_split B l)]
  exact exists_inv_radius_cube_bound_physicalAngular hscale 1 (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)))

/-- The full finite candidate has an inverse-cube gradient tail in every direction. -/
theorem CandidateCoefficients.exists_inv_radius_cube_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 3 :=
  exists_inv_radius_pow_bound_fderiv_sum_add 3 B.differentiableAt_cartesianMeridionalMode
    B.differentiableAt_cartesianAzimuthalMode
    (B.exists_inv_radius_cube_bound_fderiv_cartesianMeridionalMode hscale)
    (B.exists_inv_radius_cube_bound_fderiv_cartesianAzimuthalMode hscale)

/-- Local Lipschitz regularity extends the cubic majorant through the origin. -/
theorem CandidateCoefficients.exists_one_add_norm_cube_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3,
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 3 :=
  exists_one_add_norm_cube_bound_fderiv (B.exists_bound_fderiv_cartesianVelocity 1)
    (B.exists_inv_radius_cube_bound_fderiv_cartesianVelocity hscale)

end NavierStokes.SpectralProfile.Eigenpair
