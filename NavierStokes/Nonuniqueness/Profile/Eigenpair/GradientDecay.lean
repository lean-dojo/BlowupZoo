/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Decay
public import NavierStokes.Nonuniqueness.Profile.GradientDecay
public import PDE.Analysis.Calculus.Radial.AngularDerivative

/-!
# Whole-space gradient decay of the odd eigenfunction candidate

The first radial derivative and the derivative of normalization give
inverse-square decay of the Cartesian velocity derivative. Compactness
bounds the polynomial angular kernels and their derivatives on the unit
ball. Local Lipschitz regularity handles the origin, where the totalized
Fréchet derivative need not be a classical derivative.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial Metric NormedSpace PDE.Analysis.Radial
open scoped Topology BigOperators

private theorem exists_inv_radius_sq_bound_physicalAngular {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (l : ℕ) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ physicalRadialMode scale l c ‖y‖ • H (normalize y)) x‖ ≤
        C / ‖x‖ ^ 2 :=
  exists_inv_radius_sq_bound_fderiv_radial_smul_normalize
    (mul_nonneg hscale.le (radialCoefficientBudget_nonneg c 0))
    (mul_nonneg hscale.le
      (add_nonneg (radialCoefficientBudget_nonneg c 0) (radialCoefficientBudget_nonneg c 1)))
    (fun r _ ↦ (hasDerivAt_physicalRadialMode scale l c r).differentiableAt)
    (fun _ hr ↦ abs_physicalRadialMode_le_inv_radius hscale hr l c)
    (fun _ hr ↦ abs_deriv_physicalRadialMode_le_inv_radius_sq hscale hr l c) hH

/-- Each meridional mode has inverse-square decay of its full Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianMeridionalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianMeridionalMode l) x‖ ≤ C / ‖x‖ ^ 2 := by
  rw [show B.cartesianMeridionalMode l = _ from funext (cartesianMeridionalMode_split B l)]
  exact exists_inv_radius_sq_bound_fderiv_add
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale l (fun m ↦ B.radial m l) _).differentiableAt
      ((contDiff_radialAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale l
        (polarCoefficients (fun m ↦ B.radial m l) l) _).differentiableAt
      ((contDiff_polarAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (exists_inv_radius_sq_bound_physicalAngular hscale l (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel (angularPolynomial L l)))
    (exists_inv_radius_sq_bound_physicalAngular hscale l
      (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel (angularPolynomial L l)))

/-- Each swirl mode has inverse-square decay of its full Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianAzimuthalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianAzimuthalMode l) x‖ ≤ C / ‖x‖ ^ 2 := by
  have heq : B.cartesianAzimuthalMode l = fun y ↦
      physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) ‖y‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)) (normalize y) :=
    funext fun y ↦ cartesianAzimuthalMode_split B l y
  rw [heq]
  exact exists_inv_radius_sq_bound_physicalAngular hscale 1 (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)))

/-- The full velocity derivative has inverse-square decay in every Cartesian direction. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 2 :=
  exists_inv_radius_sq_bound_fderiv_sum_add B.differentiableAt_cartesianMeridionalMode
    B.differentiableAt_cartesianAzimuthalMode
    (B.exists_inv_radius_sq_bound_fderiv_cartesianMeridionalMode hscale)
    (B.exists_inv_radius_sq_bound_fderiv_cartesianAzimuthalMode hscale)

/-- The inverse-square majorant is nonsingular at the origin, using the local
Lipschitz bound there rather than a classical derivative assumption. -/
theorem CandidateCoefficients.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3,
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 2 :=
  exists_one_add_norm_sq_bound_fderiv (B.exists_bound_fderiv_cartesianVelocity 1)
    (B.exists_inv_radius_sq_bound_fderiv_cartesianVelocity hscale)

/-- The exact candidate's totalized velocity derivative is globally bounded. -/
theorem CandidateCoefficients.exists_global_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C :=
  exists_global_bound_fderiv_of_one_add_norm_sq
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale)

end NavierStokes.SpectralProfile.Eigenpair
