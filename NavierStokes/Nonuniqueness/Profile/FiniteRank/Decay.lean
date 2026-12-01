/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.GradientTail
public import NavierStokes.Nonuniqueness.Profile.GradientDecay
public import PDE.Analysis.Calculus.Radial.DecayMajorants

/-!
# Whole-space decay of decaying finite-rank fields

Every even sine `sin((2m+2)β)` vanishes at the outer compactification endpoint `β = π/2`,
so each physical radial factor carries the square of the compactification multiplier
`cos β`. With the bounded Cartesian angular kernels this gives inverse-square decay of the
velocity in every direction, including the symmetry axis, and inverse-cube decay of its
Cartesian derivative. Local Lipschitz regularity handles the origin, where the totalized
derivative need not be classical. The decay rates need only a positive scale.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Polynomial Metric NormedSpace PDE.Analysis.Radial
open NavierStokes.SpectralProfile (angularPolynomial contDiff_radialAngularKernel
  contDiff_polarAngularKernel contDiff_swirlAngularKernel cos_arctan_radius_le
  exists_inv_radius_pow_bound_fderiv_add exists_inv_radius_pow_bound_fderiv_sum_add
  exists_one_add_norm_cube_bound_fderiv exists_global_bound_fderiv_of_one_add_norm_sq)
open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode hasDerivAt_physicalRadialMode
  radialCoefficientBudget_nonneg abs_physicalRadialMode_le_cos_sq
  exists_inv_radius_cube_bound_physicalAngular evenSineBranch)
open scoped NNReal Topology BigOperators

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The whole Cartesian field carries the square of the compactification factor.
The finite bound depends only on the coefficient arrays and the angular kernels. -/
theorem exists_compactification_bound_cartesianVelocity :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤
      Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 * C := by
  have hw (x : ℝ^3) : 0 ≤ Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 := sq_nonneg _
  have hmode {N : ℕ} (c : Fin N → ℝ) {H : ℝ^3 → ℝ^3} (hH : Continuous H) :
      ∃ C ≥ 0, ∀ x : ℝ^3,
        ‖physicalRadialMode B.scale evenSineBranch c ‖x‖ • H (normalize x)‖ ≤
          Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 * C :=
    exists_weighted_bound_radial_smul_normalize hw (radialCoefficientBudget_nonneg c 1)
      (fun x ↦ abs_physicalRadialMode_le_cos_sq B.scale evenSineBranch c ‖x‖) hH
  refine exists_weighted_bound_sum Finset.univ fun l ↦ exists_weighted_bound_add ?_ ?_
  · simp_rw [cartesianMeridionalMode_split]
    exact exists_weighted_bound_add
      (hmode _ (contDiff_radialAngularKernel (angularPolynomial L l)).continuous)
      (hmode (evenSinePolarCoefficients (fun m ↦ B.radial m l) l)
        (contDiff_polarAngularKernel (angularPolynomial L l)).continuous)
  · simp_rw [cartesianAzimuthalMode_split]
    exact hmode _ (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ)))).continuous

/-- Every finite field is uniformly bounded on all of Cartesian space. -/
theorem exists_bound_cartesianVelocity :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  have hcos := abs_le.mp (Real.abs_cos_le_one (Real.arctan (‖x‖ / B.scale)))
  exact mul_le_of_le_one_left hC (by nlinarith only [hcos.1, hcos.2])

/-- Every direction, including the axis, obeys the inverse-square velocity tail. -/
theorem exists_inv_radius_sq_bound_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨B.scale ^ 2 * C, mul_nonneg (sq_nonneg _) hC, fun x hx ↦ (hbound x).trans ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcos := (sq_le_sq₀ (Real.cos_arctan_pos _).le (by positivity :
    0 ≤ B.scale / ‖x‖)).mpr (cos_arctan_radius_le hscale hr)
  calc
    _ ≤ (B.scale / ‖x‖) ^ 2 * C := mul_le_mul_of_nonneg_right hcos hC
    _ = _ := by ring

/-- The nonsingular inverse-square majorant, valid also at the origin. -/
theorem exists_one_add_norm_sq_bound_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  obtain ⟨A, _, hnear⟩ := B.exists_bound_cartesianVelocity
  exact exists_one_add_norm_pow_bound_of_near_far 2 (fun x ↦ norm_nonneg _)
    ⟨A, fun x _ ↦ hnear x⟩ (B.exists_inv_radius_sq_bound_cartesianVelocity hscale)

/-- Each meridional mode has inverse-cube decay of its Cartesian derivative. -/
theorem exists_inv_radius_cube_bound_fderiv_cartesianMeridionalMode (hscale : 0 < B.scale)
    (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianMeridionalMode l) x‖ ≤ C / ‖x‖ ^ 3 := by
  rw [show B.cartesianMeridionalMode l = _ from funext (B.cartesianMeridionalMode_split l)]
  exact exists_inv_radius_pow_bound_fderiv_add 3
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l)
        _).differentiableAt
      ((contDiff_radialAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale evenSineBranch
        (evenSinePolarCoefficients (fun m ↦ B.radial m l) l) _).differentiableAt
      ((contDiff_polarAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (exists_inv_radius_cube_bound_physicalAngular hscale evenSineBranch (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel (angularPolynomial L l)))
    (exists_inv_radius_cube_bound_physicalAngular hscale evenSineBranch
      (evenSinePolarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel (angularPolynomial L l)))

/-- Each swirl mode has inverse-cube decay of its Cartesian derivative. -/
theorem exists_inv_radius_cube_bound_fderiv_cartesianAzimuthalMode (hscale : 0 < B.scale)
    (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianAzimuthalMode l) x‖ ≤ C / ‖x‖ ^ 3 := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  exact exists_inv_radius_cube_bound_physicalAngular hscale evenSineBranch
    (fun m ↦ B.swirl m l) (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))))

/-- The full field has an inverse-cube derivative tail in every direction. -/
theorem exists_inv_radius_cube_bound_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 3 :=
  exists_inv_radius_pow_bound_fderiv_sum_add 3 B.differentiableAt_cartesianMeridionalMode
    B.differentiableAt_cartesianAzimuthalMode
    (B.exists_inv_radius_cube_bound_fderiv_cartesianMeridionalMode hscale)
    (B.exists_inv_radius_cube_bound_fderiv_cartesianAzimuthalMode hscale)

/-- Local Lipschitz regularity extends the cubic derivative majorant through the origin. -/
theorem exists_one_add_norm_cube_bound_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 3 :=
  exists_one_add_norm_cube_bound_fderiv (B.exists_bound_fderiv_cartesianVelocity 1)
    (B.exists_inv_radius_cube_bound_fderiv_cartesianVelocity hscale)

/-- The derivative also has the nonsingular inverse-square majorant. -/
theorem exists_one_add_norm_sq_bound_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_cube_bound_fderiv_cartesianVelocity hscale
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  exact div_le_div_of_nonneg_left hC (by positivity)
    (by nlinarith [norm_nonneg x, sq_nonneg (1 + ‖x‖)])

/-- The totalized velocity derivative is globally bounded. -/
theorem exists_global_bound_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C :=
  exists_global_bound_fderiv_of_one_add_norm_sq
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale)

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
