/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialBounds
public import Mathlib.Analysis.Normed.Group.Bounded
public import PDE.Analysis.Calculus.Radial.DecayMajorants

/-!
# Inverse-square decay of the odd eigenfunction candidate

The Cartesian angular kernels are bounded on the closed unit ball. Their
finite radial factors retain the compactification multiplier, proving a
global velocity bound and inverse-square decay without excluding the
symmetry axis. The radius bound uses a positive scale, as supplied by the
published candidate. No numerical stability or residual hypothesis is used.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial Metric NormedSpace Filter
open scoped Topology BigOperators
open PDE.Analysis.Radial (exists_weighted_bound_radial_smul_normalize exists_weighted_bound_add
  exists_weighted_bound_sum exists_one_add_norm_pow_bound_of_near_far)

/-- The whole Cartesian field retains the exact compactification factor.
The finite bound depends only on its coefficient arrays and angular kernels. -/
theorem CandidateCoefficients.exists_compactification_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤
      Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 * C := by
  have hw (x : ℝ^3) : 0 ≤ Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 := sq_nonneg _
  have hmode {N : ℕ} (l : ℕ) (c : Fin N → ℝ) {H : ℝ^3 → ℝ^3} (hH : Continuous H) :
      ∃ C ≥ 0, ∀ x : ℝ^3, ‖physicalRadialMode B.scale l c ‖x‖ • H (normalize x)‖ ≤
        Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 * C :=
    exists_weighted_bound_radial_smul_normalize hw (radialCoefficientBudget_nonneg c 1)
      (fun x ↦ abs_physicalRadialMode_le_cos_sq B.scale l c ‖x‖) hH
  refine exists_weighted_bound_sum Finset.univ fun l ↦ exists_weighted_bound_add ?_ ?_
  · simp_rw [cartesianMeridionalMode_split]
    exact exists_weighted_bound_add
      (hmode l _ (contDiff_radialAngularKernel (angularPolynomial L l)).continuous)
      (hmode l (polarCoefficients (fun m ↦ B.radial m l) l)
        (contDiff_polarAngularKernel (angularPolynomial L l)).continuous)
  · simp_rw [cartesianAzimuthalMode_split]
    exact hmode 1 _
      (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1))).continuous

/-- Every finite candidate is uniformly bounded on all of Cartesian space. -/
theorem CandidateCoefficients.exists_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  have hcos := abs_le.mp (Real.abs_cos_le_one (Real.arctan (‖x‖ / B.scale)))
  exact mul_le_of_le_one_left hC (by nlinarith only [hcos.1, hcos.2])

/-- Every direction, including the axis, obeys the inverse-square velocity tail. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨B.scale ^ 2 * C, mul_nonneg (sq_nonneg _) hC, fun x hx ↦ (hbound x).trans ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcos := (sq_le_sq₀ (Real.cos_arctan_pos _).le (by positivity :
    0 ≤ B.scale / ‖x‖)).mpr (cos_arctan_radius_le hscale hr)
  calc
    _ ≤ (B.scale / ‖x‖) ^ 2 * C := mul_le_mul_of_nonneg_right hcos hC
    _ = _ := by ring

/-- The nonsingular inverse-square majorant includes the nonzero axial origin value. -/
theorem CandidateCoefficients.exists_one_add_norm_sq_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  obtain ⟨A, _, hnear⟩ := B.exists_bound_cartesianVelocity
  exact exists_one_add_norm_pow_bound_of_near_far 2 (fun x ↦ norm_nonneg _)
    ⟨A, fun x _ ↦ hnear x⟩ (B.exists_inv_radius_sq_bound_cartesianVelocity hscale)

end NavierStokes.SpectralProfile.Eigenpair
