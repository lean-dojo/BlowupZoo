/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.RadialBounds
public import Mathlib.Analysis.Normed.Group.Bounded
public import PDE.Analysis.Calculus.Radial.DecayMajorants

/-!
# Whole-space decay of the exact spectral candidate

The Cartesian angular kernels are bounded on the closed unit ball. Their
finite radial factors retain the compactification multiplier, proving a
global velocity bound and inverse-radius decay without excluding the
symmetry axis. The radius bound uses a positive scale, as supplied by the
published candidate. No numerical stability or residual hypothesis is used.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial Metric NormedSpace Filter
open scoped Topology BigOperators
open PDE.Analysis.Radial (exists_weighted_bound_radial_smul_normalize exists_weighted_bound_add
  exists_weighted_bound_sum exists_one_add_norm_pow_bound_of_near_far)

/-- The whole Cartesian field retains the exact compactification factor.
The finite bound depends only on its coefficient arrays and angular kernels. -/
theorem CandidateCoefficients.exists_compactification_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤
      Real.cos (Real.arctan (‖x‖ / B.scale)) * C := by
  have hw (x : ℝ^3) : 0 ≤ Real.cos (Real.arctan (‖x‖ / B.scale)) :=
    (Real.cos_arctan_pos _).le
  have hmode {N : ℕ} (c : Fin N → ℝ) {H : ℝ^3 → ℝ^3} (hH : Continuous H) :
      ∃ C ≥ 0, ∀ x : ℝ^3, ‖physicalRadialMode B.scale c ‖x‖ • H (normalize x)‖ ≤
        Real.cos (Real.arctan (‖x‖ / B.scale)) * C :=
    exists_weighted_bound_radial_smul_normalize hw (radialCoefficientBudget_nonneg c 0)
      (fun x ↦ abs_physicalRadialMode_le B.scale c ‖x‖) hH
  refine exists_weighted_bound_sum Finset.univ fun l ↦ exists_weighted_bound_add ?_ ?_
  · simp_rw [cartesianMeridionalMode_split]
    exact exists_weighted_bound_add
      (hmode _ (contDiff_radialAngularKernel (angularPolynomial L l)).continuous)
      (hmode (polarCoefficients (fun m ↦ B.radial m l) l)
        (contDiff_polarAngularKernel (angularPolynomial L l)).continuous)
  · simp_rw [cartesianAzimuthalMode_split]
    exact hmode _ (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ)))).continuous

/-- Every finite candidate is uniformly bounded on all of Cartesian space. -/
theorem CandidateCoefficients.exists_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  exact mul_le_of_le_one_left hC (Real.cos_le_one _)

/-- A positive compactification scale gives uniform inverse-radius decay in every direction. -/
theorem CandidateCoefficients.exists_inv_radius_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖B.cartesianVelocity x‖ ≤ C / ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := B.exists_compactification_bound_cartesianVelocity
  refine ⟨B.scale * C, mul_nonneg hscale.le hC, fun x hx ↦ (hbound x).trans ?_⟩
  calc
    _ ≤ (B.scale / ‖x‖) * C :=
      mul_le_mul_of_nonneg_right (cos_arctan_radius_le hscale (norm_pos_iff.mpr hx)) hC
    _ = _ := by ring

/-- Global boundedness and the far-field estimate combine into a nonsingular
inverse-radius majorant, valid also at the origin. -/
theorem CandidateCoefficients.exists_one_add_norm_bound_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) := by
  obtain ⟨C₀, _, h₀⟩ := B.exists_bound_cartesianVelocity
  obtain ⟨C₁, hC₁, h₁⟩ := B.exists_inv_radius_bound_cartesianVelocity hscale
  simpa only [pow_one] using exists_one_add_norm_pow_bound_of_near_far 1
    (fun x ↦ norm_nonneg (B.cartesianVelocity x)) ⟨C₀, fun x _ ↦ h₀ x⟩
    ⟨C₁, hC₁, fun x hx ↦ by simpa only [pow_one] using h₁ x hx⟩

end NavierStokes.SpectralProfile
