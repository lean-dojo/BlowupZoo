/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smoothness of the exact Cartesian spectral velocity off the origin

Radius and normalization preserve the smoothness of the finite radial
trigonometric expansions and polynomial angular kernels away from zero,
including the symmetry axis. No differentiability at zero is assumed.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Assumption 1: the smoothness of `U` on `ℝ³ \ {0}`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial NormedSpace
open scoped BigOperators

/-- A smooth radial factor times a smooth field of the normalized point is smooth away
from zero. -/
theorem contDiffAt_radial_smul_normalize {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ f ‖y‖ • H (NormedSpace.normalize y)) x := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (NormedSpace.normalize : ℝ^3 → ℝ^3) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact (hf.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul (hH.contDiffAt.comp x hn)

/-- A physical radial-angular mode is smooth away from its assigned origin value. -/
theorem contDiffAt_physicalAngular {M : ℕ} (scale : ℝ) (c : Fin M → ℝ)
    {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ physicalRadialMode scale c ‖y‖ • H (NormedSpace.normalize y)) x :=
  contDiffAt_radial_smul_normalize (contDiff_physicalRadialMode_infty scale c) hH hx

/-- Each meridional mode is smooth away from zero, including on the symmetry axis. -/
theorem CandidateCoefficients.contDiffAt_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianMeridionalMode l) x := by
  rw [show B.cartesianMeridionalMode l = _ from
    funext (cartesianMeridionalMode_split B l)]
  exact (contDiffAt_physicalAngular B.scale (fun m ↦ B.radial m l)
    (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).add
    (contDiffAt_physicalAngular B.scale
      (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx)

/-- Each swirl mode is smooth away from zero, including on the symmetry axis. -/
theorem CandidateCoefficients.contDiffAt_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianAzimuthalMode l) x := by
  rw [show B.cartesianAzimuthalMode l = _ from
    funext (cartesianAzimuthalMode_split B l)]
  exact contDiffAt_physicalAngular B.scale (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ)))) hx

/-- The full Cartesian velocity has every classical derivative off the origin. -/
theorem CandidateCoefficients.contDiffAt_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianVelocity x := by
  unfold cartesianVelocity
  apply ContDiffAt.sum
  intro l _
  exact (B.contDiffAt_cartesianMeridionalMode l hx).add
    (B.contDiffAt_cartesianAzimuthalMode l hx)

end NavierStokes.SpectralProfile
