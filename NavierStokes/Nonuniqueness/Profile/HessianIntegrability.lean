/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Smoothness
public import PDE.Analysis.Calculus.Hessian.MemLp
public import PDE.Analysis.Calculus.Radial.AngularHessianIntegrability
public import PDE.Analysis.Calculus.Radial.ArctanBounds

/-!
# Finite whole-space Cartesian Hessian energy of the exact spectral velocity

Each physical radial mode is smooth, vanishes at zero and inherits quadratic and
cubic derivative tails from the arctangent compactification, so every radial-angular
mode has a square-integrable Hessian in three dimensions. All radial, overwritten
polar, and swirl modes contribute to the full Hessian. Integrability is shown for the
classical representative.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory PDE.Analysis PDE.Analysis.Radial
open scoped BigOperators ENNReal

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance instNormedAddCommGroupEndR3 : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance instNormedSpaceEndR3 : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance instNormedAddCommGroupBilinR3 :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance instNormedSpaceBilinR3 : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance

/-- A full physical angular mode has a square-integrable Cartesian Hessian. -/
theorem memLp_two_hessian_physicalAngular {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    MemLp (fderiv ℝ (fderiv ℝ (fun y ↦ physicalRadialMode scale c ‖y‖ •
      H (NormedSpace.normalize y)))) 2 volume :=
  memLp_two_hessian_radial_smul_normalize
    ((contDiff_physicalRadialMode_infty scale c).of_le (by simp))
    (physicalRadialMode_zero scale c) hH
    (exists_bounds_comp_arctan_div hscale
      ((contDiff_compactifiedRadialMode c).of_le (by simp)))

/-- Every full meridional mode has finite Cartesian Hessian energy, with the polar overwrite. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianMeridionalMode l))) 2 volume := by
  rw [show B.cartesianMeridionalMode l = _ from funext (cartesianMeridionalMode_split B l)]
  apply memLp_fderiv_fderiv_add
  · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_physicalAngular B.scale (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_physicalAngular B.scale (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  · exact memLp_two_hessian_physicalAngular hscale (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel_infty (angularPolynomial L l))
  · exact memLp_two_hessian_physicalAngular hscale
      (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel_infty (angularPolynomial L l))

/-- Every full swirl mode has finite Cartesian Hessian energy. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianAzimuthalMode l))) 2 volume := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (cartesianAzimuthalMode_split B l)]
  exact memLp_two_hessian_physicalAngular hscale (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel_infty (Polynomial.Chebyshev.U ℝ (2 * (l.val : ℤ))))

/-- The exact reconstructed velocity has finite whole-space Cartesian Hessian energy. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ (fderiv ℝ B.cartesianVelocity)) 2 volume := by
  unfold CandidateCoefficients.cartesianVelocity
  apply memLp_fderiv_fderiv_sum (s := Finset.univ)
    (U := fun l y ↦ B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)
  · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    intro l _
    exact ((B.contDiffAt_cartesianMeridionalMode l hx).add
      (B.contDiffAt_cartesianAzimuthalMode l hx)).of_le (by simp)
  · intro l _
    exact memLp_fderiv_fderiv_add
      ((volume.ae_ne 0).mono fun x hx ↦
        (B.contDiffAt_cartesianMeridionalMode l hx).of_le (by simp))
      ((volume.ae_ne 0).mono fun x hx ↦
        (B.contDiffAt_cartesianAzimuthalMode l hx).of_le (by simp))
      (B.memLp_two_hessian_cartesianMeridionalMode hscale l)
      (B.memLp_two_hessian_cartesianAzimuthalMode hscale l)

end NavierStokes.SpectralProfile
