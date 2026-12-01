/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.SobolevRegularity
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.HessianRadial
public import PDE.Analysis.Calculus.Hessian.MemLp

/-!
# Square-integrable Hessians of the odd finite-rank fields

Centering every radial and polar factor at the origin leaves the value of the mode at the origin,
the axial vector of the first column, as a constant. The centred factors vanish at the origin
and arctangent compactification supplies their derivative tails, so each centred radial-angular
mode has a square-integrable Cartesian Hessian. For a positive scale the Cartesian field
therefore has a square-integrable Hessian, and every scalar second partial derivative of its
components is square integrable.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis Polynomial
open NavierStokes.SpectralProfile (radialAngularKernel polarAngularKernel swirlAngularKernel
  contDiff_radialAngularKernel_infty contDiff_polarAngularKernel_infty
  contDiff_swirlAngularKernel_infty memLp_two_secondPartialDeriv_component_of_hessian)
open NavierStokes.SpectralProfile.Eigenpair (angularPolynomial angularPolynomial_first
  physicalRadialMode memLp_two_hessian_centered_physicalAngular contDiffAt_centered_physicalAngular
  memLp_two_hessian_physicalAngular_of_ne_zero)
open scoped BigOperators ENNReal Sobolev

namespace OddCoefficients

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable {M L : ℕ} (B : OddCoefficients M L)

/-- Subtracting the radial values at the origin leaves the value of the mode at the origin. -/
theorem cartesianMeridionalMode_centered_split (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      (physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ -
        physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) 0) •
          radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      (physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) ‖x‖ -
        physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) 0) •
          polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      B.cartesianMeridionalMode l 0 := by
  rw [B.cartesianMeridionalMode_split l x, B.cartesianMeridionalMode_zero l]
  by_cases hl : l.val = 0
  · have h := physicalOddRadialMode_polar_zero_first B.scale (fun m ↦ B.radial m l) l hl
    rw [hl] at h
    have h0 : physicalOddRadialMode B.scale 0 (fun m ↦ B.radial m l) 0 = ∑ m, B.radial m l := by
      simp [physicalOddRadialMode_zero]
    simp only [hl, ite_true]
    rw [angularPolynomial_first l hl, h, h0]
    ext i
    simp only [radialAngularKernel, polarAngularKernel, eval_X, derivative_X, eval_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    ring
  · have hl' : (l : ℕ) ≠ 0 := hl
    simp only [physicalOddRadialMode_zero_of_ne_zero _ hl', hl, ite_false, sub_zero, add_zero]

/-- Every meridional mode has finite Cartesian Hessian energy, including the first column with
its axial value at the origin. -/
theorem memLp_two_hessian_cartesianMeridionalMode (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianMeridionalMode l))) 2 volume := by
  let c₁ := radialCosineCoefficients l (fun m ↦ B.radial m l)
  let c₂ := radialCosineCoefficients l (oddPolarCoefficients (fun m ↦ B.radial m l) l)
  let U := fun y : ℝ^3 ↦ (physicalRadialMode B.scale 0 c₁ ‖y‖ - physicalRadialMode B.scale 0 c₁ 0) •
    radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  let V := fun y : ℝ^3 ↦ (physicalRadialMode B.scale 0 c₂ ‖y‖ - physicalRadialMode B.scale 0 c₂ 0) •
    polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  have hU : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 U x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_centered_physicalAngular B.scale 0 c₁
      (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  have hV : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 V x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_centered_physicalAngular B.scale 0 c₂
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  have hconst : MemLp
      (fderiv ℝ (fderiv ℝ (fun _ : ℝ^3 ↦ B.cartesianMeridionalMode l 0))) 2 volume := by
    rw [show fderiv ℝ (fun _ : ℝ^3 ↦ B.cartesianMeridionalMode l 0) = 0 from
      fderiv_const _, fderiv_zero]
    exact MemLp.zero
  rw [show B.cartesianMeridionalMode l =
      (fun y ↦ U y + V y + B.cartesianMeridionalMode l 0) from
    funext (B.cartesianMeridionalMode_centered_split l)]
  have hsum : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 (fun y ↦ U y + V y) x := by
    filter_upwards [hU, hV] with x hxU hxV
    exact hxU.add hxV
  exact memLp_fderiv_fderiv_add hsum (Filter.Eventually.of_forall fun _ ↦ contDiffAt_const)
    (memLp_fderiv_fderiv_add hU hV
      (memLp_two_hessian_centered_physicalAngular hscale 0 c₁
        (contDiff_radialAngularKernel_infty (angularPolynomial L l)))
      (memLp_two_hessian_centered_physicalAngular hscale 0 c₂
        (contDiff_polarAngularKernel_infty (angularPolynomial L l)))) hconst

/-- Every swirl mode has finite Cartesian Hessian energy. -/
theorem memLp_two_hessian_cartesianAzimuthalMode (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianAzimuthalMode l))) 2 volume := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  have h := memLp_two_hessian_centered_physicalAngular hscale 0
    (radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l))
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)))
  have h0 : physicalRadialMode B.scale 0
      (radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l)) 0 = 0 :=
    physicalOddRadialMode_zero_of_ne_zero _ vanishingCosineBranch_ne_zero _
  simp only [h0, sub_zero] at h
  exact h

/-- The full finite field has a square-integrable Cartesian Hessian. -/
theorem memLp_two_hessian_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ (fderiv ℝ B.cartesianVelocity)) 2 volume := by
  unfold OddCoefficients.cartesianVelocity
  apply memLp_fderiv_fderiv_sum (s := Finset.univ)
    (U := fun l y ↦ B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)
  · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    intro l _
    exact ((B.contDiffAt_cartesianMeridionalMode l hx).add
      (B.contDiffAt_cartesianAzimuthalMode l hx)).of_le (by simp)
  · intro l _
    apply memLp_fderiv_fderiv_add
    · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
      exact (B.contDiffAt_cartesianMeridionalMode l hx).of_le (by simp)
    · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
      exact (B.contDiffAt_cartesianAzimuthalMode l hx).of_le (by simp)
    · exact B.memLp_two_hessian_cartesianMeridionalMode hscale l
    · exact B.memLp_two_hessian_cartesianAzimuthalMode hscale l

/-- Every scalar mixed second partial derivative of the Cartesian field belongs to `L²`. -/
theorem memLp_two_secondPartialDeriv_cartesianVelocity_component (hscale : 0 < B.scale)
    (i j k : Fin 3) :
    MemLp (PDE.partialDeriv k (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)))
      2 volume :=
  memLp_two_secondPartialDeriv_component_of_hessian
    (fun hx ↦ (B.contDiffAt_cartesianVelocity hx).of_le (by simp))
    (B.memLp_two_hessian_cartesianVelocity hscale) i j k

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
