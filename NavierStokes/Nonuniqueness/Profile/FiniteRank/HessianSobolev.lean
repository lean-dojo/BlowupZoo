/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.SobolevRegularity
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.HessianRadial
public import PDE.Analysis.Calculus.Hessian.MemLp

/-!
# Square-integrable Hessians of decaying finite-rank fields

Every physical even sine factor vanishes at zero, and arctangent compactification supplies its
derivative tails, so each radial-angular mode has a square-integrable Cartesian Hessian. For a
positive scale the Cartesian field therefore has a square-integrable Hessian, and every scalar
second partial derivative of its components is square integrable.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis Polynomial
open NavierStokes.SpectralProfile (angularPolynomial radialAngularKernel polarAngularKernel
  swirlAngularKernel contDiff_radialAngularKernel_infty contDiff_polarAngularKernel_infty
  contDiff_swirlAngularKernel_infty memLp_two_secondPartialDeriv_component_of_hessian)
open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode evenSineBranch
  evenSineBranch_ne_zero memLp_two_hessian_physicalAngular_of_ne_zero)
open scoped BigOperators ENNReal Sobolev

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

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- Every meridional mode has finite Cartesian Hessian energy. -/
theorem memLp_two_hessian_cartesianMeridionalMode (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianMeridionalMode l))) 2 volume := by
  let U := fun y : ℝ^3 ↦
    physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l) ‖y‖ •
      radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  let V := fun y : ℝ^3 ↦
    physicalEvenSinePolarMode B.scale (fun m ↦ B.radial m l) l ‖y‖ •
      polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  have hU : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 U x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (NavierStokes.SpectralProfile.contDiffAt_radial_smul_normalize
      (SpectralProfile.Eigenpair.contDiff_physicalRadialMode_infty B.scale evenSineBranch
        (fun m ↦ B.radial m l))
      (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  have hV : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 V x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (NavierStokes.SpectralProfile.contDiffAt_radial_smul_normalize
      (SpectralProfile.Eigenpair.contDiff_physicalRadialMode_infty B.scale evenSineBranch
        (evenSinePolarCoefficients (fun m ↦ B.radial m l) l))
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  rw [show B.cartesianMeridionalMode l = (fun y ↦ U y + V y) from
    funext (B.cartesianMeridionalMode_split l)]
  exact memLp_fderiv_fderiv_add hU hV
    (memLp_two_hessian_physicalAngular_of_ne_zero hscale evenSineBranch_ne_zero
      (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel_infty (angularPolynomial L l)))
    (memLp_two_hessian_physicalAngular_of_ne_zero hscale evenSineBranch_ne_zero
      (evenSinePolarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)))

/-- Every swirl mode has finite Cartesian Hessian energy. -/
theorem memLp_two_hessian_cartesianAzimuthalMode (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianAzimuthalMode l))) 2 volume := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  exact memLp_two_hessian_physicalAngular_of_ne_zero hscale evenSineBranch_ne_zero
    (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ))))

/-- The full finite field has a square-integrable Cartesian Hessian. -/
theorem memLp_two_hessian_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ (fderiv ℝ B.cartesianVelocity)) 2 volume := by
  unfold DecayingCoefficients.cartesianVelocity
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

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
