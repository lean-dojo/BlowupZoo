/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.Smoothness
public import PDE.Fluid.Incompressible.RemovableDivergence

/-!
# Continuity, weak incompressibility and smoothness of decaying finite-rank fields

Every physical even sine factor is smooth and vanishes at radius zero, and every Cartesian
angular kernel is polynomial. The radial normalization estimate makes each mode Lipschitz on
every finite radius ball, including its origin, so the Cartesian field is locally Lipschitz and
continuous on all of space. Classical divergence vanishes off the origin, and removing the
single exceptional point gives global distributional incompressibility. Off the origin the field
is smooth, including on the symmetry axis; no differentiability at the origin is asserted.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Polynomial Metric NormedSpace PDE.FDeriv.Spherical
open NavierStokes.SpectralProfile (angularPolynomial radialAngularKernel polarAngularKernel
  swirlAngularKernel contDiff_radialAngularKernel contDiff_polarAngularKernel
  contDiff_swirlAngularKernel contDiff_radialAngularKernel_infty contDiff_polarAngularKernel_infty
  contDiff_swirlAngularKernel_infty exists_lipschitzOnWith_radialAngular
  exists_lipschitzOnWith_sum_add locallyLipschitz_of_lipschitzOnWith_closedBall
  exists_bound_fderiv_of_lipschitzOnWith_closedBall contDiffAt_radial_smul_normalize)
open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode contDiff_physicalRadialMode
  contDiff_physicalRadialMode_infty physicalRadialMode_zero_of_ne_zero evenSineBranch
  evenSineBranch_ne_zero)
open scoped NNReal Topology BigOperators

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The meridional mode splits into physical radial factors and normalized angular kernels. -/
theorem cartesianMeridionalMode_split (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l) ‖x‖ •
        radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      physicalEvenSinePolarMode B.scale (fun m ↦ B.radial m l) l ‖x‖ •
        polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.meridionalField_split _ _ _ x

/-- The swirl mode is its physical radial factor times a normalized angular kernel. -/
theorem cartesianAzimuthalMode_split (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l x =
      physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l) ‖x‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.azimuthalField_split _ _ x

/-- Each meridional mode is Lipschitz on every finite radius ball. -/
theorem exists_lipschitzOnWith_cartesianMeridionalMode (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianMeridionalMode l) (closedBall 0 R) := by
  obtain ⟨A, hA⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l))
    (physicalRadialMode_zero_of_ne_zero _ evenSineBranch_ne_zero _)
    (contDiff_radialAngularKernel (angularPolynomial L l))
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale evenSineBranch
      (evenSinePolarCoefficients (fun m ↦ B.radial m l) l))
    (physicalRadialMode_zero_of_ne_zero _ evenSineBranch_ne_zero _)
    (contDiff_polarAngularKernel (angularPolynomial L l))
  refine ⟨A + K, ?_⟩
  convert hA.add hK using 1
  funext x
  exact B.cartesianMeridionalMode_split l x

/-- Each swirl mode is Lipschitz on every finite radius ball. -/
theorem exists_lipschitzOnWith_cartesianAzimuthalMode (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianAzimuthalMode l) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l))
    (physicalRadialMode_zero_of_ne_zero _ evenSineBranch_ne_zero _)
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))))
  refine ⟨K, ?_⟩
  convert hK using 1
  funext x
  exact B.cartesianAzimuthalMode_split l x

/-- The full Cartesian field is Lipschitz on every finite radius ball. -/
theorem exists_lipschitzOnWith_cartesianVelocity {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K B.cartesianVelocity (closedBall 0 R) :=
  exists_lipschitzOnWith_sum_add (fun l ↦ B.exists_lipschitzOnWith_cartesianMeridionalMode l hR)
    (fun l ↦ B.exists_lipschitzOnWith_cartesianAzimuthalMode l hR)

/-- The Cartesian field is locally Lipschitz, including at the origin. -/
theorem locallyLipschitz_cartesianVelocity : LocallyLipschitz B.cartesianVelocity :=
  locallyLipschitz_of_lipschitzOnWith_closedBall fun _ hR ↦
    B.exists_lipschitzOnWith_cartesianVelocity hR

/-- The Cartesian field is continuous on all of space, with value zero at the origin. -/
theorem continuous_cartesianVelocity : Continuous B.cartesianVelocity :=
  B.locallyLipschitz_cartesianVelocity.continuous

/-- On each finite radius ball the totalized derivative is bounded, including its value at
the origin; no differentiability there is asserted. -/
theorem exists_bound_fderiv_cartesianVelocity (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ R → ‖fderiv ℝ B.cartesianVelocity x‖ ≤ K :=
  exists_bound_fderiv_of_lipschitzOnWith_closedBall
    (fun _ hR ↦ B.exists_lipschitzOnWith_cartesianVelocity hR) R

/-- The finite field is incompressible in distributions on all of space, including its
continuous extension through the origin. -/
theorem distributionallyDivergenceFree_cartesianVelocity :
    IncompressibleFlow.DistributionallyDivergenceFree B.cartesianVelocity := by
  apply IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable
    (n := 2) (s := {0}) B.continuous_cartesianVelocity (Set.countable_singleton 0)
  · intro x hx
    exact B.differentiableAt_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)
  · intro x hx
    exact B.divergence_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)

/-- Each meridional mode is smooth away from zero, including on the symmetry axis. -/
theorem contDiffAt_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianMeridionalMode l) x := by
  rw [show B.cartesianMeridionalMode l = _ from funext (B.cartesianMeridionalMode_split l)]
  exact (contDiffAt_radial_smul_normalize
    (contDiff_physicalRadialMode_infty B.scale evenSineBranch (fun m ↦ B.radial m l))
    (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).add
    (contDiffAt_radial_smul_normalize
      (contDiff_physicalRadialMode_infty B.scale evenSineBranch
        (evenSinePolarCoefficients (fun m ↦ B.radial m l) l))
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx)

/-- Each swirl mode is smooth away from zero, including on the symmetry axis. -/
theorem contDiffAt_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianAzimuthalMode l) x := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  exact contDiffAt_radial_smul_normalize
    (contDiff_physicalRadialMode_infty B.scale evenSineBranch (fun m ↦ B.swirl m l))
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ)))) hx

/-- The full Cartesian field has every classical derivative off the origin. -/
theorem contDiffAt_cartesianVelocity {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianVelocity x := by
  unfold cartesianVelocity
  apply ContDiffAt.sum
  intro l _
  exact (B.contDiffAt_cartesianMeridionalMode l hx).add
    (B.contDiffAt_cartesianAzimuthalMode l hx)

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
