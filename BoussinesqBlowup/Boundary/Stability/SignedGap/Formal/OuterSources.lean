module

public import BoussinesqBlowup.Boundary.Stability.PoissonErrorSplit
public import PDE.FDeriv.PartialDeriv.Support

/-!
# The frozen vorticity residual outside the jet square

## Motivation
Which correction still acts on the frozen residual after both compact cutoffs vanish?

## The idea
Beyond either outer coordinate knot, both localized polynomials vanish on a neighborhood.
Their derivatives vanish there too. The rate difference is not compact: it is exactly the
origin strain of the Poisson error remainder, and multiplies the vorticity as well as its slopes.

## Main results
* `nonlinearRange_eq_zero_of_outerCoord` (all): every localized jet direction vanishes.
* `FrozenProfile.Spec.localResidual_omega_of_outerCoord` (all): the two exterior source terms.

## Relations
Uses `FrozenProfile.Spec.poissonStrain_eq` and the rate identity
`FrozenProfile.Spec.vorticityRate_eq_add_poissonStrain`.
The resulting terms are the nominal and velocity-error branches in the directional residual.

## What stays open
Identification of the physical mesh and the weighted value and slope bounds of both branches.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common

private theorem outerCoord_cutoffs {p : ℝ^2} {i : Fin 2}
    (hp : (nonlinearCutoffScale 1 : ℝ) < |p i|) :
    nonlinearCutoff p = 0 ∧ poissonCorrector p = 0 := by
  have hc := nearCutoff_eq_zero (ν₁ := (nonlinearCutoffScale 0 : ℝ))
    (by norm_num [nonlinearCutoffScale] : 0 < (nonlinearCutoffScale 1 : ℝ)) hp.le
  have hs := nearCutoff_eq_zero (ν₁ := (1 / 192 : ℝ)) (by norm_num : (0 : ℝ) < 3 / 2)
    ((show (3 / 2 : ℝ) ≤ nonlinearCutoffScale 1 by norm_num [nonlinearCutoffScale]).trans hp.le)
  fin_cases i <;> simp_all [nonlinearCutoff, poissonCorrector, poissonCutoff]

private theorem outerCoord_eventually {p : ℝ^2} {i : Fin 2}
    (hp : (nonlinearCutoffScale 1 : ℝ) < |p i|) :
    ∀ᶠ y in nhds p, nonlinearCutoff y = 0 ∧ poissonCorrector y = 0 := by
  filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj i).continuous.abs).mem_nhds hp]
    with y hy using outerCoord_cutoffs hy

/-- Outside either cutoff knot the Laplacian defining the first range vanishes, and the
other two ranges vanish with the cutoff itself. -/
theorem nonlinearRange_eq_zero_of_outerCoord {p : ℝ^2} {i : Fin 2}
    (hp : (nonlinearCutoffScale 1 : ℝ) < |p i|) (k j : Fin 3) :
    (nonlinearRange k).component j p = 0 := by
  have hcut := (outerCoord_cutoffs hp).1
  have hLap : laplacian (fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * nonlinearCutoff y) p = 0 := by
    apply EuclideanLaplacian.laplacian_eq_zero_of_notMem_tsupport
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [outerCoord_eventually hp] with y hy
    simp [hy.1]
  fin_cases k <;> fin_cases j <;> simp [nonlinearRange, PerturbationState.component, hcut, hLap]

/-- In the exterior the two surviving corrections are origin strain acting on the profile
and advection by the approximating velocity. In particular the reaction uses the exact rate. -/
theorem FrozenProfile.Spec.localResidual_omega_of_outerCoord {P : FrozenProfile} (hP : P.Spec)
    (A : VelocityApproximation) {p : ℝ^2} {i : Fin 2}
    (hp : (nonlinearCutoffScale 1 : ℝ) < |p i|) :
    let err := P.poissonErrorRemainder
    let wx := partialDerivWithin 0 P.vorticity {y | 0 ≤ y 1} p
    let wy := partialDerivWithin 1 P.vorticity {y | 0 ≤ y 1} p
    let nominal := -((P.spatialRate * p 0 + P.numericalVelocity p 0) * wx +
      (P.spatialRate * p 1 + P.numericalVelocity p 1) * wy) + P.state.eta p +
        P.numericalVorticityRate * P.vorticity p
    (P.localResidual A).omega p = nominal + strainAtOrigin err * (P.vorticity p - p 0 * wx +
      p 1 * wy) - (A.approx err .u p * wx + A.approx err .v p * wy) := by
  have hr : (nonlinearRange 0).omega p = 0 := nonlinearRange_eq_zero_of_outerCoord hp 0 0
  have hs : p ∉ tsupport poissonCorrector := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [outerCoord_eventually hp] with y hy using hy.2
  dsimp only
  simp only [FrozenProfile.localResidual, FrozenProfile.localResidualRaw,
    FrozenProfile.localTransport, transportTerm, FrozenProfile.localVelocity, hr,
    partialDeriv_eq_zero_of_notMem_tsupport _ hs,
    hP.vorticityRate_eq_add_poissonStrain, hP.poissonStrain_eq]
  ring

end Boussinesq.BoundaryBlowup
