module

public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# Removing the exact mode stream from the stopped density

## Motivation
Which velocity and scalar strain error must the numerical residual table enclose?

## The idea
Subtract the residuals evaluated with the exact and numerical mode streams. The time derivative
and the entire frozen-profile correction cancel. Linearity of strain-free velocity cancels the
exact mode stream against the corrected Poisson error; the scalar strain uses the vorticity law.

## Main results
* `FrozenProfile.numericalResidual_eq_spline` (all): the signed density with its numerical stream.
* `FrozenProfile.Spec.localEvolutionResidual_eq_grid` (all): cancellation of frozen Poisson action.

## Relations
Uses `strainFreeVelocity_sum_smul` and `IsHalfPlaneStream.streamStrain_eq_of_decay` in
`FrozenProfile.numericalResidual`, before bounding the mode's stopped prefix.

## What stays open
Matching these signed terms to same-cell spline error and derivative tables, and the endpoint atoms.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common IncompressibleFlow
open scoped ContDiff

/-- The mode density is the residual with the numerical stream, less the finite-rank error
velocity, plus the quartic correction and the signed scalar strain discrepancy. Subtract the two
linearized operators before estimating either one; no exact mode velocity remains. -/
theorem FrozenProfile.numericalResidual_eq_spline (P : FrozenProfile) (D : FiniteRankData)
    (m : D.Mode) (t : ℝ) (hex : ContDiffOn ℝ 2 (D.solutionStream m t) {x | 0 ≤ x 1})
    (hnum : ContDiffOn ℝ 2 (D.numericalStream m t) {x | 0 ≤ x 1})
    (hstream : IsHalfPlaneStream (D.solution m t).omega (D.solutionStream m t))
    (hdec : IsDecayingVorticity (D.solution m t).omega) :
    P.numericalResidual D m t = P.localEvolutionResidual (D.solution m) (D.numericalStream m) t -
      velocityTerm (D.approx.approx (D.modeErrorRemainder m t)) 0 P.state +
      mixedDerivAtOrigin (D.modeError m t) • velocityTerm (strainFreeVelocity modeErrorCorrector) 0
        P.state - (strainAtOrigin (D.solution m t).omega - streamStrain (D.numericalStream m t)) •
          P.strainRange := by
  let streams : Fin 3 → ℝ^2 → ℝ :=
    ![D.solutionStream m t, D.numericalStream m t, modeErrorCorrector]
  let coeff : Fin 3 → ℝ := ![1, -1, mixedDerivAtOrigin (D.modeError m t)]
  have hreg : ∀ i ∈ Finset.univ, ContDiffOn ℝ 2 (streams i) {x | 0 ≤ x 1} := by
    intro i _
    fin_cases i
    · exact hex
    · exact hnum
    · exact (contDiff_modeErrorCorrector.of_le (by simp)).contDiffOn
  have hrep : D.modeErrorRemainderStream m t = ∑ i, coeff i • streams i := by
    funext x
    simp [FiniteRankData.modeErrorRemainderStream, Fin.sum_univ_three, streams, coeff,
      sub_eq_add_neg]
  have hvel f x := strainFreeVelocity_sum_smul Finset.univ coeff streams hreg f x
  rw [← hrep] at hvel
  simp [Fin.sum_univ_three, streams, coeff] at hvel
  have hstrain := hstream.streamStrain_eq_of_decay hdec
  ext x <;>
    simp only [FrozenProfile.numericalResidual, FrozenProfile.localEvolutionResidual,
      FrozenProfile.localResidualOperator, FrozenProfile.evolutionResidual,
      FrozenProfile.linearizedOperator, FrozenProfile.modeErrorVelocity,
      PerturbationState.add_omega, PerturbationState.add_eta, PerturbationState.add_xi,
      PerturbationState.sub_omega, PerturbationState.sub_eta, PerturbationState.sub_xi,
      PerturbationState.smul_omega, PerturbationState.smul_eta, PerturbationState.smul_xi,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, velocityTerm, transportTerm,
      VelocityApproximation.remainder, hvel, hstrain, FrozenProfile.state,
      PerturbationState.ofScalars] <;> ring

/-- On the closed half-plane the frozen transport in the local residual is the numerical one.
The Poisson action cancels before taking a bound; its localized origin jets do not. -/
theorem FrozenProfile.Spec.localEvolutionResidual_eq_grid {P : FrozenProfile} (hP : P.Spec)
    (F : ℝ → PerturbationState) (N : ℝ → ℝ^2 → ℝ) (t : ℝ) (j : Fin 3) {x : ℝ^2}
    (hx : 0 ≤ x 1) :
    (P.localEvolutionResidual F N t).component j x = deriv (fun s ↦ (F s).component j x) t +
      advectiveDerivativeWithin P.numericalTransport ((F t).component j) {y | 0 ≤ y 1} x -
      P.numericalRate j x * (F t).component j x - (P.numericalCoupling (F t)).component j x -
      (velocityTerm (streamVelocity (N t)) (streamStrain (N t)) P.state).component j x -
      ∑ k, (P.poissonErrorTerm (F t)).originJet k * (nonlinearRange k).component j x := by
  simp only [FrozenProfile.localEvolutionResidual, FrozenProfile.localResidualOperator,
    PerturbationState.sub_component, PerturbationState.add_component, Pi.sub_apply, Pi.add_apply,
    FrozenProfile.evolutionResidual_component, FrozenProfile.linearizedOperator_eq_add,
    hP.localOperator_eq hx, PerturbationState.sum_component, Finset.sum_apply,
    PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  ring

end Boussinesq.BoundaryBlowup
