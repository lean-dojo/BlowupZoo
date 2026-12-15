module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.DensityStream
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.RawStrain
public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.Corrections

/-!
# The scalar price after the amplitude equation

## Motivation
Why does the numerical density price the jet-projected profile strain rather than the full one?

## The idea
In the derivative of the second correction substitute the amplitude equation. Its exact strain
multiplies the profile jet times the fixed correction, canceling exactly this part of the full
profile strain in the scalar discrepancy. Both sides use the same raw stream quadrature.

## Main results
* `FrozenProfile.Spec.numericalResidual_eq_projected` (all): the density at a regular pre-stop time.

## Relations
Uses `SpaceTimeSpec.amplitude_deriv`, `FiniteRankData.strainDiscrepancy_eq_raw`, and the signed
stream elimination in `FrozenProfile.numericalResidual_eq_spline`.

## What stays open
The same-cell price for the other residual terms, end atoms, and their stopped time integral.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common IncompressibleFlow Filter Topology
open scoped ContDiff

/-- The exact scalar discrepancy multiplies only the *second-correction* jet projection of the
frozen strain. The amplitude derivative supplies the missing signed jet even inside the cutoff.
The identity is for ordinary densities at regular pre-stop times, not endpoint atoms. -/
theorem FrozenProfile.Spec.numericalResidual_eq_projected {P : FrozenProfile} (hP : P.Spec)
    (D : FiniteRankData) {m : D.Mode} {t : ℝ} {x : ℝ^2} (j : Fin 3) (hx : 0 ≤ x 1)
    (before : t < D.stoppingTime m)
    (smooth : DifferentiableAt ℝ (fun s ↦ (D.raw m s).component j x) t)
    (amp : HasDerivAt (D.amplitude m) (P.jetMatrix (D.amplitude m t) - D.amplitudeForcing P m t) t)
    (stream : IsHalfPlaneStream (D.solution m t).omega (D.solutionStream m t))
    (dec : IsDecayingVorticity (D.solution m t).omega)
    (num : ContDiffOn ℝ 2 (D.numericalStream m t) {y | 0 ≤ y 1})
    (reg : ContDiffOn ℝ 2 (D.computedNumericalStream m t) {y | 0 ≤ y 1}) :
    let W := D.solution m t
    let N := D.numericalStream m t
    let J := fun s ↦ (D.raw m s).originJet
    let χ := (secondCorrection (fun _ ↦ 1)).component j x
    let δ := strainAtOrigin (D.computedRaw m t).omega - streamStrain (D.computedNumericalStream m t)
    (P.numericalResidual D m t).component j x = deriv (fun s ↦ (D.raw m s).component j x) t +
      ((P.jetMatrix (D.amplitude m t)) j - deriv J t j + (P.jetMatrix (J t)) j +
        streamStrain N * P.strainJet j) * χ +
      advectiveDerivativeWithin P.numericalTransport (W.component j) {y | 0 ≤ y 1} x -
      P.numericalRate j x * W.component j x - (P.numericalCoupling W).component j x -
      (velocityTerm (streamVelocity N) (streamStrain N) P.state).component j x -
      ∑ k, (P.poissonErrorTerm W).originJet k * (nonlinearRange k).component j x -
      (velocityTerm (D.approx.approx (D.modeErrorRemainder m t)) 0 P.state).component j x +
      mixedDerivAtOrigin (D.modeError m t) * (velocityTerm (strainFreeVelocity modeErrorCorrector)
        0 P.state).component j x - δ * (P.strainRange.component j x - P.strainJet j * χ) := by
  intro W N J χ δ
  have time := smooth.hasDerivAt.add ((hasDerivAt_pi.mp amp j).mul_const χ)
  have sum : (fun s ↦ (D.solution m s).component j x) =ᶠ[𝓝 t]
      fun s ↦ (D.raw m s).component j x + D.amplitude m s j * χ := by
    filter_upwards [gt_mem_nhds before] with s hs
    simp only [FiniteRankData.solution, hs, ↓reduceIte, PerturbationState.add_component,
      Pi.add_apply, D.tail_component_eq, χ]
  have dt := (time.congr_of_eventuallyEq sum).deriv
  have signed := congrArg (fun state : PerturbationState ↦ state.component j x)
    (P.numericalResidual_eq_spline D m t stream.contDiffOn num stream dec)
  simp only [PerturbationState.sub_component, PerturbationState.add_component,
    PerturbationState.smul_component, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hP.localEvolutionResidual_eq_grid _ _ _ _ hx, dt, FiniteRankData.amplitudeForcing, before,
    ↓reduceIte] at signed
  have scalar := D.strainDiscrepancy_eq_raw before (integrableOn_strainKernel_mul_of_decay dec) reg
  have strain := (D.streamStrain_solutionStream_of_lt before stream.contDiffOn).symm.trans
    (stream.streamStrain_eq_of_decay dec)
  dsimp only [δ, W, N, J]
  rw [← scalar, signed, strain]
  ring

end Boussinesq.BoundaryBlowup
