/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ResidualValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Curvature
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds

/-!
# Numerical controls for a continuum residual remainder

The residual derivative is `U'' P - (c x + U) P''`. Its midpoint enclosure
retains the cancellation of these two terms. A second check controls the
product of the transport and the third spline jet, rather than multiplying
their unrelated global maxima. Two integer coefficient checks bound the
whole source polynomial and its second derivative.

All inputs are the existing checked spline coefficients, logarithms, and
convolution products. The index tree stores no new numerical samples.
-/

@[expose] public section

open CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (candidateVelocity candidateVelocity_sound candidateFirst candidateFirst_sound
    candidateCurvature candidateCurvature_sound sourceNumerator sourceDenominator)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The reaction coefficient at a midpoint. -/
def midpointReaction (j : Fin 8000) : RationalInterval :=
  normalizationInterval.add (candidateFirst j)

/-- The transport coefficient at a midpoint. -/
def midpointTransport (j : Fin 8000) : RationalInterval :=
  (normalizationInterval.mul (const (referenceMidpointQ j))).add (candidateVelocity j)

/-- The cancellation formula for the residual derivative at a midpoint. -/
def midpointResidualDeriv (j : Fin 8000) : RationalInterval :=
  ((candidateCurvature j).mul (const (candidateCenteredCoefficients 0 j 0))).sub
    ((midpointTransport j).mul (const (candidateCenteredCoefficients 2 j 0)))

/-- The third-jet term in the residual derivative variation. -/
def midpointTransportThird (j : Fin 8000) : RationalInterval :=
  (midpointTransport j).mul (const (candidateCenteredCoefficients 3 j 0))

/-- The reaction enclosure uses the checked normalization and first velocity jet. -/
theorem midpointReaction_sound (j : Fin 8000) :
    (midpointReaction j).MemReal
      (candidateNormalization +
        deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (referenceMidpointQ j)) :=
  add_sound normalizationInterval_sound (candidateFirst_sound j)

/-- The transport enclosure includes normalization error before multiplication. -/
theorem midpointTransport_sound (j : Fin 8000) :
    (midpointTransport j).MemReal
      (candidateNormalization * (referenceMidpointQ j : ℝ) +
        interpolatedVelocity GlobalReplay.candidateSlopes (referenceMidpointQ j)) :=
  add_sound (mul_sound normalizationInterval_sound (memReal_const _)) (candidateVelocity_sound j)

/-- The midpoint interval encloses the cancellation expression. -/
theorem midpointResidualDeriv_sound (j : Fin 8000) :
    (midpointResidualDeriv j).MemReal
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (referenceMidpointQ j) *
          (profilePanel GlobalReplay.candidateSlopes j).eval (referenceMidpointQ j : ℝ) -
        (candidateNormalization * (referenceMidpointQ j : ℝ) +
          interpolatedVelocity GlobalReplay.candidateSlopes (referenceMidpointQ j)) *
          (profilePanel GlobalReplay.candidateSlopes j).derivative.derivative.eval
            (referenceMidpointQ j : ℝ)) := by
  have hp := panelJet_midpoint 0 j
  have hq := panelJet_midpoint 2 j
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply'] at hp hq
  rw [hp, hq]
  exact sub_sound (mul_sound (candidateCurvature_sound j) (memReal_const _))
    (mul_sound (midpointTransport_sound j) (memReal_const _))

/-- The transport-times-third-jet interval retains their correlation in the panel address. -/
theorem midpointTransportThird_sound (j : Fin 8000) :
    (midpointTransportThird j).MemReal
      ((candidateNormalization * (referenceMidpointQ j : ℝ) +
          interpolatedVelocity GlobalReplay.candidateSlopes (referenceMidpointQ j)) *
        (candidateCenteredCoefficients 3 j 0 : ℝ)) :=
  mul_sound (midpointTransport_sound j) (memReal_const _)

/-- Two exact integer controls for the source polynomial's value and second derivative. -/
def sharpSourceCheck (i : ℕ) : Bool :=
  decide (1000 * |sourceNumerator 0 i| ≤ 3009 * (sourceDenominator : ℤ) ∧
    3200 * |sourceNumerator 2 i| + 6 * |sourceNumerator 3 i| ≤
      832 * (sourceDenominator : ℤ))

/-- One row checks all numerical controls used by the continuum remainder proof. -/
def remainderCheck (i : Fin 8000) : Bool :=
  sharpSourceCheck i.val &&
    decide ((midpointReaction i).absMax ≤ 29 / 10 ∧
      (midpointTransport i).absMax ≤ 9 ∧
      (midpointResidualDeriv i).absMax ≤ 13 / 10000 ∧
      (midpointTransportThird i).absMax ≤ 3 / 5)

end DeGregorio.Certificates.Residual.Convolution
