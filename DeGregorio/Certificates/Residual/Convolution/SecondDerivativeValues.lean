/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivative
public import DeGregorio.Certificates.Residual.Convolution.ThirdBoundary
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Values

/-!
# Midpoint enclosures for the second residual derivative

The four terms in the second derivative are combined before taking absolute
values. One checked third-source convolution and the existing lower velocity
jets supply every midpoint. The support logarithm and rational term are
retained exactly. The small interior jump logarithms are separated explicitly;
they still require an integrated error estimate.
-/

@[expose] public section

noncomputable section

open Set DeGregorio.Profiles
open CAS.Continuum RationalInterval
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (candidateCurvature candidateCurvature_sound)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The second jet at the support endpoint, computed from its centered affine form. -/
def candidateEndpointSecondQ : ℚ :=
  candidateCenteredCoefficients 2 (Fin.last 7999) 0 +
    candidateCenteredCoefficients 3 (Fin.last 7999) 0 / 1600

/-- The endpoint coefficient is an exact rational value of the frozen spline. -/
theorem candidateEndpointSecondQ_cast :
    (candidateEndpointSecondQ : ℝ) =
      (profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.derivative.eval
        10 := by
  have h := candidate_second_jet_sub (Fin.last 7999) 10 (referenceMidpointQ (Fin.last 7999))
  have hm := panelJet_midpoint 2 (Fin.last 7999)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hm
  rw [hm] at h
  norm_num only [referenceMidpointQ, Fin.val_last, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast] at h
  simp only [candidateEndpointSecondQ, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  linarith

/-- The third velocity jet after removing only the small interior jump logarithms. -/
def regularVelocityThird (x : ℝ) : ℝ :=
  (velocityThirdSource GlobalReplay.candidateSlopes x -
      (candidateEndpointSecondQ : ℝ) * evenKnotLog x 10 +
      GlobalReplay.candidateSlopes (Fin.last 8000) * (1 / (x + 10) - 1 / (x - 10))) /
    Real.pi

/-- The regular part of the second residual derivative retains all four cancelling terms. -/
def regularResidualSecond (i : Fin 8000) (x : ℝ) : ℝ :=
  regularVelocityThird x * (profilePanel GlobalReplay.candidateSlopes i).eval x +
    deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x -
    (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x -
    (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x

/-- The omitted term is exactly the profile times the small jump-logarithm sum. -/
theorem deriv_candidatePanelResidual_second_eq (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv (deriv (candidatePanelResidual i)) x =
      regularResidualSecond i x +
        candidateThirdBoundaryError x / Real.pi *
          (profilePanel GlobalReplay.candidateSlopes i).eval x := by
  rw [(hasDerivAt_deriv_candidatePanelResidual i hx).deriv, velocityThirdBoundary_eq,
    ← candidateEndpointSecondQ_cast]
  unfold regularResidualSecond regularVelocityThird
  have halg (s e q b π p u a t : ℝ) :
      (s + (e - q + b)) / π * p + u - a - t =
        ((s - q + b) / π * p + u - a - t) + e / π * p := by cas
  exact halg _ _ _ _ _ _ _ _ _

/-- Both support logarithms use entries already present in the common log table. -/
def endpointEvenLogInterval (j : Fin 8000) : RationalInterval :=
  (storedMidpointLogTable LogTable.logData (midpointLogIndex false (Fin.last 8000) j)).add
    (storedMidpointLogTable LogTable.logData (midpointLogIndex true (Fin.last 8000) j))

/-- The logarithm enclosure uses the real absolute-log convention on both sides. -/
private theorem endpointEvenLogInterval_sound (j : Fin 8000) :
    (endpointEvenLogInterval j).MemReal (evenKnotLog (referenceMidpointQ j) 10) := by
  have hl := LogTable.logData_sound (midpointLogIndex true (Fin.last 8000) j)
  have hr := LogTable.logData_sound (midpointLogIndex false (Fin.last 8000) j)
  rw [midpointLogArgument_index] at hl hr
  norm_num only [↓reduceIte, Bool.false_eq_true, Fin.val_last, Rat.cast_abs,
    Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Real.log_abs,
    sub_neg_eq_add] at hl hr
  have h := add_sound hr hl
  have hm (x : ℝ) : 10 - x = -(x - 10) := by cas
  have hp (x : ℝ) : -x - 10 = -(10 + x) := by cas
  simpa only [endpointEvenLogInterval, evenKnotLog, hm, hp,
    Rat.cast_add, Rat.cast_ofNat, Real.log_neg_eq_log] using h

/-- The additional source product and support terms enclose the regular third velocity jet. -/
def regularVelocityThirdInterval (j : Fin 8000) : RationalInterval :=
  ((((ThirdSource.sourceSumInterval false j).add (ThirdSource.sourceSumInterval true j)).sub
      ((const candidateEndpointSecondQ).mul (endpointEvenLogInterval j))).add
      ((const (candidateSlopeQ (Fin.last 8000))).mul
        (const (1 / (referenceMidpointQ j + 10) - 1 / (referenceMidpointQ j - 10))))).divPositive
    piInterval piInterval_lo_pos

/-- Each regular third-velocity interval contains its continuum value. -/
theorem regularVelocityThirdInterval_sound (j : Fin 8000) :
    (regularVelocityThirdInterval j).MemReal (regularVelocityThird (referenceMidpointQ j)) := by
  have hs := add_sound (ThirdSource.sourceSumInterval_sound false j)
    (ThirdSource.sourceSumInterval_sound true j)
  simp only [Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply',
    Function.iterate_zero_apply, ← Finset.sum_add_distrib] at hs
  have h := divPositive_sound piInterval_lo_pos
    (add_sound (sub_sound hs
      (mul_sound (memReal_const candidateEndpointSecondQ) (endpointEvenLogInterval_sound j)))
      (mul_sound (memReal_const (candidateSlopeQ (Fin.last 8000)))
        (memReal_const (1 / (referenceMidpointQ j + 10) - 1 / (referenceMidpointQ j - 10)))))
    piInterval_sound
  simpa only [regularVelocityThirdInterval, regularVelocityThird, velocityThirdSource,
    candidateSlopeQ_cast,
    Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- Combining before squaring preserves the residual's cancellation at every midpoint. -/
def regularResidualSecondInterval (j : Fin 8000) : RationalInterval :=
  ((((regularVelocityThirdInterval j).mul (const (candidateCenteredCoefficients 0 j 0))).add
      ((candidateCurvature j).mul (const (candidateCenteredCoefficients 1 j 0)))).sub
      ((midpointReaction j).mul (const (candidateCenteredCoefficients 2 j 0)))).sub
    (midpointTransportThird j)

/-- The complete regular second residual derivative is enclosed with all moment errors. -/
theorem regularResidualSecondInterval_sound (j : Fin 8000) :
    (regularResidualSecondInterval j).MemReal (regularResidualSecond j (referenceMidpointQ j)) := by
  have hp := panelJet_midpoint 0 j
  have hd := panelJet_midpoint 1 j
  have hq := panelJet_midpoint 2 j
  have ht := panelJet_midpoint 3 j
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hp hd hq ht
  unfold regularResidualSecond
  rw [hp, hd, hq, ht]
  exact sub_sound (sub_sound
    (add_sound (mul_sound (regularVelocityThirdInterval_sound j) (memReal_const _))
      (mul_sound (candidateCurvature_sound j) (memReal_const _)))
    (mul_sound (midpointReaction_sound j) (memReal_const _))) (midpointTransportThird_sound j)

end DeGregorio.Certificates.Residual.Convolution
