/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.CurvatureVariation
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.EndpointCell
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Convolution.CurvatureVariation
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.EndpointCell

/-!
# Parameters of the candidate's logarithmic endpoint model

The endpoint reaction belongs to the rounded candidate, with its own checked
normalization. The curvature constant is anchored at the final midpoint.
Only that midpoint and the exact polynomial coefficients are replayed here.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles
open CAS.Continuum RationalInterval
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

/-- The candidate reaction at the support endpoint. -/
def reaction : ℝ :=
  candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) 10

/-- The coefficient of the singular support logarithm. -/
def logCoefficient : ℝ :=
  GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi

/-- The regular curvature constant, anchored at the last paper midpoint. -/
def curvatureConstant : ℝ :=
  deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) (15999 / 1600) +
    logCoefficient * Real.log (1 / 1600)

/-- The last polynomial's third derivative, in the original spatial coordinate. -/
def third : ℝ :=
  candidateCenteredCoefficients 3 (Fin.last 7999) 0

/-- Candidate midpoint data and its own modulus control the endpoint reaction. -/
theorem reaction_mem : reaction ∈ Icc (-193 / 100 : ℝ) (-191 / 100) := by
  have hm := candidateFirst_sound (Fin.last 7999)
  have hlo : (-611 / 500 : ℝ) ≤ (candidateFirst (Fin.last 7999)).lo := by
    exact_mod_cast candidateFirst_last_bounds.1
  have hhi : ((candidateFirst (Fin.last 7999)).hi : ℝ) ≤ -61 / 50 := by
    exact_mod_cast candidateFirst_last_bounds.2
  have hv := abs_le.mp (abs_candidate_velocity_deriv_sub_le
    (x := 10) (m := 15999 / 1600) (by norm_num) (by norm_num) (by norm_num))
  have hc := candidateNormalization_mem
  norm_num only [referenceMidpointQ, Fin.val_last, Rat.cast_div, Rat.cast_add,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at hm
  change _ ≤ _ ∧ _ ≤ _
  unfold reaction
  constructor <;> linarith [hm.1, hm.2, hc.1, hc.2, hv.1, hv.2]

/-- The support slope is enclosed directly from the candidate's rational coefficient. -/
theorem slope_mem :
    GlobalReplay.candidateSlopes (Fin.last 8000) ∈
      Icc (66345 / 100000 : ℝ) (66346 / 100000) := by
  rw [← candidateSlopeQ_cast]
  have h : (66345 / 100000 : ℚ) ≤ candidateSlopeQ (Fin.last 8000) ∧
      candidateSlopeQ (Fin.last 8000) ≤ 66346 / 100000 := by cega [fast]
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.2

/-- The second derivative at ten retains the exact endpoint polynomial. -/
theorem second_mem :
    (candidateEndpointSecondQ : ℝ) ∈ Icc (-18032 / 100000 : ℝ) (-18031 / 100000) := by
  have h : (-18032 / 100000 : ℚ) ≤ candidateEndpointSecondQ ∧
      candidateEndpointSecondQ ≤ -18031 / 100000 := by cega [fast]
  change _ ≤ _ ∧ _ ≤ _
  exact_mod_cast h

/-- The last cubic's third derivative is small enough for the endpoint model. -/
theorem third_mem : third ∈ Icc (-54121 / 1000 : ℝ) (-54120 / 1000) := by
  have h : (-54121 / 1000 : ℚ) ≤ candidateCenteredCoefficients 3 (Fin.last 7999) 0 ∧
      candidateCenteredCoefficients 3 (Fin.last 7999) 0 ≤ -54120 / 1000 := by
    cega [fast]
  unfold third
  change _ ≤ _ ∧ _ ≤ _
  exact_mod_cast h

/-- The logarithmic coefficient is positive and has a narrow rational enclosure. -/
theorem logCoefficient_mem :
    logCoefficient ∈ Icc (21118 / 100000 : ℝ) (21119 / 100000) := by
  have hs := slope_mem
  unfold logCoefficient
  generalize GlobalReplay.candidateSlopes (Fin.last 8000) = s at *
  cega

private def curvatureConstantInterval : RationalInterval :=
  (candidateCurvature (Fin.last 7999)).add
    (((const (candidateSlopeQ (Fin.last 8000))).divPositive piInterval piInterval_lo_pos).mul
      (storedMidpointLogTable LogTable.logData 0))

private theorem curvatureConstantInterval_sound :
    curvatureConstantInterval.MemReal curvatureConstant := by
  have hlog := LogTable.logData_sound 0
  norm_num only [midpointLogArgument, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Real.log_abs] at hlog
  have hα := divPositive_sound piInterval_lo_pos
    (memReal_const (candidateSlopeQ (Fin.last 8000))) piInterval_sound
  rw [candidateSlopeQ_cast] at hα
  have h := add_sound (candidateCurvature_sound (Fin.last 7999)) (mul_sound hα hlog)
  norm_num only [referenceMidpointQ, Fin.val_last, Rat.cast_div, Rat.cast_add,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at h
  exact h

/-- The midpoint curvature and its support logarithm nearly cancel. -/
theorem curvatureConstant_mem :
    curvatureConstant ∈ Icc (1 / 4 : ℝ) (27 / 100) := by
  have hb : (1 / 4 : ℚ) ≤ curvatureConstantInterval.lo ∧
      curvatureConstantInterval.hi ≤ 27 / 100 := by cega [fast]
  have hlo : (1 / 4 : ℝ) ≤ curvatureConstantInterval.lo := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb.1
  have hhi : (curvatureConstantInterval.hi : ℝ) ≤ 27 / 100 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hb.2
  exact ⟨hlo.trans curvatureConstantInterval_sound.1,
    curvatureConstantInterval_sound.2.trans hhi⟩

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
