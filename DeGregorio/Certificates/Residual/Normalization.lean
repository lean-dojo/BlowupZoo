/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Rational.Bounds

public import DeGregorio.Certificates.Residual.Enclosures.Residual
public import DeGregorio.Certificates.Residual.Ten
public import CAS.CEGA
public meta import CAS.Continuum.Interval.Rational.Bounds
public meta import DeGregorio.Certificates.Residual.Enclosures.Residual
public meta import DeGregorio.Certificates.Residual.Ten

/-!
# Absolute candidate velocity and normalization certificates

The complete sum over 8000 reflected Hermite panels was checked in eighty blocks.
Division by the certified π interval yields an absolute enclosure of the
velocity at ten and hence its exact normalization coefficient.
-/

@[expose] public section

open Set CAS.Continuum
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The fully replayed velocity interval at the support endpoint. -/
def candidateTenVelocityInterval : RationalInterval :=
  candidateTenNumeratorInterval.divPositive piInterval piInterval_lo_pos

/-- The stored block bounds enclose the velocity at the support endpoint. -/
private theorem candidateTenVelocityInterval_sound :
    candidateTenVelocityInterval.MemReal
      (interpolatedVelocity GlobalReplay.candidateSlopes 10) := by
  have hnum := candidateTen_numerator_mem
    (candidateOddLogInterval_sound 100 48 0 (10 / 1))
  simp only [Function.iterate_zero_apply, Rat.cast_ofNat, div_one] at hnum
  rw [candidateTenVelocityInterval, interpolatedVelocity_eq_panels, mul_comm,
    ← div_eq_mul_inv]
  exact divPositive_sound piInterval_lo_pos hnum piInterval_sound

/-- The normalization interval assembled from the checked endpoint velocity. -/
def certifiedCandidateNormalizationInterval : RationalInterval :=
  (const (-1 / 10)).mul candidateTenVelocityInterval

/-- The stored velocity bounds enclose the exact normalization coefficient. -/
private theorem certifiedCandidateNormalizationInterval_sound :
    certifiedCandidateNormalizationInterval.MemReal candidateNormalization := by
  have h := mul_sound (memReal_const (-1 / 10)) candidateTenVelocityInterval_sound
  convert h using 1
  · rfl
  · simp [candidateNormalization]
    ring

/-- Explicit rational bounds on the common rescaling coefficient. -/
private theorem certifiedCandidateNormalizationInterval_bounds :
    (-699137110468373 / 10 ^ 15 : ℚ) ≤ certifiedCandidateNormalizationInterval.lo ∧
      certifiedCandidateNormalizationInterval.hi ≤ (-699137110468372 / 10 ^ 15 : ℚ) := by
  cega [fast]

/-- The normalization is enclosed with no candidate-transfer error. -/
theorem candidateNormalization_mem :
    candidateNormalization ∈
      Icc (-699137110468373 / 10 ^ 15 : ℝ) (-699137110468372 / 10 ^ 15 : ℝ) := by
  convert mem_Icc_of_bounds certifiedCandidateNormalizationInterval_sound
    certifiedCandidateNormalizationInterval_bounds.1
    certifiedCandidateNormalizationInterval_bounds.2 using 1
  norm_num

end DeGregorio.Certificates.Residual
