/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues
public import DeGregorio.Certificates.Residual.LogTable.Table

/-!
# Frozen velocity curvature at the paper midpoints

The second-jet products give the interior logarithmic contribution. The
nonzero slope at the support boundary contributes a separate logarithm; omitting
it would give the wrong curvature. Both contributions use checked tables.

These are midpoint enclosures for the frozen spline. A bound throughout a
cell, or a transfer to the canonical curvature, requires a further estimate.
-/

@[expose] public section

open PDE.Analysis CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The second-jet convolution together with the support slope jump. -/
def candidateCurvature (j : Fin 8000) : RationalInterval :=
  (((sourceSumInterval 2 false j).sub (sourceSumInterval 2 true j)).add
    (candidateMidpointSlopeJump (storedMidpointLogTable LogTable.logData) j)).divPositive
      piInterval piInterval_lo_pos

/-- Every enclosure contains the ordinary second derivative of the frozen velocity. -/
theorem candidateCurvature_sound (j : Fin 8000) :
    (candidateCurvature j).MemReal
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
        (referenceMidpointQ j)) := by
  have heq : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun z ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes z).deriv
  rw [heq, (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes
    (referenceMidpointQ j) (by simpa using referenceMidpoint_ne_knot false j)
      (by simpa using referenceMidpoint_ne_knot true j)).deriv]
  have h := divPositive_sound piInterval_lo_pos
    (add_sound
      (sub_sound (sourceSumInterval_sound 2 false j) (sourceSumInterval_sound 2 true j))
      (candidateMidpointSlopeJump_sound (storedMidpointLogTable LogTable.logData)
        LogTable.logData_sound j)) piInterval_sound
  simpa only [candidateCurvature, show (2 : Fin 3).val = 2 by rfl, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Bool.false_eq_true, ↓reduceIte,
    ← Finset.sum_sub_distrib, div_eq_mul_inv, mul_comm] using h

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
end
