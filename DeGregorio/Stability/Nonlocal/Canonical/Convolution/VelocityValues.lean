/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.Transfer
public import DeGregorio.Profiles.Approximation.Error
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products.Values
public import CAS.Continuum.IntervalRefinement

/-!
# Frozen velocity enclosures at every paper midpoint

The signed products determine the two reflected logarithmic sums. Widened by
their rounding error and divided by the certified interval for π, they enclose
the velocity of the frozen spline and its first derivative at every paper
midpoint. No fitted velocity samples enter this calculation.
-/

@[expose] public section

open Set PDE.Analysis CAS.Splines CAS.Continuum RationalInterval
open CAS.Analysis
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The complete checked source sum, widened by its accumulated moment error. -/
def sourceSumInterval (k : Fin 3) (reflected : Bool) (j : Fin 8000) : RationalInterval :=
  (const (Products.value k reflected j)).inflate (1 / 10 ^ 15) (by norm_num)

/-- Every interval contains its logarithmic source sum. -/
theorem sourceSumInterval_sound (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    (sourceSumInterval k reflected j).MemReal
      (∑ i : Fin 8000,
        polynomialLogPanel (Polynomial.derivative^[k.val]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
          (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) := by
  apply inflate_sound _ (memReal_const _)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
    (Products.value_error k reflected j).le

/-- The odd combination of the checked sums encloses the frozen velocity. -/
def candidateVelocity (j : Fin 8000) : RationalInterval :=
  ((sourceSumInterval 0 false j).sub (sourceSumInterval 0 true j)).divPositive
    piInterval piInterval_lo_pos

/-- The even first-jet combination encloses the frozen Hilbert derivative. -/
def candidateFirst (j : Fin 8000) : RationalInterval :=
  ((sourceSumInterval 1 false j).add (sourceSumInterval 1 true j)).divPositive
    piInterval piInterval_lo_pos

/-- The odd logarithmic convolution is the velocity of the frozen spline. -/
theorem candidateVelocity_sound (j : Fin 8000) :
    (candidateVelocity j).MemReal
      (interpolatedVelocity GlobalReplay.candidateSlopes (referenceMidpointQ j)) := by
  rw [interpolatedVelocity_eq_panels]
  have h := divPositive_sound piInterval_lo_pos
    (sub_sound (sourceSumInterval_sound 0 false j) (sourceSumInterval_sound 0 true j))
    piInterval_sound
  simpa only [candidateVelocity, Fin.val_zero, Function.iterate_zero_apply,
    Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib, div_eq_mul_inv, mul_comm] using h

/-- Differentiation gives the even first-jet logarithmic convolution. -/
theorem candidateFirst_sound (j : Fin 8000) :
    (candidateFirst j).MemReal
      (deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (referenceMidpointQ j)) := by
  rw [(hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes _).deriv,
    hilbertPV_interpolatedProfile_eq_panels]
  have h := divPositive_sound piInterval_lo_pos
    (add_sound (sourceSumInterval_sound 1 false j) (sourceSumInterval_sound 1 true j))
    piInterval_sound
  simpa only [candidateFirst, Fin.val_one, Function.iterate_one, Bool.false_eq_true,
    ↓reduceIte, ← Finset.sum_add_distrib, div_eq_mul_inv, mul_comm] using h

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
