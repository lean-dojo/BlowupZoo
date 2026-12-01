/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.WeightFloor.IntegerControls

/-!
# Integer targets for the reflected weight comparison

Five affine denominator bounds retain the zero at ten. Every integer control
includes the full certified error in the canonical spline slopes.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor

open Profiles.TimeMargin Profiles.GlobalReplay

/-- Numerator of the affine slope, with common denominator one hundred. -/
def slopeNumerator (i : ℕ) : ℕ :=
  if i < 5600 then 57 else if i < 6400 then 55 else if i < 7200 then 53
  else if i < 7600 then 49 else 47

/-- The four exact lower controls dominate the chosen affine denominator bound. -/
def Panel (i : ℕ) : Prop :=
  ∀ k : Fin 4,
    -3 * (slopeNumerator i : ℤ) * (24000 - 3 * (i : ℤ) - k.val) *
      (denominator : ℤ) ≤ 100 * integerFactorLower 3 8000 i k

instance (i : ℕ) : Decidable (Panel i) := by
  unfold Panel
  infer_instance

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
