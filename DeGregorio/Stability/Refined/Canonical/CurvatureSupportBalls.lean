/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureSupport
public import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls

/-!
# Balls for the curvature support coefficients

The support slope `curvatureSupportSlopeRange` and the incoming second jet at ten
`curvatureSupportSecondRange` are integer intervals of stored numerators scaled by positive
fractions. Their balls (`curvatureSupportSlopeBalls`, `curvatureSupportSecondBalls`) are built
from the slot balls of the numerators with natural-number operations only.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Profiles.NonlinearWeightBounds Profiles.GlobalReplay
open CAS.Numerics IntervalBalls CAS.Continuum

/-- The balls of `curvatureSupportSlopeRange` at precision `P`. -/
def curvatureSupportSlopeBalls (P : ℕ) : IntervalBalls :=
  let r := GridBall.ofNat P residualBudget
  constMulFrac false 1 denominator
    (integerHullBalls ((slopeBall P 8000).sub r) ((slopeBall P 8000).add r))

/-- The balls of `curvatureSupportSecondRange` at precision `P`. -/
def curvatureSupportSecondBalls (P : ℕ) : IntervalBalls :=
  let a := ((GridBall.scaleNat 14400 ((valueBall P 7999).sub (valueBall P 8000))).add
    (GridBall.scaleNat 6 (slopeBall P 7999))).add (GridBall.scaleNat 12 (slopeBall P 8000))
  let r := GridBall.ofNat P (18 * residualBudget)
  constMulFrac false 800 (3 * denominator) (integerHullBalls (a.sub r) (a.add r))

/-! ### Enclosures -/

/-- `curvatureSupportSlopeBalls P` encloses `curvatureSupportSlopeRange`. -/
theorem curvatureSupportSlopeBalls_encloses (P : ℕ) :
    (curvatureSupportSlopeBalls P).Encloses P curvatureSupportSlopeRange := by
  have hs := slopeBall_encloses P (i := 8000) (by norm_num)
  have hr : (GridBall.ofNat P residualBudget).Encloses P ((residualBudget : ℤ) : ℚ) :=
    encloses_of_eq (GridBall.ofNat_encloses P _) (by simp)
  exact constMulFrac_encloses
    (integerHullBalls_encloses
      (encloses_of_eq (GridBall.sub_encloses hs hr) (Int.cast_sub _ _).symm)
      (encloses_of_eq (GridBall.add_encloses hs hr) (Int.cast_add _ _).symm))
    (by simp)

/-- `curvatureSupportSecondBalls P` encloses `curvatureSupportSecondRange`. -/
theorem curvatureSupportSecondBalls_encloses (P : ℕ) :
    (curvatureSupportSecondBalls P).Encloses P curvatureSupportSecondRange := by
  have hv₀ := valueBall_encloses P (i := 7999) (by norm_num)
  have hv₁ := valueBall_encloses P (i := 8000) (by norm_num)
  have hs₀ := slopeBall_encloses P (i := 7999) (by norm_num)
  have hs₁ := slopeBall_encloses P (i := 8000) (by norm_num)
  have ha : (((GridBall.scaleNat 14400 ((valueBall P 7999).sub (valueBall P 8000))).add
      (GridBall.scaleNat 6 (slopeBall P 7999))).add
        (GridBall.scaleNat 12 (slopeBall P 8000))).Encloses P
      ((-14400 * (valueInteger 8000 - valueInteger 7999) + 6 * slopeInteger 7999 +
        12 * slopeInteger 8000 : ℤ) : ℚ) :=
    encloses_of_eq (GridBall.add_encloses (GridBall.add_encloses
      (GridBall.scaleNat_encloses (GridBall.sub_encloses hv₀ hv₁))
      (GridBall.scaleNat_encloses hs₀)) (GridBall.scaleNat_encloses hs₁))
      (by push_cast; ring)
  have hr : (GridBall.ofNat P (18 * residualBudget)).Encloses P
      ((18 * (residualBudget : ℤ) : ℤ) : ℚ) :=
    encloses_of_eq (GridBall.ofNat_encloses P _) (by simp)
  exact constMulFrac_encloses
    (integerHullBalls_encloses
      (encloses_of_eq (GridBall.sub_encloses ha hr) (Int.cast_sub _ _).symm)
      (encloses_of_eq (GridBall.add_encloses ha hr) (Int.cast_add _ _).symm))
    (by simp)

end DeGregorio.Stability.Refined.Canonical
