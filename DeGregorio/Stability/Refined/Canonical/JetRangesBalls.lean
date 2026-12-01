/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls
public import DeGregorio.Stability.Refined.Canonical.JetRanges

/-!
# Balls for the canonical jet ranges

The coordinate and jet ranges of `JetRanges` are the integer transition ranges scaled by
positive rational constants. Their balls scale the balls of `SpatialBalls` by the same
fractions of natural numbers (`IntervalBalls.constMulFrac`), so no rational arithmetic is
evaluated per panel.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Profiles.NonlinearWeightBounds Profiles.GlobalReplay
open CAS.Numerics IntervalBalls CAS.Continuum

/-- The balls of `coordinateRange i` at precision `P`. -/
def coordinateBalls (P i : ℕ) : IntervalBalls :=
  constMulFrac false 1 800 (integerHullBalls (GridBall.ofNat P i) (GridBall.ofNat P (i + 1)))

/-- The balls of `valueRange i` at precision `P`. -/
def valueBalls (P i : ℕ) : IntervalBalls :=
  constMulFrac false 1 (2400 * denominator) (transitionValueBalls P i)

/-- The balls of `firstRange i` at precision `P`. -/
def firstBalls (P i : ℕ) : IntervalBalls :=
  constMulFrac false 1 (3 * denominator) (transitionFirstBalls P i)

/-- The balls of `secondRange i` at precision `P`. -/
def secondBalls (P i : ℕ) : IntervalBalls :=
  constMulFrac false 800 (3 * denominator) (transitionSecondBalls P i)

/-- The balls of `thirdRange i` at precision `P`. -/
def thirdBalls (P i : ℕ) : IntervalBalls :=
  let a := ((GridBall.scaleNat 1600 ((valueBall P i).sub (valueBall P (i + 1)))).add
    (slopeBall P i)).add (slopeBall P (i + 1))
  let r := GridBall.ofNat P (2 * residualBudget)
  constMulFrac false 3840000 denominator (integerHullBalls (a.sub r) (a.add r))

/-! ### Enclosures -/

variable {P : ℕ}

/-- The balls of the integer interval of panel `i` enclose it. -/
private theorem panelHullBalls_encloses (P i : ℕ) :
    (integerHullBalls (GridBall.ofNat P i) (GridBall.ofNat P (i + 1))).Encloses P
      (integerHull i (i + 1)) :=
  integerHullBalls_encloses (encloses_of_eq (GridBall.ofNat_encloses P i) (by simp))
    (encloses_of_eq (GridBall.ofNat_encloses P (i + 1)) (by simp))

/-- `coordinateBalls P i` encloses `coordinateRange i`. -/
theorem coordinateBalls_encloses (P i : ℕ) :
    (coordinateBalls P i).Encloses P (coordinateRange i) :=
  constMulFrac_encloses (panelHullBalls_encloses P i) (by simp)

/-- `valueBalls P i` encloses `valueRange i` for `i < 8000`. -/
theorem valueBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (valueBalls P i).Encloses P (valueRange i) :=
  constMulFrac_encloses (transitionValueBalls_encloses P hi) (by simp)

/-- `firstBalls P i` encloses `firstRange i` for `i < 8000`. -/
theorem firstBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (firstBalls P i).Encloses P (firstRange i) :=
  constMulFrac_encloses (transitionFirstBalls_encloses P hi) (by simp)

/-- `secondBalls P i` encloses `secondRange i` for `i < 8000`. -/
theorem secondBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (secondBalls P i).Encloses P (secondRange i) :=
  constMulFrac_encloses (transitionSecondBalls_encloses P hi) (by simp)

/-- `thirdBalls P i` encloses `thirdRange i` for `i < 8000`. -/
theorem thirdBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (thirdBalls P i).Encloses P (thirdRange i) := by
  have hv₀ := valueBall_encloses P (i := i) (by omega)
  have hv₁ := valueBall_encloses P (i := i + 1) (by omega)
  have hs₀ := slopeBall_encloses P (i := i) (by omega)
  have hs₁ := slopeBall_encloses P (i := i + 1) (by omega)
  have ha : (((GridBall.scaleNat 1600 ((valueBall P i).sub (valueBall P (i + 1)))).add
      (slopeBall P i)).add (slopeBall P (i + 1))).Encloses P
      ((1600 * (valueInteger i - valueInteger (i + 1)) + slopeInteger i +
        slopeInteger (i + 1) : ℤ) : ℚ) :=
    encloses_of_eq (GridBall.add_encloses (GridBall.add_encloses
      (GridBall.scaleNat_encloses (GridBall.sub_encloses hv₀ hv₁)) hs₀) hs₁)
      (by push_cast; ring)
  have hr : (GridBall.ofNat P (2 * residualBudget)).Encloses P
      ((2 * (residualBudget : ℤ) : ℤ) : ℚ) :=
    encloses_of_eq (GridBall.ofNat_encloses P _) (by simp)
  exact constMulFrac_encloses
    (integerHullBalls_encloses
      (encloses_of_eq (GridBall.sub_encloses ha hr) (Int.cast_sub _ _).symm)
      (encloses_of_eq (GridBall.add_encloses ha hr) (Int.cast_add _ _).symm))
    (by simp)

end DeGregorio.Stability.Refined.Canonical
