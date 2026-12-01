/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import CAS.Numerics.GridBallLog

/-!
# Logarithms of the support distances of a paper panel

The coordinate range of panel `j` has the exact endpoints `j / 800` and `(j + 1) / 800`
(`coordinateRange_lo`, `coordinateRange_hi`), so the support distances `x + 10` and `10 - x`
have endpoints with natural numerators over `800`. The balls `supportPlusLogBalls` and
`supportMinusLogBalls` enclose their logarithm ranges by the logarithms at these exact points,
which decide the binary scale of the argument from the numerators, also when an endpoint is a
power of two.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum

private theorem coordinateRange_lo (j : ℕ) : (coordinateRange j).lo = (j : ℚ) / 800 := by
  have h : (j : ℚ) ≤ (j : ℚ) + 1 := by linarith
  have h' : 1 / 800 * (j : ℚ) ≤ 1 / 800 * ((j : ℚ) + 1) := by linarith
  simp only [coordinateRange, Profiles.NonlinearWeightBounds.integerHull,
    RationalInterval.mul_lo, RationalInterval.const_lo, RationalInterval.const_hi,
    RationalInterval.hull_lo, RationalInterval.hull_hi, Int.cast_add, Int.cast_natCast,
    Int.cast_one, min_eq_left h, max_eq_right h, min_self, min_eq_left h']
  ring

private theorem coordinateRange_hi (j : ℕ) : (coordinateRange j).hi = ((j : ℚ) + 1) / 800 := by
  have h : (j : ℚ) ≤ (j : ℚ) + 1 := by linarith
  have h' : 1 / 800 * (j : ℚ) ≤ 1 / 800 * ((j : ℚ) + 1) := by linarith
  simp only [coordinateRange, Profiles.NonlinearWeightBounds.integerHull,
    RationalInterval.mul_hi, RationalInterval.const_lo, RationalInterval.const_hi,
    RationalInterval.hull_lo, RationalInterval.hull_hi, Int.cast_add, Int.cast_natCast,
    Int.cast_one, min_eq_left h, max_eq_right h, max_self, max_eq_right h']
  ring

private theorem supportPlus_lo (j : ℕ) :
    ((coordinateRange j).add (RationalInterval.const 10)).lo =
      ((j + 8000 : ℕ) : ℚ) / (800 : ℕ) := by
  rw [RationalInterval.add_lo, coordinateRange_lo, RationalInterval.const_lo]
  push_cast
  ring

private theorem supportPlus_hi (j : ℕ) :
    ((coordinateRange j).add (RationalInterval.const 10)).hi =
      ((j + 8001 : ℕ) : ℚ) / (800 : ℕ) := by
  rw [RationalInterval.add_hi, coordinateRange_hi, RationalInterval.const_hi]
  push_cast
  ring

private theorem supportMinus_lo {j : ℕ} (hj : j < 8000) :
    ((RationalInterval.const 10).sub (coordinateRange j)).lo =
      ((7999 - j : ℕ) : ℚ) / (800 : ℕ) := by
  rw [RationalInterval.sub_lo, RationalInterval.const_lo, coordinateRange_hi,
    Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem supportMinus_hi {j : ℕ} (hj : j < 8000) :
    ((RationalInterval.const 10).sub (coordinateRange j)).hi =
      ((8000 - j : ℕ) : ℚ) / (800 : ℕ) := by
  rw [RationalInterval.sub_hi, RationalInterval.const_hi, coordinateRange_lo,
    Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The balls of the logarithm range of `x + 10` on panel `j`, with `terms` series terms. -/
def supportPlusLogBalls (P terms j : ℕ) : IntervalBalls :=
  logRangeFrac P terms (j + 8000) 800 (j + 8001) 800

/-- The balls of the logarithm range of `10 - x` on panel `j`, with `terms` series terms. -/
def supportMinusLogBalls (P terms j : ℕ) : IntervalBalls :=
  logRangeFrac P terms (7999 - j) 800 (8000 - j) 800

/-- `supportPlusLogBalls P terms j` encloses the logarithm range of
`coordinateRange j + 10`. -/
theorem supportPlusLogBalls_encloses (P terms j : ℕ)
    (h : 0 < ((coordinateRange j).add (RationalInterval.const 10)).lo) :
    (supportPlusLogBalls P terms j).Encloses P
      (RationalInterval.logRangeWith ((coordinateRange j).add (RationalInterval.const 10))
        terms h) :=
  logRangeFrac_encloses (supportPlus_lo j) (supportPlus_hi j) h

/-- For `j < 8000`, `supportMinusLogBalls P terms j` encloses the logarithm range of
`10 - coordinateRange j`. -/
theorem supportMinusLogBalls_encloses (P terms : ℕ) {j : ℕ} (hj : j < 8000)
    (h : 0 < ((RationalInterval.const 10).sub (coordinateRange j)).lo) :
    (supportMinusLogBalls P terms j).Encloses P
      (RationalInterval.logRangeWith ((RationalInterval.const 10).sub (coordinateRange j))
        terms h) :=
  logRangeFrac_encloses (supportMinus_lo hj) (supportMinus_hi hj) h

end DeGregorio.Stability.Refined.Canonical
