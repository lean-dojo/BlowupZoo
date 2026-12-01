/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramIntegration
public import CAS.Continuum.Interval.Rational.IntegerGrid
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Exact integer integration of the recorded Gram intervals

The recorded numerator and inverse-weight endpoints have denominator `2^40`.
Their products, multiplied by a cell width, therefore share the denominator
`800 * 2^120`. Integer endpoint arithmetic avoids rational normalization in
the finite sums.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.GramSums

open CAS.Continuum RationalInterval Profiles.NonlinearWeightBounds

/-- A stored dyadic hull equals its ordered integer endpoints at scale `2⁻⁴⁰`. -/
private theorem recorded_range_eq_unitsRange (p : ℤ × ℤ) :
    (const (1 / 1099511627776)).mul (integerHull p.1 p.2) =
      unitsRange (orderedUnits p) (min_le_max ..) (1 / 1099511627776)
        (by norm_num) := by
  ext <;>
    simp [unitsRange, orderedUnits, integerHull, const, FloatLib.Numerics.Interval.point,
      ofBounds, mul_min_of_nonneg, mul_max_of_nonneg]

/-- One normalized integer range in a recorded cell. -/
def rowUnits (row : Array (ℤ × ℤ)) (j : ℕ) : ℤ × ℤ :=
  orderedUnits (row[j]?.getD (0, 0))

/-- Sorting a stored pair gives ordered integer endpoints. -/
private theorem rowUnits_ordered (row : Array (ℤ × ℤ)) (j : ℕ) :
    (rowUnits row j).1 ≤ (rowUnits row j).2 :=
  min_le_max ..

/-- Numerator-product times reciprocal weight, in units of `2⁻¹²⁰`. -/
def densityUnits (row : Array (ℤ × ℤ)) (i j : Fin 3 × Bool) : ℤ × ℤ :=
  let index (k : Fin 3 × Bool) := 2 * k.1.val + if k.2 then 1 else 0
  mulUnits (mulUnits (rowUnits row (index i)) (rowUnits row (index j))) (rowUnits row 6)

/-- The density endpoints are ordered. -/
private theorem densityUnits_ordered (row : Array (ℤ × ℤ)) (i j : Fin 3 × Bool) :
    (densityUnits row i j).1 ≤ (densityUnits row i j).2 :=
  mulUnits_ordered _ _

/-- The exact width of a grouped cell, in units of one coarse panel. -/
def cellWidth (k : ℕ) : ℕ :=
  gramCellStart (k + 1) - gramCellStart k

/-- Signed integral endpoints, in units of `(800 * 2^120)⁻¹`. -/
def cellUnits (k : ℕ) (row : Array (ℤ × ℤ)) (i j : Fin 3 × Bool) : ℤ × ℤ :=
  ((cellWidth k : ℤ) * (densityUnits row i j).1,
    (cellWidth k : ℤ) * (densityUnits row i j).2)

/-- The integral endpoints remain ordered after multiplication by the cell width. -/
theorem cellUnits_ordered (k : ℕ) (row : Array (ℤ × ℤ)) (i j : Fin 3 × Bool) :
    (cellUnits k row i j).1 ≤ (cellUnits k row i j).2 :=
  mul_le_mul_of_nonneg_left (densityUnits_ordered row i j) (Int.natCast_nonneg _)

/-- The existing rational cell integral equals the common-denominator integer calculation. -/
theorem gramCellIntegralRange_eq_unitsRange (k : ℕ) (i j : Fin 3 × Bool) :
    gramCellIntegralRange k (recordedGramCellBox k) i j =
      unitsRange (cellUnits k (gramCellDyadicData[k]?.getD #[]) i j)
        (cellUnits_ordered k _ i j) (1 / (800 * 2 ^ 120)) (by positivity) := by
  let row := gramCellDyadicData[k]?.getD #[]
  have hn (t : Fin 3 × Bool) :
      (recordedGramCellBox k).numerator t =
        unitsRange (rowUnits row (2 * t.1.val + if t.2 then 1 else 0))
          (rowUnits_ordered _ _) (1 / 1099511627776) (by norm_num) :=
    recorded_range_eq_unitsRange _
  have hw :
      (recordedGramCellBox k).inverseWeight =
        unitsRange (rowUnits row 6) (rowUnits_ordered _ _)
          (1 / 1099511627776) (by norm_num) :=
    recorded_range_eq_unitsRange _
  unfold gramCellIntegralRange GramCellBox.densityRange
  rw [hn, hn, hw, unitsRange_mul, unitsRange_mul]
  ext <;>
    simp only [unitsRange, scaleNonneg_lo, scaleNonneg_hi, ofBounds, cellUnits, densityUnits,
      Int.cast_mul, Int.cast_natCast, cellWidth]
  all_goals cas


/-- Sum the integral endpoints in an array beginning at the indicated cell. -/
def arrayUnits (start : ℕ) (rows : Array (Array (ℤ × ℤ))) (i j : Fin 3 × Bool) :
    ℤ × ℤ :=
  ∑ k ∈ Finset.range rows.size, cellUnits (start + k) (rows[k]?.getD #[]) i j

/-- The integer endpoint sum remains ordered. -/
theorem arrayUnits_ordered (start : ℕ) (rows : Array (Array (ℤ × ℤ)))
    (i j : Fin 3 × Bool) :
    (arrayUnits start rows i j).1 ≤ (arrayUnits start rows i j).2 := by
  simp only [arrayUnits, Prod.fst_sum, Prod.snd_sum]
  exact Finset.sum_le_sum (fun _ _ ↦ cellUnits_ordered _ _ _ _)

/-- Every stored cell is included in the integer sum for the regular interval. -/
theorem gramRegularIntegralRange_eq_unitsRange (i j : Fin 3 × Bool) :
    gramRegularIntegralRange i j =
      unitsRange (arrayUnits 0 gramCellDyadicData i j)
        (arrayUnits_ordered 0 _ i j) (1 / (800 * 2 ^ 120)) (by positivity) := by
  have hsize := gramCellDyadicData_shape.1
  unfold gramRegularIntegralRange
  simp_rw [gramCellIntegralRange_eq_unitsRange]
  ext <;>
    simp only [sum, unitsRange, scaleNonneg_lo, scaleNonneg_hi, ofBounds, arrayUnits, Prod.fst_sum,
      Prod.snd_sum, Int.cast_sum, hsize, Nat.zero_add, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]

end DeGregorio.Stability.Refined.Canonical.GramSums
