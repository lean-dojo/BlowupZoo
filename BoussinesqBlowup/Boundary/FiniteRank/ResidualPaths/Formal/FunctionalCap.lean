module

public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Semantics

/-!
# The two tolerances for the linear mode functionals

## Motivation
Does the smaller tolerance of the diagnostic justify the prices paid by the time sum?

## The idea
Compare the two binary factors. The input of the diagnostic may be a lower endpoint;
monotonicity of rounding compares the completed products, even at a subnormal value.

## Main results
* `functionalPrice_le_archive` (all): the padded diagnostic transfers to the time sum.

## Relations
Prices the functional coefficients in `FiniteRankData.prefixEdgePrice_le_common_root`.

## What stays open
The two readers must select the same array entries; nonfinite products are excluded.
-/

public section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- The multiplier formed by adding the already rounded decimal tolerance to one. -/
def modePaddingFactor (denominator : ℕ) : Model FloatFormat.binary64 :=
  let rnd := Model.roundRat FloatFormat.binary64 false
  (rnd 1 1).add (rnd 1 denominator)

/-- A verified functional bound on a scalar diagnostic product still holds after padding the
same or a larger finite table entry for the time sum. All comparisons are between the actual
rounded products, not against an ideal decimal multiplier. -/
theorem functionalPrice_le_archive (lower chosen : Model FloatFormat.binary64) {price : ℝ}
    (hinput : lower.toReal ≤ chosen.toReal) (hn : 0 ≤ chosen.toReal)
    (hsmall : (lower.mul (modePaddingFactor modePaddingDenominators.1)).isFinite = true)
    (hlarge : (chosen.mul (modePaddingFactor modePaddingDenominators.2)).isFinite = true)
    (checked : price ≤ (lower.mul (modePaddingFactor modePaddingDenominators.1)).toReal) :
    price ≤ (chosen.mul (modePaddingFactor modePaddingDenominators.2)).toReal := by
  have hs : (modePaddingFactor modePaddingDenominators.1).toRat? =
      some (4512606826625237 / 2 ^ 52 : ℚ) := by decide +kernel
  have hl : (modePaddingFactor modePaddingDenominators.2).toRat? =
      some (4548635623644201 / 2 ^ 52 : ℚ) := by decide +kernel
  apply checked.trans
  rw [Model.toReal_mul_eq_roundAt _ _ rfl hsmall, Model.toReal_mul_eq_roundAt _ _ rfl hlarge]
  apply Model.roundAt_mono
  rw [Model.Algebraic.toReal_of_toRat?_eq_some hs, Model.Algebraic.toReal_of_toRat?_eq_some hl]
  exact mul_le_mul hinput (by norm_num) (by norm_num) hn

end Boussinesq.BoundaryBlowup
