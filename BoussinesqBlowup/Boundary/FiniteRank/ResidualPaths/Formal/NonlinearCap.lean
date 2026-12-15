module

public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime

/-!
# The two nonlinear mode coefficients used in the time sum

## Motivation
Does rounding the bootstrap energy downward also underprice the two nonlinear modes?

## The idea
Evaluate the two source multiplications separately. Both last products are halfway between
adjacent words; both round up to an even significand, above the printed coefficient.

## Main results
* `printedModeCap_lt_archive` (construction): both normalized coefficients round outward.
* `printedModeSum_le_archive` (all): this comparison persists in a sum of absolute prices.

## Relations
Supplies the nonlinear summands of `FiniteRankData.prefixEdgePrice_le_common_root`.

## What stays open
Neither the other modes nor a signed aggregate price follows from the comparison.
-/

public section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- Scalar normalized cap: first round the reciprocal, multiply by five, then multiply by
the respective printed coefficient. The two multiplications are not fused. -/
def modeArchiveCap (k : Fin 2) : Model FloatFormat.binary64 :=
  let rnd := Model.roundRat FloatFormat.binary64 false
  (rnd (modeArchiveScale k) 1).mul
    ((rnd modeArchiveEnergyInput.1 1).mul (rnd 1 modeArchiveEnergyInput.2))

/-- Both final ties round above the exact price, although the intermediate bootstrap energy
is below the exact threshold. This compares only the scalar nearest-even calculation. -/
theorem printedModeCap_lt_archive (k : Fin 2) :
    modeArchiveScale k * (energyThreshold : ℝ) < (modeArchiveCap k).toReal := by
  have hq : (modeArchiveCap k).toRat? = some
      (if k = 0 then (1152921504606847 / 2^59 : ℚ) else 1152921504606847 / 2^58) := by
    fin_cases k <;> decide +kernel
  rw [Model.Algebraic.toReal_of_toRat?_eq_some hq]
  fin_cases k <;> norm_num [modeArchiveScale, energyThreshold]

/-- Charge the normalized nonlinear coefficients against nonnegative absolute mode prices,
without changing either amplitude or the common bootstrap factor in the caller. -/
theorem printedModeSum_le_archive (mass : Fin 2 → ℝ) (hn : ∀ k, 0 ≤ mass k) :
    (∑ k, modeArchiveScale k * (energyThreshold : ℝ) * mass k) ≤
      ∑ k, (modeArchiveCap k).toReal * mass k :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (printedModeCap_lt_archive k).le (hn k)

end Boussinesq.BoundaryBlowup
