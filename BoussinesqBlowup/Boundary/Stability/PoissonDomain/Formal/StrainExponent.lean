module

public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
public import Upstream.FloatLib.IntervalInterior
import Mathlib.Tactic.FinCases

/-!
# Shifted exponents of the refined strain-flow weights

## Motivation
Does subtracting the leading exponent enclose the printed milder powers?

## The idea
Both the actual difference and the printed exponent lie strictly above the same
representable base and below its roundoff threshold. Check the coefficients separately.

## Main results
* `shiftedHolderExponent_mem_interval` (all): both shifted powers in the same enclosure.
* `holderWeightCoeff_le_binary` (all): one allowance for all three coefficient rows.

## Relations
Uses `mem_Icc_of_common_roundoff_gap` for estimates of `FiniteRankData.strainPairCost`.

## What stays open
The ordinary signed derivative, the finite-cell slack and the singular endpoint are not
settled by an interval containing the shifted exponent.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- Outward subtraction of the leading exponent encloses the exact printed exponent too.
This statement is about interval inputs, not about a scalar evaluated at a rounded exponent. -/
theorem shiftedHolderExponent_mem_interval (temperature : Bool)
    {lower upper : Model FloatFormat.binary64}
    (hl : lower.isFinite = true) (hu : upper.isFinite = true)
    (hi : (if temperature then 5 / 2 - (binaryVorticityTail : ℝ)
      else 2 + (binaryVorticityTail : ℝ)) ∈ Set.Icc lower.toReal upper.toReal) :
    (if temperature then (8 / 3 : ℝ) else 11 / 6) ∈ Set.Icc lower.toReal upper.toReal := by
  let base : Model FloatFormat.binary64 := Model.ofNatBits (shiftedHolderFloorWord temperature)
  have hf : base.isFinite = true := by cases temperature <;> decide +kernel
  have hq : base.toRat? = some (if temperature then (6004799503160661 / 2^51 : ℚ)
      else 8256599316845909 / 2^52) := by cases temperature <;> decide +kernel
  have hr := Model.Algebraic.toReal_of_toRat?_eq_some hq
  apply Model.mem_Icc_of_common_roundoff_gap hf hl hu _ _ _ hi <;>
    rw [hr] <;> cases temperature <;>
    norm_num [Set.mem_Ioc, binaryVorticityTail, FloatFormat.binary64,
      FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]

/-- The same exact allowance covers every coefficient of all three Hölder weights;
it does not cover a signed derivative merely by multiplication. -/
theorem holderWeightCoeff_le_binary (component : Fin 3) (term : Fin 4) :
    holderWeightCoeff component term ≤
      regionalEllipticFactor * binaryHolderWeightCoeff component term := by
  fin_cases component <;> fin_cases term <;> decide +kernel

end Boussinesq.BoundaryBlowup
