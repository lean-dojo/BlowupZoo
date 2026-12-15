module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import Upstream.FloatLib.EndpointSeparation
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import Mathlib.Tactic.NormNum

/-!
# The scalar strain margins at the printed divisors

## Motivation

Does the strict interval check at the machine divisor give damping at the printed divisor?

## The idea

The relative excess of the binary divisor is less than one binary64 unit roundoff. Distinct
ordered endpoints leave at least this much space, even if no decimal margin is printed.

## Main results

* `strain_margin_of_interval`: a positive rate for either rounded divisor of (D.17) (all).

## Relations

Uses `mul_one_add_roundoff_lt_of_lt` for the arithmetic of `ScalarInequalities.strain_omega_cutoff`
and `ScalarInequalities.strain_eta`. The normalized price includes all forcing addends.

## What stays open

No profile or integral budget is computed here.
-/

public section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- The separated inner endpoints of the strain test give a positive rate at the printed
scale. Keeping the interval endpoints, rather than just the sign of a real difference, pays
for replacing the slightly larger binary divisor. -/
theorem strain_margin_of_interval (cutoff : Bool) {forcing damping : ℝ}
    {upper lower : Model FloatFormat.binary64} (hu : Model.isFinite upper = true)
    (hl : Model.isFinite lower = true) (hf : 0 ≤ forcing)
    (hquot : forcing / binaryStrainDivisor cutoff ≤ Model.toReal upper)
    (hcmp : Model.toReal upper < Model.toReal lower) (hdamp : Model.toReal lower ≤ damping) :
    ∃ rate : ℝ, 0 < rate ∧ rate < damping - forcing / scalarScale (if cutoff then 0 else 3) := by
  let divisor : ℝ := scalarScale (if cutoff then 0 else 3)
  have hdiv : 0 < divisor := by cases cutoff <;> norm_num [divisor, scalarScale]
  have hbinary : 0 < (binaryStrainDivisor cutoff : ℝ) := by
    cases cutoff <;> norm_num [binaryStrainDivisor]
  have hnonneg := div_nonneg hf hbinary.le
  have hsep := Model.mul_one_add_roundoff_lt_of_lt hu hl (hnonneg.trans hquot) hcmp
  let factor := 1 + FloatLib.Floats.Formats.Flocq.bpow FloatLib.Numerics.binaryRadix (-53)
  have hfactor : (binaryStrainDivisor cutoff : ℝ) / divisor ≤ factor := by
    cases cutoff <;> norm_num [factor, divisor, scalarScale, binaryStrainDivisor,
      FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  have hmargin : forcing / divisor < damping := calc
    forcing / divisor = (forcing / binaryStrainDivisor cutoff) *
        (binaryStrainDivisor cutoff / divisor) := by field_simp
    _ ≤ Model.toReal upper * factor :=
      mul_le_mul hquot hfactor (div_nonneg hbinary.le hdiv.le) (hnonneg.trans hquot)
    _ < damping := hsep.trans_le hdamp
  exact exists_between (sub_pos.mpr hmargin)

end Boussinesq.BoundaryBlowup
