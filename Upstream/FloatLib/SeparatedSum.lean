module

public import Upstream.FloatLib.EndpointSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A shared relative allowance for a nonnegative sum

## Motivation
When do two distinct finite endpoints leave room for correcting every summand?

## The idea
The same relative factor can be pulled outside the sum, without raising it to the number
of terms. The strict gap above the upper endpoint of the old cost pays that one factor.

## Main results
* `sum_lt_of_separated_endpoints` (all): a relative correction for any finite binary format.

## Relations
Uses `mul_one_add_roundoff_lt_of_lt`; applies to the two gradient stretching prices.

## What stays open
The endpoints must enclose the cost and the allowable budget of the same comparison.
-/

public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- A finite sum still fits strictly below the next budget when each term rises by at most
one unit roundoff relative to its price. The unchanged nonnegative cost is paid only once. -/
theorem sum_lt_of_separated_endpoints {ι : Type*} (terms : Finset ι) {actual price : ι → ℝ}
    {fmt : FloatFormat} {rest : ℝ} (hrest : 0 ≤ rest) (hprice : ∀ i ∈ terms, 0 ≤ price i)
    (hrow : ∀ i ∈ terms,
      actual i ≤ (1 + Flocq.bpow binaryRadix (-(fmt.fracWidth + 1 : ℤ))) * price i)
    {upper lower : Model fmt} (hu : isFinite upper = true) (hl : isFinite lower = true)
    (hbound : rest + ∑ i ∈ terms, price i ≤ toReal upper) (hcmp : toReal upper < toReal lower) :
    rest + ∑ i ∈ terms, actual i < toReal lower := by
  let factor := 1 + Flocq.bpow binaryRadix (-(fmt.fracWidth + 1 : ℤ))
  have hf : 1 ≤ factor := le_add_of_nonneg_right (Flocq.bpow.pos _ _).le
  have hgap := mul_one_add_roundoff_lt_of_lt hu hl
    ((add_nonneg hrest (Finset.sum_nonneg hprice)).trans hbound) hcmp
  change toReal upper * factor < _ at hgap
  rw [mul_comm] at hgap
  apply lt_of_le_of_lt _ hgap
  apply le_trans _ (mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hf))
  rw [mul_add, Finset.mul_sum]
  exact add_le_add (le_mul_of_one_le_left hrest hf) (Finset.sum_le_sum hrow)

end FloatLib.Floats.Formats.BinaryInterchange.Model
