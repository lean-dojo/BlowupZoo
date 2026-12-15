module

public import Upstream.FloatLib.EndpointSeparation
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Adjacent.Proof.Boundaries

/-!
# Intervals through the interior of a floating-point gap

## Motivation
When must two real numbers belong to all the same closed machine intervals?

## The idea
Between a finite nonnegative base and its relative roundoff threshold there is no other
finite endpoint. A closed machine interval meeting this open-left gap contains all of it.

## Main results
* `mem_Icc_of_common_roundoff_gap` (all): replacement within an enclosure.
* `mem_Icc_of_common_adjacent_gap` (all): a signed gap between finite neighbors.

## Relations
Applies `mul_one_add_roundoff_lt_of_lt`; used by `shiftedHolderExponent_mem_interval`.

## What stays open
An evaluation at one rounded scalar need not enclose the gap.
-/

@[expose] public noncomputable section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- Replacing one real number by another in the same open-left roundoff gap
preserves every enclosure with finite endpoints in this format. -/
theorem mem_Icc_of_common_roundoff_gap {fmt : FloatFormat} {base lower upper : Model fmt}
    (hb : base.isFinite = true) (hl : lower.isFinite = true) (hu : upper.isFinite = true)
    (hn : 0 ≤ base.toReal) {stored printed : ℝ}
    (hs : stored ∈ Set.Ioc base.toReal
      (base.toReal * (1 + Flocq.bpow binaryRadix (-(fmt.fracWidth + 1 : ℤ)))))
    (hp : printed ∈ Set.Ioc base.toReal
      (base.toReal * (1 + Flocq.bpow binaryRadix (-(fmt.fracWidth + 1 : ℤ)))))
    (hi : stored ∈ Set.Icc lower.toReal upper.toReal) :
    printed ∈ Set.Icc lower.toReal upper.toReal := by
  have hlow : lower.toReal ≤ base.toReal := by
    by_contra! h
    exact (not_lt_of_ge hi.1) (hs.2.trans_lt (mul_one_add_roundoff_lt_of_lt hb hl hn h))
  exact ⟨hlow.trans hp.1.le, hp.2.trans
    (mul_one_add_roundoff_lt_of_lt hb hu hn (hs.1.trans_le hi.2)).le⟩

/-- Two reals strictly between adjacent finite words belong to the same enclosures with
finite format endpoints. This applies on either side of zero without a relative-error test. -/
theorem mem_Icc_of_common_adjacent_gap {fmt : FloatFormat} {base low high : Model fmt}
    (hb : base.isFinite = true) (hn : base.nextUp.isFinite = true)
    (hl : low.isFinite = true) (hu : high.isFinite = true) {stored printed : ℝ}
    (hs : stored ∈ Set.Ioo base.toReal base.nextUp.toReal)
    (hp : printed ∈ Set.Ioo base.toReal base.nextUp.toReal)
    (hi : stored ∈ Set.Icc low.toReal high.toReal) : printed ∈ Set.Icc low.toReal high.toReal := by
  have skip {value : Model fmt} (hv : value.isFinite = true)
      (hlt : base.toReal < value.toReal) : base.nextUp.toReal ≤ value.toReal := by
    by_contra! h
    apply no_value_between_nextUp base (isNaN_eq_false_of_isFinite_eq_true _ hb)
    refine ⟨value, isNaN_eq_false_of_isFinite_eq_true _ hv, ?_, ?_⟩
    · simpa only [toEReal_eq_coe_toReal_of_isFinite _ hb, toEReal_eq_coe_toReal_of_isFinite _ hv,
        EReal.coe_lt_coe_iff] using hlt
    · simpa only [toEReal_eq_coe_toReal_of_isFinite _ hv, toEReal_eq_coe_toReal_of_isFinite _ hn,
        EReal.coe_lt_coe_iff] using h
  refine ⟨?_, hp.2.le.trans (skip hu (hs.1.trans_le hi.2))⟩
  by_contra! h
  exact (not_le_of_gt hs.2) ((skip hl (hp.1.trans h)).trans hi.1)

end FloatLib.Floats.Formats.BinaryInterchange.Model
