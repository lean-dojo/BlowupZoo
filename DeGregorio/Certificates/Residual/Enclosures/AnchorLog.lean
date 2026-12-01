/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Elementary.Log
public import CAS.Continuum.Interval.Rational.Arithmetic
public import CAS.Continuum.Interval.Rational.DyadicHull
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

/-!
# FloatLib logarithmic corrections to a shared anchor table

FloatLib's power-of-two reduction selects a reduced positive argument. A stored logarithm of
one of 33 anchors in `[1, 2]` is combined with a short correction computed by FloatLib's certified
binary-grid logarithm. Arguments below one are inverted before reduction and the result is negated.

The anchor table is certified separately. The soundness theorem needs only positive inputs and
certified anchors; every stored midpoint entry checks containment in its unchanged rational bounds.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

/-- Attach CEGA's order invariant to FloatLib's binary-grid logarithm enclosure. -/
def floatLibLogInterval (degree precision : ℕ) (q : ℚ) (hq : 0 < q) : RationalInterval :=
  let I := FloatLib.Numerics.Enclosure.BinaryGrid.log q degree precision
  { lo := I.lo
    hi := I.hi
    hle := FloatLib.Numerics.RationalInterval.lo_le_hi
      (FloatLib.Numerics.Enclosure.BinaryGrid.contains_log q degree precision hq) }

/-- FloatLib certifies the logarithm at every degree and grid precision. -/
theorem floatLibLogInterval_sound (degree precision : ℕ) (q : ℚ) (hq : 0 < q) :
    (floatLibLogInterval degree precision q hq).MemReal (Real.log q) :=
  FloatLib.Numerics.Enclosure.BinaryGrid.contains_log q degree precision hq

/-- A short FloatLib correction with enough guard bits for the stored midpoint table. -/
def shortLogInterval (q : ℚ) (hq : 0 < q) : RationalInterval :=
  floatLibLogInterval 18 144 q hq

/-- The short interval contains the logarithm of its positive rational argument. -/
private theorem shortLogInterval_sound (q : ℚ) (hq : 0 < q) :
    (shortLogInterval q hq).MemReal (Real.log q) :=
  floatLibLogInterval_sound 18 144 q hq

/-- Equally spaced anchors, including the endpoints one and two. -/
def logAnchorArgument (i : Fin 33) : ℚ := (32 + i.val) / 32

/-- Every anchor is positive. -/
theorem logAnchorArgument_pos (i : Fin 33) : 0 < logAnchorArgument i := by
  unfold logAnchorArgument
  positivity

/-- Select the left anchor after reduction, with a total fallback outside `[1, 2]`. -/
def logAnchorIndex (q : ℚ) : Fin 33 := ⟨min 32 ((⌊32 * q⌋.toNat) - 32), by omega⟩

/-- Reconstruct a logarithm from FloatLib's reduction scale and a stored anchor. -/
def anchoredLogLargeInterval (anchors : Fin 33 → RationalInterval) (q : ℚ) (hq : 0 < q) :
    RationalInterval :=
  let scale := FloatLib.Numerics.Enclosure.logScale q
  let reduced := q / 2 ^ scale
  let a := logAnchorIndex reduced
  ((anchors a).add (shortLogInterval (reduced / logAnchorArgument a)
    (div_pos (div_pos hq (by positivity)) (logAnchorArgument_pos a)))).add
      ((const (scale : ℚ)).mul (anchors 32))

/-- FloatLib's reduction identity restores the exact multiple of `log 2`. -/
private theorem anchoredLogLargeInterval_sound (anchors : Fin 33 → RationalInterval)
    (ha : ∀ i, (anchors i).MemReal (Real.log (logAnchorArgument i)))
    (q : ℚ) (hq : 0 < q) :
    (anchoredLogLargeInterval anchors q hq).MemReal (Real.log q) := by
  let scale := FloatLib.Numerics.Enclosure.logScale q
  let reduced := q / 2 ^ scale
  let a := logAnchorIndex reduced
  have hr : 0 < reduced := div_pos hq (by positivity)
  have hc := shortLogInterval_sound (reduced / logAnchorArgument a)
    (div_pos hr (logAnchorArgument_pos a))
  have hlog :
      Real.log (logAnchorArgument a) + Real.log ((reduced / logAnchorArgument a : ℚ) : ℝ) =
        Real.log reduced := by
    have hp : (0 : ℝ) < reduced := by exact_mod_cast hr
    have hap : (0 : ℝ) < logAnchorArgument a := by exact_mod_cast logAnchorArgument_pos a
    rw [Rat.cast_div, Real.log_div hp.ne' hap.ne']
    ring
  have htwo : (anchors 32).MemReal (Real.log 2) := by
    convert ha 32 using 1
    norm_num [logAnchorArgument]
  have he : (const (scale : ℚ)).MemReal (scale : ℝ) := by
    exact_mod_cast memReal_const (scale : ℚ)
  have h := add_sound (add_sound (ha a) hc) (mul_sound he htwo)
  rw [hlog, FloatLib.Numerics.Enclosure.log_reduction_identity q hq] at h
  exact h

/-- Enclose a positive logarithm using stored anchors and one FloatLib correction. -/
def anchoredLogInterval (anchors : Fin 33 → RationalInterval) (q : ℚ) (hq : 0 < q) :
    RationalInterval :=
  if q < 1 then (anchoredLogLargeInterval anchors q⁻¹ (inv_pos.mpr hq)).neg
  else anchoredLogLargeInterval anchors q hq

/-- Certified anchor values suffice for every positive input to the short evaluator. -/
theorem anchoredLogInterval_sound (anchors : Fin 33 → RationalInterval)
    (ha : ∀ i, (anchors i).MemReal (Real.log (logAnchorArgument i)))
    (q : ℚ) (hq : 0 < q) :
    (anchoredLogInterval anchors q hq).MemReal (Real.log q) := by
  unfold anchoredLogInterval
  split
  · have h := neg_sound (anchoredLogLargeInterval_sound anchors ha q⁻¹ (inv_pos.mpr hq))
    simpa only [Rat.cast_inv, Real.log_inv, neg_neg] using h
  · exact anchoredLogLargeInterval_sound anchors ha q hq

end DeGregorio.Certificates.Residual
