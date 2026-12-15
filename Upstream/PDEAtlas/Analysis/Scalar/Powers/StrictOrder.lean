module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Strict power comparison at the positive side of zero

## Motivation

Which local power bounds make a Taylor jet vanish?

## The idea

Factor out the lower power; the remaining positive power tends to zero from the right.

## Main results

* `isLittleO_rpow_rpow_nhdsGT_zero` (all): strict comparison of arbitrary real powers.

## Relations

Uses `Real.continuous_rpow_const`; `FiniteRankData.SeparatedSolution.jumpJet_eq_zero` uses the
comparison at the radius of the spatial point.

## What stays open

This compares powers, not the order of any particular field.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace PDE.Analysis

/-- At positive radii tending to zero the higher of two powers is little-o of the lower one,
including negative powers. Divide out the lower power to see the positive exponent difference. -/
theorem isLittleO_rpow_rpow_nhdsGT_zero {low high : ℝ} (h : low < high) :
    (fun radius : ℝ ↦ radius ^ high) =o[𝓝[>] 0] fun radius ↦ radius ^ low := by
  have hzero : Tendsto (fun radius : ℝ ↦ radius ^ (high - low)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuous_rpow_const (sub_pos.mpr h).le).continuousAt (x := (0 : ℝ))
    simpa [Real.zero_rpow (sub_ne_zero.mpr h.ne')] using
      (ht.continuousWithinAt (s := Ioi 0)).tendsto
  apply (((isLittleO_one_iff ℝ).2 hzero).mul_isBigO
    (isBigO_refl (fun radius : ℝ ↦ radius ^ low) (𝓝[>] 0))).congr' _ (by simp)
  filter_upwards [self_mem_nhdsWithin] with radius hr
  rw [← Real.rpow_add (show 0 < radius from hr), sub_add_cancel]

end PDE.Analysis
