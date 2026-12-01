/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds -- shake: keep

/-!
# The norm bounds of the factors of the November eigenfunction are checked: the indices 0 to 3

## Motivation

Are the stored bounds of the norms of the 29 factor tables of the eigenfunction right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The declarations of this module are checked one
after the other.

## Main results

* `eigenNormBounds_range0` (one example): the indices `0` to `0`.
* `eigenNormBounds_range1` (one example): the indices `1` to `1`.
* `eigenNormBounds_range2` (one example): the indices `2` to `2`.
* `eigenNormBounds_range3` (one example): the indices `3` to `3`.

## Relations

The sum is `eigenNormNumerator` of `EigenResidual.NormSums`, and `eigenTableNorm_dataArray_le` turns
it into a bound of the norm. The certificate of (4.65) has the same form of modules
(`ExactCert/Residual/Norms0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For the indices `0 ≤ t < 1`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range0 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 0 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `1 ≤ t < 2`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range1 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 1 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `2 ≤ t < 3`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range2 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 2 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `3 ≤ t < 4`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range3 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 3 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
