/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms3
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds -- shake: keep

/-!
# The norm bounds of the factors of the November eigenfunction are checked: the indices 16 to 19

## Motivation

Are the stored bounds of the norms of the 29 factor tables of the eigenfunction right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The declarations of this module are checked one
after the other. This module imports the check module before it only to be built after it: the chain
keeps the kernel checks of the norms from running at the same time.

## Main results

* `eigenNormBounds_range16` (one example): the indices `16` to `16`.
* `eigenNormBounds_range17` (one example): the indices `17` to `17`.
* `eigenNormBounds_range18` (one example): the indices `18` to `18`.
* `eigenNormBounds_range19` (one example): the indices `19` to `19`.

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

/-- For the indices `16 ≤ t < 17`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range16 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 16 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `17 ≤ t < 18`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range17 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 17 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `18 ≤ t < 19`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range18 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 18 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `19 ≤ t < 20`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range19 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 19 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
