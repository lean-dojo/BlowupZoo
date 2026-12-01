/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms0
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds -- shake: keep

/-!
# The norm bounds of the factors of the November eigenfunction are checked: the indices 4 to 7

## Motivation

Are the stored bounds of the norms of the 29 factor tables of the eigenfunction right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The declarations of this module are checked one
after the other. This module imports the check module before it only to be built after it: the chain
keeps the kernel checks of the norms from running at the same time.

## Main results

* `eigenNormBounds_range4` (one example): the indices `4` to `4`.
* `eigenNormBounds_range5` (one example): the indices `5` to `5`.
* `eigenNormBounds_range6` (one example): the indices `6` to `6`.
* `eigenNormBounds_range7` (one example): the indices `7` to `7`.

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

/-- For the indices `4 ≤ t < 5`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range4 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 4 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `5 ≤ t < 6`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range5 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 5 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `6 ≤ t < 7`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range6 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 6 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `7 ≤ t < 8`, the weighted sum of the absolute data slots of the factor table is
at most `eigenNormBound t`. -/
theorem eigenNormBounds_range7 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 7 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
