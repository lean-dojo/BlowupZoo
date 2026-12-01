/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms4
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds -- shake: keep

/-!
# The norm bounds of the factors of the November eigenfunction are checked: the indices 20 to 23

## Motivation

Are the stored bounds of the norms of the 29 factor tables of the eigenfunction right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The declarations of this module are checked one
after the other. This module imports the check module before it only to be built after it: the chain
keeps the kernel checks of the norms from running at the same time.

## Main results

* `eigenNormBounds_range20` (one example): the indices `20` to `20`.
* `eigenNormBounds_range21` (one example): the indices `21` to `21`.
* `eigenNormBounds_range22` (one example): the indices `22` to `22`.
* `eigenNormBounds_range23` (one example): the indices `23` to `23`.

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

/-- For the indices `20 ≤ t < 21`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range20 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 20 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `21 ≤ t < 22`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range21 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 21 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `22 ≤ t < 23`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range22 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 22 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `23 ≤ t < 24`, the weighted sum of the absolute data slots of the factor table
is at most `eigenNormBound t`. -/
theorem eigenNormBounds_range23 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t) 23 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
