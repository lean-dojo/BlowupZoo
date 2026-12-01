/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas1
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormBounds -- shake: keep

/-!
# The weight sums of the factors of the November eigenfunction are checked: the indices 18 to 26

## Motivation

Are the stored bounds of the products of the weight sums of the 29 factors right?

## The idea

Yes. The kernel forms the two sums of weights of each factor and compares their product with the
stored bound. The declarations of this module are checked one after the other. This module imports
the check module before it only to be built after it: the chain keeps the kernel checks of the norms
from running at the same time.

## Main results

* `eigenDeltaBounds_range18` (one example): the indices `18` to `20`.
* `eigenDeltaBounds_range21` (one example): the indices `21` to `23`.
* `eigenDeltaBounds_range24` (one example): the indices `24` to `26`.

## Relations

The product is `eigenNormDelta` of `EigenResidual.NormSums`, and `eigenTableNorm_le_of_abs_le` turns
it into a bound of the norm of the factor tables of arrays with small entries. The certificate of
(4.65) has the same form of modules (`ExactCert/Residual/Deltas0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For the indices `18 ≤ t < 21`, the product of the two sums of weights is at most
`eigenDeltaBound t`. -/
theorem eigenDeltaBounds_range18 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t) 18 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `21 ≤ t < 24`, the product of the two sums of weights is at most
`eigenDeltaBound t`. -/
theorem eigenDeltaBounds_range21 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t) 21 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `24 ≤ t < 27`, the product of the two sums of weights is at most
`eigenDeltaBound t`. -/
theorem eigenDeltaBounds_range24 :
    RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t) 24 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
