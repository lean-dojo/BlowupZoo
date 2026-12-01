/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms12
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds -- shake: keep

/-!
# The weight sums of the factors of the November profile are checked: the indices 0 to 8

## Motivation

Are the stored bounds of the products of the weight sums of the 26 factors right?

## The idea

Yes. The kernel forms the two sums for each factor and compares their product with the stored bound.
This module imports the check module before it only to be built after it: these checks hold several
GB in the kernel, and the chain keeps them from running at the same time.

## Main results

* `deltaBounds_range0` (one example): the indices `0` to `2`.
* `deltaBounds_range3` (one example): the indices `3` to `5`.
* `deltaBounds_range6` (one example): the indices `6` to `8`.

## Relations

The product is `normDelta` of `Residual.NormSums`, and `l1Norm_factorTable_delta_le` turns it into a
bound of the norm of the factor tables of small arrays.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For the indices `0 ≤ t < 3`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range0 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 0 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `3 ≤ t < 6`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range3 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 3 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `6 ≤ t < 9`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range6 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 6 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.Residual
