/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas1
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds -- shake: keep

/-!
# The weight sums of the factors of the November profile are checked: the indices 18 to 25

## Motivation

Are the stored bounds of the products of the weight sums of the 26 factors right?

## The idea

Yes. The kernel forms the two sums for each factor and compares their product with the stored bound.
This module imports the check module before it only to be built after it: these checks hold several
GB in the kernel, and the chain keeps them from running at the same time.

## Main results

* `deltaBounds_range18` (one example): the indices `18` to `20`.
* `deltaBounds_range21` (one example): the indices `21` to `23`.
* `deltaBounds_range24` (one example): the indices `24` to `25`.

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

/-- For the indices `18 ≤ t < 21`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range18 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 18 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `21 ≤ t < 24`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range21 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 21 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `24 ≤ t < 26`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range24 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 24 2 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.Residual
