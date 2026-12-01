/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas0
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds -- shake: keep

/-!
# The weight sums of the factors of the November profile are checked: the indices 9 to 17

## Motivation

Are the stored bounds of the products of the weight sums of the 26 factors right?

## The idea

Yes. The kernel forms the two sums for each factor and compares their product with the stored bound.
This module imports the check module before it only to be built after it: these checks hold several
GB in the kernel, and the chain keeps them from running at the same time.

## Main results

* `deltaBounds_range9` (one example): the indices `9` to `11`.
* `deltaBounds_range12` (one example): the indices `12` to `14`.
* `deltaBounds_range15` (one example): the indices `15` to `17`.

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

/-- For the indices `9 ≤ t < 12`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range9 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 9 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `12 ≤ t < 15`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range12 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 12 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `15 ≤ t < 18`, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_range15 :
    RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t) 15 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.Residual
