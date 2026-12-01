/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas2

/-!
# The weight sums of the factors of the November profile are checked

## Motivation

Are the stored bounds of the products of the weight sums of the 26 factors right?

## The idea

Yes. The kernel forms the two sums for each factor and compares their product with the stored bound.
The 9 checked ranges of the modules `Deltas0` to `Deltas2` cover all 26 indices, and
`CAS.Numerics.rangeAll_append` joins them.

## Main results

* `deltaBounds_check` (one example): the statement for all 26 indices.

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

/-- For all 26 indices, the product of the two weight sums is at most `deltaBound t`. -/
theorem deltaBounds_check : ∀ t : Fin 26,
    normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t := by
  have h0 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      0 6 := rangeAll_append deltaBounds_range0 deltaBounds_range3
  have h1 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      6 6 := rangeAll_append deltaBounds_range6 deltaBounds_range9
  have h2 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      0 12 := rangeAll_append h0 h1
  have h3 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      12 6 := rangeAll_append deltaBounds_range12 deltaBounds_range15
  have h4 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      21 5 := rangeAll_append deltaBounds_range21 deltaBounds_range24
  have h5 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      18 8 := rangeAll_append deltaBounds_range18 h4
  have h6 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      12 14 := rangeAll_append h3 h5
  have h7 : RangeAll (fun t : Fin 26 ↦
      normDelta 350 700 profileRadNum profilePolNum t ≤ deltaBound t)
      0 26 := rangeAll_append h2 h6
  exact forall_of_rangeAll h7

end NavierStokes.Nonuniqueness.Exact.Residual
