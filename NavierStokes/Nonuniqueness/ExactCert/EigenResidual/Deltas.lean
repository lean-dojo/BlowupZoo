/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas3

/-!
# The weight sums of the factors of the November eigenfunction are checked

## Motivation

Are the stored bounds of the products of the weight sums of the 29 factors right?

## The idea

Yes. The kernel forms the two sums of weights of each factor and compares their product with the
stored bound. The 10 checked ranges of the modules `Deltas0` to `Deltas3` cover all 29 indices, and
`CAS.Numerics.rangeAll_append` joins them.

## Main results

* `eigenDeltaBounds_check` (one example): the statement for all 29 indices.

## Relations

The product is `eigenNormDelta` of `EigenResidual.NormSums`, and `eigenTableNorm_le_of_abs_le` turns
it into a bound of the norm of the factor tables of arrays with small entries. The certificate of
(4.65) has the same form of modules (`ExactCert/Residual/Deltas0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For all 29 indices, the product of the two sums of weights is at most `eigenDeltaBound t`. -/
theorem eigenDeltaBounds_check : ∀ t : Fin 29,
    eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t := by
  have h0 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      0 6 := rangeAll_append eigenDeltaBounds_range0 eigenDeltaBounds_range3
  have h1 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      9 6 := rangeAll_append eigenDeltaBounds_range9 eigenDeltaBounds_range12
  have h2 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      6 9 := rangeAll_append eigenDeltaBounds_range6 h1
  have h3 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      0 15 := rangeAll_append h0 h2
  have h4 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      15 6 := rangeAll_append eigenDeltaBounds_range15 eigenDeltaBounds_range18
  have h5 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      24 5 := rangeAll_append eigenDeltaBounds_range24 eigenDeltaBounds_range27
  have h6 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      21 8 := rangeAll_append eigenDeltaBounds_range21 h5
  have h7 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      15 14 := rangeAll_append h4 h6
  have h8 : RangeAll (fun t : Fin 29 ↦
      eigenNormDelta 150 300 eigenAngNum t ≤ eigenDeltaBound t)
      0 29 := rangeAll_append h3 h7
  exact forall_of_rangeAll h8

end NavierStokes.Nonuniqueness.Exact.EigenResidual
