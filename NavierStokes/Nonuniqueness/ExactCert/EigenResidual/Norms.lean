/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms3
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms4
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms5
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms6
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms7

/-!
# The norm bounds of the factors of the November eigenfunction are checked

## Motivation

Are the stored bounds of the norms of the 29 factor tables of the eigenfunction right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The 29 checked ranges of the modules `Norms0` to
`Norms7` cover all 29 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `eigenNormBounds_check` (one example): the statement for all 29 indices.

## Relations

The sum is `eigenNormNumerator` of `EigenResidual.NormSums`, and `eigenTableNorm_dataArray_le` turns
it into a bound of the norm. The certificate of (4.65) has the same form of modules
(`ExactCert/Residual/Norms0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For all 29 indices, the weighted sum of the absolute data slots of the factor table is at most
`eigenNormBound t`. -/
theorem eigenNormBounds_check : ∀ t : Fin 29,
    eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t := by
  have h0 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      1 2 := rangeAll_append eigenNormBounds_range1 eigenNormBounds_range2
  have h1 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      0 3 := rangeAll_append eigenNormBounds_range0 h0
  have h2 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      3 2 := rangeAll_append eigenNormBounds_range3 eigenNormBounds_range4
  have h3 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      5 2 := rangeAll_append eigenNormBounds_range5 eigenNormBounds_range6
  have h4 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      3 4 := rangeAll_append h2 h3
  have h5 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      0 7 := rangeAll_append h1 h4
  have h6 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      8 2 := rangeAll_append eigenNormBounds_range8 eigenNormBounds_range9
  have h7 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      7 3 := rangeAll_append eigenNormBounds_range7 h6
  have h8 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      10 2 := rangeAll_append eigenNormBounds_range10 eigenNormBounds_range11
  have h9 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      12 2 := rangeAll_append eigenNormBounds_range12 eigenNormBounds_range13
  have h10 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      10 4 := rangeAll_append h8 h9
  have h11 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      7 7 := rangeAll_append h7 h10
  have h12 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      0 14 := rangeAll_append h5 h11
  have h13 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      15 2 := rangeAll_append eigenNormBounds_range15 eigenNormBounds_range16
  have h14 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      14 3 := rangeAll_append eigenNormBounds_range14 h13
  have h15 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      17 2 := rangeAll_append eigenNormBounds_range17 eigenNormBounds_range18
  have h16 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      19 2 := rangeAll_append eigenNormBounds_range19 eigenNormBounds_range20
  have h17 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      17 4 := rangeAll_append h15 h16
  have h18 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      14 7 := rangeAll_append h14 h17
  have h19 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      21 2 := rangeAll_append eigenNormBounds_range21 eigenNormBounds_range22
  have h20 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      23 2 := rangeAll_append eigenNormBounds_range23 eigenNormBounds_range24
  have h21 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      21 4 := rangeAll_append h19 h20
  have h22 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      25 2 := rangeAll_append eigenNormBounds_range25 eigenNormBounds_range26
  have h23 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      27 2 := rangeAll_append eigenNormBounds_range27 eigenNormBounds_range28
  have h24 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      25 4 := rangeAll_append h22 h23
  have h25 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      21 8 := rangeAll_append h21 h24
  have h26 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      14 15 := rangeAll_append h18 h25
  have h27 : RangeAll (fun t : Fin 29 ↦
      eigenNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr t ≤
      eigenNormBound t)
      0 29 := rangeAll_append h12 h26
  exact forall_of_rangeAll h27

end NavierStokes.Nonuniqueness.Exact.EigenResidual
