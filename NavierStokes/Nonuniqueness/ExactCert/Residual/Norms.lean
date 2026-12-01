/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms3
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms4
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms5
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms6
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms7
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms8
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms9
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms10
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms11
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms12

/-!
# The norm bounds of the factors of the November profile are checked

## Motivation

Are the stored bounds of the norms of the 26 factor tables right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. The 26 checked ranges of the modules `Norms0` to
`Norms12` cover all 26 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `normBounds_check` (one example): the statement for all 26 indices.

## Relations

The sum is `normNumerator` of `Residual.NormSums`, and `l1Norm_factorTable_le` turns it into a bound
of the norm.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For all 26 indices, the weighted sum of the absolute data slots of the factor table is at most
`normBound t`. -/
theorem normBounds_check : ∀ t : Fin 26,
    normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t := by
  have h0 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      1 2 := rangeAll_append normBounds_range1 normBounds_range2
  have h1 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      0 3 := rangeAll_append normBounds_range0 h0
  have h2 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      4 2 := rangeAll_append normBounds_range4 normBounds_range5
  have h3 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      3 3 := rangeAll_append normBounds_range3 h2
  have h4 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      0 6 := rangeAll_append h1 h3
  have h5 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      7 2 := rangeAll_append normBounds_range7 normBounds_range8
  have h6 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      6 3 := rangeAll_append normBounds_range6 h5
  have h7 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      9 2 := rangeAll_append normBounds_range9 normBounds_range10
  have h8 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      11 2 := rangeAll_append normBounds_range11 normBounds_range12
  have h9 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      9 4 := rangeAll_append h7 h8
  have h10 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      6 7 := rangeAll_append h6 h9
  have h11 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      0 13 := rangeAll_append h4 h10
  have h12 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      14 2 := rangeAll_append normBounds_range14 normBounds_range15
  have h13 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      13 3 := rangeAll_append normBounds_range13 h12
  have h14 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      17 2 := rangeAll_append normBounds_range17 normBounds_range18
  have h15 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      16 3 := rangeAll_append normBounds_range16 h14
  have h16 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      13 6 := rangeAll_append h13 h15
  have h17 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      20 2 := rangeAll_append normBounds_range20 normBounds_range21
  have h18 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      19 3 := rangeAll_append normBounds_range19 h17
  have h19 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      22 2 := rangeAll_append normBounds_range22 normBounds_range23
  have h20 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      24 2 := rangeAll_append normBounds_range24 normBounds_range25
  have h21 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      22 4 := rangeAll_append h19 h20
  have h22 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      19 7 := rangeAll_append h18 h21
  have h23 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      13 13 := rangeAll_append h16 h22
  have h24 : RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t)
      0 26 := rangeAll_append h11 h23
  exact forall_of_rangeAll h24

end NavierStokes.Nonuniqueness.Exact.Residual
