/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.WeightChecks0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.WeightChecks1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.WeightChecks2

/-!
# The stored weight bounds are checked

## Motivation

The row check uses stored upper bounds of the sine weights. Are the stored numbers the bounds that
the cosine words give?

## The idea

Yes. For each of the 1411 nodes the kernel evaluates `sinWeightUpper 1410 100` of the stored cosine
words, a sum of 1410 terms, and compares. The 15 checked ranges of the modules `WeightChecks0` to
`WeightChecks2` cover all 1411 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `tables_weight_check` (one example): the statement for all 1411 indices.

## Relations

The definitions and what a passing check gives are in `Residual.TableRows`. `Residual.Sound`
collects the checks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For all 1411 indices, every stored weight bound is `sinWeightUpper` of the cosine words. -/
theorem tables_weight_check : ∀ l : Fin 1411,
    tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l := by
  have h0 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      100 200 := rangeAll_append tables_weight_range100 tables_weight_range200
  have h1 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      0 300 := rangeAll_append tables_weight_range0 h0
  have h2 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      300 200 := rangeAll_append tables_weight_range300 tables_weight_range400
  have h3 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      500 200 := rangeAll_append tables_weight_range500 tables_weight_range600
  have h4 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      300 400 := rangeAll_append h2 h3
  have h5 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      0 700 := rangeAll_append h1 h4
  have h6 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      700 200 := rangeAll_append tables_weight_range700 tables_weight_range800
  have h7 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      900 200 := rangeAll_append tables_weight_range900 tables_weight_range1000
  have h8 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      700 400 := rangeAll_append h6 h7
  have h9 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      1100 200 := rangeAll_append tables_weight_range1100 tables_weight_range1200
  have h10 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      1300 111 := rangeAll_append tables_weight_range1300 tables_weight_range1400
  have h11 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      1100 311 := rangeAll_append h9 h10
  have h12 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      700 711 := rangeAll_append h8 h11
  have h13 : RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l)
      0 1411 := rangeAll_append h5 h12
  exact forall_of_rangeAll h13

end NavierStokes.Nonuniqueness.Exact.Residual
