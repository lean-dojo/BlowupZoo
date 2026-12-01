/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks3
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks4
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks5
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks6
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks7
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks8
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks9
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks10

/-!
# The stored sine rows are checked

## Motivation

The row program trusts nothing about its tables. Are the stored sine rows of `tables` the numbers
they stand for?

## The idea

Yes. The kernel evaluates the definition of each of the 702 rows, 1411 words of the trigonometric
literal moved to slots of 352 bits, and compares it with the stored row. The 11 checked ranges of
the modules `SinChecks0` to `SinChecks10` cover all 702 indices, and `CAS.Numerics.rangeAll_append`
joins them.

## Main results

* `tables_sin_check` (one example): the statement for all 702 indices.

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

/-- For all 702 indices, every stored sine row is `nodeRowOf` of the trigonometric literal. -/
theorem tables_sin_check : ∀ l : Fin 702,
    tables.sin l = nodeRowOf 1410 tables.lit 1 l := by
  have h0 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      0 128 := rangeAll_append tables_sin_range0 tables_sin_range64
  have h1 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      192 128 := rangeAll_append tables_sin_range192 tables_sin_range256
  have h2 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      128 192 := rangeAll_append tables_sin_range128 h1
  have h3 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      0 320 := rangeAll_append h0 h2
  have h4 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      384 128 := rangeAll_append tables_sin_range384 tables_sin_range448
  have h5 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      320 192 := rangeAll_append tables_sin_range320 h4
  have h6 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      576 126 := rangeAll_append tables_sin_range576 tables_sin_range640
  have h7 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      512 190 := rangeAll_append tables_sin_range512 h6
  have h8 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      320 382 := rangeAll_append h5 h7
  have h9 : RangeAll (fun l : Fin 702 ↦
      tables.sin l = nodeRowOf 1410 tables.lit 1 l)
      0 702 := rangeAll_append h3 h8
  exact forall_of_rangeAll h9

end NavierStokes.Nonuniqueness.Exact.Residual
