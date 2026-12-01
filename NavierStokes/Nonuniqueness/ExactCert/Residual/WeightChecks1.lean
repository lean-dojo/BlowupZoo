/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance -- shake: keep

/-!
# The stored weight bounds are checked: the indices 500 to 999

## Motivation

The row check uses stored upper bounds of the sine weights. Are the stored numbers the bounds that
the cosine words give?

## The idea

Yes. For each of the 1411 nodes the kernel evaluates `sinWeightUpper 1410 100` of the stored cosine
words, a sum of 1410 terms, and compares.

## Main results

* `tables_weight_range500` (one example): the indices `500` to `599`.
* `tables_weight_range600` (one example): the indices `600` to `699`.
* `tables_weight_range700` (one example): the indices `700` to `799`.
* `tables_weight_range800` (one example): the indices `800` to `899`.
* `tables_weight_range900` (one example): the indices `900` to `999`.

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

/-- For the indices `500 ≤ l < 600`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range500 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 500 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `600 ≤ l < 700`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range600 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 600 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `700 ≤ l < 800`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range700 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 700 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `800 ≤ l < 900`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range800 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 800 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `900 ≤ l < 1000`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range900 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 900 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
