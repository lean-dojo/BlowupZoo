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
# The stored weight bounds are checked: the indices 1000 to 1410

## Motivation

The row check uses stored upper bounds of the sine weights. Are the stored numbers the bounds that
the cosine words give?

## The idea

Yes. For each of the 1411 nodes the kernel evaluates `sinWeightUpper 1410 100` of the stored cosine
words, a sum of 1410 terms, and compares.

## Main results

* `tables_weight_range1000` (one example): the indices `1000` to `1099`.
* `tables_weight_range1100` (one example): the indices `1100` to `1199`.
* `tables_weight_range1200` (one example): the indices `1200` to `1299`.
* `tables_weight_range1300` (one example): the indices `1300` to `1399`.
* `tables_weight_range1400` (one example): the indices `1400` to `1410`.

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

/-- For the indices `1000 ≤ l < 1100`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range1000 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 1000 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `1100 ≤ l < 1200`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range1100 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 1100 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `1200 ≤ l < 1300`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range1200 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 1200 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `1300 ≤ l < 1400`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range1300 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 1300 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `1400 ≤ l < 1411`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range1400 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 1400 11 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
