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
# The stored weight bounds are checked: the indices 0 to 499

## Motivation

The row check uses stored upper bounds of the sine weights. Are the stored numbers the bounds that
the cosine words give?

## The idea

Yes. For each of the 1411 nodes the kernel evaluates `sinWeightUpper 1410 100` of the stored cosine
words, a sum of 1410 terms, and compares.

## Main results

* `tables_weight_range0` (one example): the indices `0` to `99`.
* `tables_weight_range100` (one example): the indices `100` to `199`.
* `tables_weight_range200` (one example): the indices `200` to `299`.
* `tables_weight_range300` (one example): the indices `300` to `399`.
* `tables_weight_range400` (one example): the indices `400` to `499`.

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

/-- For the indices `0 ≤ l < 100`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range0 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 0 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `100 ≤ l < 200`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range100 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 100 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `200 ≤ l < 300`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range200 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 200 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `300 ≤ l < 400`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range300 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 300 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `400 ≤ l < 500`, every stored weight bound is `sinWeightUpper` of the cosine
words. -/
theorem tables_weight_range400 :
    RangeAll (fun l : Fin 1411 ↦
      tables.weight l = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) l) 400 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
