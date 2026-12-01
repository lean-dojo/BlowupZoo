/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows -- shake: keep

/-!
# The enclosures of the weights of the period rule are checked, nodes 3263 to 3513

## Motivation

Are the stored pairs of the nodes 3263 to 3513 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range3263` (one example): the nodes `3263` to `3270`.
* `eigenWeights_range3271` (one example): the nodes `3271` to `3278`.
* `eigenWeights_range3279` (one example): the nodes `3279` to `3286`.
* `eigenWeights_range3287` (one example): the nodes `3287` to `3294`.
* `eigenWeights_range3295` (one example): the nodes `3295` to `3302`.
* `eigenWeights_range3303` (one example): the nodes `3303` to `3310`.
* `eigenWeights_range3311` (one example): the nodes `3311` to `3318`.
* `eigenWeights_range3319` (one example): the nodes `3319` to `3326`.
* `eigenWeights_range3327` (one example): the nodes `3327` to `3334`.
* `eigenWeights_range3335` (one example): the nodes `3335` to `3342`.
* `eigenWeights_range3343` (one example): the nodes `3343` to `3350`.
* `eigenWeights_range3351` (one example): the nodes `3351` to `3358`.
* `eigenWeights_range3359` (one example): the nodes `3359` to `3366`.
* `eigenWeights_range3367` (one example): the nodes `3367` to `3374`.
* `eigenWeights_range3375` (one example): the nodes `3375` to `3382`.
* `eigenWeights_range3383` (one example): the nodes `3383` to `3390`.
* `eigenWeights_range3391` (one example): the nodes `3391` to `3398`.
* `eigenWeights_range3399` (one example): the nodes `3399` to `3406`.
* `eigenWeights_range3407` (one example): the nodes `3407` to `3414`.
* `eigenWeights_range3415` (one example): the nodes `3415` to `3422`.
* `eigenWeights_range3423` (one example): the nodes `3423` to `3430`.
* `eigenWeights_range3431` (one example): the nodes `3431` to `3438`.
* `eigenWeights_range3439` (one example): the nodes `3439` to `3446`.
* `eigenWeights_range3447` (one example): the nodes `3447` to `3454`.
* `eigenWeights_range3455` (one example): the nodes `3455` to `3462`.
* `eigenWeights_range3463` (one example): the nodes `3463` to `3470`.
* `eigenWeights_range3471` (one example): the nodes `3471` to `3478`.
* `eigenWeights_range3479` (one example): the nodes `3479` to `3486`.
* `eigenWeights_range3487` (one example): the nodes `3487` to `3494`.
* `eigenWeights_range3495` (one example): the nodes `3495` to `3502`.
* `eigenWeights_range3503` (one example): the nodes `3503` to `3510`.
* `eigenWeights_range3511` (one example): the nodes `3511` to `3513`.
* `eigenWeights_block3263` (one example): the nodes `3263` to `3513` together.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`); the stored
form, the test of a node and what a passing test gives are in `EigenResidual.PeriodWeightStore`. The
(4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). The test is `eigenWeightTest` of `EigenResidual.PeriodWeightRows`.
`EigenResidual.PeriodWeightBounds` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- The stored pairs of the nodes `3263 ≤ i < 3271` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3263 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3263 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3271 ≤ i < 3279` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3271 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3271 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3279 ≤ i < 3287` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3279 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3279 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3287 ≤ i < 3295` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3287 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3287 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3295 ≤ i < 3303` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3295 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3295 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3303 ≤ i < 3311` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3303 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3303 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3311 ≤ i < 3319` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3311 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3311 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3319 ≤ i < 3327` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3319 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3319 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3327 ≤ i < 3335` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3327 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3327 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3335 ≤ i < 3343` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3335 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3335 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3343 ≤ i < 3351` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3343 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3343 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3351 ≤ i < 3359` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3351 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3351 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3359 ≤ i < 3367` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3359 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3359 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3367 ≤ i < 3375` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3367 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3367 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3375 ≤ i < 3383` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3375 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3375 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3383 ≤ i < 3391` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3383 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3383 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3391 ≤ i < 3399` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3391 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3391 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3399 ≤ i < 3407` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3399 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3399 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3407 ≤ i < 3415` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3407 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3407 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3415 ≤ i < 3423` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3415 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3415 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3423 ≤ i < 3431` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3423 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3423 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3431 ≤ i < 3439` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3431 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3431 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3439 ≤ i < 3447` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3439 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3439 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3447 ≤ i < 3455` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3447 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3447 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3455 ≤ i < 3463` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3455 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3455 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3463 ≤ i < 3471` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3463 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3463 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3471 ≤ i < 3479` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3471 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3471 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3479 ≤ i < 3487` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3479 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3479 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3487 ≤ i < 3495` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3487 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3487 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3495 ≤ i < 3503` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3495 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3495 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3503 ≤ i < 3511` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3503 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3503 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3511 ≤ i < 3514` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3511 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3511 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3263 ≤ i < 3514` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block3263 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3263 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3263 16 := rangeAll_append eigenWeights_range3263 eigenWeights_range3271
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3279 16 := rangeAll_append eigenWeights_range3279 eigenWeights_range3287
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3263 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3295 16 := rangeAll_append eigenWeights_range3295 eigenWeights_range3303
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3311 16 := rangeAll_append eigenWeights_range3311 eigenWeights_range3319
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3295 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3263 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3327 16 := rangeAll_append eigenWeights_range3327 eigenWeights_range3335
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3343 16 := rangeAll_append eigenWeights_range3343 eigenWeights_range3351
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3327 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3359 16 := rangeAll_append eigenWeights_range3359 eigenWeights_range3367
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3375 16 := rangeAll_append eigenWeights_range3375 eigenWeights_range3383
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3359 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3327 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3263 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3391 16 := rangeAll_append eigenWeights_range3391 eigenWeights_range3399
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3407 16 := rangeAll_append eigenWeights_range3407 eigenWeights_range3415
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3391 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3423 16 := rangeAll_append eigenWeights_range3423 eigenWeights_range3431
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3439 16 := rangeAll_append eigenWeights_range3439 eigenWeights_range3447
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3423 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3391 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3455 16 := rangeAll_append eigenWeights_range3455 eigenWeights_range3463
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3471 16 := rangeAll_append eigenWeights_range3471 eigenWeights_range3479
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3455 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3487 16 := rangeAll_append eigenWeights_range3487 eigenWeights_range3495
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3503 11 := rangeAll_append eigenWeights_range3503 eigenWeights_range3511
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3487 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3455 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3391 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3263 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
