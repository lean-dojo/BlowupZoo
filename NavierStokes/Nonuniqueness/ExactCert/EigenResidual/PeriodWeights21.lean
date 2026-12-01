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
# The enclosures of the weights of the period rule are checked, nodes 5271 to 5521

## Motivation

Are the stored pairs of the nodes 5271 to 5521 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range5271` (one example): the nodes `5271` to `5278`.
* `eigenWeights_range5279` (one example): the nodes `5279` to `5286`.
* `eigenWeights_range5287` (one example): the nodes `5287` to `5294`.
* `eigenWeights_range5295` (one example): the nodes `5295` to `5302`.
* `eigenWeights_range5303` (one example): the nodes `5303` to `5310`.
* `eigenWeights_range5311` (one example): the nodes `5311` to `5318`.
* `eigenWeights_range5319` (one example): the nodes `5319` to `5326`.
* `eigenWeights_range5327` (one example): the nodes `5327` to `5334`.
* `eigenWeights_range5335` (one example): the nodes `5335` to `5342`.
* `eigenWeights_range5343` (one example): the nodes `5343` to `5350`.
* `eigenWeights_range5351` (one example): the nodes `5351` to `5358`.
* `eigenWeights_range5359` (one example): the nodes `5359` to `5366`.
* `eigenWeights_range5367` (one example): the nodes `5367` to `5374`.
* `eigenWeights_range5375` (one example): the nodes `5375` to `5382`.
* `eigenWeights_range5383` (one example): the nodes `5383` to `5390`.
* `eigenWeights_range5391` (one example): the nodes `5391` to `5398`.
* `eigenWeights_range5399` (one example): the nodes `5399` to `5406`.
* `eigenWeights_range5407` (one example): the nodes `5407` to `5414`.
* `eigenWeights_range5415` (one example): the nodes `5415` to `5422`.
* `eigenWeights_range5423` (one example): the nodes `5423` to `5430`.
* `eigenWeights_range5431` (one example): the nodes `5431` to `5438`.
* `eigenWeights_range5439` (one example): the nodes `5439` to `5446`.
* `eigenWeights_range5447` (one example): the nodes `5447` to `5454`.
* `eigenWeights_range5455` (one example): the nodes `5455` to `5462`.
* `eigenWeights_range5463` (one example): the nodes `5463` to `5470`.
* `eigenWeights_range5471` (one example): the nodes `5471` to `5478`.
* `eigenWeights_range5479` (one example): the nodes `5479` to `5486`.
* `eigenWeights_range5487` (one example): the nodes `5487` to `5494`.
* `eigenWeights_range5495` (one example): the nodes `5495` to `5502`.
* `eigenWeights_range5503` (one example): the nodes `5503` to `5510`.
* `eigenWeights_range5511` (one example): the nodes `5511` to `5518`.
* `eigenWeights_range5519` (one example): the nodes `5519` to `5521`.
* `eigenWeights_block5271` (one example): the nodes `5271` to `5521` together.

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

/-- The stored pairs of the nodes `5271 ≤ i < 5279` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5271 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5271 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5279 ≤ i < 5287` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5279 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5279 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5287 ≤ i < 5295` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5287 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5287 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5295 ≤ i < 5303` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5295 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5295 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5303 ≤ i < 5311` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5303 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5303 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5311 ≤ i < 5319` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5311 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5311 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5319 ≤ i < 5327` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5319 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5319 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5327 ≤ i < 5335` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5327 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5327 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5335 ≤ i < 5343` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5335 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5335 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5343 ≤ i < 5351` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5343 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5343 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5351 ≤ i < 5359` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5351 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5351 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5359 ≤ i < 5367` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5359 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5359 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5367 ≤ i < 5375` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5367 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5367 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5375 ≤ i < 5383` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5375 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5375 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5383 ≤ i < 5391` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5383 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5383 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5391 ≤ i < 5399` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5391 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5391 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5399 ≤ i < 5407` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5399 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5399 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5407 ≤ i < 5415` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5407 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5407 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5415 ≤ i < 5423` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5415 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5415 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5423 ≤ i < 5431` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5423 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5423 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5431 ≤ i < 5439` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5431 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5431 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5439 ≤ i < 5447` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5439 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5439 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5447 ≤ i < 5455` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5447 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5447 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5455 ≤ i < 5463` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5455 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5455 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5463 ≤ i < 5471` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5463 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5463 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5471 ≤ i < 5479` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5471 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5471 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5479 ≤ i < 5487` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5479 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5479 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5487 ≤ i < 5495` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5487 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5487 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5495 ≤ i < 5503` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5495 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5495 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5503 ≤ i < 5511` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5503 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5503 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5511 ≤ i < 5519` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5511 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5511 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5519 ≤ i < 5522` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5519 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5519 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5271 ≤ i < 5522` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block5271 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5271 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5271 16 := rangeAll_append eigenWeights_range5271 eigenWeights_range5279
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5287 16 := rangeAll_append eigenWeights_range5287 eigenWeights_range5295
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5271 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5303 16 := rangeAll_append eigenWeights_range5303 eigenWeights_range5311
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5319 16 := rangeAll_append eigenWeights_range5319 eigenWeights_range5327
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5303 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5271 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5335 16 := rangeAll_append eigenWeights_range5335 eigenWeights_range5343
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5351 16 := rangeAll_append eigenWeights_range5351 eigenWeights_range5359
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5335 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5367 16 := rangeAll_append eigenWeights_range5367 eigenWeights_range5375
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5383 16 := rangeAll_append eigenWeights_range5383 eigenWeights_range5391
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5367 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5335 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5271 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5399 16 := rangeAll_append eigenWeights_range5399 eigenWeights_range5407
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5415 16 := rangeAll_append eigenWeights_range5415 eigenWeights_range5423
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5399 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5431 16 := rangeAll_append eigenWeights_range5431 eigenWeights_range5439
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5447 16 := rangeAll_append eigenWeights_range5447 eigenWeights_range5455
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5431 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5399 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5463 16 := rangeAll_append eigenWeights_range5463 eigenWeights_range5471
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5479 16 := rangeAll_append eigenWeights_range5479 eigenWeights_range5487
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5463 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5495 16 := rangeAll_append eigenWeights_range5495 eigenWeights_range5503
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5511 11 := rangeAll_append eigenWeights_range5511 eigenWeights_range5519
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5495 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5463 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5399 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5271 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
