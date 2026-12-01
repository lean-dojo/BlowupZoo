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
# The enclosures of the weights of the period rule are checked, nodes 6275 to 6525

## Motivation

Are the stored pairs of the nodes 6275 to 6525 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range6275` (one example): the nodes `6275` to `6282`.
* `eigenWeights_range6283` (one example): the nodes `6283` to `6290`.
* `eigenWeights_range6291` (one example): the nodes `6291` to `6298`.
* `eigenWeights_range6299` (one example): the nodes `6299` to `6306`.
* `eigenWeights_range6307` (one example): the nodes `6307` to `6314`.
* `eigenWeights_range6315` (one example): the nodes `6315` to `6322`.
* `eigenWeights_range6323` (one example): the nodes `6323` to `6330`.
* `eigenWeights_range6331` (one example): the nodes `6331` to `6338`.
* `eigenWeights_range6339` (one example): the nodes `6339` to `6346`.
* `eigenWeights_range6347` (one example): the nodes `6347` to `6354`.
* `eigenWeights_range6355` (one example): the nodes `6355` to `6362`.
* `eigenWeights_range6363` (one example): the nodes `6363` to `6370`.
* `eigenWeights_range6371` (one example): the nodes `6371` to `6378`.
* `eigenWeights_range6379` (one example): the nodes `6379` to `6386`.
* `eigenWeights_range6387` (one example): the nodes `6387` to `6394`.
* `eigenWeights_range6395` (one example): the nodes `6395` to `6402`.
* `eigenWeights_range6403` (one example): the nodes `6403` to `6410`.
* `eigenWeights_range6411` (one example): the nodes `6411` to `6418`.
* `eigenWeights_range6419` (one example): the nodes `6419` to `6426`.
* `eigenWeights_range6427` (one example): the nodes `6427` to `6434`.
* `eigenWeights_range6435` (one example): the nodes `6435` to `6442`.
* `eigenWeights_range6443` (one example): the nodes `6443` to `6450`.
* `eigenWeights_range6451` (one example): the nodes `6451` to `6458`.
* `eigenWeights_range6459` (one example): the nodes `6459` to `6466`.
* `eigenWeights_range6467` (one example): the nodes `6467` to `6474`.
* `eigenWeights_range6475` (one example): the nodes `6475` to `6482`.
* `eigenWeights_range6483` (one example): the nodes `6483` to `6490`.
* `eigenWeights_range6491` (one example): the nodes `6491` to `6498`.
* `eigenWeights_range6499` (one example): the nodes `6499` to `6506`.
* `eigenWeights_range6507` (one example): the nodes `6507` to `6514`.
* `eigenWeights_range6515` (one example): the nodes `6515` to `6522`.
* `eigenWeights_range6523` (one example): the nodes `6523` to `6525`.
* `eigenWeights_block6275` (one example): the nodes `6275` to `6525` together.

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

/-- The stored pairs of the nodes `6275 ≤ i < 6283` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6275 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6275 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6283 ≤ i < 6291` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6283 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6283 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6291 ≤ i < 6299` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6291 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6291 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6299 ≤ i < 6307` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6299 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6299 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6307 ≤ i < 6315` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6307 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6307 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6315 ≤ i < 6323` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6315 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6315 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6323 ≤ i < 6331` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6323 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6323 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6331 ≤ i < 6339` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6331 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6331 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6339 ≤ i < 6347` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6339 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6339 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6347 ≤ i < 6355` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6347 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6347 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6355 ≤ i < 6363` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6355 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6355 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6363 ≤ i < 6371` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6363 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6363 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6371 ≤ i < 6379` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6371 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6371 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6379 ≤ i < 6387` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6379 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6379 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6387 ≤ i < 6395` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6387 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6387 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6395 ≤ i < 6403` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6395 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6395 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6403 ≤ i < 6411` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6403 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6403 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6411 ≤ i < 6419` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6411 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6411 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6419 ≤ i < 6427` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6419 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6419 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6427 ≤ i < 6435` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6427 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6427 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6435 ≤ i < 6443` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6435 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6435 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6443 ≤ i < 6451` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6443 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6443 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6451 ≤ i < 6459` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6451 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6451 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6459 ≤ i < 6467` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6459 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6459 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6467 ≤ i < 6475` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6467 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6467 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6475 ≤ i < 6483` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6475 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6475 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6483 ≤ i < 6491` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6483 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6483 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6491 ≤ i < 6499` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6491 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6491 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6499 ≤ i < 6507` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6499 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6499 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6507 ≤ i < 6515` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6507 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6507 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6515 ≤ i < 6523` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6515 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6515 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6523 ≤ i < 6526` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6523 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6523 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6275 ≤ i < 6526` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block6275 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6275 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6275 16 := rangeAll_append eigenWeights_range6275 eigenWeights_range6283
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6291 16 := rangeAll_append eigenWeights_range6291 eigenWeights_range6299
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6275 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6307 16 := rangeAll_append eigenWeights_range6307 eigenWeights_range6315
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6323 16 := rangeAll_append eigenWeights_range6323 eigenWeights_range6331
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6307 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6275 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6339 16 := rangeAll_append eigenWeights_range6339 eigenWeights_range6347
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6355 16 := rangeAll_append eigenWeights_range6355 eigenWeights_range6363
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6339 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6371 16 := rangeAll_append eigenWeights_range6371 eigenWeights_range6379
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6387 16 := rangeAll_append eigenWeights_range6387 eigenWeights_range6395
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6371 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6339 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6275 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6403 16 := rangeAll_append eigenWeights_range6403 eigenWeights_range6411
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6419 16 := rangeAll_append eigenWeights_range6419 eigenWeights_range6427
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6403 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6435 16 := rangeAll_append eigenWeights_range6435 eigenWeights_range6443
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6451 16 := rangeAll_append eigenWeights_range6451 eigenWeights_range6459
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6435 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6403 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6467 16 := rangeAll_append eigenWeights_range6467 eigenWeights_range6475
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6483 16 := rangeAll_append eigenWeights_range6483 eigenWeights_range6491
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6467 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6499 16 := rangeAll_append eigenWeights_range6499 eigenWeights_range6507
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6515 11 := rangeAll_append eigenWeights_range6515 eigenWeights_range6523
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6499 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6467 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6403 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6275 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
