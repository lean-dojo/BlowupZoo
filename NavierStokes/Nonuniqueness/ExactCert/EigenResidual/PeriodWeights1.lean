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
# The enclosures of the weights of the period rule are checked, nodes 251 to 501

## Motivation

Are the stored pairs of the nodes 251 to 501 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range251` (one example): the nodes `251` to `258`.
* `eigenWeights_range259` (one example): the nodes `259` to `266`.
* `eigenWeights_range267` (one example): the nodes `267` to `274`.
* `eigenWeights_range275` (one example): the nodes `275` to `282`.
* `eigenWeights_range283` (one example): the nodes `283` to `290`.
* `eigenWeights_range291` (one example): the nodes `291` to `298`.
* `eigenWeights_range299` (one example): the nodes `299` to `306`.
* `eigenWeights_range307` (one example): the nodes `307` to `314`.
* `eigenWeights_range315` (one example): the nodes `315` to `322`.
* `eigenWeights_range323` (one example): the nodes `323` to `330`.
* `eigenWeights_range331` (one example): the nodes `331` to `338`.
* `eigenWeights_range339` (one example): the nodes `339` to `346`.
* `eigenWeights_range347` (one example): the nodes `347` to `354`.
* `eigenWeights_range355` (one example): the nodes `355` to `362`.
* `eigenWeights_range363` (one example): the nodes `363` to `370`.
* `eigenWeights_range371` (one example): the nodes `371` to `378`.
* `eigenWeights_range379` (one example): the nodes `379` to `386`.
* `eigenWeights_range387` (one example): the nodes `387` to `394`.
* `eigenWeights_range395` (one example): the nodes `395` to `402`.
* `eigenWeights_range403` (one example): the nodes `403` to `410`.
* `eigenWeights_range411` (one example): the nodes `411` to `418`.
* `eigenWeights_range419` (one example): the nodes `419` to `426`.
* `eigenWeights_range427` (one example): the nodes `427` to `434`.
* `eigenWeights_range435` (one example): the nodes `435` to `442`.
* `eigenWeights_range443` (one example): the nodes `443` to `450`.
* `eigenWeights_range451` (one example): the nodes `451` to `458`.
* `eigenWeights_range459` (one example): the nodes `459` to `466`.
* `eigenWeights_range467` (one example): the nodes `467` to `474`.
* `eigenWeights_range475` (one example): the nodes `475` to `482`.
* `eigenWeights_range483` (one example): the nodes `483` to `490`.
* `eigenWeights_range491` (one example): the nodes `491` to `498`.
* `eigenWeights_range499` (one example): the nodes `499` to `501`.
* `eigenWeights_block251` (one example): the nodes `251` to `501` together.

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

/-- The stored pairs of the nodes `251 ≤ i < 259` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range251 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 251 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `259 ≤ i < 267` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range259 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 259 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `267 ≤ i < 275` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range267 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 267 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `275 ≤ i < 283` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range275 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 275 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `283 ≤ i < 291` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range283 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 283 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `291 ≤ i < 299` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range291 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 291 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `299 ≤ i < 307` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range299 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 299 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `307 ≤ i < 315` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range307 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 307 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `315 ≤ i < 323` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range315 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 315 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `323 ≤ i < 331` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range323 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 323 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `331 ≤ i < 339` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range331 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 331 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `339 ≤ i < 347` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range339 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 339 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `347 ≤ i < 355` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range347 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 347 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `355 ≤ i < 363` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range355 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 355 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `363 ≤ i < 371` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range363 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 363 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `371 ≤ i < 379` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range371 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 371 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `379 ≤ i < 387` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range379 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 379 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `387 ≤ i < 395` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range387 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 387 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `395 ≤ i < 403` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range395 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 395 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `403 ≤ i < 411` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range403 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 403 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `411 ≤ i < 419` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range411 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 411 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `419 ≤ i < 427` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range419 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 419 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `427 ≤ i < 435` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range427 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 427 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `435 ≤ i < 443` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range435 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 435 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `443 ≤ i < 451` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range443 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 443 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `451 ≤ i < 459` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range451 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 451 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `459 ≤ i < 467` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range459 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 459 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `467 ≤ i < 475` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range467 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 467 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `475 ≤ i < 483` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range475 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 475 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `483 ≤ i < 491` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range483 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 483 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `491 ≤ i < 499` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range491 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 491 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `499 ≤ i < 502` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range499 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 499 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `251 ≤ i < 502` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block251 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 251 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      251 16 := rangeAll_append eigenWeights_range251 eigenWeights_range259
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      267 16 := rangeAll_append eigenWeights_range267 eigenWeights_range275
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      251 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      283 16 := rangeAll_append eigenWeights_range283 eigenWeights_range291
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      299 16 := rangeAll_append eigenWeights_range299 eigenWeights_range307
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      283 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      251 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      315 16 := rangeAll_append eigenWeights_range315 eigenWeights_range323
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      331 16 := rangeAll_append eigenWeights_range331 eigenWeights_range339
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      315 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      347 16 := rangeAll_append eigenWeights_range347 eigenWeights_range355
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      363 16 := rangeAll_append eigenWeights_range363 eigenWeights_range371
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      347 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      315 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      251 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      379 16 := rangeAll_append eigenWeights_range379 eigenWeights_range387
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      395 16 := rangeAll_append eigenWeights_range395 eigenWeights_range403
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      379 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      411 16 := rangeAll_append eigenWeights_range411 eigenWeights_range419
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      427 16 := rangeAll_append eigenWeights_range427 eigenWeights_range435
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      411 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      379 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      443 16 := rangeAll_append eigenWeights_range443 eigenWeights_range451
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      459 16 := rangeAll_append eigenWeights_range459 eigenWeights_range467
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      443 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      475 16 := rangeAll_append eigenWeights_range475 eigenWeights_range483
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      491 11 := rangeAll_append eigenWeights_range491 eigenWeights_range499
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      475 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      443 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      379 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      251 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
