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
# The enclosures of the weights of the period rule are checked, nodes 7279 to 7529

## Motivation

Are the stored pairs of the nodes 7279 to 7529 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range7279` (one example): the nodes `7279` to `7286`.
* `eigenWeights_range7287` (one example): the nodes `7287` to `7294`.
* `eigenWeights_range7295` (one example): the nodes `7295` to `7302`.
* `eigenWeights_range7303` (one example): the nodes `7303` to `7310`.
* `eigenWeights_range7311` (one example): the nodes `7311` to `7318`.
* `eigenWeights_range7319` (one example): the nodes `7319` to `7326`.
* `eigenWeights_range7327` (one example): the nodes `7327` to `7334`.
* `eigenWeights_range7335` (one example): the nodes `7335` to `7342`.
* `eigenWeights_range7343` (one example): the nodes `7343` to `7350`.
* `eigenWeights_range7351` (one example): the nodes `7351` to `7358`.
* `eigenWeights_range7359` (one example): the nodes `7359` to `7366`.
* `eigenWeights_range7367` (one example): the nodes `7367` to `7374`.
* `eigenWeights_range7375` (one example): the nodes `7375` to `7382`.
* `eigenWeights_range7383` (one example): the nodes `7383` to `7390`.
* `eigenWeights_range7391` (one example): the nodes `7391` to `7398`.
* `eigenWeights_range7399` (one example): the nodes `7399` to `7406`.
* `eigenWeights_range7407` (one example): the nodes `7407` to `7414`.
* `eigenWeights_range7415` (one example): the nodes `7415` to `7422`.
* `eigenWeights_range7423` (one example): the nodes `7423` to `7430`.
* `eigenWeights_range7431` (one example): the nodes `7431` to `7438`.
* `eigenWeights_range7439` (one example): the nodes `7439` to `7446`.
* `eigenWeights_range7447` (one example): the nodes `7447` to `7454`.
* `eigenWeights_range7455` (one example): the nodes `7455` to `7462`.
* `eigenWeights_range7463` (one example): the nodes `7463` to `7470`.
* `eigenWeights_range7471` (one example): the nodes `7471` to `7478`.
* `eigenWeights_range7479` (one example): the nodes `7479` to `7486`.
* `eigenWeights_range7487` (one example): the nodes `7487` to `7494`.
* `eigenWeights_range7495` (one example): the nodes `7495` to `7502`.
* `eigenWeights_range7503` (one example): the nodes `7503` to `7510`.
* `eigenWeights_range7511` (one example): the nodes `7511` to `7518`.
* `eigenWeights_range7519` (one example): the nodes `7519` to `7526`.
* `eigenWeights_range7527` (one example): the nodes `7527` to `7529`.
* `eigenWeights_block7279` (one example): the nodes `7279` to `7529` together.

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

/-- The stored pairs of the nodes `7279 ≤ i < 7287` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7279 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7279 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7287 ≤ i < 7295` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7287 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7287 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7295 ≤ i < 7303` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7295 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7295 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7303 ≤ i < 7311` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7303 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7303 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7311 ≤ i < 7319` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7311 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7311 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7319 ≤ i < 7327` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7319 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7319 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7327 ≤ i < 7335` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7327 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7327 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7335 ≤ i < 7343` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7335 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7335 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7343 ≤ i < 7351` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7343 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7343 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7351 ≤ i < 7359` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7351 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7351 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7359 ≤ i < 7367` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7359 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7359 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7367 ≤ i < 7375` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7367 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7367 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7375 ≤ i < 7383` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7375 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7375 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7383 ≤ i < 7391` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7383 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7383 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7391 ≤ i < 7399` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7391 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7391 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7399 ≤ i < 7407` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7399 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7399 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7407 ≤ i < 7415` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7407 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7407 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7415 ≤ i < 7423` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7415 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7415 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7423 ≤ i < 7431` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7423 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7423 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7431 ≤ i < 7439` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7431 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7431 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7439 ≤ i < 7447` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7439 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7439 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7447 ≤ i < 7455` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7447 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7447 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7455 ≤ i < 7463` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7455 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7455 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7463 ≤ i < 7471` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7463 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7463 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7471 ≤ i < 7479` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7471 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7471 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7479 ≤ i < 7487` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7479 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7479 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7487 ≤ i < 7495` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7487 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7487 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7495 ≤ i < 7503` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7495 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7495 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7503 ≤ i < 7511` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7503 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7503 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7511 ≤ i < 7519` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7511 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7511 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7519 ≤ i < 7527` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7519 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7519 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7527 ≤ i < 7530` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7527 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7527 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7279 ≤ i < 7530` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block7279 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7279 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7279 16 := rangeAll_append eigenWeights_range7279 eigenWeights_range7287
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7295 16 := rangeAll_append eigenWeights_range7295 eigenWeights_range7303
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7279 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7311 16 := rangeAll_append eigenWeights_range7311 eigenWeights_range7319
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7327 16 := rangeAll_append eigenWeights_range7327 eigenWeights_range7335
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7311 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7279 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7343 16 := rangeAll_append eigenWeights_range7343 eigenWeights_range7351
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7359 16 := rangeAll_append eigenWeights_range7359 eigenWeights_range7367
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7343 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7375 16 := rangeAll_append eigenWeights_range7375 eigenWeights_range7383
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7391 16 := rangeAll_append eigenWeights_range7391 eigenWeights_range7399
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7375 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7343 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7279 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7407 16 := rangeAll_append eigenWeights_range7407 eigenWeights_range7415
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7423 16 := rangeAll_append eigenWeights_range7423 eigenWeights_range7431
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7407 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7439 16 := rangeAll_append eigenWeights_range7439 eigenWeights_range7447
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7455 16 := rangeAll_append eigenWeights_range7455 eigenWeights_range7463
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7439 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7407 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7471 16 := rangeAll_append eigenWeights_range7471 eigenWeights_range7479
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7487 16 := rangeAll_append eigenWeights_range7487 eigenWeights_range7495
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7471 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7503 16 := rangeAll_append eigenWeights_range7503 eigenWeights_range7511
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7519 11 := rangeAll_append eigenWeights_range7519 eigenWeights_range7527
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7503 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7471 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7407 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7279 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
