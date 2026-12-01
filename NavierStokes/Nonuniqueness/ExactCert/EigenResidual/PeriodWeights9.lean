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
# The enclosures of the weights of the period rule are checked, nodes 2259 to 2509

## Motivation

Are the stored pairs of the nodes 2259 to 2509 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range2259` (one example): the nodes `2259` to `2266`.
* `eigenWeights_range2267` (one example): the nodes `2267` to `2274`.
* `eigenWeights_range2275` (one example): the nodes `2275` to `2282`.
* `eigenWeights_range2283` (one example): the nodes `2283` to `2290`.
* `eigenWeights_range2291` (one example): the nodes `2291` to `2298`.
* `eigenWeights_range2299` (one example): the nodes `2299` to `2306`.
* `eigenWeights_range2307` (one example): the nodes `2307` to `2314`.
* `eigenWeights_range2315` (one example): the nodes `2315` to `2322`.
* `eigenWeights_range2323` (one example): the nodes `2323` to `2330`.
* `eigenWeights_range2331` (one example): the nodes `2331` to `2338`.
* `eigenWeights_range2339` (one example): the nodes `2339` to `2346`.
* `eigenWeights_range2347` (one example): the nodes `2347` to `2354`.
* `eigenWeights_range2355` (one example): the nodes `2355` to `2362`.
* `eigenWeights_range2363` (one example): the nodes `2363` to `2370`.
* `eigenWeights_range2371` (one example): the nodes `2371` to `2378`.
* `eigenWeights_range2379` (one example): the nodes `2379` to `2386`.
* `eigenWeights_range2387` (one example): the nodes `2387` to `2394`.
* `eigenWeights_range2395` (one example): the nodes `2395` to `2402`.
* `eigenWeights_range2403` (one example): the nodes `2403` to `2410`.
* `eigenWeights_range2411` (one example): the nodes `2411` to `2418`.
* `eigenWeights_range2419` (one example): the nodes `2419` to `2426`.
* `eigenWeights_range2427` (one example): the nodes `2427` to `2434`.
* `eigenWeights_range2435` (one example): the nodes `2435` to `2442`.
* `eigenWeights_range2443` (one example): the nodes `2443` to `2450`.
* `eigenWeights_range2451` (one example): the nodes `2451` to `2458`.
* `eigenWeights_range2459` (one example): the nodes `2459` to `2466`.
* `eigenWeights_range2467` (one example): the nodes `2467` to `2474`.
* `eigenWeights_range2475` (one example): the nodes `2475` to `2482`.
* `eigenWeights_range2483` (one example): the nodes `2483` to `2490`.
* `eigenWeights_range2491` (one example): the nodes `2491` to `2498`.
* `eigenWeights_range2499` (one example): the nodes `2499` to `2506`.
* `eigenWeights_range2507` (one example): the nodes `2507` to `2509`.
* `eigenWeights_block2259` (one example): the nodes `2259` to `2509` together.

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

/-- The stored pairs of the nodes `2259 ≤ i < 2267` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2259 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2259 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2267 ≤ i < 2275` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2267 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2267 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2275 ≤ i < 2283` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2275 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2275 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2283 ≤ i < 2291` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2283 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2283 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2291 ≤ i < 2299` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2291 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2291 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2299 ≤ i < 2307` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2299 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2299 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2307 ≤ i < 2315` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2307 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2307 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2315 ≤ i < 2323` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2315 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2315 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2323 ≤ i < 2331` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2323 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2323 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2331 ≤ i < 2339` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2331 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2331 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2339 ≤ i < 2347` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2339 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2339 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2347 ≤ i < 2355` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2347 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2347 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2355 ≤ i < 2363` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2355 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2355 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2363 ≤ i < 2371` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2363 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2363 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2371 ≤ i < 2379` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2371 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2371 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2379 ≤ i < 2387` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2379 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2379 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2387 ≤ i < 2395` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2387 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2387 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2395 ≤ i < 2403` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2395 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2395 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2403 ≤ i < 2411` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2403 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2403 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2411 ≤ i < 2419` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2411 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2411 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2419 ≤ i < 2427` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2419 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2419 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2427 ≤ i < 2435` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2427 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2427 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2435 ≤ i < 2443` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2435 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2435 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2443 ≤ i < 2451` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2443 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2443 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2451 ≤ i < 2459` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2451 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2451 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2459 ≤ i < 2467` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2459 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2459 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2467 ≤ i < 2475` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2467 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2467 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2475 ≤ i < 2483` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2475 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2475 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2483 ≤ i < 2491` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2483 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2483 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2491 ≤ i < 2499` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2491 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2491 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2499 ≤ i < 2507` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2499 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2499 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2507 ≤ i < 2510` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2507 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2507 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2259 ≤ i < 2510` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block2259 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2259 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2259 16 := rangeAll_append eigenWeights_range2259 eigenWeights_range2267
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2275 16 := rangeAll_append eigenWeights_range2275 eigenWeights_range2283
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2259 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2291 16 := rangeAll_append eigenWeights_range2291 eigenWeights_range2299
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2307 16 := rangeAll_append eigenWeights_range2307 eigenWeights_range2315
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2291 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2259 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2323 16 := rangeAll_append eigenWeights_range2323 eigenWeights_range2331
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2339 16 := rangeAll_append eigenWeights_range2339 eigenWeights_range2347
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2323 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2355 16 := rangeAll_append eigenWeights_range2355 eigenWeights_range2363
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2371 16 := rangeAll_append eigenWeights_range2371 eigenWeights_range2379
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2355 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2323 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2259 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2387 16 := rangeAll_append eigenWeights_range2387 eigenWeights_range2395
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2403 16 := rangeAll_append eigenWeights_range2403 eigenWeights_range2411
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2387 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2419 16 := rangeAll_append eigenWeights_range2419 eigenWeights_range2427
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2435 16 := rangeAll_append eigenWeights_range2435 eigenWeights_range2443
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2419 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2387 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2451 16 := rangeAll_append eigenWeights_range2451 eigenWeights_range2459
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2467 16 := rangeAll_append eigenWeights_range2467 eigenWeights_range2475
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2451 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2483 16 := rangeAll_append eigenWeights_range2483 eigenWeights_range2491
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2499 11 := rangeAll_append eigenWeights_range2499 eigenWeights_range2507
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2483 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2451 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2387 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2259 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
