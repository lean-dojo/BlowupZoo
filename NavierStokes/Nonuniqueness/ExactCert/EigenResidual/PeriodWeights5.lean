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
# The enclosures of the weights of the period rule are checked, nodes 1255 to 1505

## Motivation

Are the stored pairs of the nodes 1255 to 1505 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range1255` (one example): the nodes `1255` to `1262`.
* `eigenWeights_range1263` (one example): the nodes `1263` to `1270`.
* `eigenWeights_range1271` (one example): the nodes `1271` to `1278`.
* `eigenWeights_range1279` (one example): the nodes `1279` to `1286`.
* `eigenWeights_range1287` (one example): the nodes `1287` to `1294`.
* `eigenWeights_range1295` (one example): the nodes `1295` to `1302`.
* `eigenWeights_range1303` (one example): the nodes `1303` to `1310`.
* `eigenWeights_range1311` (one example): the nodes `1311` to `1318`.
* `eigenWeights_range1319` (one example): the nodes `1319` to `1326`.
* `eigenWeights_range1327` (one example): the nodes `1327` to `1334`.
* `eigenWeights_range1335` (one example): the nodes `1335` to `1342`.
* `eigenWeights_range1343` (one example): the nodes `1343` to `1350`.
* `eigenWeights_range1351` (one example): the nodes `1351` to `1358`.
* `eigenWeights_range1359` (one example): the nodes `1359` to `1366`.
* `eigenWeights_range1367` (one example): the nodes `1367` to `1374`.
* `eigenWeights_range1375` (one example): the nodes `1375` to `1382`.
* `eigenWeights_range1383` (one example): the nodes `1383` to `1390`.
* `eigenWeights_range1391` (one example): the nodes `1391` to `1398`.
* `eigenWeights_range1399` (one example): the nodes `1399` to `1406`.
* `eigenWeights_range1407` (one example): the nodes `1407` to `1414`.
* `eigenWeights_range1415` (one example): the nodes `1415` to `1422`.
* `eigenWeights_range1423` (one example): the nodes `1423` to `1430`.
* `eigenWeights_range1431` (one example): the nodes `1431` to `1438`.
* `eigenWeights_range1439` (one example): the nodes `1439` to `1446`.
* `eigenWeights_range1447` (one example): the nodes `1447` to `1454`.
* `eigenWeights_range1455` (one example): the nodes `1455` to `1462`.
* `eigenWeights_range1463` (one example): the nodes `1463` to `1470`.
* `eigenWeights_range1471` (one example): the nodes `1471` to `1478`.
* `eigenWeights_range1479` (one example): the nodes `1479` to `1486`.
* `eigenWeights_range1487` (one example): the nodes `1487` to `1494`.
* `eigenWeights_range1495` (one example): the nodes `1495` to `1502`.
* `eigenWeights_range1503` (one example): the nodes `1503` to `1505`.
* `eigenWeights_block1255` (one example): the nodes `1255` to `1505` together.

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

/-- The stored pairs of the nodes `1255 ≤ i < 1263` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1255 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1255 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1263 ≤ i < 1271` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1263 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1263 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1271 ≤ i < 1279` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1271 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1271 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1279 ≤ i < 1287` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1279 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1279 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1287 ≤ i < 1295` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1287 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1287 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1295 ≤ i < 1303` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1295 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1295 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1303 ≤ i < 1311` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1303 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1303 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1311 ≤ i < 1319` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1311 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1311 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1319 ≤ i < 1327` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1319 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1319 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1327 ≤ i < 1335` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1327 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1327 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1335 ≤ i < 1343` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1335 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1335 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1343 ≤ i < 1351` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1343 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1343 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1351 ≤ i < 1359` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1351 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1351 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1359 ≤ i < 1367` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1359 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1359 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1367 ≤ i < 1375` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1367 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1367 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1375 ≤ i < 1383` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1375 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1375 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1383 ≤ i < 1391` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1383 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1383 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1391 ≤ i < 1399` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1391 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1391 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1399 ≤ i < 1407` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1399 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1399 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1407 ≤ i < 1415` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1407 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1407 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1415 ≤ i < 1423` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1415 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1415 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1423 ≤ i < 1431` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1423 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1423 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1431 ≤ i < 1439` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1431 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1431 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1439 ≤ i < 1447` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1439 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1439 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1447 ≤ i < 1455` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1447 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1447 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1455 ≤ i < 1463` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1455 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1455 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1463 ≤ i < 1471` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1463 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1463 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1471 ≤ i < 1479` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1471 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1471 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1479 ≤ i < 1487` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1479 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1479 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1487 ≤ i < 1495` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1487 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1487 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1495 ≤ i < 1503` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1495 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1495 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1503 ≤ i < 1506` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1503 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1503 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1255 ≤ i < 1506` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block1255 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1255 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1255 16 := rangeAll_append eigenWeights_range1255 eigenWeights_range1263
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1271 16 := rangeAll_append eigenWeights_range1271 eigenWeights_range1279
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1255 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1287 16 := rangeAll_append eigenWeights_range1287 eigenWeights_range1295
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1303 16 := rangeAll_append eigenWeights_range1303 eigenWeights_range1311
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1287 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1255 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1319 16 := rangeAll_append eigenWeights_range1319 eigenWeights_range1327
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1335 16 := rangeAll_append eigenWeights_range1335 eigenWeights_range1343
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1319 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1351 16 := rangeAll_append eigenWeights_range1351 eigenWeights_range1359
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1367 16 := rangeAll_append eigenWeights_range1367 eigenWeights_range1375
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1351 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1319 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1255 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1383 16 := rangeAll_append eigenWeights_range1383 eigenWeights_range1391
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1399 16 := rangeAll_append eigenWeights_range1399 eigenWeights_range1407
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1383 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1415 16 := rangeAll_append eigenWeights_range1415 eigenWeights_range1423
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1431 16 := rangeAll_append eigenWeights_range1431 eigenWeights_range1439
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1415 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1383 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1447 16 := rangeAll_append eigenWeights_range1447 eigenWeights_range1455
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1463 16 := rangeAll_append eigenWeights_range1463 eigenWeights_range1471
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1447 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1479 16 := rangeAll_append eigenWeights_range1479 eigenWeights_range1487
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1495 11 := rangeAll_append eigenWeights_range1495 eigenWeights_range1503
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1479 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1447 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1383 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1255 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
