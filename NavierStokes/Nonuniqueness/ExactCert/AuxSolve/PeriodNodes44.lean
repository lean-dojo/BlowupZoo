/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes32
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1408 to 1439 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1408 ≤ a ≤ 1439`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `32` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds44`: the stored words of the 32 nodes.
* `periodNodeOk_node1408` to `periodNodeOk_node1439`: one node each.
* `periodNodeOk_block44`: the 32 nodes together.

## Relations

The test is `periodNodeOk` of `ExactCert/AuxSolve/PeriodCheck.lean`. The stored words come from
a computation in floating point that is not trusted: a word that is wrong fails the test.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-solve-period.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The stored words of the nodes `1408` to `1439`: four words of 64 bits a node, a node a line. -/
def periodBounds44 : List ℕ := [
  0x0000000000000000, 0x0000000000076ead, 0x000000008de023ae, 0x00000000003ee8ba,
  0x0000000000000000, 0x0000000000080d32, 0x000000008b8456ab, 0x00000000003ee886,
  0x0000000000000000, 0x0000000000095696, 0x00000000893397bd, 0x00000000003ee855,
  0x0000000000000000, 0x00000000000a375c, 0x0000000086edb141, 0x00000000003ee826,
  0x0000000000000000, 0x000000000009f0df, 0x0000000084b266d3, 0x00000000003ee7f9,
  0x0000000000000000, 0x000000000008b62a, 0x0000000082817699, 0x00000000003ee7cc,
  0x0000000000000000, 0x00000000000780b2, 0x00000000805a9bfc, 0x00000000003ee7a0,
  0x0000000000000000, 0x00000000000742c2, 0x000000007e3d933a, 0x00000000003ee773,
  0x0000000000000000, 0x0000000000082269, 0x000000007c2a1ced, 0x00000000003ee746,
  0x0000000000000000, 0x0000000000095e69, 0x000000007a2000df, 0x00000000003ee71a,
  0x0000000000000000, 0x000000000009f0dc, 0x00000000781f0f6f, 0x00000000003ee6ee,
  0x0000000000000000, 0x0000000000096712, 0x000000007627215b, 0x00000000003ee6c4,
  0x0000000000000000, 0x0000000000083c7d, 0x00000000743815e6, 0x00000000003ee69c,
  0x0000000000000000, 0x0000000000076fe6, 0x000000007251cfd8, 0x00000000003ee676,
  0x0000000000000000, 0x000000000007adee, 0x0000000070743202, 0x00000000003ee653,
  0x0000000000000000, 0x000000000008c260, 0x000000006e9f1bf9, 0x00000000003ee632,
  0x0000000000000000, 0x000000000009c528, 0x000000006cd267d6, 0x00000000003ee613,
  0x0000000000000000, 0x000000000009db9c, 0x000000006b0de959, 0x00000000003ee5f5,
  0x0000000000000000, 0x000000000008ed12, 0x0000000069516eaa, 0x00000000003ee5d8,
  0x0000000000000000, 0x000000000007b62c, 0x00000000679cc285, 0x00000000003ee5bb,
  0x0000000000000000, 0x0000000000072ccf, 0x0000000065efaf44, 0x00000000003ee59e,
  0x0000000000000000, 0x000000000007b703, 0x00000000644a022c, 0x00000000003ee580,
  0x0000000000000000, 0x000000000008da5b, 0x0000000062ab8e2e, 0x00000000003ee562,
  0x0000000000000000, 0x000000000009a43f, 0x0000000061142d95, 0x00000000003ee545,
  0x0000000000000000, 0x00000000000972a9, 0x000000005f83c237, 0x00000000003ee528,
  0x0000000000000000, 0x000000000008770a, 0x000000005dfa3435, 0x00000000003ee50d,
  0x0000000000000000, 0x00000000000788f9, 0x000000005c776f80, 0x00000000003ee4f4,
  0x0000000000000000, 0x00000000000770bd, 0x000000005afb60c4, 0x00000000003ee4dc,
  0x0000000000000000, 0x000000000008414a, 0x000000005985f258, 0x00000000003ee4c6,
  0x0000000000000000, 0x0000000000094a3d, 0x00000000581709ee, 0x00000000003ee4b1,
  0x0000000000000000, 0x000000000009ab93, 0x0000000056ae876a, 0x00000000003ee49d,
  0x0000000000000000, 0x0000000000090f48, 0x00000000554c452f, 0x00000000003ee48a]

/-- The node `a = 1408` passes its test. -/
theorem periodNodeOk_node1408 : periodNodeOk periodBounds44 1408 = true := by
  cega

/-- The node `a = 1409` passes its test. -/
theorem periodNodeOk_node1409 : periodNodeOk periodBounds44 1409 = true := by
  cega

/-- The node `a = 1410` passes its test. -/
theorem periodNodeOk_node1410 : periodNodeOk periodBounds44 1410 = true := by
  cega

/-- The node `a = 1411` passes its test. -/
theorem periodNodeOk_node1411 : periodNodeOk periodBounds44 1411 = true := by
  cega

/-- The node `a = 1412` passes its test. -/
theorem periodNodeOk_node1412 : periodNodeOk periodBounds44 1412 = true := by
  cega

/-- The node `a = 1413` passes its test. -/
theorem periodNodeOk_node1413 : periodNodeOk periodBounds44 1413 = true := by
  cega

/-- The node `a = 1414` passes its test. -/
theorem periodNodeOk_node1414 : periodNodeOk periodBounds44 1414 = true := by
  cega

/-- The node `a = 1415` passes its test. -/
theorem periodNodeOk_node1415 : periodNodeOk periodBounds44 1415 = true := by
  cega

/-- The node `a = 1416` passes its test. -/
theorem periodNodeOk_node1416 : periodNodeOk periodBounds44 1416 = true := by
  cega

/-- The node `a = 1417` passes its test. -/
theorem periodNodeOk_node1417 : periodNodeOk periodBounds44 1417 = true := by
  cega

/-- The node `a = 1418` passes its test. -/
theorem periodNodeOk_node1418 : periodNodeOk periodBounds44 1418 = true := by
  cega

/-- The node `a = 1419` passes its test. -/
theorem periodNodeOk_node1419 : periodNodeOk periodBounds44 1419 = true := by
  cega

/-- The node `a = 1420` passes its test. -/
theorem periodNodeOk_node1420 : periodNodeOk periodBounds44 1420 = true := by
  cega

/-- The node `a = 1421` passes its test. -/
theorem periodNodeOk_node1421 : periodNodeOk periodBounds44 1421 = true := by
  cega

/-- The node `a = 1422` passes its test. -/
theorem periodNodeOk_node1422 : periodNodeOk periodBounds44 1422 = true := by
  cega

/-- The node `a = 1423` passes its test. -/
theorem periodNodeOk_node1423 : periodNodeOk periodBounds44 1423 = true := by
  cega

/-- The node `a = 1424` passes its test. -/
theorem periodNodeOk_node1424 : periodNodeOk periodBounds44 1424 = true := by
  cega

/-- The node `a = 1425` passes its test. -/
theorem periodNodeOk_node1425 : periodNodeOk periodBounds44 1425 = true := by
  cega

/-- The node `a = 1426` passes its test. -/
theorem periodNodeOk_node1426 : periodNodeOk periodBounds44 1426 = true := by
  cega

/-- The node `a = 1427` passes its test. -/
theorem periodNodeOk_node1427 : periodNodeOk periodBounds44 1427 = true := by
  cega

/-- The node `a = 1428` passes its test. -/
theorem periodNodeOk_node1428 : periodNodeOk periodBounds44 1428 = true := by
  cega

/-- The node `a = 1429` passes its test. -/
theorem periodNodeOk_node1429 : periodNodeOk periodBounds44 1429 = true := by
  cega

/-- The node `a = 1430` passes its test. -/
theorem periodNodeOk_node1430 : periodNodeOk periodBounds44 1430 = true := by
  cega

/-- The node `a = 1431` passes its test. -/
theorem periodNodeOk_node1431 : periodNodeOk periodBounds44 1431 = true := by
  cega

/-- The node `a = 1432` passes its test. -/
theorem periodNodeOk_node1432 : periodNodeOk periodBounds44 1432 = true := by
  cega

/-- The node `a = 1433` passes its test. -/
theorem periodNodeOk_node1433 : periodNodeOk periodBounds44 1433 = true := by
  cega

/-- The node `a = 1434` passes its test. -/
theorem periodNodeOk_node1434 : periodNodeOk periodBounds44 1434 = true := by
  cega

/-- The node `a = 1435` passes its test. -/
theorem periodNodeOk_node1435 : periodNodeOk periodBounds44 1435 = true := by
  cega

/-- The node `a = 1436` passes its test. -/
theorem periodNodeOk_node1436 : periodNodeOk periodBounds44 1436 = true := by
  cega

/-- The node `a = 1437` passes its test. -/
theorem periodNodeOk_node1437 : periodNodeOk periodBounds44 1437 = true := by
  cega

/-- The node `a = 1438` passes its test. -/
theorem periodNodeOk_node1438 : periodNodeOk periodBounds44 1438 = true := by
  cega

/-- The node `a = 1439` passes its test. -/
theorem periodNodeOk_node1439 : periodNodeOk periodBounds44 1439 = true := by
  cega

/-- The nodes `1408 ≤ a ≤ 1439` pass their tests. -/
theorem periodNodeOk_block44 (a : ℕ) (h₁ : 1408 ≤ a) (h₂ : a < 1440) :
    periodNodeOk periodBounds44 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1408, periodNodeOk_node1409, periodNodeOk_node1410, periodNodeOk_node1411,
    periodNodeOk_node1412, periodNodeOk_node1413, periodNodeOk_node1414, periodNodeOk_node1415,
    periodNodeOk_node1416, periodNodeOk_node1417, periodNodeOk_node1418, periodNodeOk_node1419,
    periodNodeOk_node1420, periodNodeOk_node1421, periodNodeOk_node1422, periodNodeOk_node1423,
    periodNodeOk_node1424, periodNodeOk_node1425, periodNodeOk_node1426, periodNodeOk_node1427,
    periodNodeOk_node1428, periodNodeOk_node1429, periodNodeOk_node1430, periodNodeOk_node1431,
    periodNodeOk_node1432, periodNodeOk_node1433, periodNodeOk_node1434, periodNodeOk_node1435,
    periodNodeOk_node1436, periodNodeOk_node1437, periodNodeOk_node1438, periodNodeOk_node1439]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
