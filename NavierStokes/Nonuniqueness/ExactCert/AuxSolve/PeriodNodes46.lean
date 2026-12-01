/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes34
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1472 to 1503 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1472 ≤ a ≤ 1503`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `34` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds46`: the stored words of the 32 nodes.
* `periodNodeOk_node1472` to `periodNodeOk_node1503`: one node each.
* `periodNodeOk_block46`: the 32 nodes together.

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

/-- The stored words of the nodes `1472` to `1503`: four words of 64 bits a node, a node a line. -/
def periodBounds46 : List ℕ := [
  0x0000000000000000, 0x000000000008d267, 0x0000000032941f1f, 0x00000000003ee2dc,
  0x0000000000000000, 0x0000000000080cc0, 0x0000000031cb4064, 0x00000000003ee2d4,
  0x0000000000000000, 0x0000000000075e98, 0x0000000031059f18, 0x00000000003ee2cc,
  0x0000000000000000, 0x0000000000075758, 0x000000003043369c, 0x00000000003ee2c5,
  0x0000000000000000, 0x000000000007f869, 0x000000002f84000c, 0x00000000003ee2be,
  0x0000000000000000, 0x000000000008b63a, 0x000000002ec7f0a8, 0x00000000003ee2b9,
  0x0000000000000000, 0x000000000008edac, 0x000000002e0ef92a, 0x00000000003ee2b3,
  0x0000000000000000, 0x0000000000086b8f, 0x000000002d590632, 0x00000000003ee2ae,
  0x0000000000000000, 0x0000000000079662, 0x000000002ca60199, 0x00000000003ee2a9,
  0x0000000000000000, 0x0000000000071917, 0x000000002bf5d474, 0x00000000003ee2a3,
  0x0000000000000000, 0x0000000000075685, 0x000000002b486942, 0x00000000003ee29e,
  0x0000000000000000, 0x0000000000081989, 0x000000002a9dadd1, 0x00000000003ee298,
  0x0000000000000000, 0x000000000008c281, 0x0000000029f59474, 0x00000000003ee293,
  0x0000000000000000, 0x000000000008caf9, 0x000000002950143e, 0x00000000003ee28d,
  0x0000000000000000, 0x0000000000083260, 0x0000000028ad284b, 0x00000000003ee287,
  0x0000000000000000, 0x0000000000077b2b, 0x00000000280cce29, 0x00000000003ee282,
  0x0000000000000000, 0x0000000000073cb6, 0x00000000276f03d9, 0x00000000003ee27d,
  0x0000000000000000, 0x000000000007a636, 0x0000000026d3c5c3, 0x00000000003ee279,
  0x0000000000000000, 0x00000000000859a8, 0x00000000263b0d19, 0x00000000003ee275,
  0x0000000000000000, 0x000000000008bbe7, 0x0000000025a4cf02, 0x00000000003ee271,
  0x0000000000000000, 0x000000000008761c, 0x000000002510fcaf, 0x00000000003ee26e,
  0x0000000000000000, 0x000000000007bd54, 0x00000000247f8462, 0x00000000003ee26b,
  0x0000000000000000, 0x0000000000072602, 0x0000000023f05316, 0x00000000003ee267,
  0x0000000000000000, 0x0000000000072979, 0x0000000023635677, 0x00000000003ee264,
  0x0000000000000000, 0x000000000007c2f0, 0x0000000022d87ebe, 0x00000000003ee260,
  0x0000000000000000, 0x00000000000874e4, 0x00000000224fbff0, 0x00000000003ee25c,
  0x0000000000000000, 0x000000000008b0f9, 0x0000000021c91263, 0x00000000003ee259,
  0x0000000000000000, 0x0000000000084bc0, 0x0000000021447247, 0x00000000003ee255,
  0x0000000000000000, 0x0000000000079d8a, 0x0000000020c1de70, 0x00000000003ee251,
  0x0000000000000000, 0x00000000000736e3, 0x0000000020415697, 0x00000000003ee24e,
  0x0000000000000000, 0x00000000000768a1, 0x000000001fc2d977, 0x00000000003ee24b,
  0x0000000000000000, 0x00000000000802b2, 0x000000001f466335, 0x00000000003ee248]

/-- The node `a = 1472` passes its test. -/
theorem periodNodeOk_node1472 : periodNodeOk periodBounds46 1472 = true := by
  cega

/-- The node `a = 1473` passes its test. -/
theorem periodNodeOk_node1473 : periodNodeOk periodBounds46 1473 = true := by
  cega

/-- The node `a = 1474` passes its test. -/
theorem periodNodeOk_node1474 : periodNodeOk periodBounds46 1474 = true := by
  cega

/-- The node `a = 1475` passes its test. -/
theorem periodNodeOk_node1475 : periodNodeOk periodBounds46 1475 = true := by
  cega

/-- The node `a = 1476` passes its test. -/
theorem periodNodeOk_node1476 : periodNodeOk periodBounds46 1476 = true := by
  cega

/-- The node `a = 1477` passes its test. -/
theorem periodNodeOk_node1477 : periodNodeOk periodBounds46 1477 = true := by
  cega

/-- The node `a = 1478` passes its test. -/
theorem periodNodeOk_node1478 : periodNodeOk periodBounds46 1478 = true := by
  cega

/-- The node `a = 1479` passes its test. -/
theorem periodNodeOk_node1479 : periodNodeOk periodBounds46 1479 = true := by
  cega

/-- The node `a = 1480` passes its test. -/
theorem periodNodeOk_node1480 : periodNodeOk periodBounds46 1480 = true := by
  cega

/-- The node `a = 1481` passes its test. -/
theorem periodNodeOk_node1481 : periodNodeOk periodBounds46 1481 = true := by
  cega

/-- The node `a = 1482` passes its test. -/
theorem periodNodeOk_node1482 : periodNodeOk periodBounds46 1482 = true := by
  cega

/-- The node `a = 1483` passes its test. -/
theorem periodNodeOk_node1483 : periodNodeOk periodBounds46 1483 = true := by
  cega

/-- The node `a = 1484` passes its test. -/
theorem periodNodeOk_node1484 : periodNodeOk periodBounds46 1484 = true := by
  cega

/-- The node `a = 1485` passes its test. -/
theorem periodNodeOk_node1485 : periodNodeOk periodBounds46 1485 = true := by
  cega

/-- The node `a = 1486` passes its test. -/
theorem periodNodeOk_node1486 : periodNodeOk periodBounds46 1486 = true := by
  cega

/-- The node `a = 1487` passes its test. -/
theorem periodNodeOk_node1487 : periodNodeOk periodBounds46 1487 = true := by
  cega

/-- The node `a = 1488` passes its test. -/
theorem periodNodeOk_node1488 : periodNodeOk periodBounds46 1488 = true := by
  cega

/-- The node `a = 1489` passes its test. -/
theorem periodNodeOk_node1489 : periodNodeOk periodBounds46 1489 = true := by
  cega

/-- The node `a = 1490` passes its test. -/
theorem periodNodeOk_node1490 : periodNodeOk periodBounds46 1490 = true := by
  cega

/-- The node `a = 1491` passes its test. -/
theorem periodNodeOk_node1491 : periodNodeOk periodBounds46 1491 = true := by
  cega

/-- The node `a = 1492` passes its test. -/
theorem periodNodeOk_node1492 : periodNodeOk periodBounds46 1492 = true := by
  cega

/-- The node `a = 1493` passes its test. -/
theorem periodNodeOk_node1493 : periodNodeOk periodBounds46 1493 = true := by
  cega

/-- The node `a = 1494` passes its test. -/
theorem periodNodeOk_node1494 : periodNodeOk periodBounds46 1494 = true := by
  cega

/-- The node `a = 1495` passes its test. -/
theorem periodNodeOk_node1495 : periodNodeOk periodBounds46 1495 = true := by
  cega

/-- The node `a = 1496` passes its test. -/
theorem periodNodeOk_node1496 : periodNodeOk periodBounds46 1496 = true := by
  cega

/-- The node `a = 1497` passes its test. -/
theorem periodNodeOk_node1497 : periodNodeOk periodBounds46 1497 = true := by
  cega

/-- The node `a = 1498` passes its test. -/
theorem periodNodeOk_node1498 : periodNodeOk periodBounds46 1498 = true := by
  cega

/-- The node `a = 1499` passes its test. -/
theorem periodNodeOk_node1499 : periodNodeOk periodBounds46 1499 = true := by
  cega

/-- The node `a = 1500` passes its test. -/
theorem periodNodeOk_node1500 : periodNodeOk periodBounds46 1500 = true := by
  cega

/-- The node `a = 1501` passes its test. -/
theorem periodNodeOk_node1501 : periodNodeOk periodBounds46 1501 = true := by
  cega

/-- The node `a = 1502` passes its test. -/
theorem periodNodeOk_node1502 : periodNodeOk periodBounds46 1502 = true := by
  cega

/-- The node `a = 1503` passes its test. -/
theorem periodNodeOk_node1503 : periodNodeOk periodBounds46 1503 = true := by
  cega

/-- The nodes `1472 ≤ a ≤ 1503` pass their tests. -/
theorem periodNodeOk_block46 (a : ℕ) (h₁ : 1472 ≤ a) (h₂ : a < 1504) :
    periodNodeOk periodBounds46 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1472, periodNodeOk_node1473, periodNodeOk_node1474, periodNodeOk_node1475,
    periodNodeOk_node1476, periodNodeOk_node1477, periodNodeOk_node1478, periodNodeOk_node1479,
    periodNodeOk_node1480, periodNodeOk_node1481, periodNodeOk_node1482, periodNodeOk_node1483,
    periodNodeOk_node1484, periodNodeOk_node1485, periodNodeOk_node1486, periodNodeOk_node1487,
    periodNodeOk_node1488, periodNodeOk_node1489, periodNodeOk_node1490, periodNodeOk_node1491,
    periodNodeOk_node1492, periodNodeOk_node1493, periodNodeOk_node1494, periodNodeOk_node1495,
    periodNodeOk_node1496, periodNodeOk_node1497, periodNodeOk_node1498, periodNodeOk_node1499,
    periodNodeOk_node1500, periodNodeOk_node1501, periodNodeOk_node1502, periodNodeOk_node1503]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
