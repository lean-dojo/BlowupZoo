/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes35
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1504 to 1535 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1504 ≤ a ≤ 1535`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `35` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds47`: the stored words of the 32 nodes.
* `periodNodeOk_node1504` to `periodNodeOk_node1535`: one node each.
* `periodNodeOk_block47`: the 32 nodes together.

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

/-- The stored words of the nodes `1504` to `1535`: four words of 64 bits a node, a node a line. -/
def periodBounds47 : List ℕ := [
  0x0000000000000000, 0x0000000000087e57, 0x000000001ecbec69, 0x00000000003ee246,
  0x0000000000000000, 0x0000000000086f37, 0x000000001e5369f3, 0x00000000003ee244,
  0x0000000000000000, 0x000000000007dd34, 0x000000001ddccdb1, 0x00000000003ee241,
  0x0000000000000000, 0x0000000000073d54, 0x000000001d6807da, 0x00000000003ee23f,
  0x0000000000000000, 0x00000000000710cf, 0x000000001cf508c5, 0x00000000003ee23d,
  0x0000000000000000, 0x0000000000077b08, 0x000000001c83c29c, 0x00000000003ee23b,
  0x0000000000000000, 0x0000000000082583, 0x000000001c142ab3, 0x00000000003ee238,
  0x0000000000000000, 0x00000000000887ba, 0x000000001ba63a30, 0x00000000003ee236,
  0x0000000000000000, 0x0000000000085692, 0x000000001b39ede3, 0x00000000003ee233,
  0x0000000000000000, 0x000000000007bfa5, 0x000000001acf4551, 0x00000000003ee231,
  0x0000000000000000, 0x00000000000740ed, 0x000000001a664142, 0x00000000003ee22f,
  0x0000000000000000, 0x0000000000073fb2, 0x0000000019fee208, 0x00000000003ee22d,
  0x0000000000000000, 0x000000000007b608, 0x00000000199925f4, 0x00000000003ee22b,
  0x0000000000000000, 0x0000000000083a2b, 0x0000000019350847, 0x00000000003ee229,
  0x0000000000000000, 0x000000000008580d, 0x0000000018d280db, 0x00000000003ee228,
  0x0000000000000000, 0x000000000007f20b, 0x0000000018718488, 0x00000000003ee226,
  0x0000000000000000, 0x0000000000075915, 0x0000000018120644, 0x00000000003ee225,
  0x0000000000000000, 0x0000000000070957, 0x0000000017b3f8a3, 0x00000000003ee223,
  0x0000000000000000, 0x00000000000743e4, 0x0000000017574f75, 0x00000000003ee222,
  0x0000000000000000, 0x000000000007d9cd, 0x0000000016fc0115, 0x00000000003ee220,
  0x0000000000000000, 0x0000000000085364, 0x0000000016a20739, 0x00000000003ee21f,
  0x0000000000000000, 0x000000000008521f, 0x0000000016495ef9, 0x00000000003ee21d,
  0x0000000000000000, 0x000000000007dc54, 0x0000000015f2082c, 0x00000000003ee21c,
  0x0000000000000000, 0x0000000000075552, 0x00000000159c042b, 0x00000000003ee21a,
  0x0000000000000000, 0x00000000000729f1, 0x000000001547544f, 0x00000000003ee219,
  0x0000000000000000, 0x000000000007775b, 0x0000000014f3f879, 0x00000000003ee217,
  0x0000000000000000, 0x000000000007f53f, 0x0000000014a1edfa, 0x00000000003ee216,
  0x0000000000000000, 0x00000000000833ff, 0x0000000014512f0a, 0x00000000003ee215,
  0x0000000000000000, 0x000000000007fa3c, 0x000000001401b301, 0x00000000003ee214,
  0x0000000000000000, 0x0000000000077445, 0x0000000013b36f27, 0x00000000003ee213,
  0x0000000000000000, 0x0000000000070ef3, 0x0000000013665803, 0x00000000003ee213,
  0x0000000000000000, 0x0000000000071da2, 0x00000000131a62ce, 0x00000000003ee212]

/-- The node `a = 1504` passes its test. -/
theorem periodNodeOk_node1504 : periodNodeOk periodBounds47 1504 = true := by
  cega

/-- The node `a = 1505` passes its test. -/
theorem periodNodeOk_node1505 : periodNodeOk periodBounds47 1505 = true := by
  cega

/-- The node `a = 1506` passes its test. -/
theorem periodNodeOk_node1506 : periodNodeOk periodBounds47 1506 = true := by
  cega

/-- The node `a = 1507` passes its test. -/
theorem periodNodeOk_node1507 : periodNodeOk periodBounds47 1507 = true := by
  cega

/-- The node `a = 1508` passes its test. -/
theorem periodNodeOk_node1508 : periodNodeOk periodBounds47 1508 = true := by
  cega

/-- The node `a = 1509` passes its test. -/
theorem periodNodeOk_node1509 : periodNodeOk periodBounds47 1509 = true := by
  cega

/-- The node `a = 1510` passes its test. -/
theorem periodNodeOk_node1510 : periodNodeOk periodBounds47 1510 = true := by
  cega

/-- The node `a = 1511` passes its test. -/
theorem periodNodeOk_node1511 : periodNodeOk periodBounds47 1511 = true := by
  cega

/-- The node `a = 1512` passes its test. -/
theorem periodNodeOk_node1512 : periodNodeOk periodBounds47 1512 = true := by
  cega

/-- The node `a = 1513` passes its test. -/
theorem periodNodeOk_node1513 : periodNodeOk periodBounds47 1513 = true := by
  cega

/-- The node `a = 1514` passes its test. -/
theorem periodNodeOk_node1514 : periodNodeOk periodBounds47 1514 = true := by
  cega

/-- The node `a = 1515` passes its test. -/
theorem periodNodeOk_node1515 : periodNodeOk periodBounds47 1515 = true := by
  cega

/-- The node `a = 1516` passes its test. -/
theorem periodNodeOk_node1516 : periodNodeOk periodBounds47 1516 = true := by
  cega

/-- The node `a = 1517` passes its test. -/
theorem periodNodeOk_node1517 : periodNodeOk periodBounds47 1517 = true := by
  cega

/-- The node `a = 1518` passes its test. -/
theorem periodNodeOk_node1518 : periodNodeOk periodBounds47 1518 = true := by
  cega

/-- The node `a = 1519` passes its test. -/
theorem periodNodeOk_node1519 : periodNodeOk periodBounds47 1519 = true := by
  cega

/-- The node `a = 1520` passes its test. -/
theorem periodNodeOk_node1520 : periodNodeOk periodBounds47 1520 = true := by
  cega

/-- The node `a = 1521` passes its test. -/
theorem periodNodeOk_node1521 : periodNodeOk periodBounds47 1521 = true := by
  cega

/-- The node `a = 1522` passes its test. -/
theorem periodNodeOk_node1522 : periodNodeOk periodBounds47 1522 = true := by
  cega

/-- The node `a = 1523` passes its test. -/
theorem periodNodeOk_node1523 : periodNodeOk periodBounds47 1523 = true := by
  cega

/-- The node `a = 1524` passes its test. -/
theorem periodNodeOk_node1524 : periodNodeOk periodBounds47 1524 = true := by
  cega

/-- The node `a = 1525` passes its test. -/
theorem periodNodeOk_node1525 : periodNodeOk periodBounds47 1525 = true := by
  cega

/-- The node `a = 1526` passes its test. -/
theorem periodNodeOk_node1526 : periodNodeOk periodBounds47 1526 = true := by
  cega

/-- The node `a = 1527` passes its test. -/
theorem periodNodeOk_node1527 : periodNodeOk periodBounds47 1527 = true := by
  cega

/-- The node `a = 1528` passes its test. -/
theorem periodNodeOk_node1528 : periodNodeOk periodBounds47 1528 = true := by
  cega

/-- The node `a = 1529` passes its test. -/
theorem periodNodeOk_node1529 : periodNodeOk periodBounds47 1529 = true := by
  cega

/-- The node `a = 1530` passes its test. -/
theorem periodNodeOk_node1530 : periodNodeOk periodBounds47 1530 = true := by
  cega

/-- The node `a = 1531` passes its test. -/
theorem periodNodeOk_node1531 : periodNodeOk periodBounds47 1531 = true := by
  cega

/-- The node `a = 1532` passes its test. -/
theorem periodNodeOk_node1532 : periodNodeOk periodBounds47 1532 = true := by
  cega

/-- The node `a = 1533` passes its test. -/
theorem periodNodeOk_node1533 : periodNodeOk periodBounds47 1533 = true := by
  cega

/-- The node `a = 1534` passes its test. -/
theorem periodNodeOk_node1534 : periodNodeOk periodBounds47 1534 = true := by
  cega

/-- The node `a = 1535` passes its test. -/
theorem periodNodeOk_node1535 : periodNodeOk periodBounds47 1535 = true := by
  cega

/-- The nodes `1504 ≤ a ≤ 1535` pass their tests. -/
theorem periodNodeOk_block47 (a : ℕ) (h₁ : 1504 ≤ a) (h₂ : a < 1536) :
    periodNodeOk periodBounds47 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1504, periodNodeOk_node1505, periodNodeOk_node1506, periodNodeOk_node1507,
    periodNodeOk_node1508, periodNodeOk_node1509, periodNodeOk_node1510, periodNodeOk_node1511,
    periodNodeOk_node1512, periodNodeOk_node1513, periodNodeOk_node1514, periodNodeOk_node1515,
    periodNodeOk_node1516, periodNodeOk_node1517, periodNodeOk_node1518, periodNodeOk_node1519,
    periodNodeOk_node1520, periodNodeOk_node1521, periodNodeOk_node1522, periodNodeOk_node1523,
    periodNodeOk_node1524, periodNodeOk_node1525, periodNodeOk_node1526, periodNodeOk_node1527,
    periodNodeOk_node1528, periodNodeOk_node1529, periodNodeOk_node1530, periodNodeOk_node1531,
    periodNodeOk_node1532, periodNodeOk_node1533, periodNodeOk_node1534, periodNodeOk_node1535]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
