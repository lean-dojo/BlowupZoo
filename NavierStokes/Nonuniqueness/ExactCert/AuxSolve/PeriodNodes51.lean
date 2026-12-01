/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes39
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1632 to 1663 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1632 ≤ a ≤ 1663`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `39` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds51`: the stored words of the 32 nodes.
* `periodNodeOk_node1632` to `periodNodeOk_node1663`: one node each.
* `periodNodeOk_block51`: the 32 nodes together.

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

/-- The stored words of the nodes `1632` to `1663`: four words of 64 bits a node, a node a line. -/
def periodBounds51 : List ℕ := [
  0x0000000000000000, 0x0000000000077afe, 0x00000000041afebc, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000007410d, 0x000000000409cd1e, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070d0b, 0x0000000003f8e1cc, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070283, 0x0000000003e83e36, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072099, 0x0000000003d7e2c8, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000074530, 0x0000000003c7cea3, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000074b28, 0x0000000003b7ff9d, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072a18, 0x0000000003a87289, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fd5c, 0x00000000039923be, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ed04, 0x00000000038a0fab, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070c13, 0x00000000037b3372, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000747ec, 0x00000000036c8d51, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000077668, 0x00000000035e1cce, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000776e9, 0x00000000034fe29d, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000074b77, 0x000000000341e041, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000715ed, 0x000000000334178b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fc25, 0x00000000032689ff, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070a43, 0x0000000003193859, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072b05, 0x00000000030c2239, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000073b92, 0x0000000002ff4611, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000729b0, 0x0000000002f2a157, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007033c, 0x0000000002e630e8, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ea6a, 0x0000000002d9f194, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f8d9, 0x0000000002cde0a2, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007298c, 0x0000000002c1fc41, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000075bcb, 0x0000000002b643be, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000076c86, 0x0000000002aab77d, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000075176, 0x00000000029f58b9, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072041, 0x0000000002942914, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fc5b, 0x0000000002892a12, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fae2, 0x00000000027e5ca2, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071358, 0x000000000273c0c7, 0x00000000003ee1f4]

/-- The node `a = 1632` passes its test. -/
theorem periodNodeOk_node1632 : periodNodeOk periodBounds51 1632 = true := by
  cega

/-- The node `a = 1633` passes its test. -/
theorem periodNodeOk_node1633 : periodNodeOk periodBounds51 1633 = true := by
  cega

/-- The node `a = 1634` passes its test. -/
theorem periodNodeOk_node1634 : periodNodeOk periodBounds51 1634 = true := by
  cega

/-- The node `a = 1635` passes its test. -/
theorem periodNodeOk_node1635 : periodNodeOk periodBounds51 1635 = true := by
  cega

/-- The node `a = 1636` passes its test. -/
theorem periodNodeOk_node1636 : periodNodeOk periodBounds51 1636 = true := by
  cega

/-- The node `a = 1637` passes its test. -/
theorem periodNodeOk_node1637 : periodNodeOk periodBounds51 1637 = true := by
  cega

/-- The node `a = 1638` passes its test. -/
theorem periodNodeOk_node1638 : periodNodeOk periodBounds51 1638 = true := by
  cega

/-- The node `a = 1639` passes its test. -/
theorem periodNodeOk_node1639 : periodNodeOk periodBounds51 1639 = true := by
  cega

/-- The node `a = 1640` passes its test. -/
theorem periodNodeOk_node1640 : periodNodeOk periodBounds51 1640 = true := by
  cega

/-- The node `a = 1641` passes its test. -/
theorem periodNodeOk_node1641 : periodNodeOk periodBounds51 1641 = true := by
  cega

/-- The node `a = 1642` passes its test. -/
theorem periodNodeOk_node1642 : periodNodeOk periodBounds51 1642 = true := by
  cega

/-- The node `a = 1643` passes its test. -/
theorem periodNodeOk_node1643 : periodNodeOk periodBounds51 1643 = true := by
  cega

/-- The node `a = 1644` passes its test. -/
theorem periodNodeOk_node1644 : periodNodeOk periodBounds51 1644 = true := by
  cega

/-- The node `a = 1645` passes its test. -/
theorem periodNodeOk_node1645 : periodNodeOk periodBounds51 1645 = true := by
  cega

/-- The node `a = 1646` passes its test. -/
theorem periodNodeOk_node1646 : periodNodeOk periodBounds51 1646 = true := by
  cega

/-- The node `a = 1647` passes its test. -/
theorem periodNodeOk_node1647 : periodNodeOk periodBounds51 1647 = true := by
  cega

/-- The node `a = 1648` passes its test. -/
theorem periodNodeOk_node1648 : periodNodeOk periodBounds51 1648 = true := by
  cega

/-- The node `a = 1649` passes its test. -/
theorem periodNodeOk_node1649 : periodNodeOk periodBounds51 1649 = true := by
  cega

/-- The node `a = 1650` passes its test. -/
theorem periodNodeOk_node1650 : periodNodeOk periodBounds51 1650 = true := by
  cega

/-- The node `a = 1651` passes its test. -/
theorem periodNodeOk_node1651 : periodNodeOk periodBounds51 1651 = true := by
  cega

/-- The node `a = 1652` passes its test. -/
theorem periodNodeOk_node1652 : periodNodeOk periodBounds51 1652 = true := by
  cega

/-- The node `a = 1653` passes its test. -/
theorem periodNodeOk_node1653 : periodNodeOk periodBounds51 1653 = true := by
  cega

/-- The node `a = 1654` passes its test. -/
theorem periodNodeOk_node1654 : periodNodeOk periodBounds51 1654 = true := by
  cega

/-- The node `a = 1655` passes its test. -/
theorem periodNodeOk_node1655 : periodNodeOk periodBounds51 1655 = true := by
  cega

/-- The node `a = 1656` passes its test. -/
theorem periodNodeOk_node1656 : periodNodeOk periodBounds51 1656 = true := by
  cega

/-- The node `a = 1657` passes its test. -/
theorem periodNodeOk_node1657 : periodNodeOk periodBounds51 1657 = true := by
  cega

/-- The node `a = 1658` passes its test. -/
theorem periodNodeOk_node1658 : periodNodeOk periodBounds51 1658 = true := by
  cega

/-- The node `a = 1659` passes its test. -/
theorem periodNodeOk_node1659 : periodNodeOk periodBounds51 1659 = true := by
  cega

/-- The node `a = 1660` passes its test. -/
theorem periodNodeOk_node1660 : periodNodeOk periodBounds51 1660 = true := by
  cega

/-- The node `a = 1661` passes its test. -/
theorem periodNodeOk_node1661 : periodNodeOk periodBounds51 1661 = true := by
  cega

/-- The node `a = 1662` passes its test. -/
theorem periodNodeOk_node1662 : periodNodeOk periodBounds51 1662 = true := by
  cega

/-- The node `a = 1663` passes its test. -/
theorem periodNodeOk_node1663 : periodNodeOk periodBounds51 1663 = true := by
  cega

/-- The nodes `1632 ≤ a ≤ 1663` pass their tests. -/
theorem periodNodeOk_block51 (a : ℕ) (h₁ : 1632 ≤ a) (h₂ : a < 1664) :
    periodNodeOk periodBounds51 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1632, periodNodeOk_node1633, periodNodeOk_node1634, periodNodeOk_node1635,
    periodNodeOk_node1636, periodNodeOk_node1637, periodNodeOk_node1638, periodNodeOk_node1639,
    periodNodeOk_node1640, periodNodeOk_node1641, periodNodeOk_node1642, periodNodeOk_node1643,
    periodNodeOk_node1644, periodNodeOk_node1645, periodNodeOk_node1646, periodNodeOk_node1647,
    periodNodeOk_node1648, periodNodeOk_node1649, periodNodeOk_node1650, periodNodeOk_node1651,
    periodNodeOk_node1652, periodNodeOk_node1653, periodNodeOk_node1654, periodNodeOk_node1655,
    periodNodeOk_node1656, periodNodeOk_node1657, periodNodeOk_node1658, periodNodeOk_node1659,
    periodNodeOk_node1660, periodNodeOk_node1661, periodNodeOk_node1662, periodNodeOk_node1663]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
