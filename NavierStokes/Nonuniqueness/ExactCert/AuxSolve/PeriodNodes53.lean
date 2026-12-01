/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes41
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1696 to 1727 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1696 ≤ a ≤ 1727`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `41` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds53`: the stored words of the 32 nodes.
* `periodNodeOk_node1696` to `periodNodeOk_node1727`: one node each.
* `periodNodeOk_block53`: the 32 nodes together.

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

/-- The stored words of the nodes `1696` to `1727`: four words of 64 bits a node, a node a line. -/
def periodBounds53 : List ℕ := [
  0x0000000000000000, 0x000000000007101e, 0x000000000168c898, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000073535, 0x000000000162cb93, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000074428, 0x00000000015ce6a5, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000733ab, 0x0000000001571ac4, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071029, 0x0000000001516922, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f184, 0x00000000014bd2d1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e888, 0x0000000001465871, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f31d, 0x000000000140f9ff, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070036, 0x00000000013bb6c1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ffa0, 0x0000000001368d5b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f037, 0x0000000001317c0d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e0d2, 0x00000000012c8100, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e35d, 0x0000000001279a98, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fcf9, 0x000000000122c7bd, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007205d, 0x00000000011e07fb, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000073724, 0x0000000001195b8b, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000732a0, 0x000000000114c32c, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000716b1, 0x0000000001103fe6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f642, 0x00000000010bd2ba, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e471, 0x0000000001077c5d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e69c, 0x0000000001033cfa, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f21f, 0x0000000000ff1421, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f70e, 0x0000000000fb00cc, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ee81, 0x0000000000f7018c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e08c, 0x0000000000f314c9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dd1c, 0x0000000000ef390a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006edd6, 0x0000000000eb6d38, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070ccb, 0x0000000000e7b0c6, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000727bc, 0x0000000000e403bf, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072d81, 0x0000000000e066af, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071acc, 0x0000000000dcda72, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fc41, 0x0000000000d95ff2, 0x00000000003ee1f4]

/-- The node `a = 1696` passes its test. -/
theorem periodNodeOk_node1696 : periodNodeOk periodBounds53 1696 = true := by
  cega

/-- The node `a = 1697` passes its test. -/
theorem periodNodeOk_node1697 : periodNodeOk periodBounds53 1697 = true := by
  cega

/-- The node `a = 1698` passes its test. -/
theorem periodNodeOk_node1698 : periodNodeOk periodBounds53 1698 = true := by
  cega

/-- The node `a = 1699` passes its test. -/
theorem periodNodeOk_node1699 : periodNodeOk periodBounds53 1699 = true := by
  cega

/-- The node `a = 1700` passes its test. -/
theorem periodNodeOk_node1700 : periodNodeOk periodBounds53 1700 = true := by
  cega

/-- The node `a = 1701` passes its test. -/
theorem periodNodeOk_node1701 : periodNodeOk periodBounds53 1701 = true := by
  cega

/-- The node `a = 1702` passes its test. -/
theorem periodNodeOk_node1702 : periodNodeOk periodBounds53 1702 = true := by
  cega

/-- The node `a = 1703` passes its test. -/
theorem periodNodeOk_node1703 : periodNodeOk periodBounds53 1703 = true := by
  cega

/-- The node `a = 1704` passes its test. -/
theorem periodNodeOk_node1704 : periodNodeOk periodBounds53 1704 = true := by
  cega

/-- The node `a = 1705` passes its test. -/
theorem periodNodeOk_node1705 : periodNodeOk periodBounds53 1705 = true := by
  cega

/-- The node `a = 1706` passes its test. -/
theorem periodNodeOk_node1706 : periodNodeOk periodBounds53 1706 = true := by
  cega

/-- The node `a = 1707` passes its test. -/
theorem periodNodeOk_node1707 : periodNodeOk periodBounds53 1707 = true := by
  cega

/-- The node `a = 1708` passes its test. -/
theorem periodNodeOk_node1708 : periodNodeOk periodBounds53 1708 = true := by
  cega

/-- The node `a = 1709` passes its test. -/
theorem periodNodeOk_node1709 : periodNodeOk periodBounds53 1709 = true := by
  cega

/-- The node `a = 1710` passes its test. -/
theorem periodNodeOk_node1710 : periodNodeOk periodBounds53 1710 = true := by
  cega

/-- The node `a = 1711` passes its test. -/
theorem periodNodeOk_node1711 : periodNodeOk periodBounds53 1711 = true := by
  cega

/-- The node `a = 1712` passes its test. -/
theorem periodNodeOk_node1712 : periodNodeOk periodBounds53 1712 = true := by
  cega

/-- The node `a = 1713` passes its test. -/
theorem periodNodeOk_node1713 : periodNodeOk periodBounds53 1713 = true := by
  cega

/-- The node `a = 1714` passes its test. -/
theorem periodNodeOk_node1714 : periodNodeOk periodBounds53 1714 = true := by
  cega

/-- The node `a = 1715` passes its test. -/
theorem periodNodeOk_node1715 : periodNodeOk periodBounds53 1715 = true := by
  cega

/-- The node `a = 1716` passes its test. -/
theorem periodNodeOk_node1716 : periodNodeOk periodBounds53 1716 = true := by
  cega

/-- The node `a = 1717` passes its test. -/
theorem periodNodeOk_node1717 : periodNodeOk periodBounds53 1717 = true := by
  cega

/-- The node `a = 1718` passes its test. -/
theorem periodNodeOk_node1718 : periodNodeOk periodBounds53 1718 = true := by
  cega

/-- The node `a = 1719` passes its test. -/
theorem periodNodeOk_node1719 : periodNodeOk periodBounds53 1719 = true := by
  cega

/-- The node `a = 1720` passes its test. -/
theorem periodNodeOk_node1720 : periodNodeOk periodBounds53 1720 = true := by
  cega

/-- The node `a = 1721` passes its test. -/
theorem periodNodeOk_node1721 : periodNodeOk periodBounds53 1721 = true := by
  cega

/-- The node `a = 1722` passes its test. -/
theorem periodNodeOk_node1722 : periodNodeOk periodBounds53 1722 = true := by
  cega

/-- The node `a = 1723` passes its test. -/
theorem periodNodeOk_node1723 : periodNodeOk periodBounds53 1723 = true := by
  cega

/-- The node `a = 1724` passes its test. -/
theorem periodNodeOk_node1724 : periodNodeOk periodBounds53 1724 = true := by
  cega

/-- The node `a = 1725` passes its test. -/
theorem periodNodeOk_node1725 : periodNodeOk periodBounds53 1725 = true := by
  cega

/-- The node `a = 1726` passes its test. -/
theorem periodNodeOk_node1726 : periodNodeOk periodBounds53 1726 = true := by
  cega

/-- The node `a = 1727` passes its test. -/
theorem periodNodeOk_node1727 : periodNodeOk periodBounds53 1727 = true := by
  cega

/-- The nodes `1696 ≤ a ≤ 1727` pass their tests. -/
theorem periodNodeOk_block53 (a : ℕ) (h₁ : 1696 ≤ a) (h₂ : a < 1728) :
    periodNodeOk periodBounds53 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1696, periodNodeOk_node1697, periodNodeOk_node1698, periodNodeOk_node1699,
    periodNodeOk_node1700, periodNodeOk_node1701, periodNodeOk_node1702, periodNodeOk_node1703,
    periodNodeOk_node1704, periodNodeOk_node1705, periodNodeOk_node1706, periodNodeOk_node1707,
    periodNodeOk_node1708, periodNodeOk_node1709, periodNodeOk_node1710, periodNodeOk_node1711,
    periodNodeOk_node1712, periodNodeOk_node1713, periodNodeOk_node1714, periodNodeOk_node1715,
    periodNodeOk_node1716, periodNodeOk_node1717, periodNodeOk_node1718, periodNodeOk_node1719,
    periodNodeOk_node1720, periodNodeOk_node1721, periodNodeOk_node1722, periodNodeOk_node1723,
    periodNodeOk_node1724, periodNodeOk_node1725, periodNodeOk_node1726, periodNodeOk_node1727]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
