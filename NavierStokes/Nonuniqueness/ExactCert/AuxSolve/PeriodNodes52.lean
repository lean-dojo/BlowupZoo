/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes40
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1664 to 1695 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1664 ≤ a ≤ 1695`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `40` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds52`: the stored words of the 32 nodes.
* `periodNodeOk_node1664` to `periodNodeOk_node1695`: one node each.
* `periodNodeOk_block52`: the 32 nodes together.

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

/-- The stored words of the nodes `1664` to `1695`: four words of 64 bits a node, a node a line. -/
def periodBounds52 : List ℕ := [
  0x0000000000000000, 0x00000000000728fc, 0x0000000002695578, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072449, 0x00000000025f18b8, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070729, 0x00000000025507e7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006eb49, 0x00000000024b2032, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ec4c, 0x0000000002415f12, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071016, 0x000000000237c2b3, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000740bb, 0x00000000022e4a33, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000075d0a, 0x000000000224f5b4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007522c, 0x00000000021bc625, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000729b5, 0x000000000212bcf4, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070125, 0x000000000209db93, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f24f, 0x000000000201230e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ffe4, 0x0000000001f893b2, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071590, 0x0000000001f02ce1, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071ac5, 0x0000000001e7ed1c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007081a, 0x0000000001dfd23a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006eda0, 0x0000000001d7d9c8, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e523, 0x0000000001d00174, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fc02, 0x0000000001c84773, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000726fb, 0x0000000001c0aac6, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000749f8, 0x0000000001b92b50, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000074d81, 0x0000000001b1c9bf, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000073088, 0x0000000001aa8744, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007086b, 0x0000000001a36535, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006efa9, 0x00000000019c64a9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f18f, 0x0000000001958620, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007031d, 0x00000000018ec953, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070e42, 0x0000000001882d2e, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070587, 0x000000000181aff4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006efaf, 0x00000000017b4f8d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e1da, 0x00000000017509e6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ed52, 0x00000000016edd45, 0x00000000003ee1f4]

/-- The node `a = 1664` passes its test. -/
theorem periodNodeOk_node1664 : periodNodeOk periodBounds52 1664 = true := by
  cega

/-- The node `a = 1665` passes its test. -/
theorem periodNodeOk_node1665 : periodNodeOk periodBounds52 1665 = true := by
  cega

/-- The node `a = 1666` passes its test. -/
theorem periodNodeOk_node1666 : periodNodeOk periodBounds52 1666 = true := by
  cega

/-- The node `a = 1667` passes its test. -/
theorem periodNodeOk_node1667 : periodNodeOk periodBounds52 1667 = true := by
  cega

/-- The node `a = 1668` passes its test. -/
theorem periodNodeOk_node1668 : periodNodeOk periodBounds52 1668 = true := by
  cega

/-- The node `a = 1669` passes its test. -/
theorem periodNodeOk_node1669 : periodNodeOk periodBounds52 1669 = true := by
  cega

/-- The node `a = 1670` passes its test. -/
theorem periodNodeOk_node1670 : periodNodeOk periodBounds52 1670 = true := by
  cega

/-- The node `a = 1671` passes its test. -/
theorem periodNodeOk_node1671 : periodNodeOk periodBounds52 1671 = true := by
  cega

/-- The node `a = 1672` passes its test. -/
theorem periodNodeOk_node1672 : periodNodeOk periodBounds52 1672 = true := by
  cega

/-- The node `a = 1673` passes its test. -/
theorem periodNodeOk_node1673 : periodNodeOk periodBounds52 1673 = true := by
  cega

/-- The node `a = 1674` passes its test. -/
theorem periodNodeOk_node1674 : periodNodeOk periodBounds52 1674 = true := by
  cega

/-- The node `a = 1675` passes its test. -/
theorem periodNodeOk_node1675 : periodNodeOk periodBounds52 1675 = true := by
  cega

/-- The node `a = 1676` passes its test. -/
theorem periodNodeOk_node1676 : periodNodeOk periodBounds52 1676 = true := by
  cega

/-- The node `a = 1677` passes its test. -/
theorem periodNodeOk_node1677 : periodNodeOk periodBounds52 1677 = true := by
  cega

/-- The node `a = 1678` passes its test. -/
theorem periodNodeOk_node1678 : periodNodeOk periodBounds52 1678 = true := by
  cega

/-- The node `a = 1679` passes its test. -/
theorem periodNodeOk_node1679 : periodNodeOk periodBounds52 1679 = true := by
  cega

/-- The node `a = 1680` passes its test. -/
theorem periodNodeOk_node1680 : periodNodeOk periodBounds52 1680 = true := by
  cega

/-- The node `a = 1681` passes its test. -/
theorem periodNodeOk_node1681 : periodNodeOk periodBounds52 1681 = true := by
  cega

/-- The node `a = 1682` passes its test. -/
theorem periodNodeOk_node1682 : periodNodeOk periodBounds52 1682 = true := by
  cega

/-- The node `a = 1683` passes its test. -/
theorem periodNodeOk_node1683 : periodNodeOk periodBounds52 1683 = true := by
  cega

/-- The node `a = 1684` passes its test. -/
theorem periodNodeOk_node1684 : periodNodeOk periodBounds52 1684 = true := by
  cega

/-- The node `a = 1685` passes its test. -/
theorem periodNodeOk_node1685 : periodNodeOk periodBounds52 1685 = true := by
  cega

/-- The node `a = 1686` passes its test. -/
theorem periodNodeOk_node1686 : periodNodeOk periodBounds52 1686 = true := by
  cega

/-- The node `a = 1687` passes its test. -/
theorem periodNodeOk_node1687 : periodNodeOk periodBounds52 1687 = true := by
  cega

/-- The node `a = 1688` passes its test. -/
theorem periodNodeOk_node1688 : periodNodeOk periodBounds52 1688 = true := by
  cega

/-- The node `a = 1689` passes its test. -/
theorem periodNodeOk_node1689 : periodNodeOk periodBounds52 1689 = true := by
  cega

/-- The node `a = 1690` passes its test. -/
theorem periodNodeOk_node1690 : periodNodeOk periodBounds52 1690 = true := by
  cega

/-- The node `a = 1691` passes its test. -/
theorem periodNodeOk_node1691 : periodNodeOk periodBounds52 1691 = true := by
  cega

/-- The node `a = 1692` passes its test. -/
theorem periodNodeOk_node1692 : periodNodeOk periodBounds52 1692 = true := by
  cega

/-- The node `a = 1693` passes its test. -/
theorem periodNodeOk_node1693 : periodNodeOk periodBounds52 1693 = true := by
  cega

/-- The node `a = 1694` passes its test. -/
theorem periodNodeOk_node1694 : periodNodeOk periodBounds52 1694 = true := by
  cega

/-- The node `a = 1695` passes its test. -/
theorem periodNodeOk_node1695 : periodNodeOk periodBounds52 1695 = true := by
  cega

/-- The nodes `1664 ≤ a ≤ 1695` pass their tests. -/
theorem periodNodeOk_block52 (a : ℕ) (h₁ : 1664 ≤ a) (h₂ : a < 1696) :
    periodNodeOk periodBounds52 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1664, periodNodeOk_node1665, periodNodeOk_node1666, periodNodeOk_node1667,
    periodNodeOk_node1668, periodNodeOk_node1669, periodNodeOk_node1670, periodNodeOk_node1671,
    periodNodeOk_node1672, periodNodeOk_node1673, periodNodeOk_node1674, periodNodeOk_node1675,
    periodNodeOk_node1676, periodNodeOk_node1677, periodNodeOk_node1678, periodNodeOk_node1679,
    periodNodeOk_node1680, periodNodeOk_node1681, periodNodeOk_node1682, periodNodeOk_node1683,
    periodNodeOk_node1684, periodNodeOk_node1685, periodNodeOk_node1686, periodNodeOk_node1687,
    periodNodeOk_node1688, periodNodeOk_node1689, periodNodeOk_node1690, periodNodeOk_node1691,
    periodNodeOk_node1692, periodNodeOk_node1693, periodNodeOk_node1694, periodNodeOk_node1695]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
