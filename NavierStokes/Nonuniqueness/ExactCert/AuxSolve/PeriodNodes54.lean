/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes42
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1728 to 1759 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1728 ≤ a ≤ 1759`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `42` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds54`: the stored words of the 32 nodes.
* `periodNodeOk_node1728` to `periodNodeOk_node1759`: one node each.
* `periodNodeOk_block54`: the 32 nodes together.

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

/-- The stored words of the nodes `1728` to `1759`: four words of 64 bits a node, a node a line. -/
def periodBounds54 : List ℕ := [
  0x0000000000000000, 0x000000000006e47a, 0x0000000000d5f7e7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006de2c, 0x0000000000d2a2a1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e566, 0x0000000000cf5fe8, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ece1, 0x0000000000cc2f00, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ea68, 0x0000000000c90ec4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dfd9, 0x0000000000c5fdd9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d95f, 0x0000000000c2faed, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e28d, 0x0000000000c004f4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006fb88, 0x0000000000bd1b52, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007175a, 0x0000000000ba3ded, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000724f6, 0x0000000000b76d22, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071bcd, 0x0000000000b4a9a3, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000701fe, 0x0000000000b1f43e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e766, 0x0000000000af4da6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d9ae, 0x0000000000acb63f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006daf2, 0x0000000000aa2dff, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e21c, 0x0000000000a7b467, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e415, 0x0000000000a54891, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ddd4, 0x0000000000a2e95f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d6e3, 0x0000000000a095a8, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006da81, 0x00000000009e4c71, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ed22, 0x00000000009c0d19, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070743, 0x000000000099d768, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000719ee, 0x000000000097ab95, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000071984, 0x0000000000958a2a, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070645, 0x00000000009373d5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ebe1, 0x000000000091693f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d8ad, 0x00000000008f6ad4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d375, 0x00000000008d78ac, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d7fa, 0x00000000008b9276, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dc4c, 0x000000000089b78a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006da2e, 0x000000000087e6fc, 0x00000000003ee1f4]

/-- The node `a = 1728` passes its test. -/
theorem periodNodeOk_node1728 : periodNodeOk periodBounds54 1728 = true := by
  cega

/-- The node `a = 1729` passes its test. -/
theorem periodNodeOk_node1729 : periodNodeOk periodBounds54 1729 = true := by
  cega

/-- The node `a = 1730` passes its test. -/
theorem periodNodeOk_node1730 : periodNodeOk periodBounds54 1730 = true := by
  cega

/-- The node `a = 1731` passes its test. -/
theorem periodNodeOk_node1731 : periodNodeOk periodBounds54 1731 = true := by
  cega

/-- The node `a = 1732` passes its test. -/
theorem periodNodeOk_node1732 : periodNodeOk periodBounds54 1732 = true := by
  cega

/-- The node `a = 1733` passes its test. -/
theorem periodNodeOk_node1733 : periodNodeOk periodBounds54 1733 = true := by
  cega

/-- The node `a = 1734` passes its test. -/
theorem periodNodeOk_node1734 : periodNodeOk periodBounds54 1734 = true := by
  cega

/-- The node `a = 1735` passes its test. -/
theorem periodNodeOk_node1735 : periodNodeOk periodBounds54 1735 = true := by
  cega

/-- The node `a = 1736` passes its test. -/
theorem periodNodeOk_node1736 : periodNodeOk periodBounds54 1736 = true := by
  cega

/-- The node `a = 1737` passes its test. -/
theorem periodNodeOk_node1737 : periodNodeOk periodBounds54 1737 = true := by
  cega

/-- The node `a = 1738` passes its test. -/
theorem periodNodeOk_node1738 : periodNodeOk periodBounds54 1738 = true := by
  cega

/-- The node `a = 1739` passes its test. -/
theorem periodNodeOk_node1739 : periodNodeOk periodBounds54 1739 = true := by
  cega

/-- The node `a = 1740` passes its test. -/
theorem periodNodeOk_node1740 : periodNodeOk periodBounds54 1740 = true := by
  cega

/-- The node `a = 1741` passes its test. -/
theorem periodNodeOk_node1741 : periodNodeOk periodBounds54 1741 = true := by
  cega

/-- The node `a = 1742` passes its test. -/
theorem periodNodeOk_node1742 : periodNodeOk periodBounds54 1742 = true := by
  cega

/-- The node `a = 1743` passes its test. -/
theorem periodNodeOk_node1743 : periodNodeOk periodBounds54 1743 = true := by
  cega

/-- The node `a = 1744` passes its test. -/
theorem periodNodeOk_node1744 : periodNodeOk periodBounds54 1744 = true := by
  cega

/-- The node `a = 1745` passes its test. -/
theorem periodNodeOk_node1745 : periodNodeOk periodBounds54 1745 = true := by
  cega

/-- The node `a = 1746` passes its test. -/
theorem periodNodeOk_node1746 : periodNodeOk periodBounds54 1746 = true := by
  cega

/-- The node `a = 1747` passes its test. -/
theorem periodNodeOk_node1747 : periodNodeOk periodBounds54 1747 = true := by
  cega

/-- The node `a = 1748` passes its test. -/
theorem periodNodeOk_node1748 : periodNodeOk periodBounds54 1748 = true := by
  cega

/-- The node `a = 1749` passes its test. -/
theorem periodNodeOk_node1749 : periodNodeOk periodBounds54 1749 = true := by
  cega

/-- The node `a = 1750` passes its test. -/
theorem periodNodeOk_node1750 : periodNodeOk periodBounds54 1750 = true := by
  cega

/-- The node `a = 1751` passes its test. -/
theorem periodNodeOk_node1751 : periodNodeOk periodBounds54 1751 = true := by
  cega

/-- The node `a = 1752` passes its test. -/
theorem periodNodeOk_node1752 : periodNodeOk periodBounds54 1752 = true := by
  cega

/-- The node `a = 1753` passes its test. -/
theorem periodNodeOk_node1753 : periodNodeOk periodBounds54 1753 = true := by
  cega

/-- The node `a = 1754` passes its test. -/
theorem periodNodeOk_node1754 : periodNodeOk periodBounds54 1754 = true := by
  cega

/-- The node `a = 1755` passes its test. -/
theorem periodNodeOk_node1755 : periodNodeOk periodBounds54 1755 = true := by
  cega

/-- The node `a = 1756` passes its test. -/
theorem periodNodeOk_node1756 : periodNodeOk periodBounds54 1756 = true := by
  cega

/-- The node `a = 1757` passes its test. -/
theorem periodNodeOk_node1757 : periodNodeOk periodBounds54 1757 = true := by
  cega

/-- The node `a = 1758` passes its test. -/
theorem periodNodeOk_node1758 : periodNodeOk periodBounds54 1758 = true := by
  cega

/-- The node `a = 1759` passes its test. -/
theorem periodNodeOk_node1759 : periodNodeOk periodBounds54 1759 = true := by
  cega

/-- The nodes `1728 ≤ a ≤ 1759` pass their tests. -/
theorem periodNodeOk_block54 (a : ℕ) (h₁ : 1728 ≤ a) (h₂ : a < 1760) :
    periodNodeOk periodBounds54 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1728, periodNodeOk_node1729, periodNodeOk_node1730, periodNodeOk_node1731,
    periodNodeOk_node1732, periodNodeOk_node1733, periodNodeOk_node1734, periodNodeOk_node1735,
    periodNodeOk_node1736, periodNodeOk_node1737, periodNodeOk_node1738, periodNodeOk_node1739,
    periodNodeOk_node1740, periodNodeOk_node1741, periodNodeOk_node1742, periodNodeOk_node1743,
    periodNodeOk_node1744, periodNodeOk_node1745, periodNodeOk_node1746, periodNodeOk_node1747,
    periodNodeOk_node1748, periodNodeOk_node1749, periodNodeOk_node1750, periodNodeOk_node1751,
    periodNodeOk_node1752, periodNodeOk_node1753, periodNodeOk_node1754, periodNodeOk_node1755,
    periodNodeOk_node1756, periodNodeOk_node1757, periodNodeOk_node1758, periodNodeOk_node1759]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
