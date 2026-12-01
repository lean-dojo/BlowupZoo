/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes44
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1792 to 1823 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1792 ≤ a ≤ 1823`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `44` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds56`: the stored words of the 32 nodes.
* `periodNodeOk_node1792` to `periodNodeOk_node1823`: one node each.
* `periodNodeOk_block56`: the 32 nodes together.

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

/-- The stored words of the nodes `1792` to `1823`: four words of 64 bits a node, a node a line. -/
def periodBounds56 : List ℕ := [
  0x0000000000000000, 0x000000000007048e, 0x00000000005d56ff, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f6fd, 0x00000000005c7a0e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e160, 0x00000000005ba2e6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ce58, 0x00000000005ad1c7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c4e2, 0x00000000005a06b7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c481, 0x0000000000594184, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c77b, 0x00000000005881c5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c8c8, 0x000000000057c6f1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c89e, 0x0000000000571074, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cbd4, 0x0000000000565dce, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d6ca, 0x000000000055aea7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e842, 0x00000000005502dc, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f8c4, 0x0000000000545a82, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ff37, 0x000000000053b5da, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f751, 0x000000000053153a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e4bc, 0x00000000005278f9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d090, 0x000000000051e156, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c321, 0x0000000000514e65, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bef8, 0x000000000050c00b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c09e, 0x00000000005035ff, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c2ed, 0x00000000004fafd5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c404, 0x00000000004f2d15, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c6a7, 0x00000000004ead51, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cf0f, 0x00000000004e3034, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ddff, 0x00000000004db596, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ee7e, 0x00000000004d3d7a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f854, 0x00000000004cc80e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f59c, 0x00000000004c5594, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e6ff, 0x00000000004be657, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d360, 0x00000000004b7a90, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c337, 0x00000000004b125a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bb42, 0x00000000004aadad, 0x00000000003ee1f4]

/-- The node `a = 1792` passes its test. -/
theorem periodNodeOk_node1792 : periodNodeOk periodBounds56 1792 = true := by
  cega

/-- The node `a = 1793` passes its test. -/
theorem periodNodeOk_node1793 : periodNodeOk periodBounds56 1793 = true := by
  cega

/-- The node `a = 1794` passes its test. -/
theorem periodNodeOk_node1794 : periodNodeOk periodBounds56 1794 = true := by
  cega

/-- The node `a = 1795` passes its test. -/
theorem periodNodeOk_node1795 : periodNodeOk periodBounds56 1795 = true := by
  cega

/-- The node `a = 1796` passes its test. -/
theorem periodNodeOk_node1796 : periodNodeOk periodBounds56 1796 = true := by
  cega

/-- The node `a = 1797` passes its test. -/
theorem periodNodeOk_node1797 : periodNodeOk periodBounds56 1797 = true := by
  cega

/-- The node `a = 1798` passes its test. -/
theorem periodNodeOk_node1798 : periodNodeOk periodBounds56 1798 = true := by
  cega

/-- The node `a = 1799` passes its test. -/
theorem periodNodeOk_node1799 : periodNodeOk periodBounds56 1799 = true := by
  cega

/-- The node `a = 1800` passes its test. -/
theorem periodNodeOk_node1800 : periodNodeOk periodBounds56 1800 = true := by
  cega

/-- The node `a = 1801` passes its test. -/
theorem periodNodeOk_node1801 : periodNodeOk periodBounds56 1801 = true := by
  cega

/-- The node `a = 1802` passes its test. -/
theorem periodNodeOk_node1802 : periodNodeOk periodBounds56 1802 = true := by
  cega

/-- The node `a = 1803` passes its test. -/
theorem periodNodeOk_node1803 : periodNodeOk periodBounds56 1803 = true := by
  cega

/-- The node `a = 1804` passes its test. -/
theorem periodNodeOk_node1804 : periodNodeOk periodBounds56 1804 = true := by
  cega

/-- The node `a = 1805` passes its test. -/
theorem periodNodeOk_node1805 : periodNodeOk periodBounds56 1805 = true := by
  cega

/-- The node `a = 1806` passes its test. -/
theorem periodNodeOk_node1806 : periodNodeOk periodBounds56 1806 = true := by
  cega

/-- The node `a = 1807` passes its test. -/
theorem periodNodeOk_node1807 : periodNodeOk periodBounds56 1807 = true := by
  cega

/-- The node `a = 1808` passes its test. -/
theorem periodNodeOk_node1808 : periodNodeOk periodBounds56 1808 = true := by
  cega

/-- The node `a = 1809` passes its test. -/
theorem periodNodeOk_node1809 : periodNodeOk periodBounds56 1809 = true := by
  cega

/-- The node `a = 1810` passes its test. -/
theorem periodNodeOk_node1810 : periodNodeOk periodBounds56 1810 = true := by
  cega

/-- The node `a = 1811` passes its test. -/
theorem periodNodeOk_node1811 : periodNodeOk periodBounds56 1811 = true := by
  cega

/-- The node `a = 1812` passes its test. -/
theorem periodNodeOk_node1812 : periodNodeOk periodBounds56 1812 = true := by
  cega

/-- The node `a = 1813` passes its test. -/
theorem periodNodeOk_node1813 : periodNodeOk periodBounds56 1813 = true := by
  cega

/-- The node `a = 1814` passes its test. -/
theorem periodNodeOk_node1814 : periodNodeOk periodBounds56 1814 = true := by
  cega

/-- The node `a = 1815` passes its test. -/
theorem periodNodeOk_node1815 : periodNodeOk periodBounds56 1815 = true := by
  cega

/-- The node `a = 1816` passes its test. -/
theorem periodNodeOk_node1816 : periodNodeOk periodBounds56 1816 = true := by
  cega

/-- The node `a = 1817` passes its test. -/
theorem periodNodeOk_node1817 : periodNodeOk periodBounds56 1817 = true := by
  cega

/-- The node `a = 1818` passes its test. -/
theorem periodNodeOk_node1818 : periodNodeOk periodBounds56 1818 = true := by
  cega

/-- The node `a = 1819` passes its test. -/
theorem periodNodeOk_node1819 : periodNodeOk periodBounds56 1819 = true := by
  cega

/-- The node `a = 1820` passes its test. -/
theorem periodNodeOk_node1820 : periodNodeOk periodBounds56 1820 = true := by
  cega

/-- The node `a = 1821` passes its test. -/
theorem periodNodeOk_node1821 : periodNodeOk periodBounds56 1821 = true := by
  cega

/-- The node `a = 1822` passes its test. -/
theorem periodNodeOk_node1822 : periodNodeOk periodBounds56 1822 = true := by
  cega

/-- The node `a = 1823` passes its test. -/
theorem periodNodeOk_node1823 : periodNodeOk periodBounds56 1823 = true := by
  cega

/-- The nodes `1792 ≤ a ≤ 1823` pass their tests. -/
theorem periodNodeOk_block56 (a : ℕ) (h₁ : 1792 ≤ a) (h₂ : a < 1824) :
    periodNodeOk periodBounds56 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1792, periodNodeOk_node1793, periodNodeOk_node1794, periodNodeOk_node1795,
    periodNodeOk_node1796, periodNodeOk_node1797, periodNodeOk_node1798, periodNodeOk_node1799,
    periodNodeOk_node1800, periodNodeOk_node1801, periodNodeOk_node1802, periodNodeOk_node1803,
    periodNodeOk_node1804, periodNodeOk_node1805, periodNodeOk_node1806, periodNodeOk_node1807,
    periodNodeOk_node1808, periodNodeOk_node1809, periodNodeOk_node1810, periodNodeOk_node1811,
    periodNodeOk_node1812, periodNodeOk_node1813, periodNodeOk_node1814, periodNodeOk_node1815,
    periodNodeOk_node1816, periodNodeOk_node1817, periodNodeOk_node1818, periodNodeOk_node1819,
    periodNodeOk_node1820, periodNodeOk_node1821, periodNodeOk_node1822, periodNodeOk_node1823]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
