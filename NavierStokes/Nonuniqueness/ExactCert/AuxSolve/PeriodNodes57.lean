/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes45
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1824 to 1855 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1824 ≤ a ≤ 1855`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `45` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds57`: the stored words of the 32 nodes.
* `periodNodeOk_node1824` to `periodNodeOk_node1855`: one node each.
* `periodNodeOk_block57`: the 32 nodes together.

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

/-- The stored words of the nodes `1824` to `1855`: four words of 64 bits a node, a node a line. -/
def periodBounds57 : List ℕ := [
  0x0000000000000000, 0x000000000006ba7f, 0x00000000004a4c57, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bca6, 0x000000000049ee09, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006beb0, 0x0000000000499263, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c176, 0x0000000000493906, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c84f, 0x000000000048e1a9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d504, 0x0000000000488c1f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e4b2, 0x0000000000483861, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f08b, 0x000000000047e68b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f218, 0x00000000004796d0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e7bb, 0x000000000047496a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d5fa, 0x000000000046fe8e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c485, 0x000000000046b65b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b956, 0x00000000004670d1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b59c, 0x0000000000462dd3, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b682, 0x000000000045ed27, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b8c7, 0x000000000045ae84, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bbde, 0x000000000045719e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c1f3, 0x0000000000453634, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cd02, 0x000000000044fc19, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006db9c, 0x000000000044c342, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e870, 0x0000000000448bbc, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ed31, 0x00000000004455ab, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e6d4, 0x000000000044213d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d7bf, 0x000000000043eea0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c654, 0x000000000043bdef, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b8e4, 0x0000000000438f35, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b235, 0x0000000000436260, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b10d, 0x000000000043374a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b2a6, 0x0000000000430dbc, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b5bf, 0x000000000042e57a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006bb7d, 0x000000000042be4d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c58e, 0x000000000042980f, 0x00000000003ee1f4]

/-- The node `a = 1824` passes its test. -/
theorem periodNodeOk_node1824 : periodNodeOk periodBounds57 1824 = true := by
  cega

/-- The node `a = 1825` passes its test. -/
theorem periodNodeOk_node1825 : periodNodeOk periodBounds57 1825 = true := by
  cega

/-- The node `a = 1826` passes its test. -/
theorem periodNodeOk_node1826 : periodNodeOk periodBounds57 1826 = true := by
  cega

/-- The node `a = 1827` passes its test. -/
theorem periodNodeOk_node1827 : periodNodeOk periodBounds57 1827 = true := by
  cega

/-- The node `a = 1828` passes its test. -/
theorem periodNodeOk_node1828 : periodNodeOk periodBounds57 1828 = true := by
  cega

/-- The node `a = 1829` passes its test. -/
theorem periodNodeOk_node1829 : periodNodeOk periodBounds57 1829 = true := by
  cega

/-- The node `a = 1830` passes its test. -/
theorem periodNodeOk_node1830 : periodNodeOk periodBounds57 1830 = true := by
  cega

/-- The node `a = 1831` passes its test. -/
theorem periodNodeOk_node1831 : periodNodeOk periodBounds57 1831 = true := by
  cega

/-- The node `a = 1832` passes its test. -/
theorem periodNodeOk_node1832 : periodNodeOk periodBounds57 1832 = true := by
  cega

/-- The node `a = 1833` passes its test. -/
theorem periodNodeOk_node1833 : periodNodeOk periodBounds57 1833 = true := by
  cega

/-- The node `a = 1834` passes its test. -/
theorem periodNodeOk_node1834 : periodNodeOk periodBounds57 1834 = true := by
  cega

/-- The node `a = 1835` passes its test. -/
theorem periodNodeOk_node1835 : periodNodeOk periodBounds57 1835 = true := by
  cega

/-- The node `a = 1836` passes its test. -/
theorem periodNodeOk_node1836 : periodNodeOk periodBounds57 1836 = true := by
  cega

/-- The node `a = 1837` passes its test. -/
theorem periodNodeOk_node1837 : periodNodeOk periodBounds57 1837 = true := by
  cega

/-- The node `a = 1838` passes its test. -/
theorem periodNodeOk_node1838 : periodNodeOk periodBounds57 1838 = true := by
  cega

/-- The node `a = 1839` passes its test. -/
theorem periodNodeOk_node1839 : periodNodeOk periodBounds57 1839 = true := by
  cega

/-- The node `a = 1840` passes its test. -/
theorem periodNodeOk_node1840 : periodNodeOk periodBounds57 1840 = true := by
  cega

/-- The node `a = 1841` passes its test. -/
theorem periodNodeOk_node1841 : periodNodeOk periodBounds57 1841 = true := by
  cega

/-- The node `a = 1842` passes its test. -/
theorem periodNodeOk_node1842 : periodNodeOk periodBounds57 1842 = true := by
  cega

/-- The node `a = 1843` passes its test. -/
theorem periodNodeOk_node1843 : periodNodeOk periodBounds57 1843 = true := by
  cega

/-- The node `a = 1844` passes its test. -/
theorem periodNodeOk_node1844 : periodNodeOk periodBounds57 1844 = true := by
  cega

/-- The node `a = 1845` passes its test. -/
theorem periodNodeOk_node1845 : periodNodeOk periodBounds57 1845 = true := by
  cega

/-- The node `a = 1846` passes its test. -/
theorem periodNodeOk_node1846 : periodNodeOk periodBounds57 1846 = true := by
  cega

/-- The node `a = 1847` passes its test. -/
theorem periodNodeOk_node1847 : periodNodeOk periodBounds57 1847 = true := by
  cega

/-- The node `a = 1848` passes its test. -/
theorem periodNodeOk_node1848 : periodNodeOk periodBounds57 1848 = true := by
  cega

/-- The node `a = 1849` passes its test. -/
theorem periodNodeOk_node1849 : periodNodeOk periodBounds57 1849 = true := by
  cega

/-- The node `a = 1850` passes its test. -/
theorem periodNodeOk_node1850 : periodNodeOk periodBounds57 1850 = true := by
  cega

/-- The node `a = 1851` passes its test. -/
theorem periodNodeOk_node1851 : periodNodeOk periodBounds57 1851 = true := by
  cega

/-- The node `a = 1852` passes its test. -/
theorem periodNodeOk_node1852 : periodNodeOk periodBounds57 1852 = true := by
  cega

/-- The node `a = 1853` passes its test. -/
theorem periodNodeOk_node1853 : periodNodeOk periodBounds57 1853 = true := by
  cega

/-- The node `a = 1854` passes its test. -/
theorem periodNodeOk_node1854 : periodNodeOk periodBounds57 1854 = true := by
  cega

/-- The node `a = 1855` passes its test. -/
theorem periodNodeOk_node1855 : periodNodeOk periodBounds57 1855 = true := by
  cega

/-- The nodes `1824 ≤ a ≤ 1855` pass their tests. -/
theorem periodNodeOk_block57 (a : ℕ) (h₁ : 1824 ≤ a) (h₂ : a < 1856) :
    periodNodeOk periodBounds57 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1824, periodNodeOk_node1825, periodNodeOk_node1826, periodNodeOk_node1827,
    periodNodeOk_node1828, periodNodeOk_node1829, periodNodeOk_node1830, periodNodeOk_node1831,
    periodNodeOk_node1832, periodNodeOk_node1833, periodNodeOk_node1834, periodNodeOk_node1835,
    periodNodeOk_node1836, periodNodeOk_node1837, periodNodeOk_node1838, periodNodeOk_node1839,
    periodNodeOk_node1840, periodNodeOk_node1841, periodNodeOk_node1842, periodNodeOk_node1843,
    periodNodeOk_node1844, periodNodeOk_node1845, periodNodeOk_node1846, periodNodeOk_node1847,
    periodNodeOk_node1848, periodNodeOk_node1849, periodNodeOk_node1850, periodNodeOk_node1851,
    periodNodeOk_node1852, periodNodeOk_node1853, periodNodeOk_node1854, periodNodeOk_node1855]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
