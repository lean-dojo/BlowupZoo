/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes46
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1856 to 1887 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1856 ≤ a ≤ 1887`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `46` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds58`: the stored words of the 32 nodes.
* `periodNodeOk_node1856` to `periodNodeOk_node1887`: one node each.
* `periodNodeOk_block58`: the 32 nodes together.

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

/-- The stored words of the nodes `1856` to `1887`: four words of 64 bits a node, a node a line. -/
def periodBounds58 : List ℕ := [
  0x0000000000000000, 0x000000000006d348, 0x00000000004272ad, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e088, 0x0000000000424e2d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e78a, 0x0000000000422aa7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e488, 0x000000000042083d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d856, 0x000000000041e715, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c7ed, 0x000000000041c748, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b955, 0x000000000041a8e1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b038, 0x0000000000418bdc, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006acaf, 0x000000000041701d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006accf, 0x000000000041557f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006af43, 0x0000000000413bd4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b497, 0x00000000004122ef, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006be13, 0x0000000000410ab0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cb50, 0x000000000040f304, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d8e2, 0x000000000040dbe9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e183, 0x000000000040c56f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e128, 0x000000000040afaf, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d7a0, 0x0000000000409ac3, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c8c3, 0x00000000004086c4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ba07, 0x00000000004073bd, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006af5b, 0x00000000004061ae, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a9ab, 0x0000000000405087, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a7d7, 0x000000000040402f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a8e3, 0x0000000000403084, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ad4e, 0x0000000000402164, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b63d, 0x00000000004012b4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c35e, 0x0000000000400463, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d186, 0x00000000003ff66b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006db97, 0x00000000003fe8d5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dd51, 0x00000000003fdbb2, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d5ef, 0x00000000003fcf17, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c89c, 0x00000000003fc314, 0x00000000003ee1f4]

/-- The node `a = 1856` passes its test. -/
theorem periodNodeOk_node1856 : periodNodeOk periodBounds58 1856 = true := by
  cega

/-- The node `a = 1857` passes its test. -/
theorem periodNodeOk_node1857 : periodNodeOk periodBounds58 1857 = true := by
  cega

/-- The node `a = 1858` passes its test. -/
theorem periodNodeOk_node1858 : periodNodeOk periodBounds58 1858 = true := by
  cega

/-- The node `a = 1859` passes its test. -/
theorem periodNodeOk_node1859 : periodNodeOk periodBounds58 1859 = true := by
  cega

/-- The node `a = 1860` passes its test. -/
theorem periodNodeOk_node1860 : periodNodeOk periodBounds58 1860 = true := by
  cega

/-- The node `a = 1861` passes its test. -/
theorem periodNodeOk_node1861 : periodNodeOk periodBounds58 1861 = true := by
  cega

/-- The node `a = 1862` passes its test. -/
theorem periodNodeOk_node1862 : periodNodeOk periodBounds58 1862 = true := by
  cega

/-- The node `a = 1863` passes its test. -/
theorem periodNodeOk_node1863 : periodNodeOk periodBounds58 1863 = true := by
  cega

/-- The node `a = 1864` passes its test. -/
theorem periodNodeOk_node1864 : periodNodeOk periodBounds58 1864 = true := by
  cega

/-- The node `a = 1865` passes its test. -/
theorem periodNodeOk_node1865 : periodNodeOk periodBounds58 1865 = true := by
  cega

/-- The node `a = 1866` passes its test. -/
theorem periodNodeOk_node1866 : periodNodeOk periodBounds58 1866 = true := by
  cega

/-- The node `a = 1867` passes its test. -/
theorem periodNodeOk_node1867 : periodNodeOk periodBounds58 1867 = true := by
  cega

/-- The node `a = 1868` passes its test. -/
theorem periodNodeOk_node1868 : periodNodeOk periodBounds58 1868 = true := by
  cega

/-- The node `a = 1869` passes its test. -/
theorem periodNodeOk_node1869 : periodNodeOk periodBounds58 1869 = true := by
  cega

/-- The node `a = 1870` passes its test. -/
theorem periodNodeOk_node1870 : periodNodeOk periodBounds58 1870 = true := by
  cega

/-- The node `a = 1871` passes its test. -/
theorem periodNodeOk_node1871 : periodNodeOk periodBounds58 1871 = true := by
  cega

/-- The node `a = 1872` passes its test. -/
theorem periodNodeOk_node1872 : periodNodeOk periodBounds58 1872 = true := by
  cega

/-- The node `a = 1873` passes its test. -/
theorem periodNodeOk_node1873 : periodNodeOk periodBounds58 1873 = true := by
  cega

/-- The node `a = 1874` passes its test. -/
theorem periodNodeOk_node1874 : periodNodeOk periodBounds58 1874 = true := by
  cega

/-- The node `a = 1875` passes its test. -/
theorem periodNodeOk_node1875 : periodNodeOk periodBounds58 1875 = true := by
  cega

/-- The node `a = 1876` passes its test. -/
theorem periodNodeOk_node1876 : periodNodeOk periodBounds58 1876 = true := by
  cega

/-- The node `a = 1877` passes its test. -/
theorem periodNodeOk_node1877 : periodNodeOk periodBounds58 1877 = true := by
  cega

/-- The node `a = 1878` passes its test. -/
theorem periodNodeOk_node1878 : periodNodeOk periodBounds58 1878 = true := by
  cega

/-- The node `a = 1879` passes its test. -/
theorem periodNodeOk_node1879 : periodNodeOk periodBounds58 1879 = true := by
  cega

/-- The node `a = 1880` passes its test. -/
theorem periodNodeOk_node1880 : periodNodeOk periodBounds58 1880 = true := by
  cega

/-- The node `a = 1881` passes its test. -/
theorem periodNodeOk_node1881 : periodNodeOk periodBounds58 1881 = true := by
  cega

/-- The node `a = 1882` passes its test. -/
theorem periodNodeOk_node1882 : periodNodeOk periodBounds58 1882 = true := by
  cega

/-- The node `a = 1883` passes its test. -/
theorem periodNodeOk_node1883 : periodNodeOk periodBounds58 1883 = true := by
  cega

/-- The node `a = 1884` passes its test. -/
theorem periodNodeOk_node1884 : periodNodeOk periodBounds58 1884 = true := by
  cega

/-- The node `a = 1885` passes its test. -/
theorem periodNodeOk_node1885 : periodNodeOk periodBounds58 1885 = true := by
  cega

/-- The node `a = 1886` passes its test. -/
theorem periodNodeOk_node1886 : periodNodeOk periodBounds58 1886 = true := by
  cega

/-- The node `a = 1887` passes its test. -/
theorem periodNodeOk_node1887 : periodNodeOk periodBounds58 1887 = true := by
  cega

/-- The nodes `1856 ≤ a ≤ 1887` pass their tests. -/
theorem periodNodeOk_block58 (a : ℕ) (h₁ : 1856 ≤ a) (h₂ : a < 1888) :
    periodNodeOk periodBounds58 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1856, periodNodeOk_node1857, periodNodeOk_node1858, periodNodeOk_node1859,
    periodNodeOk_node1860, periodNodeOk_node1861, periodNodeOk_node1862, periodNodeOk_node1863,
    periodNodeOk_node1864, periodNodeOk_node1865, periodNodeOk_node1866, periodNodeOk_node1867,
    periodNodeOk_node1868, periodNodeOk_node1869, periodNodeOk_node1870, periodNodeOk_node1871,
    periodNodeOk_node1872, periodNodeOk_node1873, periodNodeOk_node1874, periodNodeOk_node1875,
    periodNodeOk_node1876, periodNodeOk_node1877, periodNodeOk_node1878, periodNodeOk_node1879,
    periodNodeOk_node1880, periodNodeOk_node1881, periodNodeOk_node1882, periodNodeOk_node1883,
    periodNodeOk_node1884, periodNodeOk_node1885, periodNodeOk_node1886, periodNodeOk_node1887]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
