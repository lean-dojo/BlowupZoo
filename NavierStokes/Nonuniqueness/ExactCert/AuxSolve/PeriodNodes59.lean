/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes47
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1888 to 1919 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1888 ≤ a ≤ 1919`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `47` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds59`: the stored words of the 32 nodes.
* `periodNodeOk_node1888` to `periodNodeOk_node1919`: one node each.
* `periodNodeOk_block59`: the 32 nodes together.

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

/-- The stored words of the nodes `1888` to `1919`: four words of 64 bits a node, a node a line. -/
def periodBounds59 : List ℕ := [
  0x0000000000000000, 0x000000000006ba59, 0x00000000003fb7b7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006af0c, 0x00000000003fad01, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a7e4, 0x00000000003fa2ea, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a420, 0x00000000003f9962, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a32d, 0x00000000003f9051, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a5e8, 0x00000000003f87a0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006add9, 0x00000000003f7f38, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006baf8, 0x00000000003f770a, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ca24, 0x00000000003f6f11, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d5f1, 0x00000000003f674f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d994, 0x00000000003f5fcf, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d3cd, 0x00000000003f58a0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c78a, 0x00000000003f51d0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b9d2, 0x00000000003f4b69, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ae97, 0x00000000003f456c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a6e9, 0x00000000003f3fd8, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a1ce, 0x00000000003f3aa2, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069eaf, 0x00000000003f35bb, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069ee7, 0x00000000003f3113, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a4f1, 0x00000000003f2c99, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b1a7, 0x00000000003f2841, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c224, 0x00000000003f2406, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d053, 0x00000000003f1fe7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d646, 0x00000000003f1beb, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d1d9, 0x00000000003f181c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c5f2, 0x00000000003f1484, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b83f, 0x00000000003f1129, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ad4e, 0x00000000003f0e0f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a61a, 0x00000000003f0b36, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a0d1, 0x00000000003f0897, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069c04, 0x00000000003f0629, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006992a, 0x00000000003f03e3, 0x00000000003ee1f4]

/-- The node `a = 1888` passes its test. -/
theorem periodNodeOk_node1888 : periodNodeOk periodBounds59 1888 = true := by
  cega

/-- The node `a = 1889` passes its test. -/
theorem periodNodeOk_node1889 : periodNodeOk periodBounds59 1889 = true := by
  cega

/-- The node `a = 1890` passes its test. -/
theorem periodNodeOk_node1890 : periodNodeOk periodBounds59 1890 = true := by
  cega

/-- The node `a = 1891` passes its test. -/
theorem periodNodeOk_node1891 : periodNodeOk periodBounds59 1891 = true := by
  cega

/-- The node `a = 1892` passes its test. -/
theorem periodNodeOk_node1892 : periodNodeOk periodBounds59 1892 = true := by
  cega

/-- The node `a = 1893` passes its test. -/
theorem periodNodeOk_node1893 : periodNodeOk periodBounds59 1893 = true := by
  cega

/-- The node `a = 1894` passes its test. -/
theorem periodNodeOk_node1894 : periodNodeOk periodBounds59 1894 = true := by
  cega

/-- The node `a = 1895` passes its test. -/
theorem periodNodeOk_node1895 : periodNodeOk periodBounds59 1895 = true := by
  cega

/-- The node `a = 1896` passes its test. -/
theorem periodNodeOk_node1896 : periodNodeOk periodBounds59 1896 = true := by
  cega

/-- The node `a = 1897` passes its test. -/
theorem periodNodeOk_node1897 : periodNodeOk periodBounds59 1897 = true := by
  cega

/-- The node `a = 1898` passes its test. -/
theorem periodNodeOk_node1898 : periodNodeOk periodBounds59 1898 = true := by
  cega

/-- The node `a = 1899` passes its test. -/
theorem periodNodeOk_node1899 : periodNodeOk periodBounds59 1899 = true := by
  cega

/-- The node `a = 1900` passes its test. -/
theorem periodNodeOk_node1900 : periodNodeOk periodBounds59 1900 = true := by
  cega

/-- The node `a = 1901` passes its test. -/
theorem periodNodeOk_node1901 : periodNodeOk periodBounds59 1901 = true := by
  cega

/-- The node `a = 1902` passes its test. -/
theorem periodNodeOk_node1902 : periodNodeOk periodBounds59 1902 = true := by
  cega

/-- The node `a = 1903` passes its test. -/
theorem periodNodeOk_node1903 : periodNodeOk periodBounds59 1903 = true := by
  cega

/-- The node `a = 1904` passes its test. -/
theorem periodNodeOk_node1904 : periodNodeOk periodBounds59 1904 = true := by
  cega

/-- The node `a = 1905` passes its test. -/
theorem periodNodeOk_node1905 : periodNodeOk periodBounds59 1905 = true := by
  cega

/-- The node `a = 1906` passes its test. -/
theorem periodNodeOk_node1906 : periodNodeOk periodBounds59 1906 = true := by
  cega

/-- The node `a = 1907` passes its test. -/
theorem periodNodeOk_node1907 : periodNodeOk periodBounds59 1907 = true := by
  cega

/-- The node `a = 1908` passes its test. -/
theorem periodNodeOk_node1908 : periodNodeOk periodBounds59 1908 = true := by
  cega

/-- The node `a = 1909` passes its test. -/
theorem periodNodeOk_node1909 : periodNodeOk periodBounds59 1909 = true := by
  cega

/-- The node `a = 1910` passes its test. -/
theorem periodNodeOk_node1910 : periodNodeOk periodBounds59 1910 = true := by
  cega

/-- The node `a = 1911` passes its test. -/
theorem periodNodeOk_node1911 : periodNodeOk periodBounds59 1911 = true := by
  cega

/-- The node `a = 1912` passes its test. -/
theorem periodNodeOk_node1912 : periodNodeOk periodBounds59 1912 = true := by
  cega

/-- The node `a = 1913` passes its test. -/
theorem periodNodeOk_node1913 : periodNodeOk periodBounds59 1913 = true := by
  cega

/-- The node `a = 1914` passes its test. -/
theorem periodNodeOk_node1914 : periodNodeOk periodBounds59 1914 = true := by
  cega

/-- The node `a = 1915` passes its test. -/
theorem periodNodeOk_node1915 : periodNodeOk periodBounds59 1915 = true := by
  cega

/-- The node `a = 1916` passes its test. -/
theorem periodNodeOk_node1916 : periodNodeOk periodBounds59 1916 = true := by
  cega

/-- The node `a = 1917` passes its test. -/
theorem periodNodeOk_node1917 : periodNodeOk periodBounds59 1917 = true := by
  cega

/-- The node `a = 1918` passes its test. -/
theorem periodNodeOk_node1918 : periodNodeOk periodBounds59 1918 = true := by
  cega

/-- The node `a = 1919` passes its test. -/
theorem periodNodeOk_node1919 : periodNodeOk periodBounds59 1919 = true := by
  cega

/-- The nodes `1888 ≤ a ≤ 1919` pass their tests. -/
theorem periodNodeOk_block59 (a : ℕ) (h₁ : 1888 ≤ a) (h₂ : a < 1920) :
    periodNodeOk periodBounds59 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1888, periodNodeOk_node1889, periodNodeOk_node1890, periodNodeOk_node1891,
    periodNodeOk_node1892, periodNodeOk_node1893, periodNodeOk_node1894, periodNodeOk_node1895,
    periodNodeOk_node1896, periodNodeOk_node1897, periodNodeOk_node1898, periodNodeOk_node1899,
    periodNodeOk_node1900, periodNodeOk_node1901, periodNodeOk_node1902, periodNodeOk_node1903,
    periodNodeOk_node1904, periodNodeOk_node1905, periodNodeOk_node1906, periodNodeOk_node1907,
    periodNodeOk_node1908, periodNodeOk_node1909, periodNodeOk_node1910, periodNodeOk_node1911,
    periodNodeOk_node1912, periodNodeOk_node1913, periodNodeOk_node1914, periodNodeOk_node1915,
    periodNodeOk_node1916, periodNodeOk_node1917, periodNodeOk_node1918, periodNodeOk_node1919]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
