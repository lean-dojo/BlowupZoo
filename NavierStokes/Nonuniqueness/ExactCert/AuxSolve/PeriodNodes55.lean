/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes43
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1760 to 1791 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1760 ≤ a ≤ 1791`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `43` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds55`: the stored words of the 32 nodes.
* `periodNodeOk_node1760` to `periodNodeOk_node1791`: one node each.
* `periodNodeOk_block55`: the 32 nodes together.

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

/-- The stored words of the nodes `1760` to `1791`: four words of 64 bits a node, a node a line. -/
def periodBounds55 : List ℕ := [
  0x0000000000000000, 0x000000000006d498, 0x0000000000861fd0, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d4c6, 0x0000000000846121, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e191, 0x000000000082aa4d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f850, 0x000000000080fb0b, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070d61, 0x00000000007f5372, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007142b, 0x00000000007db3e5, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070845, 0x00000000007c1cf5, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f0a3, 0x00000000007a8f39, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006da50, 0x0000000000790b20, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cf17, 0x00000000007790d6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cf65, 0x0000000000762032, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d3e2, 0x000000000074b8ba, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d4fa, 0x00000000007359b6, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d1bc, 0x0000000000720251, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d076, 0x000000000070b1c2, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d893, 0x00000000006f676b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006eb26, 0x00000000006e22fa, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070060, 0x00000000006ce46b, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070c62, 0x00000000006bac03, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000707ad, 0x00000000006a7a35, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f499, 0x0000000000694f82, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dd90, 0x0000000000682c56, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cd94, 0x00000000006710eb, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c8f0, 0x000000000065fd32, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cbaf, 0x000000000064f0da, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ce89, 0x000000000063eb57, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cdd5, 0x000000000062ebf9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cca8, 0x000000000061f212, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d197, 0x000000000060fd13, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e00a, 0x0000000000600ca3, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006f3d5, 0x00000000005f20ac, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000702ff, 0x00000000005e3958, 0x00000000003ee1f4]

/-- The node `a = 1760` passes its test. -/
theorem periodNodeOk_node1760 : periodNodeOk periodBounds55 1760 = true := by
  cega

/-- The node `a = 1761` passes its test. -/
theorem periodNodeOk_node1761 : periodNodeOk periodBounds55 1761 = true := by
  cega

/-- The node `a = 1762` passes its test. -/
theorem periodNodeOk_node1762 : periodNodeOk periodBounds55 1762 = true := by
  cega

/-- The node `a = 1763` passes its test. -/
theorem periodNodeOk_node1763 : periodNodeOk periodBounds55 1763 = true := by
  cega

/-- The node `a = 1764` passes its test. -/
theorem periodNodeOk_node1764 : periodNodeOk periodBounds55 1764 = true := by
  cega

/-- The node `a = 1765` passes its test. -/
theorem periodNodeOk_node1765 : periodNodeOk periodBounds55 1765 = true := by
  cega

/-- The node `a = 1766` passes its test. -/
theorem periodNodeOk_node1766 : periodNodeOk periodBounds55 1766 = true := by
  cega

/-- The node `a = 1767` passes its test. -/
theorem periodNodeOk_node1767 : periodNodeOk periodBounds55 1767 = true := by
  cega

/-- The node `a = 1768` passes its test. -/
theorem periodNodeOk_node1768 : periodNodeOk periodBounds55 1768 = true := by
  cega

/-- The node `a = 1769` passes its test. -/
theorem periodNodeOk_node1769 : periodNodeOk periodBounds55 1769 = true := by
  cega

/-- The node `a = 1770` passes its test. -/
theorem periodNodeOk_node1770 : periodNodeOk periodBounds55 1770 = true := by
  cega

/-- The node `a = 1771` passes its test. -/
theorem periodNodeOk_node1771 : periodNodeOk periodBounds55 1771 = true := by
  cega

/-- The node `a = 1772` passes its test. -/
theorem periodNodeOk_node1772 : periodNodeOk periodBounds55 1772 = true := by
  cega

/-- The node `a = 1773` passes its test. -/
theorem periodNodeOk_node1773 : periodNodeOk periodBounds55 1773 = true := by
  cega

/-- The node `a = 1774` passes its test. -/
theorem periodNodeOk_node1774 : periodNodeOk periodBounds55 1774 = true := by
  cega

/-- The node `a = 1775` passes its test. -/
theorem periodNodeOk_node1775 : periodNodeOk periodBounds55 1775 = true := by
  cega

/-- The node `a = 1776` passes its test. -/
theorem periodNodeOk_node1776 : periodNodeOk periodBounds55 1776 = true := by
  cega

/-- The node `a = 1777` passes its test. -/
theorem periodNodeOk_node1777 : periodNodeOk periodBounds55 1777 = true := by
  cega

/-- The node `a = 1778` passes its test. -/
theorem periodNodeOk_node1778 : periodNodeOk periodBounds55 1778 = true := by
  cega

/-- The node `a = 1779` passes its test. -/
theorem periodNodeOk_node1779 : periodNodeOk periodBounds55 1779 = true := by
  cega

/-- The node `a = 1780` passes its test. -/
theorem periodNodeOk_node1780 : periodNodeOk periodBounds55 1780 = true := by
  cega

/-- The node `a = 1781` passes its test. -/
theorem periodNodeOk_node1781 : periodNodeOk periodBounds55 1781 = true := by
  cega

/-- The node `a = 1782` passes its test. -/
theorem periodNodeOk_node1782 : periodNodeOk periodBounds55 1782 = true := by
  cega

/-- The node `a = 1783` passes its test. -/
theorem periodNodeOk_node1783 : periodNodeOk periodBounds55 1783 = true := by
  cega

/-- The node `a = 1784` passes its test. -/
theorem periodNodeOk_node1784 : periodNodeOk periodBounds55 1784 = true := by
  cega

/-- The node `a = 1785` passes its test. -/
theorem periodNodeOk_node1785 : periodNodeOk periodBounds55 1785 = true := by
  cega

/-- The node `a = 1786` passes its test. -/
theorem periodNodeOk_node1786 : periodNodeOk periodBounds55 1786 = true := by
  cega

/-- The node `a = 1787` passes its test. -/
theorem periodNodeOk_node1787 : periodNodeOk periodBounds55 1787 = true := by
  cega

/-- The node `a = 1788` passes its test. -/
theorem periodNodeOk_node1788 : periodNodeOk periodBounds55 1788 = true := by
  cega

/-- The node `a = 1789` passes its test. -/
theorem periodNodeOk_node1789 : periodNodeOk periodBounds55 1789 = true := by
  cega

/-- The node `a = 1790` passes its test. -/
theorem periodNodeOk_node1790 : periodNodeOk periodBounds55 1790 = true := by
  cega

/-- The node `a = 1791` passes its test. -/
theorem periodNodeOk_node1791 : periodNodeOk periodBounds55 1791 = true := by
  cega

/-- The nodes `1760 ≤ a ≤ 1791` pass their tests. -/
theorem periodNodeOk_block55 (a : ℕ) (h₁ : 1760 ≤ a) (h₂ : a < 1792) :
    periodNodeOk periodBounds55 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1760, periodNodeOk_node1761, periodNodeOk_node1762, periodNodeOk_node1763,
    periodNodeOk_node1764, periodNodeOk_node1765, periodNodeOk_node1766, periodNodeOk_node1767,
    periodNodeOk_node1768, periodNodeOk_node1769, periodNodeOk_node1770, periodNodeOk_node1771,
    periodNodeOk_node1772, periodNodeOk_node1773, periodNodeOk_node1774, periodNodeOk_node1775,
    periodNodeOk_node1776, periodNodeOk_node1777, periodNodeOk_node1778, periodNodeOk_node1779,
    periodNodeOk_node1780, periodNodeOk_node1781, periodNodeOk_node1782, periodNodeOk_node1783,
    periodNodeOk_node1784, periodNodeOk_node1785, periodNodeOk_node1786, periodNodeOk_node1787,
    periodNodeOk_node1788, periodNodeOk_node1789, periodNodeOk_node1790, periodNodeOk_node1791]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
