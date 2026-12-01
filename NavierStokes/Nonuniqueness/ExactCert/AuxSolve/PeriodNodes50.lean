/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes38
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1600 to 1631 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1600 ≤ a ≤ 1631`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `38` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds50`: the stored words of the 32 nodes.
* `periodNodeOk_node1600` to `periodNodeOk_node1631`: one node each.
* `periodNodeOk_block50`: the 32 nodes together.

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

/-- The stored words of the nodes `1600` to `1631`: four words of 64 bits a node, a node a line. -/
def periodBounds50 : List ℕ := [
  0x0000000000000000, 0x000000000007121c, 0x0000000006e6460a, 0x00000000003ee1f7,
  0x0000000000000000, 0x000000000006f523, 0x0000000006ca448f, 0x00000000003ee1f7,
  0x0000000000000000, 0x0000000000071dd2, 0x0000000006aea8f4, 0x00000000003ee1f7,
  0x0000000000000000, 0x000000000007707c, 0x000000000693702c, 0x00000000003ee1f6,
  0x0000000000000000, 0x000000000007afa8, 0x00000000067898f4, 0x00000000003ee1f6,
  0x0000000000000000, 0x000000000007ad34, 0x00000000065e23bd, 0x00000000003ee1f6,
  0x0000000000000000, 0x0000000000076e61, 0x0000000006441239, 0x00000000003ee1f6,
  0x0000000000000000, 0x00000000000725ef, 0x00000000062a66a2, 0x00000000003ee1f6,
  0x0000000000000000, 0x00000000000709fe, 0x00000000061122e7, 0x00000000003ee1f6,
  0x0000000000000000, 0x00000000000728cc, 0x0000000005f847f6, 0x00000000003ee1f6,
  0x0000000000000000, 0x0000000000075f56, 0x0000000005dfd537, 0x00000000003ee1f6,
  0x0000000000000000, 0x00000000000778a2, 0x0000000005c7c868, 0x00000000003ee1f6,
  0x0000000000000000, 0x0000000000075ae5, 0x0000000005b01dd5, 0x00000000003ee1f6,
  0x0000000000000000, 0x0000000000071d22, 0x000000000598d0da, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000006f3cf, 0x000000000581dca8, 0x00000000003ee1f5,
  0x0000000000000000, 0x00000000000704fd, 0x00000000056b3cfe, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000074858, 0x000000000554eed2, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000078d33, 0x00000000053ef0a9, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000007a136, 0x00000000052942a1, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000077804, 0x000000000513e615, 0x00000000003ee1f5,
  0x0000000000000000, 0x00000000000733b9, 0x0000000004fedd11, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000007082a, 0x0000000004ea2991, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000071117, 0x0000000004d5ccd4, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000073d71, 0x0000000004c1c6d8, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000075fe5, 0x0000000004ae161e, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000075614, 0x00000000049ab7c5, 0x00000000003ee1f5,
  0x0000000000000000, 0x00000000000725a5, 0x000000000487a7ed, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000006f771, 0x000000000474e25c, 0x00000000003ee1f5,
  0x0000000000000000, 0x000000000006f53f, 0x0000000004626328, 0x00000000003ee1f5,
  0x0000000000000000, 0x00000000000726a1, 0x0000000004502756, 0x00000000003ee1f5,
  0x0000000000000000, 0x00000000000769da, 0x00000000043e2d41, 0x00000000003ee1f5,
  0x0000000000000000, 0x0000000000078e59, 0x00000000042c74b6, 0x00000000003ee1f5]

/-- The node `a = 1600` passes its test. -/
theorem periodNodeOk_node1600 : periodNodeOk periodBounds50 1600 = true := by
  cega

/-- The node `a = 1601` passes its test. -/
theorem periodNodeOk_node1601 : periodNodeOk periodBounds50 1601 = true := by
  cega

/-- The node `a = 1602` passes its test. -/
theorem periodNodeOk_node1602 : periodNodeOk periodBounds50 1602 = true := by
  cega

/-- The node `a = 1603` passes its test. -/
theorem periodNodeOk_node1603 : periodNodeOk periodBounds50 1603 = true := by
  cega

/-- The node `a = 1604` passes its test. -/
theorem periodNodeOk_node1604 : periodNodeOk periodBounds50 1604 = true := by
  cega

/-- The node `a = 1605` passes its test. -/
theorem periodNodeOk_node1605 : periodNodeOk periodBounds50 1605 = true := by
  cega

/-- The node `a = 1606` passes its test. -/
theorem periodNodeOk_node1606 : periodNodeOk periodBounds50 1606 = true := by
  cega

/-- The node `a = 1607` passes its test. -/
theorem periodNodeOk_node1607 : periodNodeOk periodBounds50 1607 = true := by
  cega

/-- The node `a = 1608` passes its test. -/
theorem periodNodeOk_node1608 : periodNodeOk periodBounds50 1608 = true := by
  cega

/-- The node `a = 1609` passes its test. -/
theorem periodNodeOk_node1609 : periodNodeOk periodBounds50 1609 = true := by
  cega

/-- The node `a = 1610` passes its test. -/
theorem periodNodeOk_node1610 : periodNodeOk periodBounds50 1610 = true := by
  cega

/-- The node `a = 1611` passes its test. -/
theorem periodNodeOk_node1611 : periodNodeOk periodBounds50 1611 = true := by
  cega

/-- The node `a = 1612` passes its test. -/
theorem periodNodeOk_node1612 : periodNodeOk periodBounds50 1612 = true := by
  cega

/-- The node `a = 1613` passes its test. -/
theorem periodNodeOk_node1613 : periodNodeOk periodBounds50 1613 = true := by
  cega

/-- The node `a = 1614` passes its test. -/
theorem periodNodeOk_node1614 : periodNodeOk periodBounds50 1614 = true := by
  cega

/-- The node `a = 1615` passes its test. -/
theorem periodNodeOk_node1615 : periodNodeOk periodBounds50 1615 = true := by
  cega

/-- The node `a = 1616` passes its test. -/
theorem periodNodeOk_node1616 : periodNodeOk periodBounds50 1616 = true := by
  cega

/-- The node `a = 1617` passes its test. -/
theorem periodNodeOk_node1617 : periodNodeOk periodBounds50 1617 = true := by
  cega

/-- The node `a = 1618` passes its test. -/
theorem periodNodeOk_node1618 : periodNodeOk periodBounds50 1618 = true := by
  cega

/-- The node `a = 1619` passes its test. -/
theorem periodNodeOk_node1619 : periodNodeOk periodBounds50 1619 = true := by
  cega

/-- The node `a = 1620` passes its test. -/
theorem periodNodeOk_node1620 : periodNodeOk periodBounds50 1620 = true := by
  cega

/-- The node `a = 1621` passes its test. -/
theorem periodNodeOk_node1621 : periodNodeOk periodBounds50 1621 = true := by
  cega

/-- The node `a = 1622` passes its test. -/
theorem periodNodeOk_node1622 : periodNodeOk periodBounds50 1622 = true := by
  cega

/-- The node `a = 1623` passes its test. -/
theorem periodNodeOk_node1623 : periodNodeOk periodBounds50 1623 = true := by
  cega

/-- The node `a = 1624` passes its test. -/
theorem periodNodeOk_node1624 : periodNodeOk periodBounds50 1624 = true := by
  cega

/-- The node `a = 1625` passes its test. -/
theorem periodNodeOk_node1625 : periodNodeOk periodBounds50 1625 = true := by
  cega

/-- The node `a = 1626` passes its test. -/
theorem periodNodeOk_node1626 : periodNodeOk periodBounds50 1626 = true := by
  cega

/-- The node `a = 1627` passes its test. -/
theorem periodNodeOk_node1627 : periodNodeOk periodBounds50 1627 = true := by
  cega

/-- The node `a = 1628` passes its test. -/
theorem periodNodeOk_node1628 : periodNodeOk periodBounds50 1628 = true := by
  cega

/-- The node `a = 1629` passes its test. -/
theorem periodNodeOk_node1629 : periodNodeOk periodBounds50 1629 = true := by
  cega

/-- The node `a = 1630` passes its test. -/
theorem periodNodeOk_node1630 : periodNodeOk periodBounds50 1630 = true := by
  cega

/-- The node `a = 1631` passes its test. -/
theorem periodNodeOk_node1631 : periodNodeOk periodBounds50 1631 = true := by
  cega

/-- The nodes `1600 ≤ a ≤ 1631` pass their tests. -/
theorem periodNodeOk_block50 (a : ℕ) (h₁ : 1600 ≤ a) (h₂ : a < 1632) :
    periodNodeOk periodBounds50 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1600, periodNodeOk_node1601, periodNodeOk_node1602, periodNodeOk_node1603,
    periodNodeOk_node1604, periodNodeOk_node1605, periodNodeOk_node1606, periodNodeOk_node1607,
    periodNodeOk_node1608, periodNodeOk_node1609, periodNodeOk_node1610, periodNodeOk_node1611,
    periodNodeOk_node1612, periodNodeOk_node1613, periodNodeOk_node1614, periodNodeOk_node1615,
    periodNodeOk_node1616, periodNodeOk_node1617, periodNodeOk_node1618, periodNodeOk_node1619,
    periodNodeOk_node1620, periodNodeOk_node1621, periodNodeOk_node1622, periodNodeOk_node1623,
    periodNodeOk_node1624, periodNodeOk_node1625, periodNodeOk_node1626, periodNodeOk_node1627,
    periodNodeOk_node1628, periodNodeOk_node1629, periodNodeOk_node1630, periodNodeOk_node1631]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
