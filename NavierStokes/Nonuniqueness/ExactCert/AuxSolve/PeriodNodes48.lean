/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes36
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1536 to 1567 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1536 ≤ a ≤ 1567`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `36` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds48`: the stored words of the 32 nodes.
* `periodNodeOk_node1536` to `periodNodeOk_node1567`: one node each.
* `periodNodeOk_block48`: the 32 nodes together.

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

/-- The stored words of the nodes `1536` to `1567`: four words of 64 bits a node, a node a line. -/
def periodBounds48 : List ℕ := [
  0x0000000000000000, 0x00000000000795d9, 0x0000000012cf86c3, 0x00000000003ee211,
  0x0000000000000000, 0x0000000000081859, 0x000000001285bdf9, 0x00000000003ee210,
  0x0000000000000000, 0x0000000000083f2b, 0x00000000123d05a2, 0x00000000003ee20f,
  0x0000000000000000, 0x000000000007efd5, 0x0000000011f55d9f, 0x00000000003ee20d,
  0x0000000000000000, 0x0000000000076e9d, 0x0000000011aec784, 0x00000000003ee20c,
  0x0000000000000000, 0x0000000000072476, 0x0000000011694544, 0x00000000003ee20b,
  0x0000000000000000, 0x000000000007487c, 0x000000001124d7d9, 0x00000000003ee20b,
  0x0000000000000000, 0x000000000007b46c, 0x0000000010e17e1e, 0x00000000003ee20a,
  0x0000000000000000, 0x00000000000806d2, 0x00000000109f3438, 0x00000000003ee209,
  0x0000000000000000, 0x000000000007f555, 0x00000000105df38e, 0x00000000003ee209,
  0x0000000000000000, 0x0000000000078a99, 0x00000000101db368, 0x00000000003ee208,
  0x0000000000000000, 0x0000000000071d10, 0x000000000fde6a01, 0x00000000003ee208,
  0x0000000000000000, 0x0000000000070733, 0x000000000fa00dd6, 0x00000000003ee207,
  0x0000000000000000, 0x0000000000075cf3, 0x000000000f6296e3, 0x00000000003ee206,
  0x0000000000000000, 0x000000000007db8f, 0x000000000f25ff89, 0x00000000003ee206,
  0x0000000000000000, 0x0000000000082042, 0x000000000eea44f8, 0x00000000003ee205,
  0x0000000000000000, 0x000000000007f82b, 0x000000000eaf66f0, 0x00000000003ee204,
  0x0000000000000000, 0x00000000000787e3, 0x000000000e756702, 0x00000000003ee204,
  0x0000000000000000, 0x0000000000072b52, 0x000000000e3c476e, 0x00000000003ee203,
  0x0000000000000000, 0x0000000000072981, 0x000000000e0409df, 0x00000000003ee202,
  0x0000000000000000, 0x0000000000077b86, 0x000000000dccae5c, 0x00000000003ee202,
  0x0000000000000000, 0x000000000007d4c9, 0x000000000d96328b, 0x00000000003ee201,
  0x0000000000000000, 0x000000000007e473, 0x000000000d60918e, 0x00000000003ee201,
  0x0000000000000000, 0x0000000000079924, 0x000000000d2bc463, 0x00000000003ee201,
  0x0000000000000000, 0x0000000000072f25, 0x000000000cf7c2ca, 0x00000000003ee200,
  0x0000000000000000, 0x000000000006fe25, 0x000000000cc48461, 0x00000000003ee200,
  0x0000000000000000, 0x00000000000730b0, 0x000000000c9201d5, 0x00000000003ee200,
  0x0000000000000000, 0x000000000007a124, 0x000000000c6035cc, 0x00000000003ee1ff,
  0x0000000000000000, 0x000000000007f872, 0x000000000c2f1d63, 0x00000000003ee1ff,
  0x0000000000000000, 0x000000000007f4a1, 0x000000000bfeb820, 0x00000000003ee1fe,
  0x0000000000000000, 0x0000000000079d07, 0x000000000bcf076a, 0x00000000003ee1fe,
  0x0000000000000000, 0x0000000000073a2f, 0x000000000ba00d8d, 0x00000000003ee1fd]

/-- The node `a = 1536` passes its test. -/
theorem periodNodeOk_node1536 : periodNodeOk periodBounds48 1536 = true := by
  cega

/-- The node `a = 1537` passes its test. -/
theorem periodNodeOk_node1537 : periodNodeOk periodBounds48 1537 = true := by
  cega

/-- The node `a = 1538` passes its test. -/
theorem periodNodeOk_node1538 : periodNodeOk periodBounds48 1538 = true := by
  cega

/-- The node `a = 1539` passes its test. -/
theorem periodNodeOk_node1539 : periodNodeOk periodBounds48 1539 = true := by
  cega

/-- The node `a = 1540` passes its test. -/
theorem periodNodeOk_node1540 : periodNodeOk periodBounds48 1540 = true := by
  cega

/-- The node `a = 1541` passes its test. -/
theorem periodNodeOk_node1541 : periodNodeOk periodBounds48 1541 = true := by
  cega

/-- The node `a = 1542` passes its test. -/
theorem periodNodeOk_node1542 : periodNodeOk periodBounds48 1542 = true := by
  cega

/-- The node `a = 1543` passes its test. -/
theorem periodNodeOk_node1543 : periodNodeOk periodBounds48 1543 = true := by
  cega

/-- The node `a = 1544` passes its test. -/
theorem periodNodeOk_node1544 : periodNodeOk periodBounds48 1544 = true := by
  cega

/-- The node `a = 1545` passes its test. -/
theorem periodNodeOk_node1545 : periodNodeOk periodBounds48 1545 = true := by
  cega

/-- The node `a = 1546` passes its test. -/
theorem periodNodeOk_node1546 : periodNodeOk periodBounds48 1546 = true := by
  cega

/-- The node `a = 1547` passes its test. -/
theorem periodNodeOk_node1547 : periodNodeOk periodBounds48 1547 = true := by
  cega

/-- The node `a = 1548` passes its test. -/
theorem periodNodeOk_node1548 : periodNodeOk periodBounds48 1548 = true := by
  cega

/-- The node `a = 1549` passes its test. -/
theorem periodNodeOk_node1549 : periodNodeOk periodBounds48 1549 = true := by
  cega

/-- The node `a = 1550` passes its test. -/
theorem periodNodeOk_node1550 : periodNodeOk periodBounds48 1550 = true := by
  cega

/-- The node `a = 1551` passes its test. -/
theorem periodNodeOk_node1551 : periodNodeOk periodBounds48 1551 = true := by
  cega

/-- The node `a = 1552` passes its test. -/
theorem periodNodeOk_node1552 : periodNodeOk periodBounds48 1552 = true := by
  cega

/-- The node `a = 1553` passes its test. -/
theorem periodNodeOk_node1553 : periodNodeOk periodBounds48 1553 = true := by
  cega

/-- The node `a = 1554` passes its test. -/
theorem periodNodeOk_node1554 : periodNodeOk periodBounds48 1554 = true := by
  cega

/-- The node `a = 1555` passes its test. -/
theorem periodNodeOk_node1555 : periodNodeOk periodBounds48 1555 = true := by
  cega

/-- The node `a = 1556` passes its test. -/
theorem periodNodeOk_node1556 : periodNodeOk periodBounds48 1556 = true := by
  cega

/-- The node `a = 1557` passes its test. -/
theorem periodNodeOk_node1557 : periodNodeOk periodBounds48 1557 = true := by
  cega

/-- The node `a = 1558` passes its test. -/
theorem periodNodeOk_node1558 : periodNodeOk periodBounds48 1558 = true := by
  cega

/-- The node `a = 1559` passes its test. -/
theorem periodNodeOk_node1559 : periodNodeOk periodBounds48 1559 = true := by
  cega

/-- The node `a = 1560` passes its test. -/
theorem periodNodeOk_node1560 : periodNodeOk periodBounds48 1560 = true := by
  cega

/-- The node `a = 1561` passes its test. -/
theorem periodNodeOk_node1561 : periodNodeOk periodBounds48 1561 = true := by
  cega

/-- The node `a = 1562` passes its test. -/
theorem periodNodeOk_node1562 : periodNodeOk periodBounds48 1562 = true := by
  cega

/-- The node `a = 1563` passes its test. -/
theorem periodNodeOk_node1563 : periodNodeOk periodBounds48 1563 = true := by
  cega

/-- The node `a = 1564` passes its test. -/
theorem periodNodeOk_node1564 : periodNodeOk periodBounds48 1564 = true := by
  cega

/-- The node `a = 1565` passes its test. -/
theorem periodNodeOk_node1565 : periodNodeOk periodBounds48 1565 = true := by
  cega

/-- The node `a = 1566` passes its test. -/
theorem periodNodeOk_node1566 : periodNodeOk periodBounds48 1566 = true := by
  cega

/-- The node `a = 1567` passes its test. -/
theorem periodNodeOk_node1567 : periodNodeOk periodBounds48 1567 = true := by
  cega

/-- The nodes `1536 ≤ a ≤ 1567` pass their tests. -/
theorem periodNodeOk_block48 (a : ℕ) (h₁ : 1536 ≤ a) (h₂ : a < 1568) :
    periodNodeOk periodBounds48 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1536, periodNodeOk_node1537, periodNodeOk_node1538, periodNodeOk_node1539,
    periodNodeOk_node1540, periodNodeOk_node1541, periodNodeOk_node1542, periodNodeOk_node1543,
    periodNodeOk_node1544, periodNodeOk_node1545, periodNodeOk_node1546, periodNodeOk_node1547,
    periodNodeOk_node1548, periodNodeOk_node1549, periodNodeOk_node1550, periodNodeOk_node1551,
    periodNodeOk_node1552, periodNodeOk_node1553, periodNodeOk_node1554, periodNodeOk_node1555,
    periodNodeOk_node1556, periodNodeOk_node1557, periodNodeOk_node1558, periodNodeOk_node1559,
    periodNodeOk_node1560, periodNodeOk_node1561, periodNodeOk_node1562, periodNodeOk_node1563,
    periodNodeOk_node1564, periodNodeOk_node1565, periodNodeOk_node1566, periodNodeOk_node1567]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
