/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes37
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1568 to 1599 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1568 ≤ a ≤ 1599`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `37` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds49`: the stored words of the 32 nodes.
* `periodNodeOk_node1568` to `periodNodeOk_node1599`: one node each.
* `periodNodeOk_block49`: the 32 nodes together.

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

/-- The stored words of the nodes `1568` to `1599`: four words of 64 bits a node, a node a line. -/
def periodBounds49 : List ℕ := [
  0x0000000000000000, 0x0000000000071938, 0x000000000b71cca3, 0x00000000003ee1fd,
  0x0000000000000000, 0x0000000000074d4d, 0x000000000b444584, 0x00000000003ee1fd,
  0x0000000000000000, 0x000000000007a235, 0x000000000b177708, 0x00000000003ee1fc,
  0x0000000000000000, 0x000000000007c9e5, 0x000000000aeb5dbc, 0x00000000003ee1fc,
  0x0000000000000000, 0x0000000000079e56, 0x000000000abff41a, 0x00000000003ee1fc,
  0x0000000000000000, 0x0000000000074122, 0x000000000a953339, 0x00000000003ee1fc,
  0x0000000000000000, 0x000000000006ff50, 0x000000000a6b13c4, 0x00000000003ee1fb,
  0x0000000000000000, 0x0000000000071167, 0x000000000a418f0f, 0x00000000003ee1fb,
  0x0000000000000000, 0x0000000000076ca1, 0x000000000a18a000, 0x00000000003ee1fb,
  0x0000000000000000, 0x000000000007cb83, 0x0000000009f0439f, 0x00000000003ee1fb,
  0x0000000000000000, 0x000000000007e611, 0x0000000009c87930, 0x00000000003ee1fa,
  0x0000000000000000, 0x000000000007ab39, 0x0000000009a141d2, 0x00000000003ee1fa,
  0x0000000000000000, 0x0000000000074ccc, 0x00000000097a9fb6, 0x00000000003ee1fa,
  0x0000000000000000, 0x000000000007154b, 0x000000000954952a, 0x00000000003ee1fa,
  0x0000000000000000, 0x0000000000072b0f, 0x00000000092f2394, 0x00000000003ee1f9,
  0x0000000000000000, 0x00000000000772c5, 0x00000000090a4ab7, 0x00000000003ee1f9,
  0x0000000000000000, 0x000000000007a88c, 0x0000000008e6084b, 0x00000000003ee1f9,
  0x0000000000000000, 0x00000000000799d2, 0x0000000008c2580e, 0x00000000003ee1f9,
  0x0000000000000000, 0x0000000000074fb0, 0x00000000089f3449, 0x00000000003ee1f9,
  0x0000000000000000, 0x0000000000070720, 0x00000000087c96a0, 0x00000000003ee1f9,
  0x0000000000000000, 0x000000000006fe30, 0x00000000085a7909, 0x00000000003ee1f8,
  0x0000000000000000, 0x0000000000074076, 0x000000000838d6ad, 0x00000000003ee1f8,
  0x0000000000000000, 0x0000000000079d22, 0x000000000817ac84, 0x00000000003ee1f8,
  0x0000000000000000, 0x000000000007ce47, 0x0000000007f6f98c, 0x00000000003ee1f8,
  0x0000000000000000, 0x000000000007b0cb, 0x0000000007d6be90, 0x00000000003ee1f8,
  0x0000000000000000, 0x0000000000075f44, 0x0000000007b6fd8b, 0x00000000003ee1f8,
  0x0000000000000000, 0x0000000000071aae, 0x000000000797b8ce, 0x00000000003ee1f7,
  0x0000000000000000, 0x00000000000714fb, 0x000000000778f21d, 0x00000000003ee1f7,
  0x0000000000000000, 0x00000000000749a4, 0x00000000075aa9e7, 0x00000000003ee1f7,
  0x0000000000000000, 0x00000000000783f4, 0x00000000073cded6, 0x00000000003ee1f7,
  0x0000000000000000, 0x0000000000078cad, 0x00000000071f8dbd, 0x00000000003ee1f7,
  0x0000000000000000, 0x00000000000758ad, 0x000000000702b1f6, 0x00000000003ee1f7]

/-- The node `a = 1568` passes its test. -/
theorem periodNodeOk_node1568 : periodNodeOk periodBounds49 1568 = true := by
  cega

/-- The node `a = 1569` passes its test. -/
theorem periodNodeOk_node1569 : periodNodeOk periodBounds49 1569 = true := by
  cega

/-- The node `a = 1570` passes its test. -/
theorem periodNodeOk_node1570 : periodNodeOk periodBounds49 1570 = true := by
  cega

/-- The node `a = 1571` passes its test. -/
theorem periodNodeOk_node1571 : periodNodeOk periodBounds49 1571 = true := by
  cega

/-- The node `a = 1572` passes its test. -/
theorem periodNodeOk_node1572 : periodNodeOk periodBounds49 1572 = true := by
  cega

/-- The node `a = 1573` passes its test. -/
theorem periodNodeOk_node1573 : periodNodeOk periodBounds49 1573 = true := by
  cega

/-- The node `a = 1574` passes its test. -/
theorem periodNodeOk_node1574 : periodNodeOk periodBounds49 1574 = true := by
  cega

/-- The node `a = 1575` passes its test. -/
theorem periodNodeOk_node1575 : periodNodeOk periodBounds49 1575 = true := by
  cega

/-- The node `a = 1576` passes its test. -/
theorem periodNodeOk_node1576 : periodNodeOk periodBounds49 1576 = true := by
  cega

/-- The node `a = 1577` passes its test. -/
theorem periodNodeOk_node1577 : periodNodeOk periodBounds49 1577 = true := by
  cega

/-- The node `a = 1578` passes its test. -/
theorem periodNodeOk_node1578 : periodNodeOk periodBounds49 1578 = true := by
  cega

/-- The node `a = 1579` passes its test. -/
theorem periodNodeOk_node1579 : periodNodeOk periodBounds49 1579 = true := by
  cega

/-- The node `a = 1580` passes its test. -/
theorem periodNodeOk_node1580 : periodNodeOk periodBounds49 1580 = true := by
  cega

/-- The node `a = 1581` passes its test. -/
theorem periodNodeOk_node1581 : periodNodeOk periodBounds49 1581 = true := by
  cega

/-- The node `a = 1582` passes its test. -/
theorem periodNodeOk_node1582 : periodNodeOk periodBounds49 1582 = true := by
  cega

/-- The node `a = 1583` passes its test. -/
theorem periodNodeOk_node1583 : periodNodeOk periodBounds49 1583 = true := by
  cega

/-- The node `a = 1584` passes its test. -/
theorem periodNodeOk_node1584 : periodNodeOk periodBounds49 1584 = true := by
  cega

/-- The node `a = 1585` passes its test. -/
theorem periodNodeOk_node1585 : periodNodeOk periodBounds49 1585 = true := by
  cega

/-- The node `a = 1586` passes its test. -/
theorem periodNodeOk_node1586 : periodNodeOk periodBounds49 1586 = true := by
  cega

/-- The node `a = 1587` passes its test. -/
theorem periodNodeOk_node1587 : periodNodeOk periodBounds49 1587 = true := by
  cega

/-- The node `a = 1588` passes its test. -/
theorem periodNodeOk_node1588 : periodNodeOk periodBounds49 1588 = true := by
  cega

/-- The node `a = 1589` passes its test. -/
theorem periodNodeOk_node1589 : periodNodeOk periodBounds49 1589 = true := by
  cega

/-- The node `a = 1590` passes its test. -/
theorem periodNodeOk_node1590 : periodNodeOk periodBounds49 1590 = true := by
  cega

/-- The node `a = 1591` passes its test. -/
theorem periodNodeOk_node1591 : periodNodeOk periodBounds49 1591 = true := by
  cega

/-- The node `a = 1592` passes its test. -/
theorem periodNodeOk_node1592 : periodNodeOk periodBounds49 1592 = true := by
  cega

/-- The node `a = 1593` passes its test. -/
theorem periodNodeOk_node1593 : periodNodeOk periodBounds49 1593 = true := by
  cega

/-- The node `a = 1594` passes its test. -/
theorem periodNodeOk_node1594 : periodNodeOk periodBounds49 1594 = true := by
  cega

/-- The node `a = 1595` passes its test. -/
theorem periodNodeOk_node1595 : periodNodeOk periodBounds49 1595 = true := by
  cega

/-- The node `a = 1596` passes its test. -/
theorem periodNodeOk_node1596 : periodNodeOk periodBounds49 1596 = true := by
  cega

/-- The node `a = 1597` passes its test. -/
theorem periodNodeOk_node1597 : periodNodeOk periodBounds49 1597 = true := by
  cega

/-- The node `a = 1598` passes its test. -/
theorem periodNodeOk_node1598 : periodNodeOk periodBounds49 1598 = true := by
  cega

/-- The node `a = 1599` passes its test. -/
theorem periodNodeOk_node1599 : periodNodeOk periodBounds49 1599 = true := by
  cega

/-- The nodes `1568 ≤ a ≤ 1599` pass their tests. -/
theorem periodNodeOk_block49 (a : ℕ) (h₁ : 1568 ≤ a) (h₂ : a < 1600) :
    periodNodeOk periodBounds49 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1568, periodNodeOk_node1569, periodNodeOk_node1570, periodNodeOk_node1571,
    periodNodeOk_node1572, periodNodeOk_node1573, periodNodeOk_node1574, periodNodeOk_node1575,
    periodNodeOk_node1576, periodNodeOk_node1577, periodNodeOk_node1578, periodNodeOk_node1579,
    periodNodeOk_node1580, periodNodeOk_node1581, periodNodeOk_node1582, periodNodeOk_node1583,
    periodNodeOk_node1584, periodNodeOk_node1585, periodNodeOk_node1586, periodNodeOk_node1587,
    periodNodeOk_node1588, periodNodeOk_node1589, periodNodeOk_node1590, periodNodeOk_node1591,
    periodNodeOk_node1592, periodNodeOk_node1593, periodNodeOk_node1594, periodNodeOk_node1595,
    periodNodeOk_node1596, periodNodeOk_node1597, periodNodeOk_node1598, periodNodeOk_node1599]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
