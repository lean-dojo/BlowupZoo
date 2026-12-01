/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes33
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1440 to 1471 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1440 ≤ a ≤ 1471`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `33` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds45`: the stored words of the 32 nodes.
* `periodNodeOk_node1440` to `periodNodeOk_node1471`: one node each.
* `periodNodeOk_block45`: the 32 nodes together.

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

/-- The stored words of the nodes `1440` to `1471`: four words of 64 bits a node, a node a line. -/
def periodBounds45 : List ℕ := [
  0x0000000000000000, 0x000000000007ef9a, 0x0000000053f019bd, 0x00000000003ee477,
  0x0000000000000000, 0x000000000007315e, 0x000000005299da50, 0x00000000003ee464,
  0x0000000000000000, 0x000000000007680f, 0x0000000051495dd0, 0x00000000003ee450,
  0x0000000000000000, 0x0000000000085ede, 0x000000004ffe7f88, 0x00000000003ee43d,
  0x0000000000000000, 0x000000000009475d, 0x000000004eb920f5, 0x00000000003ee429,
  0x0000000000000000, 0x00000000000964ff, 0x000000004d792a56, 0x00000000003ee416,
  0x0000000000000000, 0x000000000008a6ba, 0x000000004c3e89e6, 0x00000000003ee403,
  0x0000000000000000, 0x000000000007b118, 0x000000004b0931df, 0x00000000003ee3f2,
  0x0000000000000000, 0x00000000000752bc, 0x0000000049d915d2, 0x00000000003ee3e1,
  0x0000000000000000, 0x000000000007d893, 0x0000000048ae27cf, 0x00000000003ee3d2,
  0x0000000000000000, 0x000000000008cfa5, 0x0000000047885613, 0x00000000003ee3c5,
  0x0000000000000000, 0x0000000000096647, 0x00000000466789af, 0x00000000003ee3b7,
  0x0000000000000000, 0x0000000000091a7f, 0x00000000454ba66c, 0x00000000003ee3ab,
  0x0000000000000000, 0x0000000000082502, 0x0000000044348bf7, 0x00000000003ee39f,
  0x0000000000000000, 0x0000000000074981, 0x0000000043221807, 0x00000000003ee392,
  0x0000000000000000, 0x0000000000073555, 0x0000000042142903, 0x00000000003ee385,
  0x0000000000000000, 0x000000000007f262, 0x00000000410aa090, 0x00000000003ee379,
  0x0000000000000000, 0x000000000008e1ad, 0x0000000040056576, 0x00000000003ee36b,
  0x0000000000000000, 0x0000000000094011, 0x000000003f04647c, 0x00000000003ee35f,
  0x0000000000000000, 0x000000000008c61c, 0x000000003e079006, 0x00000000003ee352,
  0x0000000000000000, 0x000000000007df91, 0x000000003d0ede91, 0x00000000003ee346,
  0x0000000000000000, 0x0000000000074ecd, 0x000000003c1a486b, 0x00000000003ee33b,
  0x0000000000000000, 0x0000000000078a9a, 0x000000003b29c520, 0x00000000003ee331,
  0x0000000000000000, 0x0000000000085d01, 0x000000003a3d4936, 0x00000000003ee327,
  0x0000000000000000, 0x0000000000091225, 0x000000003954c4ad, 0x00000000003ee31e,
  0x0000000000000000, 0x0000000000090e92, 0x0000000038702297, 0x00000000003ee316,
  0x0000000000000000, 0x0000000000084fd1, 0x00000000378f49d8, 0x00000000003ee30e,
  0x0000000000000000, 0x0000000000076da3, 0x0000000036b21ee1, 0x00000000003ee306,
  0x0000000000000000, 0x0000000000071c6c, 0x0000000035d88606, 0x00000000003ee2fe,
  0x0000000000000000, 0x0000000000079984, 0x00000000350265d8, 0x00000000003ee2f5,
  0x0000000000000000, 0x0000000000087ad9, 0x00000000342fa91a, 0x00000000003ee2ed,
  0x0000000000000000, 0x0000000000090822, 0x0000000033603fcb, 0x00000000003ee2e4]

/-- The node `a = 1440` passes its test. -/
theorem periodNodeOk_node1440 : periodNodeOk periodBounds45 1440 = true := by
  cega

/-- The node `a = 1441` passes its test. -/
theorem periodNodeOk_node1441 : periodNodeOk periodBounds45 1441 = true := by
  cega

/-- The node `a = 1442` passes its test. -/
theorem periodNodeOk_node1442 : periodNodeOk periodBounds45 1442 = true := by
  cega

/-- The node `a = 1443` passes its test. -/
theorem periodNodeOk_node1443 : periodNodeOk periodBounds45 1443 = true := by
  cega

/-- The node `a = 1444` passes its test. -/
theorem periodNodeOk_node1444 : periodNodeOk periodBounds45 1444 = true := by
  cega

/-- The node `a = 1445` passes its test. -/
theorem periodNodeOk_node1445 : periodNodeOk periodBounds45 1445 = true := by
  cega

/-- The node `a = 1446` passes its test. -/
theorem periodNodeOk_node1446 : periodNodeOk periodBounds45 1446 = true := by
  cega

/-- The node `a = 1447` passes its test. -/
theorem periodNodeOk_node1447 : periodNodeOk periodBounds45 1447 = true := by
  cega

/-- The node `a = 1448` passes its test. -/
theorem periodNodeOk_node1448 : periodNodeOk periodBounds45 1448 = true := by
  cega

/-- The node `a = 1449` passes its test. -/
theorem periodNodeOk_node1449 : periodNodeOk periodBounds45 1449 = true := by
  cega

/-- The node `a = 1450` passes its test. -/
theorem periodNodeOk_node1450 : periodNodeOk periodBounds45 1450 = true := by
  cega

/-- The node `a = 1451` passes its test. -/
theorem periodNodeOk_node1451 : periodNodeOk periodBounds45 1451 = true := by
  cega

/-- The node `a = 1452` passes its test. -/
theorem periodNodeOk_node1452 : periodNodeOk periodBounds45 1452 = true := by
  cega

/-- The node `a = 1453` passes its test. -/
theorem periodNodeOk_node1453 : periodNodeOk periodBounds45 1453 = true := by
  cega

/-- The node `a = 1454` passes its test. -/
theorem periodNodeOk_node1454 : periodNodeOk periodBounds45 1454 = true := by
  cega

/-- The node `a = 1455` passes its test. -/
theorem periodNodeOk_node1455 : periodNodeOk periodBounds45 1455 = true := by
  cega

/-- The node `a = 1456` passes its test. -/
theorem periodNodeOk_node1456 : periodNodeOk periodBounds45 1456 = true := by
  cega

/-- The node `a = 1457` passes its test. -/
theorem periodNodeOk_node1457 : periodNodeOk periodBounds45 1457 = true := by
  cega

/-- The node `a = 1458` passes its test. -/
theorem periodNodeOk_node1458 : periodNodeOk periodBounds45 1458 = true := by
  cega

/-- The node `a = 1459` passes its test. -/
theorem periodNodeOk_node1459 : periodNodeOk periodBounds45 1459 = true := by
  cega

/-- The node `a = 1460` passes its test. -/
theorem periodNodeOk_node1460 : periodNodeOk periodBounds45 1460 = true := by
  cega

/-- The node `a = 1461` passes its test. -/
theorem periodNodeOk_node1461 : periodNodeOk periodBounds45 1461 = true := by
  cega

/-- The node `a = 1462` passes its test. -/
theorem periodNodeOk_node1462 : periodNodeOk periodBounds45 1462 = true := by
  cega

/-- The node `a = 1463` passes its test. -/
theorem periodNodeOk_node1463 : periodNodeOk periodBounds45 1463 = true := by
  cega

/-- The node `a = 1464` passes its test. -/
theorem periodNodeOk_node1464 : periodNodeOk periodBounds45 1464 = true := by
  cega

/-- The node `a = 1465` passes its test. -/
theorem periodNodeOk_node1465 : periodNodeOk periodBounds45 1465 = true := by
  cega

/-- The node `a = 1466` passes its test. -/
theorem periodNodeOk_node1466 : periodNodeOk periodBounds45 1466 = true := by
  cega

/-- The node `a = 1467` passes its test. -/
theorem periodNodeOk_node1467 : periodNodeOk periodBounds45 1467 = true := by
  cega

/-- The node `a = 1468` passes its test. -/
theorem periodNodeOk_node1468 : periodNodeOk periodBounds45 1468 = true := by
  cega

/-- The node `a = 1469` passes its test. -/
theorem periodNodeOk_node1469 : periodNodeOk periodBounds45 1469 = true := by
  cega

/-- The node `a = 1470` passes its test. -/
theorem periodNodeOk_node1470 : periodNodeOk periodBounds45 1470 = true := by
  cega

/-- The node `a = 1471` passes its test. -/
theorem periodNodeOk_node1471 : periodNodeOk periodBounds45 1471 = true := by
  cega

/-- The nodes `1440 ≤ a ≤ 1471` pass their tests. -/
theorem periodNodeOk_block45 (a : ℕ) (h₁ : 1440 ≤ a) (h₂ : a < 1472) :
    periodNodeOk periodBounds45 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1440, periodNodeOk_node1441, periodNodeOk_node1442, periodNodeOk_node1443,
    periodNodeOk_node1444, periodNodeOk_node1445, periodNodeOk_node1446, periodNodeOk_node1447,
    periodNodeOk_node1448, periodNodeOk_node1449, periodNodeOk_node1450, periodNodeOk_node1451,
    periodNodeOk_node1452, periodNodeOk_node1453, periodNodeOk_node1454, periodNodeOk_node1455,
    periodNodeOk_node1456, periodNodeOk_node1457, periodNodeOk_node1458, periodNodeOk_node1459,
    periodNodeOk_node1460, periodNodeOk_node1461, periodNodeOk_node1462, periodNodeOk_node1463,
    periodNodeOk_node1464, periodNodeOk_node1465, periodNodeOk_node1466, periodNodeOk_node1467,
    periodNodeOk_node1468, periodNodeOk_node1469, periodNodeOk_node1470, periodNodeOk_node1471]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
