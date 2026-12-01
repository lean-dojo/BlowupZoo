/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes158
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5440 to 5471 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5440 ≤ a ≤ 5471`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `158` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds170`: the stored words of the 32 nodes.
* `periodNodeOk_node5440` to `periodNodeOk_node5471`: one node each.
* `periodNodeOk_block170`: the 32 nodes together.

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

/-- The stored words of the nodes `5440` to `5471`: four words of 64 bits a node, a node a line. -/
def periodBounds170 : List ℕ := [
  0x0000017fd576594b, 0x0000017fd582ece3, 0x000000006c9f4a52, 0x00000000003ee613,
  0x0000017deef5e11b, 0x0000017def0274b3, 0x000000006adb9ee6, 0x00000000003ee5f5,
  0x0000017c0d0c6047, 0x0000017c0d18f3df, 0x00000000691ff327, 0x00000000003ee5d8,
  0x0000017a3035ed3b, 0x0000017a304280d4, 0x00000000676c11e0, 0x00000000003ee5bb,
  0x00000178584cdada, 0x0000017858596e72, 0x0000000065bfc5c5, 0x00000000003ee59e,
  0x000001768491d297, 0x00000176849e662f, 0x00000000641adca5, 0x00000000003ee580,
  0x00000174b3d5ba89, 0x00000174b3e24e21, 0x00000000627d2a13, 0x00000000003ee562,
  0x00000172e4bc3568, 0x00000172e4c8c900, 0x0000000060e688ef, 0x00000000003ee545,
  0x000001711607ce1f, 0x00000171161461b7, 0x000000005f56db7f, 0x00000000003ee528,
  0x0000016f46dea722, 0x0000016f46eb3aba, 0x000000005dce0a10, 0x00000000003ee50d,
  0x0000016d76f872e4, 0x0000016d7705067c, 0x000000005c4c007b, 0x00000000003ee4f4,
  0x0000016ba6abf6bb, 0x0000016ba6b88a53, 0x000000005ad0ab19, 0x00000000003ee4dc,
  0x00000169d6d9d179, 0x00000169d6e66511, 0x00000000595bf3c5, 0x00000000003ee4c6,
  0x0000016808b9cbf5, 0x0000016808c65f8d, 0x0000000057edbfa8, 0x00000000003ee4b1,
  0x000001663d95ff30, 0x000001663da292c8, 0x000000005685ee2f, 0x00000000003ee49d,
  0x0000016476829ab7, 0x00000164768f2e4f, 0x0000000055245976, 0x00000000003ee48a,
  0x00000162b421a031, 0x00000162b42e33c9, 0x0000000053c8d7f1, 0x00000000003ee477,
  0x00000160f67f77a4, 0x00000160f68c0b3c, 0x0000000052733f0d, 0x00000000003ee464,
  0x0000015f3d10255a, 0x0000015f3d1cb8f2, 0x0000000051236619, 0x00000000003ee450,
  0x0000015d86cdf218, 0x0000015d86da85b0, 0x000000004fd928e4, 0x00000000003ee43d,
  0x0000015bd272df1b, 0x0000015bd27f72b3, 0x000000004e946971, 0x00000000003ee429,
  0x0000015a1ec00f9f, 0x0000015a1ecca337, 0x000000004d55106e, 0x00000000003ee416,
  0x000001586ac3136e, 0x000001586acfa706, 0x000000004c1b0c56, 0x00000000003ee403,
  0x00000156b6099e68, 0x00000156b6163200, 0x000000004ae64f6a, 0x00000000003ee3f2,
  0x0000015500b882a4, 0x0000015500c5163c, 0x0000000049b6cd0a, 0x00000000003ee3e1,
  0x000001534b817651, 0x000001534b8e09e9, 0x00000000488c76e9, 0x00000000003ee3d2,
  0x00000151977a86d0, 0x0000015197871a68, 0x0000000047673ad6, 0x00000000003ee3c5,
  0x0000014fe5e06e22, 0x0000014fe5ed01ba, 0x0000000046470175, 0x00000000003ee3b7,
  0x0000014e37d1281a, 0x0000014e37ddbbb2, 0x00000000452bae40, 0x00000000003ee3ab,
  0x0000014c8e0d8dfe, 0x0000014c8e1a2196, 0x00000000441520c4, 0x00000000003ee39f,
  0x0000014ae8cf44f0, 0x0000014ae8dbd888, 0x00000000430336cd, 0x00000000003ee392,
  0x0000014947bc2266, 0x0000014947c8b5fe, 0x0000000041f5cf07, 0x00000000003ee385]

/-- The node `a = 5440` passes its test. -/
theorem periodNodeOk_node5440 : periodNodeOk periodBounds170 5440 = true := by
  cega

/-- The node `a = 5441` passes its test. -/
theorem periodNodeOk_node5441 : periodNodeOk periodBounds170 5441 = true := by
  cega

/-- The node `a = 5442` passes its test. -/
theorem periodNodeOk_node5442 : periodNodeOk periodBounds170 5442 = true := by
  cega

/-- The node `a = 5443` passes its test. -/
theorem periodNodeOk_node5443 : periodNodeOk periodBounds170 5443 = true := by
  cega

/-- The node `a = 5444` passes its test. -/
theorem periodNodeOk_node5444 : periodNodeOk periodBounds170 5444 = true := by
  cega

/-- The node `a = 5445` passes its test. -/
theorem periodNodeOk_node5445 : periodNodeOk periodBounds170 5445 = true := by
  cega

/-- The node `a = 5446` passes its test. -/
theorem periodNodeOk_node5446 : periodNodeOk periodBounds170 5446 = true := by
  cega

/-- The node `a = 5447` passes its test. -/
theorem periodNodeOk_node5447 : periodNodeOk periodBounds170 5447 = true := by
  cega

/-- The node `a = 5448` passes its test. -/
theorem periodNodeOk_node5448 : periodNodeOk periodBounds170 5448 = true := by
  cega

/-- The node `a = 5449` passes its test. -/
theorem periodNodeOk_node5449 : periodNodeOk periodBounds170 5449 = true := by
  cega

/-- The node `a = 5450` passes its test. -/
theorem periodNodeOk_node5450 : periodNodeOk periodBounds170 5450 = true := by
  cega

/-- The node `a = 5451` passes its test. -/
theorem periodNodeOk_node5451 : periodNodeOk periodBounds170 5451 = true := by
  cega

/-- The node `a = 5452` passes its test. -/
theorem periodNodeOk_node5452 : periodNodeOk periodBounds170 5452 = true := by
  cega

/-- The node `a = 5453` passes its test. -/
theorem periodNodeOk_node5453 : periodNodeOk periodBounds170 5453 = true := by
  cega

/-- The node `a = 5454` passes its test. -/
theorem periodNodeOk_node5454 : periodNodeOk periodBounds170 5454 = true := by
  cega

/-- The node `a = 5455` passes its test. -/
theorem periodNodeOk_node5455 : periodNodeOk periodBounds170 5455 = true := by
  cega

/-- The node `a = 5456` passes its test. -/
theorem periodNodeOk_node5456 : periodNodeOk periodBounds170 5456 = true := by
  cega

/-- The node `a = 5457` passes its test. -/
theorem periodNodeOk_node5457 : periodNodeOk periodBounds170 5457 = true := by
  cega

/-- The node `a = 5458` passes its test. -/
theorem periodNodeOk_node5458 : periodNodeOk periodBounds170 5458 = true := by
  cega

/-- The node `a = 5459` passes its test. -/
theorem periodNodeOk_node5459 : periodNodeOk periodBounds170 5459 = true := by
  cega

/-- The node `a = 5460` passes its test. -/
theorem periodNodeOk_node5460 : periodNodeOk periodBounds170 5460 = true := by
  cega

/-- The node `a = 5461` passes its test. -/
theorem periodNodeOk_node5461 : periodNodeOk periodBounds170 5461 = true := by
  cega

/-- The node `a = 5462` passes its test. -/
theorem periodNodeOk_node5462 : periodNodeOk periodBounds170 5462 = true := by
  cega

/-- The node `a = 5463` passes its test. -/
theorem periodNodeOk_node5463 : periodNodeOk periodBounds170 5463 = true := by
  cega

/-- The node `a = 5464` passes its test. -/
theorem periodNodeOk_node5464 : periodNodeOk periodBounds170 5464 = true := by
  cega

/-- The node `a = 5465` passes its test. -/
theorem periodNodeOk_node5465 : periodNodeOk periodBounds170 5465 = true := by
  cega

/-- The node `a = 5466` passes its test. -/
theorem periodNodeOk_node5466 : periodNodeOk periodBounds170 5466 = true := by
  cega

/-- The node `a = 5467` passes its test. -/
theorem periodNodeOk_node5467 : periodNodeOk periodBounds170 5467 = true := by
  cega

/-- The node `a = 5468` passes its test. -/
theorem periodNodeOk_node5468 : periodNodeOk periodBounds170 5468 = true := by
  cega

/-- The node `a = 5469` passes its test. -/
theorem periodNodeOk_node5469 : periodNodeOk periodBounds170 5469 = true := by
  cega

/-- The node `a = 5470` passes its test. -/
theorem periodNodeOk_node5470 : periodNodeOk periodBounds170 5470 = true := by
  cega

/-- The node `a = 5471` passes its test. -/
theorem periodNodeOk_node5471 : periodNodeOk periodBounds170 5471 = true := by
  cega

/-- The nodes `5440 ≤ a ≤ 5471` pass their tests. -/
theorem periodNodeOk_block170 (a : ℕ) (h₁ : 5440 ≤ a) (h₂ : a < 5472) :
    periodNodeOk periodBounds170 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5440, periodNodeOk_node5441, periodNodeOk_node5442, periodNodeOk_node5443,
    periodNodeOk_node5444, periodNodeOk_node5445, periodNodeOk_node5446, periodNodeOk_node5447,
    periodNodeOk_node5448, periodNodeOk_node5449, periodNodeOk_node5450, periodNodeOk_node5451,
    periodNodeOk_node5452, periodNodeOk_node5453, periodNodeOk_node5454, periodNodeOk_node5455,
    periodNodeOk_node5456, periodNodeOk_node5457, periodNodeOk_node5458, periodNodeOk_node5459,
    periodNodeOk_node5460, periodNodeOk_node5461, periodNodeOk_node5462, periodNodeOk_node5463,
    periodNodeOk_node5464, periodNodeOk_node5465, periodNodeOk_node5466, periodNodeOk_node5467,
    periodNodeOk_node5468, periodNodeOk_node5469, periodNodeOk_node5470, periodNodeOk_node5471]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
