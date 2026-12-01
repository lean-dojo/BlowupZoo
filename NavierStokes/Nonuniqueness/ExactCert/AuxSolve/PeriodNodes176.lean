/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes164
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5632 to 5663 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5632 ≤ a ≤ 5663`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `164` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds176`: the stored words of the 32 nodes.
* `periodNodeOk_node5632` to `periodNodeOk_node5663`: one node each.
* `periodNodeOk_block176`: the 32 nodes together.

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

/-- The stored words of the nodes `5632` to `5663`: four words of 64 bits a node, a node a line. -/
def periodBounds176 : List ℕ := [
  0x0000008a9b4a6f5a, 0x0000008a9b5702f2, 0x000000000553e5ed, 0x00000000003ee1f5,
  0x00000089cacd493f, 0x00000089cad9dcd8, 0x00000000053dee05, 0x00000000003ee1f5,
  0x00000088fa931175, 0x00000088fa9fa50d, 0x000000000528461b, 0x00000000003ee1f5,
  0x000000882a201cc1, 0x000000882a2cb059, 0x000000000512ef9b, 0x00000000003ee1f5,
  0x000000875937cfb4, 0x000000875944634c, 0x0000000004fdec97, 0x00000000003ee1f5,
  0x0000008687e8f8d6, 0x0000008687f58c6e, 0x0000000004e93f10, 0x00000000003ee1f5,
  0x00000085b6899bc7, 0x00000085b6962f60, 0x0000000004d4e842, 0x00000000003ee1f5,
  0x00000084e5a35712, 0x00000084e5afeaaa, 0x0000000004c0e824, 0x00000000003ee1f5,
  0x0000008415d4d829, 0x0000008415e16bc1, 0x0000000004ad3d2c, 0x00000000003ee1f5,
  0x0000008347af120e, 0x0000008347bba5a6, 0x000000000499e46c, 0x00000000003ee1f5,
  0x000000827b95ba2c, 0x000000827ba24dc4, 0x000000000486d9fd, 0x00000000003ee1f5,
  0x00000081b1a9cdc6, 0x00000081b1b6615e, 0x000000000474199d, 0x00000000003ee1f5,
  0x00000080e9c2b837, 0x00000080e9cf4bcf, 0x0000000004619f62, 0x00000000003ee1f5,
  0x0000008023778a94, 0x0000008023841e2c, 0x00000000044f6858, 0x00000000003ee1f5,
  0x0000007f5e3632ff, 0x0000007f5e42c697, 0x00000000043d72e2, 0x00000000003ee1f5,
  0x0000007e996389fa, 0x0000007e99701d92, 0x00000000042bbed9, 0x00000000003ee1f5,
  0x0000007dd47d17a1, 0x0000007dd489ab39, 0x00000000041a4d4e, 0x00000000003ee1f5,
  0x0000007d0f351cdb, 0x0000007d0f41b073, 0x0000000004092016, 0x00000000003ee1f4,
  0x0000007c4982c955, 0x0000007c498f5ced, 0x0000000003f83926, 0x00000000003ee1f4,
  0x0000007b83a33caf, 0x0000007b83afd047, 0x0000000003e799ed, 0x00000000003ee1f4,
  0x0000007abe0b54c0, 0x0000007abe17e858, 0x0000000003d742d4, 0x00000000003ee1f4,
  0x00000079f94d93aa, 0x00000079f95a2742, 0x0000000003c732f3, 0x00000000003ee1f4,
  0x0000007935f9e540, 0x00000079360678d8, 0x0000000003b76815, 0x00000000003ee1f4,
  0x00000078747e4293, 0x00000078748ad62b, 0x0000000003a7df07, 0x00000000003ee1f4,
  0x00000077b50ef0fb, 0x00000077b51b8493, 0x0000000003989417, 0x00000000003ee1f4,
  0x00000076f79b7144, 0x00000076f7a804dc, 0x00000000038983b3, 0x00000000003ee1f4,
  0x000000763bd27729, 0x000000763bdf0ac1, 0x00000000037aab00, 0x00000000003ee1f4,
  0x000000758133fcb9, 0x0000007581409051, 0x00000000036c0842, 0x00000000003ee1f4,
  0x00000074c72d6b23, 0x00000074c739febb, 0x00000000035d9b09, 0x00000000003ee1f4,
  0x000000740d3997e9, 0x000000740d462b81, 0x00000000034f6410, 0x00000000003ee1f4,
  0x0000007352fd8404, 0x00000073530a179c, 0x00000000034164e6, 0x00000000003ee1f4,
  0x00000072985b9520, 0x00000072986828b8, 0x0000000003339f5e, 0x00000000003ee1f4]

/-- The node `a = 5632` passes its test. -/
theorem periodNodeOk_node5632 : periodNodeOk periodBounds176 5632 = true := by
  cega

/-- The node `a = 5633` passes its test. -/
theorem periodNodeOk_node5633 : periodNodeOk periodBounds176 5633 = true := by
  cega

/-- The node `a = 5634` passes its test. -/
theorem periodNodeOk_node5634 : periodNodeOk periodBounds176 5634 = true := by
  cega

/-- The node `a = 5635` passes its test. -/
theorem periodNodeOk_node5635 : periodNodeOk periodBounds176 5635 = true := by
  cega

/-- The node `a = 5636` passes its test. -/
theorem periodNodeOk_node5636 : periodNodeOk periodBounds176 5636 = true := by
  cega

/-- The node `a = 5637` passes its test. -/
theorem periodNodeOk_node5637 : periodNodeOk periodBounds176 5637 = true := by
  cega

/-- The node `a = 5638` passes its test. -/
theorem periodNodeOk_node5638 : periodNodeOk periodBounds176 5638 = true := by
  cega

/-- The node `a = 5639` passes its test. -/
theorem periodNodeOk_node5639 : periodNodeOk periodBounds176 5639 = true := by
  cega

/-- The node `a = 5640` passes its test. -/
theorem periodNodeOk_node5640 : periodNodeOk periodBounds176 5640 = true := by
  cega

/-- The node `a = 5641` passes its test. -/
theorem periodNodeOk_node5641 : periodNodeOk periodBounds176 5641 = true := by
  cega

/-- The node `a = 5642` passes its test. -/
theorem periodNodeOk_node5642 : periodNodeOk periodBounds176 5642 = true := by
  cega

/-- The node `a = 5643` passes its test. -/
theorem periodNodeOk_node5643 : periodNodeOk periodBounds176 5643 = true := by
  cega

/-- The node `a = 5644` passes its test. -/
theorem periodNodeOk_node5644 : periodNodeOk periodBounds176 5644 = true := by
  cega

/-- The node `a = 5645` passes its test. -/
theorem periodNodeOk_node5645 : periodNodeOk periodBounds176 5645 = true := by
  cega

/-- The node `a = 5646` passes its test. -/
theorem periodNodeOk_node5646 : periodNodeOk periodBounds176 5646 = true := by
  cega

/-- The node `a = 5647` passes its test. -/
theorem periodNodeOk_node5647 : periodNodeOk periodBounds176 5647 = true := by
  cega

/-- The node `a = 5648` passes its test. -/
theorem periodNodeOk_node5648 : periodNodeOk periodBounds176 5648 = true := by
  cega

/-- The node `a = 5649` passes its test. -/
theorem periodNodeOk_node5649 : periodNodeOk periodBounds176 5649 = true := by
  cega

/-- The node `a = 5650` passes its test. -/
theorem periodNodeOk_node5650 : periodNodeOk periodBounds176 5650 = true := by
  cega

/-- The node `a = 5651` passes its test. -/
theorem periodNodeOk_node5651 : periodNodeOk periodBounds176 5651 = true := by
  cega

/-- The node `a = 5652` passes its test. -/
theorem periodNodeOk_node5652 : periodNodeOk periodBounds176 5652 = true := by
  cega

/-- The node `a = 5653` passes its test. -/
theorem periodNodeOk_node5653 : periodNodeOk periodBounds176 5653 = true := by
  cega

/-- The node `a = 5654` passes its test. -/
theorem periodNodeOk_node5654 : periodNodeOk periodBounds176 5654 = true := by
  cega

/-- The node `a = 5655` passes its test. -/
theorem periodNodeOk_node5655 : periodNodeOk periodBounds176 5655 = true := by
  cega

/-- The node `a = 5656` passes its test. -/
theorem periodNodeOk_node5656 : periodNodeOk periodBounds176 5656 = true := by
  cega

/-- The node `a = 5657` passes its test. -/
theorem periodNodeOk_node5657 : periodNodeOk periodBounds176 5657 = true := by
  cega

/-- The node `a = 5658` passes its test. -/
theorem periodNodeOk_node5658 : periodNodeOk periodBounds176 5658 = true := by
  cega

/-- The node `a = 5659` passes its test. -/
theorem periodNodeOk_node5659 : periodNodeOk periodBounds176 5659 = true := by
  cega

/-- The node `a = 5660` passes its test. -/
theorem periodNodeOk_node5660 : periodNodeOk periodBounds176 5660 = true := by
  cega

/-- The node `a = 5661` passes its test. -/
theorem periodNodeOk_node5661 : periodNodeOk periodBounds176 5661 = true := by
  cega

/-- The node `a = 5662` passes its test. -/
theorem periodNodeOk_node5662 : periodNodeOk periodBounds176 5662 = true := by
  cega

/-- The node `a = 5663` passes its test. -/
theorem periodNodeOk_node5663 : periodNodeOk periodBounds176 5663 = true := by
  cega

/-- The nodes `5632 ≤ a ≤ 5663` pass their tests. -/
theorem periodNodeOk_block176 (a : ℕ) (h₁ : 5632 ≤ a) (h₂ : a < 5664) :
    periodNodeOk periodBounds176 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5632, periodNodeOk_node5633, periodNodeOk_node5634, periodNodeOk_node5635,
    periodNodeOk_node5636, periodNodeOk_node5637, periodNodeOk_node5638, periodNodeOk_node5639,
    periodNodeOk_node5640, periodNodeOk_node5641, periodNodeOk_node5642, periodNodeOk_node5643,
    periodNodeOk_node5644, periodNodeOk_node5645, periodNodeOk_node5646, periodNodeOk_node5647,
    periodNodeOk_node5648, periodNodeOk_node5649, periodNodeOk_node5650, periodNodeOk_node5651,
    periodNodeOk_node5652, periodNodeOk_node5653, periodNodeOk_node5654, periodNodeOk_node5655,
    periodNodeOk_node5656, periodNodeOk_node5657, periodNodeOk_node5658, periodNodeOk_node5659,
    periodNodeOk_node5660, periodNodeOk_node5661, periodNodeOk_node5662, periodNodeOk_node5663]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
