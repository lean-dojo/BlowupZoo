/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes133
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4640 to 4671 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4640 ≤ a ≤ 4671`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `133` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds145`: the stored words of the 32 nodes.
* `periodNodeOk_node4640` to `periodNodeOk_node4671`: one node each.
* `periodNodeOk_block145`: the 32 nodes together.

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

/-- The stored words of the nodes `4640` to `4671`: four words of 64 bits a node, a node a line. -/
def periodBounds145 : List ℕ := [
  0x000c1e1560124836, 0x000c1e15601edbce, 0x00000871e1807d9d, 0x0000003ec10b1516,
  0x000c1297b0b9f430, 0x000c1297b0c687c8, 0x000008aab98b3f60, 0x000000405f19a420,
  0x000c071a08e2aeb5, 0x000c071a08ef424d, 0x000008e52e4ca2c0, 0x00000042080b43d7,
  0x000bfb9e5b05012a, 0x000bfb9e5b1194c2, 0x000009214c8d9a6d, 0x00000043bc2c8fc4,
  0x000bf025ecb6ca45, 0x000bf025ecc35ddd, 0x0000095f217ecd2d, 0x000000457bcc6657,
  0x000be4b12e5bf7b0, 0x000be4b12e688b48, 0x0000099ebabc5530, 0x00000047473c0077,
  0x000bd93fc49827dd, 0x000bd93fc4a4bb75, 0x000009e0265264ab, 0x000000491ecf01e2,
  0x000bcdd0c07f8b40, 0x000bcdd0c08c1ed8, 0x00000a2372c29b5e, 0x0000004b02db81d6,
  0x000bc262f963373b, 0x000bc262f96fcad3, 0x00000a68af09b61a, 0x0000004cf3ba0d46,
  0x000bb6f573ec3362, 0x000bb6f573f8c6fa, 0x00000aafeaa530fe, 0x0000004ef1c5a560,
  0x000bab87bf8b79cc, 0x000bab87bf980d64, 0x00000af935987b75, 0x00000050fd5bbe32,
  0x000ba01a35a6b0a7, 0x000ba01a35b3443f, 0x00000b44a071789b, 0x0000005316dc4153,
  0x000b94ae0cd3f258, 0x000b94ae0ce085f0, 0x00000b923c4c32eb, 0x000000553ea997cc,
  0x000b89453c5cf555, 0x000b89453c6988ed, 0x00000be21ad5dcf5, 0x000000577528bcea,
  0x000b7de236e0e3d2, 0x000b7de236ed776a, 0x00000c344e4f67c8, 0x00000059bac159cf,
  0x000b72878bd6f64b, 0x000b72878be389e3, 0x00000c88e99017b6, 0x0000005c0fdde79a,
  0x000b673784ed1394, 0x000b673784f9a72c, 0x00000ce000088a0e, 0x0000005e74ebd494,
  0x000b5bf3d4b2e540, 0x000b5bf3d4bf78d8, 0x00000d39a5c68f67, 0x00000060ea5ba7fe,
  0x000b50bd67c16333, 0x000b50bd67cdf6cb, 0x00000d95ef7a1890, 0x0000006370a12063,
  0x000b459461b04b5b, 0x000b459461bcdef3, 0x00000df4f27b4067, 0x0000006608334983,
  0x000b3a78457cf48a, 0x000b3a7845898822, 0x00000e56c4d144e5, 0x00000068b18c88a9,
  0x000b2f683fa1eed7, 0x000b2f683fae826f, 0x00000ebb7d3a127b, 0x0000006b6d2aa08e,
  0x000b246380fdd3d9, 0x000b2463810a6771, 0x00000f233331e8ca, 0x0000006e3b8eafc8,
  0x000b19699644654e, 0x000b19699650f8e6, 0x00000f8dfefa9d85, 0x000000711d3d2e33,
  0x000b0e7aa8c3d1df, 0x000b0e7aa8d06577, 0x00000ffbf9a21b9d, 0x0000007412bdee13,
  0x000b03979a8b213f, 0x000b03979a97b4d7, 0x0000106d3d07ec66, 0x000000771c9c2507,
  0x000af8c1f848f9c1, 0x000af8c1f8558d59, 0x000010e1e3e1d450, 0x0000007a3b667f4b,
  0x000aedfbc4a8e6dd, 0x000aedfbc4b57a75, 0x0000115a09bfc89b, 0x0000007d6faf3d6d,
  0x000ae3472961e008, 0x000ae347296e73a0, 0x000011d5cb0fb105, 0x00000080ba0c5a5a,
  0x000ad8a61fafa845, 0x000ad8a61fbc3bdd, 0x0000125545217e78, 0x000000841b17b5a5,
  0x000ace1a2368f551, 0x000ace1a237588e9, 0x000012d8962c179c, 0x00000087936f3cc7,
  0x000ac3a4011f3b94, 0x000ac3a4012bcf2c, 0x0000135fdd537782, 0x0000008b23b50e47]

/-- The node `a = 4640` passes its test. -/
theorem periodNodeOk_node4640 : periodNodeOk periodBounds145 4640 = true := by
  cega

/-- The node `a = 4641` passes its test. -/
theorem periodNodeOk_node4641 : periodNodeOk periodBounds145 4641 = true := by
  cega

/-- The node `a = 4642` passes its test. -/
theorem periodNodeOk_node4642 : periodNodeOk periodBounds145 4642 = true := by
  cega

/-- The node `a = 4643` passes its test. -/
theorem periodNodeOk_node4643 : periodNodeOk periodBounds145 4643 = true := by
  cega

/-- The node `a = 4644` passes its test. -/
theorem periodNodeOk_node4644 : periodNodeOk periodBounds145 4644 = true := by
  cega

/-- The node `a = 4645` passes its test. -/
theorem periodNodeOk_node4645 : periodNodeOk periodBounds145 4645 = true := by
  cega

/-- The node `a = 4646` passes its test. -/
theorem periodNodeOk_node4646 : periodNodeOk periodBounds145 4646 = true := by
  cega

/-- The node `a = 4647` passes its test. -/
theorem periodNodeOk_node4647 : periodNodeOk periodBounds145 4647 = true := by
  cega

/-- The node `a = 4648` passes its test. -/
theorem periodNodeOk_node4648 : periodNodeOk periodBounds145 4648 = true := by
  cega

/-- The node `a = 4649` passes its test. -/
theorem periodNodeOk_node4649 : periodNodeOk periodBounds145 4649 = true := by
  cega

/-- The node `a = 4650` passes its test. -/
theorem periodNodeOk_node4650 : periodNodeOk periodBounds145 4650 = true := by
  cega

/-- The node `a = 4651` passes its test. -/
theorem periodNodeOk_node4651 : periodNodeOk periodBounds145 4651 = true := by
  cega

/-- The node `a = 4652` passes its test. -/
theorem periodNodeOk_node4652 : periodNodeOk periodBounds145 4652 = true := by
  cega

/-- The node `a = 4653` passes its test. -/
theorem periodNodeOk_node4653 : periodNodeOk periodBounds145 4653 = true := by
  cega

/-- The node `a = 4654` passes its test. -/
theorem periodNodeOk_node4654 : periodNodeOk periodBounds145 4654 = true := by
  cega

/-- The node `a = 4655` passes its test. -/
theorem periodNodeOk_node4655 : periodNodeOk periodBounds145 4655 = true := by
  cega

/-- The node `a = 4656` passes its test. -/
theorem periodNodeOk_node4656 : periodNodeOk periodBounds145 4656 = true := by
  cega

/-- The node `a = 4657` passes its test. -/
theorem periodNodeOk_node4657 : periodNodeOk periodBounds145 4657 = true := by
  cega

/-- The node `a = 4658` passes its test. -/
theorem periodNodeOk_node4658 : periodNodeOk periodBounds145 4658 = true := by
  cega

/-- The node `a = 4659` passes its test. -/
theorem periodNodeOk_node4659 : periodNodeOk periodBounds145 4659 = true := by
  cega

/-- The node `a = 4660` passes its test. -/
theorem periodNodeOk_node4660 : periodNodeOk periodBounds145 4660 = true := by
  cega

/-- The node `a = 4661` passes its test. -/
theorem periodNodeOk_node4661 : periodNodeOk periodBounds145 4661 = true := by
  cega

/-- The node `a = 4662` passes its test. -/
theorem periodNodeOk_node4662 : periodNodeOk periodBounds145 4662 = true := by
  cega

/-- The node `a = 4663` passes its test. -/
theorem periodNodeOk_node4663 : periodNodeOk periodBounds145 4663 = true := by
  cega

/-- The node `a = 4664` passes its test. -/
theorem periodNodeOk_node4664 : periodNodeOk periodBounds145 4664 = true := by
  cega

/-- The node `a = 4665` passes its test. -/
theorem periodNodeOk_node4665 : periodNodeOk periodBounds145 4665 = true := by
  cega

/-- The node `a = 4666` passes its test. -/
theorem periodNodeOk_node4666 : periodNodeOk periodBounds145 4666 = true := by
  cega

/-- The node `a = 4667` passes its test. -/
theorem periodNodeOk_node4667 : periodNodeOk periodBounds145 4667 = true := by
  cega

/-- The node `a = 4668` passes its test. -/
theorem periodNodeOk_node4668 : periodNodeOk periodBounds145 4668 = true := by
  cega

/-- The node `a = 4669` passes its test. -/
theorem periodNodeOk_node4669 : periodNodeOk periodBounds145 4669 = true := by
  cega

/-- The node `a = 4670` passes its test. -/
theorem periodNodeOk_node4670 : periodNodeOk periodBounds145 4670 = true := by
  cega

/-- The node `a = 4671` passes its test. -/
theorem periodNodeOk_node4671 : periodNodeOk periodBounds145 4671 = true := by
  cega

/-- The nodes `4640 ≤ a ≤ 4671` pass their tests. -/
theorem periodNodeOk_block145 (a : ℕ) (h₁ : 4640 ≤ a) (h₂ : a < 4672) :
    periodNodeOk periodBounds145 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4640, periodNodeOk_node4641, periodNodeOk_node4642, periodNodeOk_node4643,
    periodNodeOk_node4644, periodNodeOk_node4645, periodNodeOk_node4646, periodNodeOk_node4647,
    periodNodeOk_node4648, periodNodeOk_node4649, periodNodeOk_node4650, periodNodeOk_node4651,
    periodNodeOk_node4652, periodNodeOk_node4653, periodNodeOk_node4654, periodNodeOk_node4655,
    periodNodeOk_node4656, periodNodeOk_node4657, periodNodeOk_node4658, periodNodeOk_node4659,
    periodNodeOk_node4660, periodNodeOk_node4661, periodNodeOk_node4662, periodNodeOk_node4663,
    periodNodeOk_node4664, periodNodeOk_node4665, periodNodeOk_node4666, periodNodeOk_node4667,
    periodNodeOk_node4668, periodNodeOk_node4669, periodNodeOk_node4670, periodNodeOk_node4671]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
