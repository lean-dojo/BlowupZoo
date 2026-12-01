/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes8
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 640 to 671 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `640 ≤ a ≤ 671`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `8` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds20`: the stored words of the 32 nodes.
* `periodNodeOk_node640` to `periodNodeOk_node671`: one node each.
* `periodNodeOk_block20`: the 32 nodes together.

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

/-- The stored words of the nodes `640` to `671`: four words of 64 bits a node, a node a line. -/
def periodBounds20 : List ℕ := [
  0x00012fe10dadbc89, 0x00012fe10dba5021, 0x000007e7fa15a7fa, 0x0000005e74ebd494,
  0x00012865b8da25d9, 0x00012865b8e6b971, 0x00000810e41b8c07, 0x00000060ea5ba7fe,
  0x000120ee7e590359, 0x000120ee7e6596f1, 0x0000083aa7aec058, 0x0000006370a12063,
  0x0001197cf2e3cf19, 0x0001197cf2f062b1, 0x00000865493cf69c, 0x0000006608334983,
  0x000112124922e010, 0x00011212492f73a8, 0x00000890cd4c3f1f, 0x00000068b18c88a9,
  0x00010aaf7faaf067, 0x00010aaf7fb78400, 0x000008bd387b1639, 0x0000006b6d2aa08e,
  0x0001035596d3f425, 0x0001035596e087bd, 0x000008ea8f80374c, 0x0000006e3b8eafc8,
  0x0000fc05c21a1b32, 0x0000fc05c226aeca, 0x00000918d72a6148, 0x000000711d3d2e33,
  0x0000f4c18a0ee1d7, 0x0000f4c18a1b756f, 0x0000094814603d53, 0x0000007412bdee13,
  0x0000ed8ad79a717b, 0x0000ed8ad7a70513, 0x000009784c20923d, 0x000000771c9c2507,
  0x0000e663e693439a, 0x0000e663e69fd732, 0x000009a98382e05c, 0x0000007a3b667f4b,
  0x0000df4f23481b8b, 0x0000df4f2354af23, 0x000009dbbfb86c7d, 0x0000007d6faf3d6d,
  0x0000d84efb2eed02, 0x0000d84efb3b809a, 0x00000a0f060daa86, 0x00000080ba0c5a5a,
  0x0000d165ab76b664, 0x0000d165ab8349fc, 0x00000a435bebe61b, 0x000000841b17b5a5,
  0x0000ca95183b50e5, 0x0000ca951847e47d, 0x00000a78c6dafce3, 0x00000087936f3cc7,
  0x0000c3deb4b71ba7, 0x0000c3deb4c3af3f, 0x00000aaf4c82fd81, 0x0000008b23b50e47,
  0x0000bd4380b933cd, 0x0000bd4380c5c765, 0x00000ae6f2ad877c, 0x0000008ecc8f92ae,
  0x0000b6c41ae082c0, 0x0000b6c41aed1658, 0x00000b1fbf46d9a8, 0x000000928ea98992,
  0x0000b060e2b0a20b, 0x0000b060e2bd35a3, 0x00000b59b85e91b3, 0x000000966ab20b51,
  0x0000aa1a226851b8, 0x0000aa1a2274e550, 0x00000b94e428346d, 0x0000009a615c82ce,
  0x0000a3f0372a625f, 0x0000a3f03736f5f8, 0x00000bd148fba5f2, 0x0000009e7360a41b,
  0x00009de3aec3a642, 0x00009de3aed039da, 0x00000c0eed55c029, 0x000000a2a17a65e9,
  0x000097f554f3464b, 0x000097f554ffd9e3, 0x00000c4dd7d93359, 0x000000a6ec6a02cf,
  0x000092262dfeea04, 0x000092262e0b7d9c, 0x00000c8e0f4fd09e, 0x000000ab54f405d6,
  0x00008c7760a1fc1b, 0x00008c7760ae8fb3, 0x00000ccf9aac4ba9, 0x000000afdbe1630b,
  0x000086ea150c8557, 0x000086ea151918ef, 0x00000d12810c6c90, 0x000000b481ff99f5,
  0x0000817f50d2a8ed, 0x0000817f50df3c85, 0x00000d56c9bb982f, 0x000000b94820dd57,
  0x00007c37d7f116b6, 0x00007c37d7fdaa4e, 0x00000d9c7c358955, 0x000000be2f1c3a0f,
  0x00007714197605a7, 0x000077141982993f, 0x00000de3a029119e, 0x000000c337cdb6a4,
  0x000072142b7371a0, 0x000072142b800538, 0x00000e2c3d7abee0, 0x000000c863166659,
  0x00006d37d66012f0, 0x00006d37d66ca688, 0x00000e765c475037, 0x000000cdb1dc6cd3,
  0x0000687eacc20282, 0x0000687eacce961a, 0x00000ec204e5f8c2, 0x000000d3250af294]

/-- The node `a = 640` passes its test. -/
theorem periodNodeOk_node640 : periodNodeOk periodBounds20 640 = true := by
  cega

/-- The node `a = 641` passes its test. -/
theorem periodNodeOk_node641 : periodNodeOk periodBounds20 641 = true := by
  cega

/-- The node `a = 642` passes its test. -/
theorem periodNodeOk_node642 : periodNodeOk periodBounds20 642 = true := by
  cega

/-- The node `a = 643` passes its test. -/
theorem periodNodeOk_node643 : periodNodeOk periodBounds20 643 = true := by
  cega

/-- The node `a = 644` passes its test. -/
theorem periodNodeOk_node644 : periodNodeOk periodBounds20 644 = true := by
  cega

/-- The node `a = 645` passes its test. -/
theorem periodNodeOk_node645 : periodNodeOk periodBounds20 645 = true := by
  cega

/-- The node `a = 646` passes its test. -/
theorem periodNodeOk_node646 : periodNodeOk periodBounds20 646 = true := by
  cega

/-- The node `a = 647` passes its test. -/
theorem periodNodeOk_node647 : periodNodeOk periodBounds20 647 = true := by
  cega

/-- The node `a = 648` passes its test. -/
theorem periodNodeOk_node648 : periodNodeOk periodBounds20 648 = true := by
  cega

/-- The node `a = 649` passes its test. -/
theorem periodNodeOk_node649 : periodNodeOk periodBounds20 649 = true := by
  cega

/-- The node `a = 650` passes its test. -/
theorem periodNodeOk_node650 : periodNodeOk periodBounds20 650 = true := by
  cega

/-- The node `a = 651` passes its test. -/
theorem periodNodeOk_node651 : periodNodeOk periodBounds20 651 = true := by
  cega

/-- The node `a = 652` passes its test. -/
theorem periodNodeOk_node652 : periodNodeOk periodBounds20 652 = true := by
  cega

/-- The node `a = 653` passes its test. -/
theorem periodNodeOk_node653 : periodNodeOk periodBounds20 653 = true := by
  cega

/-- The node `a = 654` passes its test. -/
theorem periodNodeOk_node654 : periodNodeOk periodBounds20 654 = true := by
  cega

/-- The node `a = 655` passes its test. -/
theorem periodNodeOk_node655 : periodNodeOk periodBounds20 655 = true := by
  cega

/-- The node `a = 656` passes its test. -/
theorem periodNodeOk_node656 : periodNodeOk periodBounds20 656 = true := by
  cega

/-- The node `a = 657` passes its test. -/
theorem periodNodeOk_node657 : periodNodeOk periodBounds20 657 = true := by
  cega

/-- The node `a = 658` passes its test. -/
theorem periodNodeOk_node658 : periodNodeOk periodBounds20 658 = true := by
  cega

/-- The node `a = 659` passes its test. -/
theorem periodNodeOk_node659 : periodNodeOk periodBounds20 659 = true := by
  cega

/-- The node `a = 660` passes its test. -/
theorem periodNodeOk_node660 : periodNodeOk periodBounds20 660 = true := by
  cega

/-- The node `a = 661` passes its test. -/
theorem periodNodeOk_node661 : periodNodeOk periodBounds20 661 = true := by
  cega

/-- The node `a = 662` passes its test. -/
theorem periodNodeOk_node662 : periodNodeOk periodBounds20 662 = true := by
  cega

/-- The node `a = 663` passes its test. -/
theorem periodNodeOk_node663 : periodNodeOk periodBounds20 663 = true := by
  cega

/-- The node `a = 664` passes its test. -/
theorem periodNodeOk_node664 : periodNodeOk periodBounds20 664 = true := by
  cega

/-- The node `a = 665` passes its test. -/
theorem periodNodeOk_node665 : periodNodeOk periodBounds20 665 = true := by
  cega

/-- The node `a = 666` passes its test. -/
theorem periodNodeOk_node666 : periodNodeOk periodBounds20 666 = true := by
  cega

/-- The node `a = 667` passes its test. -/
theorem periodNodeOk_node667 : periodNodeOk periodBounds20 667 = true := by
  cega

/-- The node `a = 668` passes its test. -/
theorem periodNodeOk_node668 : periodNodeOk periodBounds20 668 = true := by
  cega

/-- The node `a = 669` passes its test. -/
theorem periodNodeOk_node669 : periodNodeOk periodBounds20 669 = true := by
  cega

/-- The node `a = 670` passes its test. -/
theorem periodNodeOk_node670 : periodNodeOk periodBounds20 670 = true := by
  cega

/-- The node `a = 671` passes its test. -/
theorem periodNodeOk_node671 : periodNodeOk periodBounds20 671 = true := by
  cega

/-- The nodes `640 ≤ a ≤ 671` pass their tests. -/
theorem periodNodeOk_block20 (a : ℕ) (h₁ : 640 ≤ a) (h₂ : a < 672) :
    periodNodeOk periodBounds20 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node640, periodNodeOk_node641, periodNodeOk_node642, periodNodeOk_node643,
    periodNodeOk_node644, periodNodeOk_node645, periodNodeOk_node646, periodNodeOk_node647,
    periodNodeOk_node648, periodNodeOk_node649, periodNodeOk_node650, periodNodeOk_node651,
    periodNodeOk_node652, periodNodeOk_node653, periodNodeOk_node654, periodNodeOk_node655,
    periodNodeOk_node656, periodNodeOk_node657, periodNodeOk_node658, periodNodeOk_node659,
    periodNodeOk_node660, periodNodeOk_node661, periodNodeOk_node662, periodNodeOk_node663,
    periodNodeOk_node664, periodNodeOk_node665, periodNodeOk_node666, periodNodeOk_node667,
    periodNodeOk_node668, periodNodeOk_node669, periodNodeOk_node670, periodNodeOk_node671]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
