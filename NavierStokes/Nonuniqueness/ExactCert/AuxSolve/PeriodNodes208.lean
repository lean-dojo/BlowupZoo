/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes196
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6656 to 6687 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6656 ≤ a ≤ 6687`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `196` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds208`: the stored words of the 32 nodes.
* `periodNodeOk_node6656` to `periodNodeOk_node6687`: one node each.
* `periodNodeOk_block208`: the 32 nodes together.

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

/-- The stored words of the nodes `6656` to `6687`: four words of 64 bits a node, a node a line. -/
def periodBounds208 : List ℕ := [
  0x00000e9c01f75332, 0x00000e9c0203e6ca, 0x00000000f5c424ee, 0x00000000003ef47e,
  0x00000ecd4c647d4b, 0x00000ecd4c7110e3, 0x00000000fa299234, 0x00000000003ef51a,
  0x00000eff3813c0e8, 0x00000eff38205480, 0x00000000fea52bd4, 0x00000000003ef5b7,
  0x00000f31d639d25d, 0x00000f31d64665f5, 0x00000001033781c5, 0x00000000003ef656,
  0x00000f6536070a16, 0x00000f6536139dae, 0x0000000107e12af3, 0x00000000003ef6f6,
  0x00000f9961c27927, 0x00000f9961cf0cbf, 0x000000010ca2c07e, 0x00000000003ef799,
  0x00000fce5cef3b43, 0x00000fce5cfbcedb, 0x00000001117cd91b, 0x00000000003ef840,
  0x0000100423e98881, 0x0000100423f61c19, 0x000000011670059d, 0x00000000003ef8ee,
  0x0000103aad187173, 0x0000103aad25050b, 0x000000011b7ccf7b, 0x00000000003ef9a5,
  0x00001071eb78bcd6, 0x00001071eb85506e, 0x0000000120a3b9af, 0x00000000003efa65,
  0x000010a9d1f7ffdc, 0x000010a9d2049374, 0x0000000125e543ce, 0x00000000003efb30,
  0x000010e256e5f505, 0x000010e256f2889d, 0x000000012b41eeb6, 0x00000000003efc06,
  0x0000111b76b907d7, 0x0000111b76c59b6f, 0x0000000130ba41d3, 0x00000000003efce5,
  0x0000115535855155, 0x000011553591e4ed, 0x00000001364ecfde, 0x00000000003efdcb,
  0x0000118f9ecc5cfc, 0x0000118f9ed8f094, 0x000000013c003a06, 0x00000000003efeb7,
  0x000011cac3a8bbdd, 0x000011cac3b54f75, 0x0000000141cf30ce, 0x00000000003effa6,
  0x00001206b7b60274, 0x00001206b7c2960c, 0x0000000147bc7270, 0x00000000003f0098,
  0x000012438d5f2c12, 0x000012438d6bbfaa, 0x000000014dc8c71e, 0x00000000003f018c,
  0x000012815261f0d4, 0x00001281526e846c, 0x0000000153f4fbe5, 0x00000000003f0285,
  0x000012c00d4d153e, 0x000012c00d59a8d6, 0x000000015a41dd6a, 0x00000000003f0383,
  0x000012ffbc8bb07b, 0x000012ffbc984413, 0x0000000160b0339b, 0x00000000003f048a,
  0x00001340573ab0b0, 0x0000134057474448, 0x000000016740bf68, 0x00000000003f059d,
  0x00001381cfa248b2, 0x00001381cfaedc4a, 0x000000016df43b08, 0x00000000003f06bd,
  0x000013c416cfa367, 0x000013c416dc36ff, 0x0000000174cb5ccf, 0x00000000003f07ed,
  0x000014072088b110, 0x00001407209544a8, 0x000000017bc6dc0a, 0x00000000003f092d,
  0x0000144ae6bb9759, 0x0000144ae6c82af1, 0x0000000182e776db, 0x00000000003f0a7b,
  0x0000148f6ba3fa64, 0x0000148f6bb08dfc, 0x000000018a2df7ce, 0x00000000003f0bd5,
  0x000014d4ba25dcad, 0x000014d4ba327045, 0x00000001919b3a01, 0x00000000003f0d39,
  0x0000151ae44193ce, 0x0000151ae44e2766, 0x0000000199302ae2, 0x00000000003f0ea4,
  0x00001561fff03b6c, 0x00001561fffccf04, 0x00000001a0edc930, 0x00000000003f1015,
  0x000015aa2313dade, 0x000015aa23206e76, 0x00000001a8d52168, 0x00000000003f118c,
  0x000015f35f5d6032, 0x000015f35f69f3ca, 0x00000001b0e74869, 0x00000000003f1308]

/-- The node `a = 6656` passes its test. -/
theorem periodNodeOk_node6656 : periodNodeOk periodBounds208 6656 = true := by
  cega

/-- The node `a = 6657` passes its test. -/
theorem periodNodeOk_node6657 : periodNodeOk periodBounds208 6657 = true := by
  cega

/-- The node `a = 6658` passes its test. -/
theorem periodNodeOk_node6658 : periodNodeOk periodBounds208 6658 = true := by
  cega

/-- The node `a = 6659` passes its test. -/
theorem periodNodeOk_node6659 : periodNodeOk periodBounds208 6659 = true := by
  cega

/-- The node `a = 6660` passes its test. -/
theorem periodNodeOk_node6660 : periodNodeOk periodBounds208 6660 = true := by
  cega

/-- The node `a = 6661` passes its test. -/
theorem periodNodeOk_node6661 : periodNodeOk periodBounds208 6661 = true := by
  cega

/-- The node `a = 6662` passes its test. -/
theorem periodNodeOk_node6662 : periodNodeOk periodBounds208 6662 = true := by
  cega

/-- The node `a = 6663` passes its test. -/
theorem periodNodeOk_node6663 : periodNodeOk periodBounds208 6663 = true := by
  cega

/-- The node `a = 6664` passes its test. -/
theorem periodNodeOk_node6664 : periodNodeOk periodBounds208 6664 = true := by
  cega

/-- The node `a = 6665` passes its test. -/
theorem periodNodeOk_node6665 : periodNodeOk periodBounds208 6665 = true := by
  cega

/-- The node `a = 6666` passes its test. -/
theorem periodNodeOk_node6666 : periodNodeOk periodBounds208 6666 = true := by
  cega

/-- The node `a = 6667` passes its test. -/
theorem periodNodeOk_node6667 : periodNodeOk periodBounds208 6667 = true := by
  cega

/-- The node `a = 6668` passes its test. -/
theorem periodNodeOk_node6668 : periodNodeOk periodBounds208 6668 = true := by
  cega

/-- The node `a = 6669` passes its test. -/
theorem periodNodeOk_node6669 : periodNodeOk periodBounds208 6669 = true := by
  cega

/-- The node `a = 6670` passes its test. -/
theorem periodNodeOk_node6670 : periodNodeOk periodBounds208 6670 = true := by
  cega

/-- The node `a = 6671` passes its test. -/
theorem periodNodeOk_node6671 : periodNodeOk periodBounds208 6671 = true := by
  cega

/-- The node `a = 6672` passes its test. -/
theorem periodNodeOk_node6672 : periodNodeOk periodBounds208 6672 = true := by
  cega

/-- The node `a = 6673` passes its test. -/
theorem periodNodeOk_node6673 : periodNodeOk periodBounds208 6673 = true := by
  cega

/-- The node `a = 6674` passes its test. -/
theorem periodNodeOk_node6674 : periodNodeOk periodBounds208 6674 = true := by
  cega

/-- The node `a = 6675` passes its test. -/
theorem periodNodeOk_node6675 : periodNodeOk periodBounds208 6675 = true := by
  cega

/-- The node `a = 6676` passes its test. -/
theorem periodNodeOk_node6676 : periodNodeOk periodBounds208 6676 = true := by
  cega

/-- The node `a = 6677` passes its test. -/
theorem periodNodeOk_node6677 : periodNodeOk periodBounds208 6677 = true := by
  cega

/-- The node `a = 6678` passes its test. -/
theorem periodNodeOk_node6678 : periodNodeOk periodBounds208 6678 = true := by
  cega

/-- The node `a = 6679` passes its test. -/
theorem periodNodeOk_node6679 : periodNodeOk periodBounds208 6679 = true := by
  cega

/-- The node `a = 6680` passes its test. -/
theorem periodNodeOk_node6680 : periodNodeOk periodBounds208 6680 = true := by
  cega

/-- The node `a = 6681` passes its test. -/
theorem periodNodeOk_node6681 : periodNodeOk periodBounds208 6681 = true := by
  cega

/-- The node `a = 6682` passes its test. -/
theorem periodNodeOk_node6682 : periodNodeOk periodBounds208 6682 = true := by
  cega

/-- The node `a = 6683` passes its test. -/
theorem periodNodeOk_node6683 : periodNodeOk periodBounds208 6683 = true := by
  cega

/-- The node `a = 6684` passes its test. -/
theorem periodNodeOk_node6684 : periodNodeOk periodBounds208 6684 = true := by
  cega

/-- The node `a = 6685` passes its test. -/
theorem periodNodeOk_node6685 : periodNodeOk periodBounds208 6685 = true := by
  cega

/-- The node `a = 6686` passes its test. -/
theorem periodNodeOk_node6686 : periodNodeOk periodBounds208 6686 = true := by
  cega

/-- The node `a = 6687` passes its test. -/
theorem periodNodeOk_node6687 : periodNodeOk periodBounds208 6687 = true := by
  cega

/-- The nodes `6656 ≤ a ≤ 6687` pass their tests. -/
theorem periodNodeOk_block208 (a : ℕ) (h₁ : 6656 ≤ a) (h₂ : a < 6688) :
    periodNodeOk periodBounds208 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6656, periodNodeOk_node6657, periodNodeOk_node6658, periodNodeOk_node6659,
    periodNodeOk_node6660, periodNodeOk_node6661, periodNodeOk_node6662, periodNodeOk_node6663,
    periodNodeOk_node6664, periodNodeOk_node6665, periodNodeOk_node6666, periodNodeOk_node6667,
    periodNodeOk_node6668, periodNodeOk_node6669, periodNodeOk_node6670, periodNodeOk_node6671,
    periodNodeOk_node6672, periodNodeOk_node6673, periodNodeOk_node6674, periodNodeOk_node6675,
    periodNodeOk_node6676, periodNodeOk_node6677, periodNodeOk_node6678, periodNodeOk_node6679,
    periodNodeOk_node6680, periodNodeOk_node6681, periodNodeOk_node6682, periodNodeOk_node6683,
    periodNodeOk_node6684, periodNodeOk_node6685, periodNodeOk_node6686, periodNodeOk_node6687]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
