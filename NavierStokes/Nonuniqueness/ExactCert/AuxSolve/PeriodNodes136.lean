/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes124
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4352 to 4383 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4352 ≤ a ≤ 4383`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `124` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds136`: the stored words of the 32 nodes.
* `periodNodeOk_node4352` to `periodNodeOk_node4383`: one node each.
* `periodNodeOk_block136`: the 32 nodes together.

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

/-- The stored words of the nodes `4352` to `4383`: four words of 64 bits a node, a node a line. -/
def periodBounds136 : List ℕ := [
  0x0019e61cf8e497be, 0x0019e61cf8f12b56, 0x0000001023aeae88, 0x00000000524f2e0b,
  0x0019d2ef1182ee37, 0x0019d2ef118f81cf, 0x0000001033ca86f3, 0x0000000051b3f84a,
  0x0019c04e4960d2dd, 0x0019c04e496d6675, 0x0000001043d056c1, 0x000000005115d5da,
  0x0019ae32f43d9fad, 0x0019ae32f44a3345, 0x0000001053c12280, 0x000000005074e340,
  0x00199c94a692115e, 0x00199c94a69ea4f6, 0x00000010639e4ce2, 0x000000004fd144af,
  0x00198b6b6d24a48f, 0x00198b6b6d313828, 0x0000001073699728, 0x000000004f2b20dc,
  0x00197ab0e7188347, 0x00197ab0e72516df, 0x0000001083251158, 0x000000004e829b73,
  0x00196a6103faa707, 0x00196a6104073a9f, 0x0000001092d2fd84, 0x000000004dd7d065,
  0x00195a7a3b43f02a, 0x00195a7a3b5083c2, 0x00000010a275ac16, 0x000000004d2ad10e,
  0x00194afd30cd4fa3, 0x00194afd30d9e33b, 0x00000010b20f58c0, 0x000000004c7ba3cb,
  0x00193bebdadd5552, 0x00193bebdae9e8ea, 0x00000010c1a20f8a, 0x000000004bca461d,
  0x00192d485aef8602, 0x00192d485afc199a, 0x00000010d12f9feb, 0x000000004b16b0d2,
  0x00191f13cb7f98d8, 0x00191f13cb8c2c70, 0x00000010e0b9a0ec, 0x000000004a60dd5e,
  0x0019114d4743d6cf, 0x0019114d47506a67, 0x00000010f04185c0, 0x0000000049a8cb2c,
  0x001903f1613d8a08, 0x001903f1614a1da0, 0x00000010ffc8beb8, 0x0000000048ee83c7,
  0x0018f6fa2c0e71da, 0x0018f6fa2c1b0572, 0x000000110f50dfcd, 0x0000000048321cea,
  0x0018ea5fcf9d494a, 0x0018ea5fcfa9dce2, 0x000000111edbc4c6, 0x000000004773b80b,
  0x0018de198ce6ebb8, 0x0018de198cf37f50, 0x000000112e6bab55, 0x0000000046b37f7d,
  0x0018d21ef776d86b, 0x0018d21ef7836c03, 0x000000113e033da9, 0x0000000045f1a1d6,
  0x0018c6691fbdd3e0, 0x0018c6691fca6778, 0x000000114da58b14, 0x00000000452e4c99,
  0x0018baf36c544ba9, 0x0018baf36c60df41, 0x000000115d55f03d, 0x000000004469a756,
  0x0018afbbf1e961c2, 0x0018afbbf1f5f55a, 0x000000116d17f3c8, 0x0000000043a3d045,
  0x0018a4c33670bf1d, 0x0018a4c3367d52b5, 0x000000117cef1ef9, 0x0000000042dcdb25,
  0x00189a0b6d7e42a7, 0x00189a0b6d8ad63f, 0x000000118cdedab2, 0x000000004214d288,
  0x00188f9759db250c, 0x00188f9759e7b8a4, 0x000000119cea5884, 0x00000000414bbb4c,
  0x001885691444a036, 0x00188569145133ce, 0x00000011ad148cef, 0x0000000040819989,
  0x00187b80fc98111c, 0x00187b80fca4a4b4, 0x00000011bd603c7a, 0x000000003fb675ca,
  0x001871dd10a74a12, 0x001871dd10b3ddaa, 0x00000011cdd01927, 0x000000003eea618a,
  0x00186878cd2bb39b, 0x00186878cd384733, 0x00000011de66ea54, 0x000000003e1d79e0,
  0x00185f4d9efcbdd7, 0x00185f4d9f09516f, 0x00000011ef27b6d6, 0x000000003d4fe7d6,
  0x00185653cb4b110b, 0x00185653cb57a4a3, 0x000000120015e86a, 0x000000003c81de55,
  0x00184d839bbe7174, 0x00184d839bcb050c, 0x00000012113560f8, 0x000000003bb39625]

/-- The node `a = 4352` passes its test. -/
theorem periodNodeOk_node4352 : periodNodeOk periodBounds136 4352 = true := by
  cega

/-- The node `a = 4353` passes its test. -/
theorem periodNodeOk_node4353 : periodNodeOk periodBounds136 4353 = true := by
  cega

/-- The node `a = 4354` passes its test. -/
theorem periodNodeOk_node4354 : periodNodeOk periodBounds136 4354 = true := by
  cega

/-- The node `a = 4355` passes its test. -/
theorem periodNodeOk_node4355 : periodNodeOk periodBounds136 4355 = true := by
  cega

/-- The node `a = 4356` passes its test. -/
theorem periodNodeOk_node4356 : periodNodeOk periodBounds136 4356 = true := by
  cega

/-- The node `a = 4357` passes its test. -/
theorem periodNodeOk_node4357 : periodNodeOk periodBounds136 4357 = true := by
  cega

/-- The node `a = 4358` passes its test. -/
theorem periodNodeOk_node4358 : periodNodeOk periodBounds136 4358 = true := by
  cega

/-- The node `a = 4359` passes its test. -/
theorem periodNodeOk_node4359 : periodNodeOk periodBounds136 4359 = true := by
  cega

/-- The node `a = 4360` passes its test. -/
theorem periodNodeOk_node4360 : periodNodeOk periodBounds136 4360 = true := by
  cega

/-- The node `a = 4361` passes its test. -/
theorem periodNodeOk_node4361 : periodNodeOk periodBounds136 4361 = true := by
  cega

/-- The node `a = 4362` passes its test. -/
theorem periodNodeOk_node4362 : periodNodeOk periodBounds136 4362 = true := by
  cega

/-- The node `a = 4363` passes its test. -/
theorem periodNodeOk_node4363 : periodNodeOk periodBounds136 4363 = true := by
  cega

/-- The node `a = 4364` passes its test. -/
theorem periodNodeOk_node4364 : periodNodeOk periodBounds136 4364 = true := by
  cega

/-- The node `a = 4365` passes its test. -/
theorem periodNodeOk_node4365 : periodNodeOk periodBounds136 4365 = true := by
  cega

/-- The node `a = 4366` passes its test. -/
theorem periodNodeOk_node4366 : periodNodeOk periodBounds136 4366 = true := by
  cega

/-- The node `a = 4367` passes its test. -/
theorem periodNodeOk_node4367 : periodNodeOk periodBounds136 4367 = true := by
  cega

/-- The node `a = 4368` passes its test. -/
theorem periodNodeOk_node4368 : periodNodeOk periodBounds136 4368 = true := by
  cega

/-- The node `a = 4369` passes its test. -/
theorem periodNodeOk_node4369 : periodNodeOk periodBounds136 4369 = true := by
  cega

/-- The node `a = 4370` passes its test. -/
theorem periodNodeOk_node4370 : periodNodeOk periodBounds136 4370 = true := by
  cega

/-- The node `a = 4371` passes its test. -/
theorem periodNodeOk_node4371 : periodNodeOk periodBounds136 4371 = true := by
  cega

/-- The node `a = 4372` passes its test. -/
theorem periodNodeOk_node4372 : periodNodeOk periodBounds136 4372 = true := by
  cega

/-- The node `a = 4373` passes its test. -/
theorem periodNodeOk_node4373 : periodNodeOk periodBounds136 4373 = true := by
  cega

/-- The node `a = 4374` passes its test. -/
theorem periodNodeOk_node4374 : periodNodeOk periodBounds136 4374 = true := by
  cega

/-- The node `a = 4375` passes its test. -/
theorem periodNodeOk_node4375 : periodNodeOk periodBounds136 4375 = true := by
  cega

/-- The node `a = 4376` passes its test. -/
theorem periodNodeOk_node4376 : periodNodeOk periodBounds136 4376 = true := by
  cega

/-- The node `a = 4377` passes its test. -/
theorem periodNodeOk_node4377 : periodNodeOk periodBounds136 4377 = true := by
  cega

/-- The node `a = 4378` passes its test. -/
theorem periodNodeOk_node4378 : periodNodeOk periodBounds136 4378 = true := by
  cega

/-- The node `a = 4379` passes its test. -/
theorem periodNodeOk_node4379 : periodNodeOk periodBounds136 4379 = true := by
  cega

/-- The node `a = 4380` passes its test. -/
theorem periodNodeOk_node4380 : periodNodeOk periodBounds136 4380 = true := by
  cega

/-- The node `a = 4381` passes its test. -/
theorem periodNodeOk_node4381 : periodNodeOk periodBounds136 4381 = true := by
  cega

/-- The node `a = 4382` passes its test. -/
theorem periodNodeOk_node4382 : periodNodeOk periodBounds136 4382 = true := by
  cega

/-- The node `a = 4383` passes its test. -/
theorem periodNodeOk_node4383 : periodNodeOk periodBounds136 4383 = true := by
  cega

/-- The nodes `4352 ≤ a ≤ 4383` pass their tests. -/
theorem periodNodeOk_block136 (a : ℕ) (h₁ : 4352 ≤ a) (h₂ : a < 4384) :
    periodNodeOk periodBounds136 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4352, periodNodeOk_node4353, periodNodeOk_node4354, periodNodeOk_node4355,
    periodNodeOk_node4356, periodNodeOk_node4357, periodNodeOk_node4358, periodNodeOk_node4359,
    periodNodeOk_node4360, periodNodeOk_node4361, periodNodeOk_node4362, periodNodeOk_node4363,
    periodNodeOk_node4364, periodNodeOk_node4365, periodNodeOk_node4366, periodNodeOk_node4367,
    periodNodeOk_node4368, periodNodeOk_node4369, periodNodeOk_node4370, periodNodeOk_node4371,
    periodNodeOk_node4372, periodNodeOk_node4373, periodNodeOk_node4374, periodNodeOk_node4375,
    periodNodeOk_node4376, periodNodeOk_node4377, periodNodeOk_node4378, periodNodeOk_node4379,
    periodNodeOk_node4380, periodNodeOk_node4381, periodNodeOk_node4382, periodNodeOk_node4383]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
