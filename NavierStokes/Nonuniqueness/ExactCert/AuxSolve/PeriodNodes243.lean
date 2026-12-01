/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes231
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7776 to 7807 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7776 ≤ a ≤ 7807`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `231` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds243`: the stored words of the 32 nodes.
* `periodNodeOk_node7776` to `periodNodeOk_node7807`: one node each.
* `periodNodeOk_block243`: the 32 nodes together.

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

/-- The stored words of the nodes `7776` to `7807`: four words of 64 bits a node, a node a line. -/
def periodBounds243 : List ℕ := [
  0x0013a8a8e30d08b9, 0x0013a8a8e3199c51, 0x00000009a6682f20, 0x000000005b8053a4,
  0x0013eea42d653c10, 0x0013eea42d71cfa8, 0x000000098e689282, 0x000000005b2a6bc5,
  0x0014360c90993796, 0x0014360c90a5cb2e, 0x0000000976672b0e, 0x000000005ad21725,
  0x00147edd65c145e9, 0x00147edd65cdd981, 0x000000095e657796, 0x000000005a77774a,
  0x0014c90efa458e8d, 0x0014c90efa522225, 0x00000009466502ef, 0x000000005a1ab6ca,
  0x00151497ad8d0f32, 0x00151497ad99a2ca, 0x000000092e673f2d, 0x0000000059bc01e2,
  0x0015616d6acac9da, 0x0015616d6ad75d72, 0x00000009166d65ce, 0x00000000595b7ea8,
  0x0015af872c91e119, 0x0015af872c9e74b1, 0x00000008fe7863bf, 0x0000000058f94687,
  0x0015fede33539cb0, 0x0015fede33603048, 0x00000008e688d582, 0x0000000058956280,
  0x00164f6ea741acb7, 0x00164f6ea74e404f, 0x00000008ce9f145a, 0x00000000582fcaee,
  0x0016a1377e8553aa, 0x0016a1377e91e742, 0x00000008b6bb51d9, 0x0000000057c86aed,
  0x0016f439aaec29c0, 0x0016f439aaf8bd58, 0x000000089eddbbf7, 0x00000000575f26b7,
  0x00174876bbfbb9d6, 0x00174876bc084d6e, 0x000000088706a216, 0x0000000056f3e38f,
  0x00179def41efb6c8, 0x00179def41fc4a60, 0x000000086f369304, 0x0000000056868f9c,
  0x0017f4a14c823227, 0x0017f4a14c8ec5bf, 0x00000008576e6d81, 0x00000000561727de,
  0x00184c875ad9a5ec, 0x00184c875ae63984, 0x000000083faf5f80, 0x0000000055a5baf3,
  0x0018a597fa377a8b, 0x0018a597fa440e23, 0x0000000827fad432, 0x00000000553267fe,
  0x0018ffc62c0595a2, 0x0018ffc62c12293a, 0x0000000810525478, 0x0000000054bd59e2,
  0x00195b0280f88bf5, 0x00195b0281051f8d, 0x00000007f8b7606e, 0x000000005446bfde,
  0x0019b73caec2d2bc, 0x0019b73caecf6654, 0x00000007e12b4a3d, 0x0000000053cec52c,
  0x001a1465490c78b2, 0x001a146549190c4a, 0x00000007c9af1a41, 0x0000000053558972,
  0x001a726f3c3abbd4, 0x001a726f3c474f6c, 0x00000007b2438278, 0x0000000052db1bb7,
  0x001ad150b492a029, 0x001ad150b49f33c1, 0x000000079ae8e414, 0x00000000525f78da,
  0x001b31033ca04cde, 0x001b31033cace076, 0x00000007839f6616, 0x0000000051e28e0e,
  0x001b91830b447de7, 0x001b91830b51117f, 0x000000076c671837, 0x0000000051643eb6,
  0x001bf2cda9610e26, 0x001bf2cda96da1be, 0x0000000755401ac5, 0x0000000050e46c87,
  0x001c54e03d5b1f8e, 0x001c54e03d67b326, 0x000000073e2ac2e8, 0x000000005063001f,
  0x001cb7b5ded33916, 0x001cb7b5dedfccae, 0x000000072727b377, 0x000000004fdff036,
  0x001d1b46531771f3, 0x001d1b465324058b, 0x000000071037e4e7, 0x000000004f5b45cb,
  0x001d7f857c104c23, 0x001d7f857c1cdfbb, 0x00000006f95c9a5a, 0x000000004ed51c4a,
  0x001de4639cf1398f, 0x001de4639cfdcd27, 0x00000006e2974611, 0x000000004e4d9d9f,
  0x001e49ce69acdbf1, 0x001e49ce69b96f89, 0x00000006cbe962f2, 0x000000004dc4fb10]

/-- The node `a = 7776` passes its test. -/
theorem periodNodeOk_node7776 : periodNodeOk periodBounds243 7776 = true := by
  cega

/-- The node `a = 7777` passes its test. -/
theorem periodNodeOk_node7777 : periodNodeOk periodBounds243 7777 = true := by
  cega

/-- The node `a = 7778` passes its test. -/
theorem periodNodeOk_node7778 : periodNodeOk periodBounds243 7778 = true := by
  cega

/-- The node `a = 7779` passes its test. -/
theorem periodNodeOk_node7779 : periodNodeOk periodBounds243 7779 = true := by
  cega

/-- The node `a = 7780` passes its test. -/
theorem periodNodeOk_node7780 : periodNodeOk periodBounds243 7780 = true := by
  cega

/-- The node `a = 7781` passes its test. -/
theorem periodNodeOk_node7781 : periodNodeOk periodBounds243 7781 = true := by
  cega

/-- The node `a = 7782` passes its test. -/
theorem periodNodeOk_node7782 : periodNodeOk periodBounds243 7782 = true := by
  cega

/-- The node `a = 7783` passes its test. -/
theorem periodNodeOk_node7783 : periodNodeOk periodBounds243 7783 = true := by
  cega

/-- The node `a = 7784` passes its test. -/
theorem periodNodeOk_node7784 : periodNodeOk periodBounds243 7784 = true := by
  cega

/-- The node `a = 7785` passes its test. -/
theorem periodNodeOk_node7785 : periodNodeOk periodBounds243 7785 = true := by
  cega

/-- The node `a = 7786` passes its test. -/
theorem periodNodeOk_node7786 : periodNodeOk periodBounds243 7786 = true := by
  cega

/-- The node `a = 7787` passes its test. -/
theorem periodNodeOk_node7787 : periodNodeOk periodBounds243 7787 = true := by
  cega

/-- The node `a = 7788` passes its test. -/
theorem periodNodeOk_node7788 : periodNodeOk periodBounds243 7788 = true := by
  cega

/-- The node `a = 7789` passes its test. -/
theorem periodNodeOk_node7789 : periodNodeOk periodBounds243 7789 = true := by
  cega

/-- The node `a = 7790` passes its test. -/
theorem periodNodeOk_node7790 : periodNodeOk periodBounds243 7790 = true := by
  cega

/-- The node `a = 7791` passes its test. -/
theorem periodNodeOk_node7791 : periodNodeOk periodBounds243 7791 = true := by
  cega

/-- The node `a = 7792` passes its test. -/
theorem periodNodeOk_node7792 : periodNodeOk periodBounds243 7792 = true := by
  cega

/-- The node `a = 7793` passes its test. -/
theorem periodNodeOk_node7793 : periodNodeOk periodBounds243 7793 = true := by
  cega

/-- The node `a = 7794` passes its test. -/
theorem periodNodeOk_node7794 : periodNodeOk periodBounds243 7794 = true := by
  cega

/-- The node `a = 7795` passes its test. -/
theorem periodNodeOk_node7795 : periodNodeOk periodBounds243 7795 = true := by
  cega

/-- The node `a = 7796` passes its test. -/
theorem periodNodeOk_node7796 : periodNodeOk periodBounds243 7796 = true := by
  cega

/-- The node `a = 7797` passes its test. -/
theorem periodNodeOk_node7797 : periodNodeOk periodBounds243 7797 = true := by
  cega

/-- The node `a = 7798` passes its test. -/
theorem periodNodeOk_node7798 : periodNodeOk periodBounds243 7798 = true := by
  cega

/-- The node `a = 7799` passes its test. -/
theorem periodNodeOk_node7799 : periodNodeOk periodBounds243 7799 = true := by
  cega

/-- The node `a = 7800` passes its test. -/
theorem periodNodeOk_node7800 : periodNodeOk periodBounds243 7800 = true := by
  cega

/-- The node `a = 7801` passes its test. -/
theorem periodNodeOk_node7801 : periodNodeOk periodBounds243 7801 = true := by
  cega

/-- The node `a = 7802` passes its test. -/
theorem periodNodeOk_node7802 : periodNodeOk periodBounds243 7802 = true := by
  cega

/-- The node `a = 7803` passes its test. -/
theorem periodNodeOk_node7803 : periodNodeOk periodBounds243 7803 = true := by
  cega

/-- The node `a = 7804` passes its test. -/
theorem periodNodeOk_node7804 : periodNodeOk periodBounds243 7804 = true := by
  cega

/-- The node `a = 7805` passes its test. -/
theorem periodNodeOk_node7805 : periodNodeOk periodBounds243 7805 = true := by
  cega

/-- The node `a = 7806` passes its test. -/
theorem periodNodeOk_node7806 : periodNodeOk periodBounds243 7806 = true := by
  cega

/-- The node `a = 7807` passes its test. -/
theorem periodNodeOk_node7807 : periodNodeOk periodBounds243 7807 = true := by
  cega

/-- The nodes `7776 ≤ a ≤ 7807` pass their tests. -/
theorem periodNodeOk_block243 (a : ℕ) (h₁ : 7776 ≤ a) (h₂ : a < 7808) :
    periodNodeOk periodBounds243 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7776, periodNodeOk_node7777, periodNodeOk_node7778, periodNodeOk_node7779,
    periodNodeOk_node7780, periodNodeOk_node7781, periodNodeOk_node7782, periodNodeOk_node7783,
    periodNodeOk_node7784, periodNodeOk_node7785, periodNodeOk_node7786, periodNodeOk_node7787,
    periodNodeOk_node7788, periodNodeOk_node7789, periodNodeOk_node7790, periodNodeOk_node7791,
    periodNodeOk_node7792, periodNodeOk_node7793, periodNodeOk_node7794, periodNodeOk_node7795,
    periodNodeOk_node7796, periodNodeOk_node7797, periodNodeOk_node7798, periodNodeOk_node7799,
    periodNodeOk_node7800, periodNodeOk_node7801, periodNodeOk_node7802, periodNodeOk_node7803,
    periodNodeOk_node7804, periodNodeOk_node7805, periodNodeOk_node7806, periodNodeOk_node7807]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
