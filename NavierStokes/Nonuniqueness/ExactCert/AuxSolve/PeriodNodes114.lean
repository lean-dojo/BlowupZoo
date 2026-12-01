/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes102
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3648 to 3679 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3648 ≤ a ≤ 3679`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `102` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds114`: the stored words of the 32 nodes.
* `periodNodeOk_node3648` to `periodNodeOk_node3679`: one node each.
* `periodNodeOk_block114`: the 32 nodes together.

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

/-- The stored words of the nodes `3648` to `3679`: four words of 64 bits a node, a node a line. -/
def periodBounds114 : List ℕ := [
  0x00177cda8761f2a8, 0x00177cda876e8640, 0x0000001c03a318fb, 0x000000003ae548e3,
  0x00178be20e637f26, 0x00178be20e7012be, 0x0000001bb382aa68, 0x000000003bb39625,
  0x00179b4bfcb8f642, 0x00179b4bfcc589da, 0x0000001b646899ca, 0x000000003c81de55,
  0x0017ab1db129cd51, 0x0017ab1db13660e9, 0x0000001b164dbd25, 0x000000003d4fe7d6,
  0x0017bb5d784a3fd1, 0x0017bb5d7856d369, 0x0000001ac92aa70d, 0x000000003e1d79e0,
  0x0017cc11ce8e2da5, 0x0017cc11ce9ac13d, 0x0000001a7cf85ce2, 0x000000003eea618a,
  0x0017dd408c7a06cb, 0x0017dd408c869a63, 0x0000001a31b0f77a, 0x000000003fb675ca,
  0x0017eeee2be0e6fe, 0x0017eeee2bed7a96, 0x00000019e7500b00, 0x0000000040819989,
  0x0018011d50dc4cae, 0x0018011d50e8e046, 0x000000199dd2bf59, 0x00000000414bbb4c,
  0x001813ceb36be9d1, 0x001813ceb3787d6a, 0x00000019553793fb, 0x000000004214d288,
  0x001827017213656f, 0x00182701721ff907, 0x000000190d7ddcbb, 0x0000000042dcdb25,
  0x00183ab3be759008, 0x00183ab3be8223a0, 0x00000018c6a514a1, 0x0000000043a3d045,
  0x00184ee3bfdc0452, 0x00184ee3bfe897ea, 0x0000001880ac2cdb, 0x000000004469a756,
  0x0018639079ccf1d9, 0x0018639079d98571, 0x000000183b90fea9, 0x00000000452e4c99,
  0x001878ba820449af, 0x001878ba8210dd47, 0x00000017f74fff36, 0x0000000045f1a1d6,
  0x00188e645aa4cfd1, 0x00188e645ab16369, 0x00000017b3e445a0, 0x0000000046b37f7d,
  0x0018a4925974fb3c, 0x0018a49259818ed4, 0x000000177147e185, 0x000000004773b80b,
  0x0018bb4a1ee67092, 0x0018bb4a1ef3042a, 0x000000172f746e92, 0x0000000048321cea,
  0x0018d291b959c970, 0x0018d291b9665d08, 0x00000016ee63c463, 0x0000000048ee83c7,
  0x0018ea6ea4885415, 0x0018ea6ea494e7ad, 0x00000016ae109bf0, 0x0000000049a8cb2c,
  0x001902e4ddd8fcec, 0x001902e4dde59084, 0x000000166e77061f, 0x000000004a60dd5e,
  0x00191bf642c24b3e, 0x00191bf642ceded6, 0x000000162f9499ae, 0x000000004b16b0d2,
  0x001935a25eff076c, 0x001935a25f0b9b04, 0x00000015f1684e94, 0x000000004bca461d,
  0x00194fe6b860ac56, 0x00194fe6b86d3fee, 0x00000015b3f20f45, 0x000000004c7ba3cb,
  0x00196abf8a513315, 0x00196abf8a5dc6ae, 0x0000001577321864, 0x000000004d2ad10e,
  0x00198628c97e86df, 0x00198628c98b1a77, 0x000000153b284a56, 0x000000004dd7d065,
  0x0019a21f368fbef3, 0x0019a21f369c528b, 0x00000014ffd392eb, 0x000000004e829b73,
  0x0019bea141a7c0c5, 0x0019bea141b4545e, 0x00000014c5319002, 0x000000004f2b20dc,
  0x0019dbaf89acb869, 0x0019dbaf89b94c01, 0x000000148b3e7f3f, 0x000000004fd144af,
  0x0019f94cd825d6ee, 0x0019f94cd8326a86, 0x0000001451f57dfc, 0x000000005074e340,
  0x001a177d980beb4f, 0x001a177d98187ee8, 0x0000001419510b02, 0x000000005115d5da,
  0x001a3646e42a2752, 0x001a3646e436baea, 0x00000013e14bad2b, 0x0000000051b3f84a]

/-- The node `a = 3648` passes its test. -/
theorem periodNodeOk_node3648 : periodNodeOk periodBounds114 3648 = true := by
  cega

/-- The node `a = 3649` passes its test. -/
theorem periodNodeOk_node3649 : periodNodeOk periodBounds114 3649 = true := by
  cega

/-- The node `a = 3650` passes its test. -/
theorem periodNodeOk_node3650 : periodNodeOk periodBounds114 3650 = true := by
  cega

/-- The node `a = 3651` passes its test. -/
theorem periodNodeOk_node3651 : periodNodeOk periodBounds114 3651 = true := by
  cega

/-- The node `a = 3652` passes its test. -/
theorem periodNodeOk_node3652 : periodNodeOk periodBounds114 3652 = true := by
  cega

/-- The node `a = 3653` passes its test. -/
theorem periodNodeOk_node3653 : periodNodeOk periodBounds114 3653 = true := by
  cega

/-- The node `a = 3654` passes its test. -/
theorem periodNodeOk_node3654 : periodNodeOk periodBounds114 3654 = true := by
  cega

/-- The node `a = 3655` passes its test. -/
theorem periodNodeOk_node3655 : periodNodeOk periodBounds114 3655 = true := by
  cega

/-- The node `a = 3656` passes its test. -/
theorem periodNodeOk_node3656 : periodNodeOk periodBounds114 3656 = true := by
  cega

/-- The node `a = 3657` passes its test. -/
theorem periodNodeOk_node3657 : periodNodeOk periodBounds114 3657 = true := by
  cega

/-- The node `a = 3658` passes its test. -/
theorem periodNodeOk_node3658 : periodNodeOk periodBounds114 3658 = true := by
  cega

/-- The node `a = 3659` passes its test. -/
theorem periodNodeOk_node3659 : periodNodeOk periodBounds114 3659 = true := by
  cega

/-- The node `a = 3660` passes its test. -/
theorem periodNodeOk_node3660 : periodNodeOk periodBounds114 3660 = true := by
  cega

/-- The node `a = 3661` passes its test. -/
theorem periodNodeOk_node3661 : periodNodeOk periodBounds114 3661 = true := by
  cega

/-- The node `a = 3662` passes its test. -/
theorem periodNodeOk_node3662 : periodNodeOk periodBounds114 3662 = true := by
  cega

/-- The node `a = 3663` passes its test. -/
theorem periodNodeOk_node3663 : periodNodeOk periodBounds114 3663 = true := by
  cega

/-- The node `a = 3664` passes its test. -/
theorem periodNodeOk_node3664 : periodNodeOk periodBounds114 3664 = true := by
  cega

/-- The node `a = 3665` passes its test. -/
theorem periodNodeOk_node3665 : periodNodeOk periodBounds114 3665 = true := by
  cega

/-- The node `a = 3666` passes its test. -/
theorem periodNodeOk_node3666 : periodNodeOk periodBounds114 3666 = true := by
  cega

/-- The node `a = 3667` passes its test. -/
theorem periodNodeOk_node3667 : periodNodeOk periodBounds114 3667 = true := by
  cega

/-- The node `a = 3668` passes its test. -/
theorem periodNodeOk_node3668 : periodNodeOk periodBounds114 3668 = true := by
  cega

/-- The node `a = 3669` passes its test. -/
theorem periodNodeOk_node3669 : periodNodeOk periodBounds114 3669 = true := by
  cega

/-- The node `a = 3670` passes its test. -/
theorem periodNodeOk_node3670 : periodNodeOk periodBounds114 3670 = true := by
  cega

/-- The node `a = 3671` passes its test. -/
theorem periodNodeOk_node3671 : periodNodeOk periodBounds114 3671 = true := by
  cega

/-- The node `a = 3672` passes its test. -/
theorem periodNodeOk_node3672 : periodNodeOk periodBounds114 3672 = true := by
  cega

/-- The node `a = 3673` passes its test. -/
theorem periodNodeOk_node3673 : periodNodeOk periodBounds114 3673 = true := by
  cega

/-- The node `a = 3674` passes its test. -/
theorem periodNodeOk_node3674 : periodNodeOk periodBounds114 3674 = true := by
  cega

/-- The node `a = 3675` passes its test. -/
theorem periodNodeOk_node3675 : periodNodeOk periodBounds114 3675 = true := by
  cega

/-- The node `a = 3676` passes its test. -/
theorem periodNodeOk_node3676 : periodNodeOk periodBounds114 3676 = true := by
  cega

/-- The node `a = 3677` passes its test. -/
theorem periodNodeOk_node3677 : periodNodeOk periodBounds114 3677 = true := by
  cega

/-- The node `a = 3678` passes its test. -/
theorem periodNodeOk_node3678 : periodNodeOk periodBounds114 3678 = true := by
  cega

/-- The node `a = 3679` passes its test. -/
theorem periodNodeOk_node3679 : periodNodeOk periodBounds114 3679 = true := by
  cega

/-- The nodes `3648 ≤ a ≤ 3679` pass their tests. -/
theorem periodNodeOk_block114 (a : ℕ) (h₁ : 3648 ≤ a) (h₂ : a < 3680) :
    periodNodeOk periodBounds114 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3648, periodNodeOk_node3649, periodNodeOk_node3650, periodNodeOk_node3651,
    periodNodeOk_node3652, periodNodeOk_node3653, periodNodeOk_node3654, periodNodeOk_node3655,
    periodNodeOk_node3656, periodNodeOk_node3657, periodNodeOk_node3658, periodNodeOk_node3659,
    periodNodeOk_node3660, periodNodeOk_node3661, periodNodeOk_node3662, periodNodeOk_node3663,
    periodNodeOk_node3664, periodNodeOk_node3665, periodNodeOk_node3666, periodNodeOk_node3667,
    periodNodeOk_node3668, periodNodeOk_node3669, periodNodeOk_node3670, periodNodeOk_node3671,
    periodNodeOk_node3672, periodNodeOk_node3673, periodNodeOk_node3674, periodNodeOk_node3675,
    periodNodeOk_node3676, periodNodeOk_node3677, periodNodeOk_node3678, periodNodeOk_node3679]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
