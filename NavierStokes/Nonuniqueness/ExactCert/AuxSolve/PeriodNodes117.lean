/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes105
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3744 to 3775 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3744 ≤ a ≤ 3775`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `105` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds117`: the stored words of the 32 nodes.
* `periodNodeOk_node3744` to `periodNodeOk_node3775`: one node each.
* `periodNodeOk_block117`: the 32 nodes together.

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

/-- The stored words of the nodes `3744` to `3775`: four words of 64 bits a node, a node a line. -/
def periodBounds117 : List ℕ := [
  0x00243d2addbbdb75, 0x00243d2addc86f0d, 0x000000099686be4a, 0x000000005f9955dd,
  0x0024592f4353a26c, 0x0024592f43603604, 0x0000000979a7fa0f, 0x000000005f6b29cb,
  0x0024743ee44bf783, 0x0024743ee4588b1b, 0x000000095d09fac8, 0x000000005f3a1d55,
  0x00248e5d76c4b839, 0x00248e5d76d14bd1, 0x0000000940aaad36, 0x000000005f062818,
  0x0024a78cc0a1c519, 0x0024a78cc0ae58b1, 0x0000000924891e6a, 0x000000005ecf50da,
  0x0024bfcbcf40d59e, 0x0024bfcbcf4d6936, 0x0000000908a58961, 0x000000005e95add3,
  0x0024d716e5892f79, 0x0024d716e595c311, 0x00000008ed01230e, 0x000000005e59618e,
  0x0024ed6825427bb4, 0x0024ed68254f0f4c, 0x00000008d19db096, 0x000000005e1a951a,
  0x002502b8d00aafdb, 0x002502b8d0174373, 0x00000008b67cff4f, 0x000000005dd970bd,
  0x00251702da4b69e5, 0x00251702da57fd7d, 0x000000089ba05c77, 0x000000005d9614d8,
  0x00252a4276e4d935, 0x00252a4276f16ccd, 0x0000000881082a84, 0x000000005d50947a,
  0x00253c774218d04f, 0x00253c77422563e7, 0x0000000866b3ab2e, 0x000000005d08f2d7,
  0x00254da4c686b898, 0x00254da4c6934c30, 0x000000084ca109a2, 0x000000005cbf242c,
  0x00255dd23ba186a2, 0x00255dd23bae1a3a, 0x0000000832cda23c, 0x000000005c7311f7,
  0x00256d0989859669, 0x00256d0989922a01, 0x00000008193677ab, 0x000000005c24a18c,
  0x00257b55c7fe8add, 0x00257b55c80b1e75, 0x00000007ffd8bb89, 0x000000005bd3bbb4,
  0x002588c18c4d7700, 0x002588c18c5a0a98, 0x00000007e6b24c65, 0x000000005b8053a4,
  0x0025955564803286, 0x00259555648cc61e, 0x00000007cdc20da1, 0x000000005b2a6bc5,
  0x0025a116d5f2b9a5, 0x0025a116d5ff4d3d, 0x00000007b5080629, 0x000000005ad21725,
  0x0025ac08191d1001, 0x0025ac081929a399, 0x000000079c853f99, 0x000000005a77774a,
  0x0025b628a4acde94, 0x0025b628a4b9722c, 0x00000007843b6d6b, 0x000000005a1ab6ca,
  0x0025bf766d00ad68, 0x0025bf766d0d4100, 0x000000076c2c7006, 0x0000000059bc01e2,
  0x0025c7ef94969ebf, 0x0025c7ef94a33257, 0x000000075459cf4f, 0x00000000595b7ea8,
  0x0025cf942ee706bd, 0x0025cf942ef39a55, 0x000000073cc449fd, 0x0000000058f94687,
  0x0025d667b05df89c, 0x0025d667b06a8c34, 0x00000007256b9232, 0x0000000058956280,
  0x0025dc71b6660dbb, 0x0025dc71b672a153, 0x000000070e4e45ca, 0x00000000582fcaee,
  0x0025e1bdf6d28edb, 0x0025e1bdf6df2273, 0x00000006f76a239c, 0x0000000057c86aed,
  0x0025e65b5638ca21, 0x0025e65b56455db9, 0x00000006e0bc71a0, 0x00000000575f26b7,
  0x0025ea5a5588c74c, 0x0025ea5a55955ae4, 0x00000006ca427d4c, 0x0000000056f3e38f,
  0x0025edcb2d1428f4, 0x0025edcb2d20bc8c, 0x00000006b3fa19df, 0x0000000056868f9c,
  0x0025f0bbfdd3b4b8, 0x0025f0bbfde04850, 0x000000069de200fc, 0x00000000561727de,
  0x0025f3377d82f59a, 0x0025f3377d8f8932, 0x0000000687fa0089, 0x0000000055a5baf3]

/-- The node `a = 3744` passes its test. -/
theorem periodNodeOk_node3744 : periodNodeOk periodBounds117 3744 = true := by
  cega

/-- The node `a = 3745` passes its test. -/
theorem periodNodeOk_node3745 : periodNodeOk periodBounds117 3745 = true := by
  cega

/-- The node `a = 3746` passes its test. -/
theorem periodNodeOk_node3746 : periodNodeOk periodBounds117 3746 = true := by
  cega

/-- The node `a = 3747` passes its test. -/
theorem periodNodeOk_node3747 : periodNodeOk periodBounds117 3747 = true := by
  cega

/-- The node `a = 3748` passes its test. -/
theorem periodNodeOk_node3748 : periodNodeOk periodBounds117 3748 = true := by
  cega

/-- The node `a = 3749` passes its test. -/
theorem periodNodeOk_node3749 : periodNodeOk periodBounds117 3749 = true := by
  cega

/-- The node `a = 3750` passes its test. -/
theorem periodNodeOk_node3750 : periodNodeOk periodBounds117 3750 = true := by
  cega

/-- The node `a = 3751` passes its test. -/
theorem periodNodeOk_node3751 : periodNodeOk periodBounds117 3751 = true := by
  cega

/-- The node `a = 3752` passes its test. -/
theorem periodNodeOk_node3752 : periodNodeOk periodBounds117 3752 = true := by
  cega

/-- The node `a = 3753` passes its test. -/
theorem periodNodeOk_node3753 : periodNodeOk periodBounds117 3753 = true := by
  cega

/-- The node `a = 3754` passes its test. -/
theorem periodNodeOk_node3754 : periodNodeOk periodBounds117 3754 = true := by
  cega

/-- The node `a = 3755` passes its test. -/
theorem periodNodeOk_node3755 : periodNodeOk periodBounds117 3755 = true := by
  cega

/-- The node `a = 3756` passes its test. -/
theorem periodNodeOk_node3756 : periodNodeOk periodBounds117 3756 = true := by
  cega

/-- The node `a = 3757` passes its test. -/
theorem periodNodeOk_node3757 : periodNodeOk periodBounds117 3757 = true := by
  cega

/-- The node `a = 3758` passes its test. -/
theorem periodNodeOk_node3758 : periodNodeOk periodBounds117 3758 = true := by
  cega

/-- The node `a = 3759` passes its test. -/
theorem periodNodeOk_node3759 : periodNodeOk periodBounds117 3759 = true := by
  cega

/-- The node `a = 3760` passes its test. -/
theorem periodNodeOk_node3760 : periodNodeOk periodBounds117 3760 = true := by
  cega

/-- The node `a = 3761` passes its test. -/
theorem periodNodeOk_node3761 : periodNodeOk periodBounds117 3761 = true := by
  cega

/-- The node `a = 3762` passes its test. -/
theorem periodNodeOk_node3762 : periodNodeOk periodBounds117 3762 = true := by
  cega

/-- The node `a = 3763` passes its test. -/
theorem periodNodeOk_node3763 : periodNodeOk periodBounds117 3763 = true := by
  cega

/-- The node `a = 3764` passes its test. -/
theorem periodNodeOk_node3764 : periodNodeOk periodBounds117 3764 = true := by
  cega

/-- The node `a = 3765` passes its test. -/
theorem periodNodeOk_node3765 : periodNodeOk periodBounds117 3765 = true := by
  cega

/-- The node `a = 3766` passes its test. -/
theorem periodNodeOk_node3766 : periodNodeOk periodBounds117 3766 = true := by
  cega

/-- The node `a = 3767` passes its test. -/
theorem periodNodeOk_node3767 : periodNodeOk periodBounds117 3767 = true := by
  cega

/-- The node `a = 3768` passes its test. -/
theorem periodNodeOk_node3768 : periodNodeOk periodBounds117 3768 = true := by
  cega

/-- The node `a = 3769` passes its test. -/
theorem periodNodeOk_node3769 : periodNodeOk periodBounds117 3769 = true := by
  cega

/-- The node `a = 3770` passes its test. -/
theorem periodNodeOk_node3770 : periodNodeOk periodBounds117 3770 = true := by
  cega

/-- The node `a = 3771` passes its test. -/
theorem periodNodeOk_node3771 : periodNodeOk periodBounds117 3771 = true := by
  cega

/-- The node `a = 3772` passes its test. -/
theorem periodNodeOk_node3772 : periodNodeOk periodBounds117 3772 = true := by
  cega

/-- The node `a = 3773` passes its test. -/
theorem periodNodeOk_node3773 : periodNodeOk periodBounds117 3773 = true := by
  cega

/-- The node `a = 3774` passes its test. -/
theorem periodNodeOk_node3774 : periodNodeOk periodBounds117 3774 = true := by
  cega

/-- The node `a = 3775` passes its test. -/
theorem periodNodeOk_node3775 : periodNodeOk periodBounds117 3775 = true := by
  cega

/-- The nodes `3744 ≤ a ≤ 3775` pass their tests. -/
theorem periodNodeOk_block117 (a : ℕ) (h₁ : 3744 ≤ a) (h₂ : a < 3776) :
    periodNodeOk periodBounds117 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3744, periodNodeOk_node3745, periodNodeOk_node3746, periodNodeOk_node3747,
    periodNodeOk_node3748, periodNodeOk_node3749, periodNodeOk_node3750, periodNodeOk_node3751,
    periodNodeOk_node3752, periodNodeOk_node3753, periodNodeOk_node3754, periodNodeOk_node3755,
    periodNodeOk_node3756, periodNodeOk_node3757, periodNodeOk_node3758, periodNodeOk_node3759,
    periodNodeOk_node3760, periodNodeOk_node3761, periodNodeOk_node3762, periodNodeOk_node3763,
    periodNodeOk_node3764, periodNodeOk_node3765, periodNodeOk_node3766, periodNodeOk_node3767,
    periodNodeOk_node3768, periodNodeOk_node3769, periodNodeOk_node3770, periodNodeOk_node3771,
    periodNodeOk_node3772, periodNodeOk_node3773, periodNodeOk_node3774, periodNodeOk_node3775]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
