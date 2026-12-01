/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes106
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3776 to 3807 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3776 ≤ a ≤ 3807`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `106` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds118`: the stored words of the 32 nodes.
* `periodNodeOk_node3776` to `periodNodeOk_node3807`: one node each.
* `periodNodeOk_block118`: the 32 nodes together.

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

/-- The stored words of the nodes `3776` to `3807`: four words of 64 bits a node, a node a line. -/
def periodBounds118 : List ℕ := [
  0x0025f54468663212, 0x0025f5446872c5aa, 0x000000067242ec25, 0x00000000553267fe,
  0x0025f6e5d9a9c125, 0x0025f6e5d9b654bd, 0x000000065cbe55c0, 0x0000000054bd59e2,
  0x0025f81c7999d33b, 0x0025f81c79a666d3, 0x00000006476e1d62, 0x000000005446bfde,
  0x0025f8e841874a29, 0x0025f8e84193ddc1, 0x000000063253f101, 0x0000000053cec52c,
  0x0025f94a7259141a, 0x0025f94a7265a7b2, 0x000000061d70d88c, 0x0000000053558972,
  0x0025f9474d0de703, 0x0025f9474d1a7a9b, 0x0000000608c4e784, 0x0000000052db1bb7,
  0x0025f8e728257e82, 0x0025f8e72832121a, 0x00000005f44f24df, 0x00000000525f78da,
  0x0025f836a05bffab, 0x0025f836a0689343, 0x00000005e00dae3a, 0x0000000051e28e0e,
  0x0025f745d66e7310, 0x0025f745d67b06a8, 0x00000005cbfe0e1f, 0x0000000051643eb6,
  0x0025f626e28ffc3b, 0x0025f626e29c8fd3, 0x00000005b81db232, 0x0000000050e46c87,
  0x0025f4ebd3bee506, 0x0025f4ebd3cb789e, 0x00000005a46a6735, 0x000000005063001f,
  0x0025f3a4aaf879b7, 0x0025f3a4ab050d4f, 0x0000000590e2bfb3, 0x000000004fdff036,
  0x0025f25dc3332d15, 0x0025f25dc33fc0ad, 0x000000057d864ef3, 0x000000004f5b45cb,
  0x0025f11eff84885f, 0x0025f11eff911bf7, 0x000000056a55ab95, 0x000000004ed51c4a,
  0x0025efebee3ee017, 0x0025efebee4b73af, 0x000000055752399f, 0x000000004e4d9d9f,
  0x0025eec4dadff44b, 0x0025eec4daec87e3, 0x00000005447dc845, 0x000000004dc4fb10,
  0x0025eda8941a25a6, 0x0025eda89426b93e, 0x0000000531da1924, 0x000000004d3b6465,
  0x0025ec968246e6f6, 0x0025ec9682537a8e, 0x000000051f686bae, 0x000000004cb0ff60,
  0x0025eb9096ceb970, 0x0025eb9096db4d08, 0x000000050d29261f, 0x000000004c25e14c,
  0x0025ea9ca427d0c4, 0x0025ea9ca434645c, 0x00000004fb1baed9, 0x000000004b9a0c1d,
  0x0025e9c4cf6a539a, 0x0025e9c4cf76e732, 0x00000004e93e7e36, 0x000000004b0d6fb7,
  0x0025e91700bf4b01, 0x0025e91700cbde99, 0x00000004d78f6477, 0x000000004a7fef26,
  0x0025e8a3728b3fb5, 0x0025e8a37297d34d, 0x00000004c60bf431, 0x0000000049f168b9,
  0x0025e87ab1f26ba1, 0x0025e87ab1feff39, 0x00000004b4b1f9b1, 0x000000004961bf40,
  0x0025e8ab8270d3ea, 0x0025e8ab827d6782, 0x00000004a37fe522, 0x0000000048d0e272,
  0x0025e9411b62870a, 0x0025e9411b6f1aa2, 0x0000000492751052, 0x00000000483ed493,
  0x0025ea422173242b, 0x0025ea42217fb7c3, 0x000000048191d103, 0x0000000047abac08,
  0x0025ebb094560356, 0x0025ebb0946296ee, 0x0000000470d75427, 0x0000000047179081,
  0x0025ed8ab3db2410, 0x0025ed8ab3e7b7a8, 0x0000000460474a72, 0x000000004682b43c,
  0x0025efcca95520a8, 0x0025efcca961b440, 0x000000044fe378e9, 0x0000000045ed4aed,
  0x0025f27296965146, 0x0025f27296a2e4de, 0x000000043fad4608, 0x0000000045578045,
  0x0025f57a946bc728, 0x0025f57a94785ac0, 0x000000042fa55c9b, 0x0000000044c17024]

/-- The node `a = 3776` passes its test. -/
theorem periodNodeOk_node3776 : periodNodeOk periodBounds118 3776 = true := by
  cega

/-- The node `a = 3777` passes its test. -/
theorem periodNodeOk_node3777 : periodNodeOk periodBounds118 3777 = true := by
  cega

/-- The node `a = 3778` passes its test. -/
theorem periodNodeOk_node3778 : periodNodeOk periodBounds118 3778 = true := by
  cega

/-- The node `a = 3779` passes its test. -/
theorem periodNodeOk_node3779 : periodNodeOk periodBounds118 3779 = true := by
  cega

/-- The node `a = 3780` passes its test. -/
theorem periodNodeOk_node3780 : periodNodeOk periodBounds118 3780 = true := by
  cega

/-- The node `a = 3781` passes its test. -/
theorem periodNodeOk_node3781 : periodNodeOk periodBounds118 3781 = true := by
  cega

/-- The node `a = 3782` passes its test. -/
theorem periodNodeOk_node3782 : periodNodeOk periodBounds118 3782 = true := by
  cega

/-- The node `a = 3783` passes its test. -/
theorem periodNodeOk_node3783 : periodNodeOk periodBounds118 3783 = true := by
  cega

/-- The node `a = 3784` passes its test. -/
theorem periodNodeOk_node3784 : periodNodeOk periodBounds118 3784 = true := by
  cega

/-- The node `a = 3785` passes its test. -/
theorem periodNodeOk_node3785 : periodNodeOk periodBounds118 3785 = true := by
  cega

/-- The node `a = 3786` passes its test. -/
theorem periodNodeOk_node3786 : periodNodeOk periodBounds118 3786 = true := by
  cega

/-- The node `a = 3787` passes its test. -/
theorem periodNodeOk_node3787 : periodNodeOk periodBounds118 3787 = true := by
  cega

/-- The node `a = 3788` passes its test. -/
theorem periodNodeOk_node3788 : periodNodeOk periodBounds118 3788 = true := by
  cega

/-- The node `a = 3789` passes its test. -/
theorem periodNodeOk_node3789 : periodNodeOk periodBounds118 3789 = true := by
  cega

/-- The node `a = 3790` passes its test. -/
theorem periodNodeOk_node3790 : periodNodeOk periodBounds118 3790 = true := by
  cega

/-- The node `a = 3791` passes its test. -/
theorem periodNodeOk_node3791 : periodNodeOk periodBounds118 3791 = true := by
  cega

/-- The node `a = 3792` passes its test. -/
theorem periodNodeOk_node3792 : periodNodeOk periodBounds118 3792 = true := by
  cega

/-- The node `a = 3793` passes its test. -/
theorem periodNodeOk_node3793 : periodNodeOk periodBounds118 3793 = true := by
  cega

/-- The node `a = 3794` passes its test. -/
theorem periodNodeOk_node3794 : periodNodeOk periodBounds118 3794 = true := by
  cega

/-- The node `a = 3795` passes its test. -/
theorem periodNodeOk_node3795 : periodNodeOk periodBounds118 3795 = true := by
  cega

/-- The node `a = 3796` passes its test. -/
theorem periodNodeOk_node3796 : periodNodeOk periodBounds118 3796 = true := by
  cega

/-- The node `a = 3797` passes its test. -/
theorem periodNodeOk_node3797 : periodNodeOk periodBounds118 3797 = true := by
  cega

/-- The node `a = 3798` passes its test. -/
theorem periodNodeOk_node3798 : periodNodeOk periodBounds118 3798 = true := by
  cega

/-- The node `a = 3799` passes its test. -/
theorem periodNodeOk_node3799 : periodNodeOk periodBounds118 3799 = true := by
  cega

/-- The node `a = 3800` passes its test. -/
theorem periodNodeOk_node3800 : periodNodeOk periodBounds118 3800 = true := by
  cega

/-- The node `a = 3801` passes its test. -/
theorem periodNodeOk_node3801 : periodNodeOk periodBounds118 3801 = true := by
  cega

/-- The node `a = 3802` passes its test. -/
theorem periodNodeOk_node3802 : periodNodeOk periodBounds118 3802 = true := by
  cega

/-- The node `a = 3803` passes its test. -/
theorem periodNodeOk_node3803 : periodNodeOk periodBounds118 3803 = true := by
  cega

/-- The node `a = 3804` passes its test. -/
theorem periodNodeOk_node3804 : periodNodeOk periodBounds118 3804 = true := by
  cega

/-- The node `a = 3805` passes its test. -/
theorem periodNodeOk_node3805 : periodNodeOk periodBounds118 3805 = true := by
  cega

/-- The node `a = 3806` passes its test. -/
theorem periodNodeOk_node3806 : periodNodeOk periodBounds118 3806 = true := by
  cega

/-- The node `a = 3807` passes its test. -/
theorem periodNodeOk_node3807 : periodNodeOk periodBounds118 3807 = true := by
  cega

/-- The nodes `3776 ≤ a ≤ 3807` pass their tests. -/
theorem periodNodeOk_block118 (a : ℕ) (h₁ : 3776 ≤ a) (h₂ : a < 3808) :
    periodNodeOk periodBounds118 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3776, periodNodeOk_node3777, periodNodeOk_node3778, periodNodeOk_node3779,
    periodNodeOk_node3780, periodNodeOk_node3781, periodNodeOk_node3782, periodNodeOk_node3783,
    periodNodeOk_node3784, periodNodeOk_node3785, periodNodeOk_node3786, periodNodeOk_node3787,
    periodNodeOk_node3788, periodNodeOk_node3789, periodNodeOk_node3790, periodNodeOk_node3791,
    periodNodeOk_node3792, periodNodeOk_node3793, periodNodeOk_node3794, periodNodeOk_node3795,
    periodNodeOk_node3796, periodNodeOk_node3797, periodNodeOk_node3798, periodNodeOk_node3799,
    periodNodeOk_node3800, periodNodeOk_node3801, periodNodeOk_node3802, periodNodeOk_node3803,
    periodNodeOk_node3804, periodNodeOk_node3805, periodNodeOk_node3806, periodNodeOk_node3807]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
