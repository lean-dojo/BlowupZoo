/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes108
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3840 to 3871 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3840 ≤ a ≤ 3871`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `108` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds120`: the stored words of the 32 nodes.
* `periodNodeOk_node3840` to `periodNodeOk_node3871`: one node each.
* `periodNodeOk_block120`: the 32 nodes together.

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

/-- The stored words of the nodes `3840` to `3871`: four words of 64 bits a node, a node a line. -/
def periodBounds120 : List ℕ := [
  0x0027806826e5cc78, 0x0027806826f26010, 0x000000027474e3e7, 0x0000000030d19e2a,
  0x002793f7d1ed1a9b, 0x002793f7d1f9ae33, 0x00000002696c840f, 0x00000000303783cc,
  0x0027a7c1239378f2, 0x0027a7c123a00c8a, 0x000000025e82a7a9, 0x000000002f9d67db,
  0x0027bbb9b941a927, 0x0027bbb9b94e3cbf, 0x0000000253b86c59, 0x000000002f03785a,
  0x0027cfd5ec802bd7, 0x0027cfd5ec8cbf6f, 0x00000002490f5542, 0x000000002e69efff,
  0x0027e4098cad1688, 0x0027e4098cb9aa20, 0x000000023e88e986, 0x000000002dd10abb,
  0x0027f84891e38d4e, 0x0027f84891f020e6, 0x00000002342652c6, 0x000000002d38f9e5,
  0x00280c87a27e3b36, 0x00280c87a28acece, 0x0000000229e810da, 0x000000002ca1daa1,
  0x002820bc543740ba, 0x002820bc5443d452, 0x000000021fcdd343, 0x000000002c0bb091,
  0x002834dd272d6277, 0x002834dd2739f60f, 0x0000000215d68052, 0x000000002b7665f6,
  0x002848e14e1c14b4, 0x002848e14e28a84c, 0x000000020c006828, 0x000000002ae1d15b,
  0x00285cc064dc5e05, 0x00285cc064e8f19d, 0x000000020249981d, 0x000000002a4dbf96,
  0x0028707237a9a8be, 0x0028707237b63c56, 0x00000001f8b03c1f, 0x0000000029ba0019,
  0x002883eeb22d108d, 0x002883eeb239a425, 0x00000001ef32f8c9, 0x00000000292670eb,
  0x0028972df9ead0f6, 0x0028972df9f7648e, 0x00000001e5d12a7d, 0x000000002893078b,
  0x0028aa28a4893265, 0x0028aa28a495c5fd, 0x00000001dc8afbe8, 0x0000000027ffd4c3,
  0x0028bcd7ef0eb408, 0x0028bcd7ef1b47a0, 0x00000001d3614f41, 0x00000000276d026d,
  0x0028cf35db315a12, 0x0028cf35db3dedaa, 0x00000001ca557f94, 0x0000000026dacb94,
  0x0028e13d21d3e728, 0x0028e13d21e07ac0, 0x00000001c169082e, 0x00000000264970bb,
  0x0028f2e8f9619733, 0x0028f2e8f96e2acc, 0x00000001b89d25b5, 0x0000000025b92ad3,
  0x00290434bee467c0, 0x00290434bef0fb58, 0x00000001aff285bd, 0x00000000252a1fc2,
  0x0029151b9d9f2e1d, 0x0029151b9dabc1b5, 0x00000001a7691642, 0x00000000249c5aef,
  0x0029259857e8a92b, 0x0029259857f53cc3, 0x000000019effff38, 0x00000000240fcb76,
  0x002935a5529e1710, 0x002935a552aaaaa8, 0x0000000196b5c752, 0x0000000023844875,
  0x0029453cf8d6fad4, 0x0029453cf8e38e6c, 0x000000018e889ba1, 0x0000000022f99a9e,
  0x0029545a77ae90fb, 0x0029545a77bb2493, 0x000000018676aa41, 0x00000000226f891a,
  0x002962fab61167c3, 0x002962fab61dfb5b, 0x000000017e7e7c39, 0x0000000021e5e706,
  0x0029711d52dfd535, 0x0029711d52ec68cd, 0x00000001769f3ae4, 0x00000000215c9e80,
  0x00297ec566678b7e, 0x00297ec566741f16, 0x000000016ed8d1ef, 0x0000000020d3b6c9,
  0x00298bf9ca69046e, 0x00298bf9ca759806, 0x00000001672be68a, 0x00000000204b53ee,
  0x002998c4c609a04c, 0x002998c4c61633e4, 0x000000015f99a628, 0x000000001fc3b00b,
  0x0029a53322398394, 0x0029a5332246172c, 0x00000001582377d6, 0x000000001f3d0f8d]

/-- The node `a = 3840` passes its test. -/
theorem periodNodeOk_node3840 : periodNodeOk periodBounds120 3840 = true := by
  cega

/-- The node `a = 3841` passes its test. -/
theorem periodNodeOk_node3841 : periodNodeOk periodBounds120 3841 = true := by
  cega

/-- The node `a = 3842` passes its test. -/
theorem periodNodeOk_node3842 : periodNodeOk periodBounds120 3842 = true := by
  cega

/-- The node `a = 3843` passes its test. -/
theorem periodNodeOk_node3843 : periodNodeOk periodBounds120 3843 = true := by
  cega

/-- The node `a = 3844` passes its test. -/
theorem periodNodeOk_node3844 : periodNodeOk periodBounds120 3844 = true := by
  cega

/-- The node `a = 3845` passes its test. -/
theorem periodNodeOk_node3845 : periodNodeOk periodBounds120 3845 = true := by
  cega

/-- The node `a = 3846` passes its test. -/
theorem periodNodeOk_node3846 : periodNodeOk periodBounds120 3846 = true := by
  cega

/-- The node `a = 3847` passes its test. -/
theorem periodNodeOk_node3847 : periodNodeOk periodBounds120 3847 = true := by
  cega

/-- The node `a = 3848` passes its test. -/
theorem periodNodeOk_node3848 : periodNodeOk periodBounds120 3848 = true := by
  cega

/-- The node `a = 3849` passes its test. -/
theorem periodNodeOk_node3849 : periodNodeOk periodBounds120 3849 = true := by
  cega

/-- The node `a = 3850` passes its test. -/
theorem periodNodeOk_node3850 : periodNodeOk periodBounds120 3850 = true := by
  cega

/-- The node `a = 3851` passes its test. -/
theorem periodNodeOk_node3851 : periodNodeOk periodBounds120 3851 = true := by
  cega

/-- The node `a = 3852` passes its test. -/
theorem periodNodeOk_node3852 : periodNodeOk periodBounds120 3852 = true := by
  cega

/-- The node `a = 3853` passes its test. -/
theorem periodNodeOk_node3853 : periodNodeOk periodBounds120 3853 = true := by
  cega

/-- The node `a = 3854` passes its test. -/
theorem periodNodeOk_node3854 : periodNodeOk periodBounds120 3854 = true := by
  cega

/-- The node `a = 3855` passes its test. -/
theorem periodNodeOk_node3855 : periodNodeOk periodBounds120 3855 = true := by
  cega

/-- The node `a = 3856` passes its test. -/
theorem periodNodeOk_node3856 : periodNodeOk periodBounds120 3856 = true := by
  cega

/-- The node `a = 3857` passes its test. -/
theorem periodNodeOk_node3857 : periodNodeOk periodBounds120 3857 = true := by
  cega

/-- The node `a = 3858` passes its test. -/
theorem periodNodeOk_node3858 : periodNodeOk periodBounds120 3858 = true := by
  cega

/-- The node `a = 3859` passes its test. -/
theorem periodNodeOk_node3859 : periodNodeOk periodBounds120 3859 = true := by
  cega

/-- The node `a = 3860` passes its test. -/
theorem periodNodeOk_node3860 : periodNodeOk periodBounds120 3860 = true := by
  cega

/-- The node `a = 3861` passes its test. -/
theorem periodNodeOk_node3861 : periodNodeOk periodBounds120 3861 = true := by
  cega

/-- The node `a = 3862` passes its test. -/
theorem periodNodeOk_node3862 : periodNodeOk periodBounds120 3862 = true := by
  cega

/-- The node `a = 3863` passes its test. -/
theorem periodNodeOk_node3863 : periodNodeOk periodBounds120 3863 = true := by
  cega

/-- The node `a = 3864` passes its test. -/
theorem periodNodeOk_node3864 : periodNodeOk periodBounds120 3864 = true := by
  cega

/-- The node `a = 3865` passes its test. -/
theorem periodNodeOk_node3865 : periodNodeOk periodBounds120 3865 = true := by
  cega

/-- The node `a = 3866` passes its test. -/
theorem periodNodeOk_node3866 : periodNodeOk periodBounds120 3866 = true := by
  cega

/-- The node `a = 3867` passes its test. -/
theorem periodNodeOk_node3867 : periodNodeOk periodBounds120 3867 = true := by
  cega

/-- The node `a = 3868` passes its test. -/
theorem periodNodeOk_node3868 : periodNodeOk periodBounds120 3868 = true := by
  cega

/-- The node `a = 3869` passes its test. -/
theorem periodNodeOk_node3869 : periodNodeOk periodBounds120 3869 = true := by
  cega

/-- The node `a = 3870` passes its test. -/
theorem periodNodeOk_node3870 : periodNodeOk periodBounds120 3870 = true := by
  cega

/-- The node `a = 3871` passes its test. -/
theorem periodNodeOk_node3871 : periodNodeOk periodBounds120 3871 = true := by
  cega

/-- The nodes `3840 ≤ a ≤ 3871` pass their tests. -/
theorem periodNodeOk_block120 (a : ℕ) (h₁ : 3840 ≤ a) (h₂ : a < 3872) :
    periodNodeOk periodBounds120 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3840, periodNodeOk_node3841, periodNodeOk_node3842, periodNodeOk_node3843,
    periodNodeOk_node3844, periodNodeOk_node3845, periodNodeOk_node3846, periodNodeOk_node3847,
    periodNodeOk_node3848, periodNodeOk_node3849, periodNodeOk_node3850, periodNodeOk_node3851,
    periodNodeOk_node3852, periodNodeOk_node3853, periodNodeOk_node3854, periodNodeOk_node3855,
    periodNodeOk_node3856, periodNodeOk_node3857, periodNodeOk_node3858, periodNodeOk_node3859,
    periodNodeOk_node3860, periodNodeOk_node3861, periodNodeOk_node3862, periodNodeOk_node3863,
    periodNodeOk_node3864, periodNodeOk_node3865, periodNodeOk_node3866, periodNodeOk_node3867,
    periodNodeOk_node3868, periodNodeOk_node3869, periodNodeOk_node3870, periodNodeOk_node3871]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
