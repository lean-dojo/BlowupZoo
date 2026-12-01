/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes201
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6816 to 6847 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6816 ≤ a ≤ 6847`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `201` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds213`: the stored words of the 32 nodes.
* `periodNodeOk_node6816` to `periodNodeOk_node6847`: one node each.
* `periodNodeOk_block213`: the 32 nodes together.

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

/-- The stored words of the nodes `6816` to `6847`: four words of 64 bits a node, a node a line. -/
def periodBounds213 : List ℕ := [
  0x00007deb7a765759, 0x00007deb7a82eaf1, 0x0000001c85d1b0a3, 0x00000000004d2141,
  0x00007fb3b704b6e2, 0x00007fb3b7114a7a, 0x0000001d429628ec, 0x00000000004da93b,
  0x0000818144bc0c71, 0x0000818144c8a009, 0x0000001e04bccb65, 0x00000000004e363f,
  0x000083544395e845, 0x0000835443a27bdd, 0x0000001ecc70e9a3, 0x00000000004ec85a,
  0x0000852ccaa2451a, 0x0000852ccaaed8b2, 0x0000001f99df4afe, 0x00000000004f5fae,
  0x0000870adeeda3f8, 0x0000870adefa3790, 0x000000206d3624eb, 0x00000000004ffc7c,
  0x000088ee6f11aca9, 0x000088ee6f1e4041, 0x0000002146a517cd, 0x0000000000509f21,
  0x00008ad7547dfe87, 0x00008ad7548a921f, 0x00000022265d3429, 0x0000000000514814,
  0x00008cc55a3b1642, 0x00008cc55a47a9da, 0x000000230c910a97, 0x000000000051f7d8,
  0x00008eb847a86c92, 0x00008eb847b5002a, 0x00000023f974c692, 0x000000000052aef2,
  0x000090afecc8243b, 0x000090afecd4b7d3, 0x00000024ed3e51f5, 0x0000000000536dda,
  0x000092ac2d4472c3, 0x000092ac2d51065b, 0x00000025e8257d30, 0x00000000005434f0,
  0x000094ad07974bc7, 0x000094ad07a3df5f, 0x00000026ea642733, 0x0000000000550479,
  0x000096b29691a9b3, 0x000096b2969e3d4b, 0x00000027f436602a, 0x000000000055dc9f,
  0x000098bd0cbfce19, 0x000098bd0ccc61b2, 0x0000002905da8360, 0x000000000056bd7c,
  0x00009accaa8be702, 0x00009accaa987a9a, 0x0000002a1f9146a6, 0x000000000057a724,
  0x00009ce1b1380c6e, 0x00009ce1b144a006, 0x0000002b419dc019, 0x00000000005899b7,
  0x00009efc558c44f1, 0x00009efc5598d889, 0x0000002c6c45657a, 0x0000000000599572,
  0x0000a11cb537d6ae, 0x0000a11cb5446a46, 0x0000002d9fd009fe, 0x00000000005a9ab5,
  0x0000a342d15d18e3, 0x0000a342d169ac7b, 0x0000002edc87e017, 0x00000000005baa0c,
  0x0000a56e8fa82edd, 0x0000a56e8fb4c275, 0x0000003022b9844c, 0x00000000005cc427,
  0x0000a79fc1e698f3, 0x0000a79fc1f32c8b, 0x0000003172b41461, 0x00000000005de9d1,
  0x0000a9d632a52e5c, 0x0000a9d632b1c1f4, 0x00000032ccc953c4, 0x00000000005f1be1,
  0x0000ac11b4348a25, 0x0000ac11b4411dbd, 0x00000034314ddb73, 0x0000000000605b22,
  0x0000ae522edbe0f6, 0x0000ae522ee8748e, 0x00000035a0995127, 0x000000000061a84a,
  0x0000b097ab1d2627, 0x0000b097ab29b9bf, 0x000000371b06a03c, 0x00000000006303ed,
  0x0000b2e255ba16e8, 0x0000b2e255c6aa80, 0x00000038a0f42e6f, 0x0000000000646e78,
  0x0000b5327c7e888f, 0x0000b5327c8b1c27, 0x0000003a32c407c1, 0x000000000065e841,
  0x0000b78884674c6f, 0x0000b7888473e007, 0x0000003bd0dbfed0, 0x0000000000677191,
  0x0000b9e4db3484bc, 0x0000b9e4db411854, 0x0000003d7ba5c1ea, 0x0000000000690ab9,
  0x0000bc47e77dec8b, 0x0000bc47e78a8023, 0x0000003f338ee7dd, 0x00000000006ab42c,
  0x0000beb1fabb9e78, 0x0000beb1fac83210, 0x00000040f908f9db, 0x00000000006c6e8a]

/-- The node `a = 6816` passes its test. -/
theorem periodNodeOk_node6816 : periodNodeOk periodBounds213 6816 = true := by
  cega

/-- The node `a = 6817` passes its test. -/
theorem periodNodeOk_node6817 : periodNodeOk periodBounds213 6817 = true := by
  cega

/-- The node `a = 6818` passes its test. -/
theorem periodNodeOk_node6818 : periodNodeOk periodBounds213 6818 = true := by
  cega

/-- The node `a = 6819` passes its test. -/
theorem periodNodeOk_node6819 : periodNodeOk periodBounds213 6819 = true := by
  cega

/-- The node `a = 6820` passes its test. -/
theorem periodNodeOk_node6820 : periodNodeOk periodBounds213 6820 = true := by
  cega

/-- The node `a = 6821` passes its test. -/
theorem periodNodeOk_node6821 : periodNodeOk periodBounds213 6821 = true := by
  cega

/-- The node `a = 6822` passes its test. -/
theorem periodNodeOk_node6822 : periodNodeOk periodBounds213 6822 = true := by
  cega

/-- The node `a = 6823` passes its test. -/
theorem periodNodeOk_node6823 : periodNodeOk periodBounds213 6823 = true := by
  cega

/-- The node `a = 6824` passes its test. -/
theorem periodNodeOk_node6824 : periodNodeOk periodBounds213 6824 = true := by
  cega

/-- The node `a = 6825` passes its test. -/
theorem periodNodeOk_node6825 : periodNodeOk periodBounds213 6825 = true := by
  cega

/-- The node `a = 6826` passes its test. -/
theorem periodNodeOk_node6826 : periodNodeOk periodBounds213 6826 = true := by
  cega

/-- The node `a = 6827` passes its test. -/
theorem periodNodeOk_node6827 : periodNodeOk periodBounds213 6827 = true := by
  cega

/-- The node `a = 6828` passes its test. -/
theorem periodNodeOk_node6828 : periodNodeOk periodBounds213 6828 = true := by
  cega

/-- The node `a = 6829` passes its test. -/
theorem periodNodeOk_node6829 : periodNodeOk periodBounds213 6829 = true := by
  cega

/-- The node `a = 6830` passes its test. -/
theorem periodNodeOk_node6830 : periodNodeOk periodBounds213 6830 = true := by
  cega

/-- The node `a = 6831` passes its test. -/
theorem periodNodeOk_node6831 : periodNodeOk periodBounds213 6831 = true := by
  cega

/-- The node `a = 6832` passes its test. -/
theorem periodNodeOk_node6832 : periodNodeOk periodBounds213 6832 = true := by
  cega

/-- The node `a = 6833` passes its test. -/
theorem periodNodeOk_node6833 : periodNodeOk periodBounds213 6833 = true := by
  cega

/-- The node `a = 6834` passes its test. -/
theorem periodNodeOk_node6834 : periodNodeOk periodBounds213 6834 = true := by
  cega

/-- The node `a = 6835` passes its test. -/
theorem periodNodeOk_node6835 : periodNodeOk periodBounds213 6835 = true := by
  cega

/-- The node `a = 6836` passes its test. -/
theorem periodNodeOk_node6836 : periodNodeOk periodBounds213 6836 = true := by
  cega

/-- The node `a = 6837` passes its test. -/
theorem periodNodeOk_node6837 : periodNodeOk periodBounds213 6837 = true := by
  cega

/-- The node `a = 6838` passes its test. -/
theorem periodNodeOk_node6838 : periodNodeOk periodBounds213 6838 = true := by
  cega

/-- The node `a = 6839` passes its test. -/
theorem periodNodeOk_node6839 : periodNodeOk periodBounds213 6839 = true := by
  cega

/-- The node `a = 6840` passes its test. -/
theorem periodNodeOk_node6840 : periodNodeOk periodBounds213 6840 = true := by
  cega

/-- The node `a = 6841` passes its test. -/
theorem periodNodeOk_node6841 : periodNodeOk periodBounds213 6841 = true := by
  cega

/-- The node `a = 6842` passes its test. -/
theorem periodNodeOk_node6842 : periodNodeOk periodBounds213 6842 = true := by
  cega

/-- The node `a = 6843` passes its test. -/
theorem periodNodeOk_node6843 : periodNodeOk periodBounds213 6843 = true := by
  cega

/-- The node `a = 6844` passes its test. -/
theorem periodNodeOk_node6844 : periodNodeOk periodBounds213 6844 = true := by
  cega

/-- The node `a = 6845` passes its test. -/
theorem periodNodeOk_node6845 : periodNodeOk periodBounds213 6845 = true := by
  cega

/-- The node `a = 6846` passes its test. -/
theorem periodNodeOk_node6846 : periodNodeOk periodBounds213 6846 = true := by
  cega

/-- The node `a = 6847` passes its test. -/
theorem periodNodeOk_node6847 : periodNodeOk periodBounds213 6847 = true := by
  cega

/-- The nodes `6816 ≤ a ≤ 6847` pass their tests. -/
theorem periodNodeOk_block213 (a : ℕ) (h₁ : 6816 ≤ a) (h₂ : a < 6848) :
    periodNodeOk periodBounds213 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6816, periodNodeOk_node6817, periodNodeOk_node6818, periodNodeOk_node6819,
    periodNodeOk_node6820, periodNodeOk_node6821, periodNodeOk_node6822, periodNodeOk_node6823,
    periodNodeOk_node6824, periodNodeOk_node6825, periodNodeOk_node6826, periodNodeOk_node6827,
    periodNodeOk_node6828, periodNodeOk_node6829, periodNodeOk_node6830, periodNodeOk_node6831,
    periodNodeOk_node6832, periodNodeOk_node6833, periodNodeOk_node6834, periodNodeOk_node6835,
    periodNodeOk_node6836, periodNodeOk_node6837, periodNodeOk_node6838, periodNodeOk_node6839,
    periodNodeOk_node6840, periodNodeOk_node6841, periodNodeOk_node6842, periodNodeOk_node6843,
    periodNodeOk_node6844, periodNodeOk_node6845, periodNodeOk_node6846, periodNodeOk_node6847]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
