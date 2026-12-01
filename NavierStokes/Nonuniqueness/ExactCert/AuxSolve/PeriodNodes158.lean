/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes146
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5056 to 5087 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5056 ≤ a ≤ 5087`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `146` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds158`: the stored words of the 32 nodes.
* `periodNodeOk_node5056` to `periodNodeOk_node5087`: one node each.
* `periodNodeOk_block158`: the 32 nodes together.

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

/-- The stored words of the nodes `5056` to `5087`: four words of 64 bits a node, a node a line. -/
def periodBounds158 : List ℕ := [
  0x0000d135b4979458, 0x0000d135b4a427f0, 0x000037e2d5262aea, 0x00000000ac642cd9,
  0x0000c980ff722b3f, 0x0000c980ff7ebed7, 0x000034c827f35dfc, 0x00000000af84b8aa,
  0x0000c2298ada2ed2, 0x0000c2298ae6c26a, 0x000031e1fd3b0114, 0x00000000b10787bc,
  0x0000bb2a334d06c2, 0x0000bb2a33599a5a, 0x00002f2c3da287da, 0x00000000b0d15b87,
  0x0000b47e191fbd28, 0x0000b47e192c50c0, 0x00002ca331f0dd5d, 0x00000000aef94af8,
  0x0000ae209bf7a983, 0x0000ae209c043d1b, 0x00002a4378825cd9, 0x00000000abb1a18a,
  0x0000a80d578954c2, 0x0000a80d5795e85a, 0x00002809fc22d02c, 0x00000000a738b5e1,
  0x0000a24021d71f61, 0x0000a24021e3b2f9, 0x000025f3ec155cc4, 0x00000000a1cf5ae3,
  0x00009cb50ac11c89, 0x00009cb50acdb021, 0x000023feb51c0c34, 0x000000009bb32f76,
  0x000097685c658b15, 0x000097685c721ead, 0x00002227fb58adfb, 0x00000000951b8b15,
  0x000092569ba37afd, 0x000092569bb00e95, 0x0000206d94e76d5e, 0x000000008e382140,
  0x00008d7c880c7935, 0x00008d7c88190ccd, 0x00001ecd8518d8e4, 0x000000008730b9af,
  0x000088d71ab3f676, 0x000088d71ac08a0e, 0x00001d45f835757a, 0x0000000080258d42,
  0x00008463838b7013, 0x00008463839803ab, 0x00001bd53fb87c11, 0x00000000792ffc13,
  0x0000801f254c8d24, 0x0000801f255920bc, 0x00001a79cef23888, 0x0000000072636af8,
  0x00007c079045c199, 0x00007c0790525531, 0x000019323804d039, 0x000000006bce2964,
  0x0000781a7c9fea4a, 0x0000781a7cac7de2, 0x000017fd29301de6, 0x00000000657a4d33,
  0x00007455c4d3522a, 0x00007455c4dfe5c2, 0x000016d96a62e8ee, 0x000000005f6e7aa3,
  0x000070b760f8187f, 0x000070b76104ac17, 0x000015c5db091b53, 0x0000000059ae944d,
  0x00006d3d636bfeae, 0x00006d3d63789246, 0x000014c1700fc9e5, 0x00000000543c525e,
  0x000069e5f6fc2f4a, 0x000069e5f708c2e2, 0x000013cb3218ec67, 0x000000004f17c238,
  0x000066af5e708739, 0x000066af5e7d1ad1, 0x000012e23bd98b8d, 0x000000004a3fb0af,
  0x00006397f5125dbd, 0x00006397f51ef155, 0x00001205b89df16e, 0x0000000045b20144,
  0x0000609e2f9fafe7, 0x0000609e2fac437f, 0x00001134e2f00e4c, 0x00000000416bf4d1,
  0x00005dc09d12299f, 0x00005dc09d1ebd37, 0x0000106f035cc8f3, 0x000000003d6a61d8,
  0x00005afde6b6a5fa, 0x00005afde6c33992, 0x00000fb36f555933, 0x0000000039a9e086,
  0x00005854cf4001c8, 0x00005854cf4c9560, 0x00000f01882a18c8, 0x000000003626ec24,
  0x000055c430bed4d9, 0x000055c430cb6871, 0x00000e58ba1c705a, 0x0000000032ddfbc5,
  0x0000534af9aaf360, 0x0000534af9b786f8, 0x00000db87b85b249, 0x000000002fcb93a9,
  0x000050e829650f48, 0x000050e82971a2e0, 0x00000d204c10da0c, 0x000000002cec50e8,
  0x00004e9accb864f7, 0x00004e9accc4f88f, 0x00000c8fb4054bc7, 0x000000002a3cf0c4,
  0x00004c61fae4ffcd, 0x00004c61faf19365, 0x00000c0643a0d7d3, 0x0000000027ba54e5]

/-- The node `a = 5056` passes its test. -/
theorem periodNodeOk_node5056 : periodNodeOk periodBounds158 5056 = true := by
  cega

/-- The node `a = 5057` passes its test. -/
theorem periodNodeOk_node5057 : periodNodeOk periodBounds158 5057 = true := by
  cega

/-- The node `a = 5058` passes its test. -/
theorem periodNodeOk_node5058 : periodNodeOk periodBounds158 5058 = true := by
  cega

/-- The node `a = 5059` passes its test. -/
theorem periodNodeOk_node5059 : periodNodeOk periodBounds158 5059 = true := by
  cega

/-- The node `a = 5060` passes its test. -/
theorem periodNodeOk_node5060 : periodNodeOk periodBounds158 5060 = true := by
  cega

/-- The node `a = 5061` passes its test. -/
theorem periodNodeOk_node5061 : periodNodeOk periodBounds158 5061 = true := by
  cega

/-- The node `a = 5062` passes its test. -/
theorem periodNodeOk_node5062 : periodNodeOk periodBounds158 5062 = true := by
  cega

/-- The node `a = 5063` passes its test. -/
theorem periodNodeOk_node5063 : periodNodeOk periodBounds158 5063 = true := by
  cega

/-- The node `a = 5064` passes its test. -/
theorem periodNodeOk_node5064 : periodNodeOk periodBounds158 5064 = true := by
  cega

/-- The node `a = 5065` passes its test. -/
theorem periodNodeOk_node5065 : periodNodeOk periodBounds158 5065 = true := by
  cega

/-- The node `a = 5066` passes its test. -/
theorem periodNodeOk_node5066 : periodNodeOk periodBounds158 5066 = true := by
  cega

/-- The node `a = 5067` passes its test. -/
theorem periodNodeOk_node5067 : periodNodeOk periodBounds158 5067 = true := by
  cega

/-- The node `a = 5068` passes its test. -/
theorem periodNodeOk_node5068 : periodNodeOk periodBounds158 5068 = true := by
  cega

/-- The node `a = 5069` passes its test. -/
theorem periodNodeOk_node5069 : periodNodeOk periodBounds158 5069 = true := by
  cega

/-- The node `a = 5070` passes its test. -/
theorem periodNodeOk_node5070 : periodNodeOk periodBounds158 5070 = true := by
  cega

/-- The node `a = 5071` passes its test. -/
theorem periodNodeOk_node5071 : periodNodeOk periodBounds158 5071 = true := by
  cega

/-- The node `a = 5072` passes its test. -/
theorem periodNodeOk_node5072 : periodNodeOk periodBounds158 5072 = true := by
  cega

/-- The node `a = 5073` passes its test. -/
theorem periodNodeOk_node5073 : periodNodeOk periodBounds158 5073 = true := by
  cega

/-- The node `a = 5074` passes its test. -/
theorem periodNodeOk_node5074 : periodNodeOk periodBounds158 5074 = true := by
  cega

/-- The node `a = 5075` passes its test. -/
theorem periodNodeOk_node5075 : periodNodeOk periodBounds158 5075 = true := by
  cega

/-- The node `a = 5076` passes its test. -/
theorem periodNodeOk_node5076 : periodNodeOk periodBounds158 5076 = true := by
  cega

/-- The node `a = 5077` passes its test. -/
theorem periodNodeOk_node5077 : periodNodeOk periodBounds158 5077 = true := by
  cega

/-- The node `a = 5078` passes its test. -/
theorem periodNodeOk_node5078 : periodNodeOk periodBounds158 5078 = true := by
  cega

/-- The node `a = 5079` passes its test. -/
theorem periodNodeOk_node5079 : periodNodeOk periodBounds158 5079 = true := by
  cega

/-- The node `a = 5080` passes its test. -/
theorem periodNodeOk_node5080 : periodNodeOk periodBounds158 5080 = true := by
  cega

/-- The node `a = 5081` passes its test. -/
theorem periodNodeOk_node5081 : periodNodeOk periodBounds158 5081 = true := by
  cega

/-- The node `a = 5082` passes its test. -/
theorem periodNodeOk_node5082 : periodNodeOk periodBounds158 5082 = true := by
  cega

/-- The node `a = 5083` passes its test. -/
theorem periodNodeOk_node5083 : periodNodeOk periodBounds158 5083 = true := by
  cega

/-- The node `a = 5084` passes its test. -/
theorem periodNodeOk_node5084 : periodNodeOk periodBounds158 5084 = true := by
  cega

/-- The node `a = 5085` passes its test. -/
theorem periodNodeOk_node5085 : periodNodeOk periodBounds158 5085 = true := by
  cega

/-- The node `a = 5086` passes its test. -/
theorem periodNodeOk_node5086 : periodNodeOk periodBounds158 5086 = true := by
  cega

/-- The node `a = 5087` passes its test. -/
theorem periodNodeOk_node5087 : periodNodeOk periodBounds158 5087 = true := by
  cega

/-- The nodes `5056 ≤ a ≤ 5087` pass their tests. -/
theorem periodNodeOk_block158 (a : ℕ) (h₁ : 5056 ≤ a) (h₂ : a < 5088) :
    periodNodeOk periodBounds158 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5056, periodNodeOk_node5057, periodNodeOk_node5058, periodNodeOk_node5059,
    periodNodeOk_node5060, periodNodeOk_node5061, periodNodeOk_node5062, periodNodeOk_node5063,
    periodNodeOk_node5064, periodNodeOk_node5065, periodNodeOk_node5066, periodNodeOk_node5067,
    periodNodeOk_node5068, periodNodeOk_node5069, periodNodeOk_node5070, periodNodeOk_node5071,
    periodNodeOk_node5072, periodNodeOk_node5073, periodNodeOk_node5074, periodNodeOk_node5075,
    periodNodeOk_node5076, periodNodeOk_node5077, periodNodeOk_node5078, periodNodeOk_node5079,
    periodNodeOk_node5080, periodNodeOk_node5081, periodNodeOk_node5082, periodNodeOk_node5083,
    periodNodeOk_node5084, periodNodeOk_node5085, periodNodeOk_node5086, periodNodeOk_node5087]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
