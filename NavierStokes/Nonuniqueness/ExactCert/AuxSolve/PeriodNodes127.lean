/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes115
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4064 to 4095 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4064 ≤ a ≤ 4095`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `115` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds127`: the stored words of the 32 nodes.
* `periodNodeOk_node4064` to `periodNodeOk_node4095`: one node each.
* `periodNodeOk_block127`: the 32 nodes together.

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

/-- The stored words of the nodes `4064` to `4095`: four words of 64 bits a node, a node a line. -/
def periodBounds127 : List ℕ := [
  0x002df100e7b6db43, 0x002df100e7c36edb, 0x0000000005604393, 0x0000000001fa4f58,
  0x002ecec36c803fb9, 0x002ecec36c8cd351, 0x0000000005cec298, 0x000000000210dd15,
  0x002fa237a4d7e853, 0x002fa237a4e47beb, 0x0000000006462d2d, 0x000000000228f86c,
  0x00306b3b44e8af0b, 0x00306b3b44f542a3, 0x0000000006c701ee, 0x000000000242bae4,
  0x003129adb1d7c9dd, 0x003129adb1e45d75, 0x000000000751574c, 0x00000000025e146f,
  0x0031dd6e181b7984, 0x0031dd6e18280d1c, 0x0000000007e4e203, 0x00000000027acdf0,
  0x0032865be6923fb7, 0x0032865be69ed34f, 0x0000000008811277, 0x00000000029894ac,
  0x00332459b66d18a6, 0x00332459b679ac3e, 0x0000000009254364, 0x0000000002b70cdf,
  0x0033b751fa654378, 0x0033b751fa71d710, 0x0000000009d0efd9, 0x0000000002d5e77f,
  0x00343f3c447d5777, 0x00343f3c4489eb0f, 0x000000000a83e3ad, 0x0000000002f4f5cc,
  0x0034bc21bc29d8bc, 0x0034bc21bc366c54, 0x000000000b3e5aae, 0x000000000314357c,
  0x00352e1f911cf5a4, 0x00352e1f9129893c, 0x000000000c0106a5, 0x000000000333d254,
  0x00359566bb3e90f8, 0x00359566bb4b2490, 0x000000000cccfa97, 0x0000000003541cdc,
  0x0035f2390040a40e, 0x0035f239004d37a6, 0x000000000da38015, 0x00000000037578be,
  0x003644e3d417a453, 0x003644e3d42437eb, 0x000000000e85e048, 0x000000000398472a,
  0x00368dba1cf154df, 0x00368dba1cfde877, 0x000000000f752ceb, 0x0000000003bcd215,
  0x0036cd0e1fd652f7, 0x0036cd0e1fe2e68f, 0x0000000010721526, 0x0000000003e33c94,
  0x0037032cdbd277ae, 0x0037032cdbdf0b46, 0x00000000117ccfcd, 0x00000000040b7b6d,
  0x0037305bda604d76, 0x0037305bda6ce10e, 0x000000001295200e, 0x0000000004355777,
  0x003754d9fd84b82d, 0x003754d9fd914bc5, 0x0000000013ba7446, 0x0000000004607990,
  0x003770e3264a0d99, 0x003770e32656a131, 0x0000000014ec18c5, 0x00000000048c7e03,
  0x003784b5d68f4edf, 0x003784b5d69be277, 0x00000000162973ac, 0x0000000004b90b43,
  0x00379099639d46e0, 0x0037909963a9da78, 0x0000000017723c48, 0x0000000004e5e6c8,
  0x003794e31ad61196, 0x003794e31ae2a52e, 0x0000000018c6a124, 0x00000000051302f5,
  0x003791f8f3b08a9f, 0x003791f8f3bd1e37, 0x000000001a2753c9, 0x00000000054082a0,
  0x0037885102081b64, 0x003788510214aefc, 0x000000001b95776b, 0x00000000056eb165,
  0x0037786da484fdd1, 0x0037786da4919169, 0x000000001d12767b, 0x00000000059df2e2,
  0x003762d72ddc8c17, 0x003762d72de91faf, 0x000000001e9fc8bc, 0x0000000005ceacee,
  0x003748145807967b, 0x0037481458142a13, 0x00000000203eb6c1, 0x00000000060131c5,
  0x003728a314ac4473, 0x003728a314b8d80b, 0x0000000021f027ed, 0x000000000635aed6,
  0x003704f33e0ac184, 0x003704f33e17551c, 0x0000000023b485cf, 0x00000000066c2397,
  0x0036dd644c2eabcb, 0x0036dd644c3b3f63, 0x00000000258bbb0a, 0x0000000006a4622b]

/-- The node `a = 4064` passes its test. -/
theorem periodNodeOk_node4064 : periodNodeOk periodBounds127 4064 = true := by
  cega

/-- The node `a = 4065` passes its test. -/
theorem periodNodeOk_node4065 : periodNodeOk periodBounds127 4065 = true := by
  cega

/-- The node `a = 4066` passes its test. -/
theorem periodNodeOk_node4066 : periodNodeOk periodBounds127 4066 = true := by
  cega

/-- The node `a = 4067` passes its test. -/
theorem periodNodeOk_node4067 : periodNodeOk periodBounds127 4067 = true := by
  cega

/-- The node `a = 4068` passes its test. -/
theorem periodNodeOk_node4068 : periodNodeOk periodBounds127 4068 = true := by
  cega

/-- The node `a = 4069` passes its test. -/
theorem periodNodeOk_node4069 : periodNodeOk periodBounds127 4069 = true := by
  cega

/-- The node `a = 4070` passes its test. -/
theorem periodNodeOk_node4070 : periodNodeOk periodBounds127 4070 = true := by
  cega

/-- The node `a = 4071` passes its test. -/
theorem periodNodeOk_node4071 : periodNodeOk periodBounds127 4071 = true := by
  cega

/-- The node `a = 4072` passes its test. -/
theorem periodNodeOk_node4072 : periodNodeOk periodBounds127 4072 = true := by
  cega

/-- The node `a = 4073` passes its test. -/
theorem periodNodeOk_node4073 : periodNodeOk periodBounds127 4073 = true := by
  cega

/-- The node `a = 4074` passes its test. -/
theorem periodNodeOk_node4074 : periodNodeOk periodBounds127 4074 = true := by
  cega

/-- The node `a = 4075` passes its test. -/
theorem periodNodeOk_node4075 : periodNodeOk periodBounds127 4075 = true := by
  cega

/-- The node `a = 4076` passes its test. -/
theorem periodNodeOk_node4076 : periodNodeOk periodBounds127 4076 = true := by
  cega

/-- The node `a = 4077` passes its test. -/
theorem periodNodeOk_node4077 : periodNodeOk periodBounds127 4077 = true := by
  cega

/-- The node `a = 4078` passes its test. -/
theorem periodNodeOk_node4078 : periodNodeOk periodBounds127 4078 = true := by
  cega

/-- The node `a = 4079` passes its test. -/
theorem periodNodeOk_node4079 : periodNodeOk periodBounds127 4079 = true := by
  cega

/-- The node `a = 4080` passes its test. -/
theorem periodNodeOk_node4080 : periodNodeOk periodBounds127 4080 = true := by
  cega

/-- The node `a = 4081` passes its test. -/
theorem periodNodeOk_node4081 : periodNodeOk periodBounds127 4081 = true := by
  cega

/-- The node `a = 4082` passes its test. -/
theorem periodNodeOk_node4082 : periodNodeOk periodBounds127 4082 = true := by
  cega

/-- The node `a = 4083` passes its test. -/
theorem periodNodeOk_node4083 : periodNodeOk periodBounds127 4083 = true := by
  cega

/-- The node `a = 4084` passes its test. -/
theorem periodNodeOk_node4084 : periodNodeOk periodBounds127 4084 = true := by
  cega

/-- The node `a = 4085` passes its test. -/
theorem periodNodeOk_node4085 : periodNodeOk periodBounds127 4085 = true := by
  cega

/-- The node `a = 4086` passes its test. -/
theorem periodNodeOk_node4086 : periodNodeOk periodBounds127 4086 = true := by
  cega

/-- The node `a = 4087` passes its test. -/
theorem periodNodeOk_node4087 : periodNodeOk periodBounds127 4087 = true := by
  cega

/-- The node `a = 4088` passes its test. -/
theorem periodNodeOk_node4088 : periodNodeOk periodBounds127 4088 = true := by
  cega

/-- The node `a = 4089` passes its test. -/
theorem periodNodeOk_node4089 : periodNodeOk periodBounds127 4089 = true := by
  cega

/-- The node `a = 4090` passes its test. -/
theorem periodNodeOk_node4090 : periodNodeOk periodBounds127 4090 = true := by
  cega

/-- The node `a = 4091` passes its test. -/
theorem periodNodeOk_node4091 : periodNodeOk periodBounds127 4091 = true := by
  cega

/-- The node `a = 4092` passes its test. -/
theorem periodNodeOk_node4092 : periodNodeOk periodBounds127 4092 = true := by
  cega

/-- The node `a = 4093` passes its test. -/
theorem periodNodeOk_node4093 : periodNodeOk periodBounds127 4093 = true := by
  cega

/-- The node `a = 4094` passes its test. -/
theorem periodNodeOk_node4094 : periodNodeOk periodBounds127 4094 = true := by
  cega

/-- The node `a = 4095` passes its test. -/
theorem periodNodeOk_node4095 : periodNodeOk periodBounds127 4095 = true := by
  cega

/-- The nodes `4064 ≤ a ≤ 4095` pass their tests. -/
theorem periodNodeOk_block127 (a : ℕ) (h₁ : 4064 ≤ a) (h₂ : a < 4096) :
    periodNodeOk periodBounds127 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4064, periodNodeOk_node4065, periodNodeOk_node4066, periodNodeOk_node4067,
    periodNodeOk_node4068, periodNodeOk_node4069, periodNodeOk_node4070, periodNodeOk_node4071,
    periodNodeOk_node4072, periodNodeOk_node4073, periodNodeOk_node4074, periodNodeOk_node4075,
    periodNodeOk_node4076, periodNodeOk_node4077, periodNodeOk_node4078, periodNodeOk_node4079,
    periodNodeOk_node4080, periodNodeOk_node4081, periodNodeOk_node4082, periodNodeOk_node4083,
    periodNodeOk_node4084, periodNodeOk_node4085, periodNodeOk_node4086, periodNodeOk_node4087,
    periodNodeOk_node4088, periodNodeOk_node4089, periodNodeOk_node4090, periodNodeOk_node4091,
    periodNodeOk_node4092, periodNodeOk_node4093, periodNodeOk_node4094, periodNodeOk_node4095]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
