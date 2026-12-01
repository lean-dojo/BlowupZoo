/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes207
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7008 to 7039 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7008 ≤ a ≤ 7039`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `207` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds219`: the stored words of the 32 nodes.
* `periodNodeOk_node7008` to `periodNodeOk_node7039`: one node each.
* `periodNodeOk_block219`: the 32 nodes together.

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

/-- The stored words of the nodes `7008` to `7039`: four words of 64 bits a node, a node a line. -/
def periodBounds219 : List ℕ := [
  0x0007329cae213ae4, 0x0007329cae2dce7c, 0x00009ce28eb0455b, 0x0000001f497c364e,
  0x00075a2d3fc5ad88, 0x00075a2d3fd24120, 0x0000a91114921475, 0x0000002c6dc457ea,
  0x00078366c534138c, 0x00078366c540a724, 0x0000b6821b6fdc49, 0x0000003e5df0dea9,
  0x0007ae630d66828c, 0x0007ae630d731624, 0x0000c56151e3bf08, 0x000000569a8869e7,
  0x0007db3d57778b98, 0x0007db3d57841f30, 0x0000d5e16373ca6f, 0x000000770a51523e,
  0x00080a1270660fc3, 0x00080a127072a35b, 0x0000e83d167b2f47, 0x000000a2104f20d6,
  0x00083b00bf8e299f, 0x00083b00bf9abd37, 0x0000fcb88db3f62c, 0x000000daa4fed140,
  0x00086e283dc40c20, 0x00086e283dd09fb8, 0x000113a2adfe6335, 0x0000012472dec897,
  0x0008a3aa57bb95c5, 0x0008a3aa57c8295d, 0x00012d56a7a692f2, 0x00000183f629add2,
  0x0008dba9c15d2a0b, 0x0008dba9c169bda3, 0x00014a3da09aa766, 0x000001fe9f79d6a0,
  0x0009164a43dae8ad, 0x0009164a43e77c45, 0x00016ad07ab6b530, 0x0000029af8cceca6,
  0x000953b092fcb7ba, 0x000953b093094b52, 0x00018f99ae75d5b3, 0x00000360cc148e95,
  0x0009940236bccb21, 0x0009940236c95eb9, 0x0001b9372ef57741, 0x000004594a29a50d,
  0x0009d76594ef5618, 0x0009d76594fbe9b0, 0x0001e85c484da850, 0x0000058f3096b851,
  0x000a1e0223b64fd2, 0x000a1e0223c2e36a, 0x00021dd364de1100, 0x0000070eec44fa1c,
  0x000a6800c9a39b0f, 0x000a6800c9b02ea7, 0x00025a7fa1709d1f, 0x000008e6b6acbe14,
  0x000ab58c6c84a8cd, 0x000ab58c6c913c65, 0x00029f5e1325a06e, 0x00000b26aac3555e,
  0x000b06d2acb8440f, 0x000b06d2acc4d7a7, 0x0002ed869d40a958, 0x00000de0ce860c42,
  0x000b5c04c945aa01, 0x000b5c04c9523d9a, 0x0003462c3073822f, 0x000011290dbe6a5f,
  0x000bb558a9048749, 0x000bb558a9111ae1, 0x0003aa9c49931910, 0x00001515227a2999,
  0x000c130a06eb305e, 0x000c130a06f7c3f6, 0x00041c3d832df924, 0x000019bc67bdba4e,
  0x000c755bc2910bd6, 0x000c755bc29d9f6e, 0x00049c8d0cc80c84, 0x00001f37933ea724,
  0x000cdc995952f8ef, 0x000cdc99595f8c87, 0x00052d1adc13d3b6, 0x000025a0537ea40f,
  0x000d49188f563178, 0x000d49188f62c511, 0x0005cf8470e3235a, 0x00002d10d078fc93,
  0x000dbb3b50ebb1d8, 0x000dbb3b50f84570, 0x0006856e0c2edf5a, 0x000035a30e3efca9,
  0x000e3371d3c6a40b, 0x000e3371d3d337a3, 0x0007507a45d77e1f, 0x00003f70325c08ea,
  0x000eb23cfb9745dd, 0x000eb23cfba3d975, 0x0008323ffbcd1786, 0x00004a8fae9fe2c2,
  0x000f3830fed4c190, 0x000f3830fee15528, 0x00092c3ea8183341, 0x0000571655edbf15,
  0x000fc5f83f33801a, 0x000fc5f83f4013b2, 0x000a3fd1416e64c1, 0x0000651561d1b6a7,
  0x00105c563e482512, 0x00105c563e54b8aa, 0x000b6e1fe2ed3474, 0x0000749971c3be75,
  0x0010fc2a8b66d397, 0x0010fc2a8b73672f, 0x000cb810923f3e54, 0x000085a98f0079d4,
  0x0011a6737d6ebc47, 0x0011a6737d7b4fdf, 0x000e1e3796761e01, 0x00009846419019ad]

/-- The node `a = 7008` passes its test. -/
theorem periodNodeOk_node7008 : periodNodeOk periodBounds219 7008 = true := by
  cega

/-- The node `a = 7009` passes its test. -/
theorem periodNodeOk_node7009 : periodNodeOk periodBounds219 7009 = true := by
  cega

/-- The node `a = 7010` passes its test. -/
theorem periodNodeOk_node7010 : periodNodeOk periodBounds219 7010 = true := by
  cega

/-- The node `a = 7011` passes its test. -/
theorem periodNodeOk_node7011 : periodNodeOk periodBounds219 7011 = true := by
  cega

/-- The node `a = 7012` passes its test. -/
theorem periodNodeOk_node7012 : periodNodeOk periodBounds219 7012 = true := by
  cega

/-- The node `a = 7013` passes its test. -/
theorem periodNodeOk_node7013 : periodNodeOk periodBounds219 7013 = true := by
  cega

/-- The node `a = 7014` passes its test. -/
theorem periodNodeOk_node7014 : periodNodeOk periodBounds219 7014 = true := by
  cega

/-- The node `a = 7015` passes its test. -/
theorem periodNodeOk_node7015 : periodNodeOk periodBounds219 7015 = true := by
  cega

/-- The node `a = 7016` passes its test. -/
theorem periodNodeOk_node7016 : periodNodeOk periodBounds219 7016 = true := by
  cega

/-- The node `a = 7017` passes its test. -/
theorem periodNodeOk_node7017 : periodNodeOk periodBounds219 7017 = true := by
  cega

/-- The node `a = 7018` passes its test. -/
theorem periodNodeOk_node7018 : periodNodeOk periodBounds219 7018 = true := by
  cega

/-- The node `a = 7019` passes its test. -/
theorem periodNodeOk_node7019 : periodNodeOk periodBounds219 7019 = true := by
  cega

/-- The node `a = 7020` passes its test. -/
theorem periodNodeOk_node7020 : periodNodeOk periodBounds219 7020 = true := by
  cega

/-- The node `a = 7021` passes its test. -/
theorem periodNodeOk_node7021 : periodNodeOk periodBounds219 7021 = true := by
  cega

/-- The node `a = 7022` passes its test. -/
theorem periodNodeOk_node7022 : periodNodeOk periodBounds219 7022 = true := by
  cega

/-- The node `a = 7023` passes its test. -/
theorem periodNodeOk_node7023 : periodNodeOk periodBounds219 7023 = true := by
  cega

/-- The node `a = 7024` passes its test. -/
theorem periodNodeOk_node7024 : periodNodeOk periodBounds219 7024 = true := by
  cega

/-- The node `a = 7025` passes its test. -/
theorem periodNodeOk_node7025 : periodNodeOk periodBounds219 7025 = true := by
  cega

/-- The node `a = 7026` passes its test. -/
theorem periodNodeOk_node7026 : periodNodeOk periodBounds219 7026 = true := by
  cega

/-- The node `a = 7027` passes its test. -/
theorem periodNodeOk_node7027 : periodNodeOk periodBounds219 7027 = true := by
  cega

/-- The node `a = 7028` passes its test. -/
theorem periodNodeOk_node7028 : periodNodeOk periodBounds219 7028 = true := by
  cega

/-- The node `a = 7029` passes its test. -/
theorem periodNodeOk_node7029 : periodNodeOk periodBounds219 7029 = true := by
  cega

/-- The node `a = 7030` passes its test. -/
theorem periodNodeOk_node7030 : periodNodeOk periodBounds219 7030 = true := by
  cega

/-- The node `a = 7031` passes its test. -/
theorem periodNodeOk_node7031 : periodNodeOk periodBounds219 7031 = true := by
  cega

/-- The node `a = 7032` passes its test. -/
theorem periodNodeOk_node7032 : periodNodeOk periodBounds219 7032 = true := by
  cega

/-- The node `a = 7033` passes its test. -/
theorem periodNodeOk_node7033 : periodNodeOk periodBounds219 7033 = true := by
  cega

/-- The node `a = 7034` passes its test. -/
theorem periodNodeOk_node7034 : periodNodeOk periodBounds219 7034 = true := by
  cega

/-- The node `a = 7035` passes its test. -/
theorem periodNodeOk_node7035 : periodNodeOk periodBounds219 7035 = true := by
  cega

/-- The node `a = 7036` passes its test. -/
theorem periodNodeOk_node7036 : periodNodeOk periodBounds219 7036 = true := by
  cega

/-- The node `a = 7037` passes its test. -/
theorem periodNodeOk_node7037 : periodNodeOk periodBounds219 7037 = true := by
  cega

/-- The node `a = 7038` passes its test. -/
theorem periodNodeOk_node7038 : periodNodeOk periodBounds219 7038 = true := by
  cega

/-- The node `a = 7039` passes its test. -/
theorem periodNodeOk_node7039 : periodNodeOk periodBounds219 7039 = true := by
  cega

/-- The nodes `7008 ≤ a ≤ 7039` pass their tests. -/
theorem periodNodeOk_block219 (a : ℕ) (h₁ : 7008 ≤ a) (h₂ : a < 7040) :
    periodNodeOk periodBounds219 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7008, periodNodeOk_node7009, periodNodeOk_node7010, periodNodeOk_node7011,
    periodNodeOk_node7012, periodNodeOk_node7013, periodNodeOk_node7014, periodNodeOk_node7015,
    periodNodeOk_node7016, periodNodeOk_node7017, periodNodeOk_node7018, periodNodeOk_node7019,
    periodNodeOk_node7020, periodNodeOk_node7021, periodNodeOk_node7022, periodNodeOk_node7023,
    periodNodeOk_node7024, periodNodeOk_node7025, periodNodeOk_node7026, periodNodeOk_node7027,
    periodNodeOk_node7028, periodNodeOk_node7029, periodNodeOk_node7030, periodNodeOk_node7031,
    periodNodeOk_node7032, periodNodeOk_node7033, periodNodeOk_node7034, periodNodeOk_node7035,
    periodNodeOk_node7036, periodNodeOk_node7037, periodNodeOk_node7038, periodNodeOk_node7039]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
