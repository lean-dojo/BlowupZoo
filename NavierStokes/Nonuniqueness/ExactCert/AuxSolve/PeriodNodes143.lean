/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes131
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4576 to 4607 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4576 ≤ a ≤ 4607`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `131` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds143`: the stored words of the 32 nodes.
* `periodNodeOk_node4576` to `periodNodeOk_node4607`: one node each.
* `periodNodeOk_block143`: the 32 nodes together.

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

/-- The stored words of the nodes `4576` to `4607`: four words of 64 bits a node, a node a line. -/
def periodBounds143 : List ℕ := [
  0x000f26e4b4f8b071, 0x000f26e4b5054409, 0x000001bac506ea62, 0x0000000c341ad93d,
  0x000f18a087a9870f, 0x000f18a087b61aa7, 0x000001c590ad484b, 0x0000000c87acfdd4,
  0x000f0a76f4fce508, 0x000f0a76f50978a0, 0x000001d0a0f8088c, 0x0000000cdd507149,
  0x000efc67b7915911, 0x000efc67b79deca9, 0x000001dbf7aa7adc, 0x0000000d35124650,
  0x000eee71819e985b, 0x000eee7181ab2bf3, 0x000001e796944929, 0x0000000d8efff925,
  0x000ee0925c0f0990, 0x000ee0925c1b9d28, 0x000001f37f92bd16, 0x0000000deb276f5c,
  0x000ed2c8291f9bf9, 0x000ed2c8292c2f91, 0x000001ffb49204e1, 0x0000000e4996f4c3,
  0x000ec5112daf9378, 0x000ec5112dbc2710, 0x0000020c378e48cd, 0x0000000eaa5d36a5,
  0x000eb76c82fb2756, 0x000eb76c8307baee, 0x000002190a946c71, 0x0000000f0d893f08,
  0x000ea9da57a4d518, 0x000ea9da57b168b0, 0x000002262fc26a24, 0x0000000f732a71a0,
  0x000e9c5bf1a41513, 0x000e9c5bf1b0a8ab, 0x00000233a9474da5, 0x0000000fdb508be6,
  0x000e8ef37096875d, 0x000e8ef370a31af5, 0x000002417962e98a, 0x00000010460ba8f6,
  0x000e81a35decb44f, 0x000e81a35df947e7, 0x0000024fa26573bb, 0x00000010b36c4933,
  0x000e746e23577a13, 0x000e746e23640dab, 0x0000025e26af3cae, 0x0000001123835cbe,
  0x000e675585505c56, 0x000e6755855cefee, 0x0000026d08b0b14f, 0x0000001196624f36,
  0x000e5a5a3e7b0505, 0x000e5a5a3e87989d, 0x0000027c4aeac934, 0x000000120c1b12f4,
  0x000e4d7bd1535902, 0x000e4d7bd15fec9a, 0x0000028befefec9e, 0x0000001284c029fc,
  0x000e40b899d03f25, 0x000e40b899dcd2bd, 0x0000029bfa6544ef, 0x000000130064ab6f,
  0x000e340e1ae4f988, 0x000e340e1af18d20, 0x000002ac6d045396, 0x000000137f1c44fb,
  0x000e277976fca24f, 0x000e2779770935e7, 0x000002bd4a9c9ca0, 0x0000001400fb38d3,
  0x000e1af7f95b69b5, 0x000e1af7f967fd4d, 0x000002ce96152df0, 0x0000001486165965,
  0x000e0e8792b8b1ce, 0x000e0e8792c54566, 0x000002e0526dd429, 0x000000150e8304ab,
  0x000e02272e3c386c, 0x000e02272e48cc04, 0x000002f282bfe0f1, 0x000000159a572121,
  0x000df5d6ccc5620e, 0x000df5d6ccd1f5a6, 0x000003052a3e7f38, 0x0000001629a91dfe,
  0x000de9976122d934, 0x000de997612f6ccc, 0x000003184c36aced, 0x00000016bc8ff7cc,
  0x000ddd6a75c65dcf, 0x000ddd6a75d2f167, 0x0000032bec0f075a, 0x0000001753234167,
  0x000dd151b066a1f7, 0x000dd151b073358f, 0x000003400d47a415, 0x00000017ed7b309f,
  0x000dc54e4f3eb565, 0x000dc54e4f4b48fd, 0x00000354b37a309c, 0x000000188bb0acb9,
  0x000db960bca82531, 0x000db960bcb4b8c9, 0x00000369e25a8606, 0x000000192ddd5cd7,
  0x000dad885092bf0f, 0x000dad88509f52a7, 0x0000037f9db7c76b, 0x00000019d41bb41a,
  0x000da1c34d20ef76, 0x000da1c34d2d830e, 0x00000395e97e057a, 0x0000001a7e86f9f4,
  0x000d960f16b9b1d8, 0x000d960f16c64570, 0x000003acc9b8460c, 0x0000001b2d3b4dec]

/-- The node `a = 4576` passes its test. -/
theorem periodNodeOk_node4576 : periodNodeOk periodBounds143 4576 = true := by
  cega

/-- The node `a = 4577` passes its test. -/
theorem periodNodeOk_node4577 : periodNodeOk periodBounds143 4577 = true := by
  cega

/-- The node `a = 4578` passes its test. -/
theorem periodNodeOk_node4578 : periodNodeOk periodBounds143 4578 = true := by
  cega

/-- The node `a = 4579` passes its test. -/
theorem periodNodeOk_node4579 : periodNodeOk periodBounds143 4579 = true := by
  cega

/-- The node `a = 4580` passes its test. -/
theorem periodNodeOk_node4580 : periodNodeOk periodBounds143 4580 = true := by
  cega

/-- The node `a = 4581` passes its test. -/
theorem periodNodeOk_node4581 : periodNodeOk periodBounds143 4581 = true := by
  cega

/-- The node `a = 4582` passes its test. -/
theorem periodNodeOk_node4582 : periodNodeOk periodBounds143 4582 = true := by
  cega

/-- The node `a = 4583` passes its test. -/
theorem periodNodeOk_node4583 : periodNodeOk periodBounds143 4583 = true := by
  cega

/-- The node `a = 4584` passes its test. -/
theorem periodNodeOk_node4584 : periodNodeOk periodBounds143 4584 = true := by
  cega

/-- The node `a = 4585` passes its test. -/
theorem periodNodeOk_node4585 : periodNodeOk periodBounds143 4585 = true := by
  cega

/-- The node `a = 4586` passes its test. -/
theorem periodNodeOk_node4586 : periodNodeOk periodBounds143 4586 = true := by
  cega

/-- The node `a = 4587` passes its test. -/
theorem periodNodeOk_node4587 : periodNodeOk periodBounds143 4587 = true := by
  cega

/-- The node `a = 4588` passes its test. -/
theorem periodNodeOk_node4588 : periodNodeOk periodBounds143 4588 = true := by
  cega

/-- The node `a = 4589` passes its test. -/
theorem periodNodeOk_node4589 : periodNodeOk periodBounds143 4589 = true := by
  cega

/-- The node `a = 4590` passes its test. -/
theorem periodNodeOk_node4590 : periodNodeOk periodBounds143 4590 = true := by
  cega

/-- The node `a = 4591` passes its test. -/
theorem periodNodeOk_node4591 : periodNodeOk periodBounds143 4591 = true := by
  cega

/-- The node `a = 4592` passes its test. -/
theorem periodNodeOk_node4592 : periodNodeOk periodBounds143 4592 = true := by
  cega

/-- The node `a = 4593` passes its test. -/
theorem periodNodeOk_node4593 : periodNodeOk periodBounds143 4593 = true := by
  cega

/-- The node `a = 4594` passes its test. -/
theorem periodNodeOk_node4594 : periodNodeOk periodBounds143 4594 = true := by
  cega

/-- The node `a = 4595` passes its test. -/
theorem periodNodeOk_node4595 : periodNodeOk periodBounds143 4595 = true := by
  cega

/-- The node `a = 4596` passes its test. -/
theorem periodNodeOk_node4596 : periodNodeOk periodBounds143 4596 = true := by
  cega

/-- The node `a = 4597` passes its test. -/
theorem periodNodeOk_node4597 : periodNodeOk periodBounds143 4597 = true := by
  cega

/-- The node `a = 4598` passes its test. -/
theorem periodNodeOk_node4598 : periodNodeOk periodBounds143 4598 = true := by
  cega

/-- The node `a = 4599` passes its test. -/
theorem periodNodeOk_node4599 : periodNodeOk periodBounds143 4599 = true := by
  cega

/-- The node `a = 4600` passes its test. -/
theorem periodNodeOk_node4600 : periodNodeOk periodBounds143 4600 = true := by
  cega

/-- The node `a = 4601` passes its test. -/
theorem periodNodeOk_node4601 : periodNodeOk periodBounds143 4601 = true := by
  cega

/-- The node `a = 4602` passes its test. -/
theorem periodNodeOk_node4602 : periodNodeOk periodBounds143 4602 = true := by
  cega

/-- The node `a = 4603` passes its test. -/
theorem periodNodeOk_node4603 : periodNodeOk periodBounds143 4603 = true := by
  cega

/-- The node `a = 4604` passes its test. -/
theorem periodNodeOk_node4604 : periodNodeOk periodBounds143 4604 = true := by
  cega

/-- The node `a = 4605` passes its test. -/
theorem periodNodeOk_node4605 : periodNodeOk periodBounds143 4605 = true := by
  cega

/-- The node `a = 4606` passes its test. -/
theorem periodNodeOk_node4606 : periodNodeOk periodBounds143 4606 = true := by
  cega

/-- The node `a = 4607` passes its test. -/
theorem periodNodeOk_node4607 : periodNodeOk periodBounds143 4607 = true := by
  cega

/-- The nodes `4576 ≤ a ≤ 4607` pass their tests. -/
theorem periodNodeOk_block143 (a : ℕ) (h₁ : 4576 ≤ a) (h₂ : a < 4608) :
    periodNodeOk periodBounds143 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4576, periodNodeOk_node4577, periodNodeOk_node4578, periodNodeOk_node4579,
    periodNodeOk_node4580, periodNodeOk_node4581, periodNodeOk_node4582, periodNodeOk_node4583,
    periodNodeOk_node4584, periodNodeOk_node4585, periodNodeOk_node4586, periodNodeOk_node4587,
    periodNodeOk_node4588, periodNodeOk_node4589, periodNodeOk_node4590, periodNodeOk_node4591,
    periodNodeOk_node4592, periodNodeOk_node4593, periodNodeOk_node4594, periodNodeOk_node4595,
    periodNodeOk_node4596, periodNodeOk_node4597, periodNodeOk_node4598, periodNodeOk_node4599,
    periodNodeOk_node4600, periodNodeOk_node4601, periodNodeOk_node4602, periodNodeOk_node4603,
    periodNodeOk_node4604, periodNodeOk_node4605, periodNodeOk_node4606, periodNodeOk_node4607]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
