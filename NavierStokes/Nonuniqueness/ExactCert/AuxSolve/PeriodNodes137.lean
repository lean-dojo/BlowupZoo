/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes125
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4384 to 4415 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4384 ≤ a ≤ 4415`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `125` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds137`: the stored words of the 32 nodes.
* `periodNodeOk_node4384` to `periodNodeOk_node4415`: one node each.
* `periodNodeOk_block137`: the 32 nodes together.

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

/-- The stored words of the nodes `4384` to `4415`: four words of 64 bits a node, a node a line. -/
def periodBounds137 : List ℕ := [
  0x001844d68c6f1666, 0x001844d68c7ba9fe, 0x00000012228a7d1b, 0x000000003ae548e3,
  0x00183c48392afaa3, 0x00183c4839378e3b, 0x00000012341a032d, 0x000000003a172c08,
  0x001833d6d5af9946, 0x001833d6d5bc2cde, 0x0000001245e90254, 0x0000000039496d24,
  0x00182b8316843783, 0x00182b831690cb1c, 0x0000001257fca88f, 0x00000000387c3007,
  0x0018234f9018dd70, 0x0018234f90257108, 0x000000126a5a18b0, 0x0000000037af8f4d,
  0x00181b3fb059a5ef, 0x00181b3fb0663987, 0x000000127d064971, 0x0000000036e39f24,
  0x001813568d008fb6, 0x001813568d0d234e, 0x000000129005f509, 0x00000000361871b7,
  0x00180b95c9c07ace, 0x00180b95c9cd0e66, 0x00000012a35d9d22, 0x00000000354e1c49,
  0x001803fcd355b44f, 0x001803fcd36247e7, 0x00000012b711a2d0, 0x000000003484bbda,
  0x0017fc889967769f, 0x0017fc8899740a37, 0x00000012cb266ddd, 0x0000000033bc7867,
  0x0017f533d56748f9, 0x0017f533d573dc91, 0x00000012dfa09b54, 0x0000000032f585f0,
  0x0017edf7ce3924ce, 0x0017edf7ce45b866, 0x00000012f48529a1, 0x0000000032302331,
  0x0017e6cd6db61533, 0x0017e6cd6dc2a8cb, 0x0000001309d998de, 0x00000000316c9640,
  0x0017dfae6b90715e, 0x0017dfae6b9d04f6, 0x000000131fa3f86e, 0x0000000030ab27de,
  0x0017d8964c862883, 0x0017d8964c92bc1b, 0x0000001335eadec6, 0x000000002fec1e8d,
  0x0017d182fe49b757, 0x0017d182fe564aef, 0x000000134cb54d0e, 0x000000002f2fba6c,
  0x0017ca74ee32750d, 0x0017ca74ee3f08a5, 0x00000013640a8486, 0x000000002e7632d3,
  0x0017c36e95d27c32, 0x0017c36e95df0fca, 0x000000137bf1d6d1, 0x000000002dbfb621,
  0x0017bc73966a43ff, 0x0017bc739676d797, 0x0000001394727b85, 0x000000002d0c6bd2,
  0x0017b5879413a167, 0x0017b587942034ff, 0x00000013ad93747c, 0x000000002c5c7860,
  0x0017aead0e35a872, 0x0017aead0e423c0a, 0x00000013c75b873d, 0x000000002bb00225,
  0x0017a7e471fb3637, 0x0017a7e47207c9cf, 0x00000013e1d14d7c, 0x000000002b07361d,
  0x0017a12b95df28c1, 0x0017a12b95ebbc59, 0x00000013fcfb59b4, 0x000000002a624b93,
  0x00179a7db655f713, 0x00179a7db6628aab, 0x0000001418e06872, 0x0000000029c185d8,
  0x001793d3f047fa30, 0x001793d3f0548dc8, 0x0000001435879427, 0x00000000292533b0,
  0x00178d261c259b21, 0x00178d261c322eb9, 0x0000001452f88080, 0x00000000288dac9b,
  0x0017866bd9267240, 0x0017866bd93305d8, 0x00000014713b741b, 0x0000000027fb4c98,
  0x00177f9d8fb0fe4c, 0x00177f9d8fbd91e4, 0x0000001490595ae0, 0x00000000276e6f4c,
  0x001778b535cc0188, 0x001778b535d89520, 0x00000014b05bb06a, 0x0000000026e76ba9,
  0x001771aeaffbfbb9, 0x001771aeb0088f51, 0x00000014d14c56f7, 0x0000000026669106,
  0x00176a87c0879153, 0x00176a87c09424eb, 0x00000014f33563a6, 0x0000000025ec2641,
  0x0017633f914da246, 0x0017633f915a35de, 0x000000151620eb51, 0x0000000025786b26]

/-- The node `a = 4384` passes its test. -/
theorem periodNodeOk_node4384 : periodNodeOk periodBounds137 4384 = true := by
  cega

/-- The node `a = 4385` passes its test. -/
theorem periodNodeOk_node4385 : periodNodeOk periodBounds137 4385 = true := by
  cega

/-- The node `a = 4386` passes its test. -/
theorem periodNodeOk_node4386 : periodNodeOk periodBounds137 4386 = true := by
  cega

/-- The node `a = 4387` passes its test. -/
theorem periodNodeOk_node4387 : periodNodeOk periodBounds137 4387 = true := by
  cega

/-- The node `a = 4388` passes its test. -/
theorem periodNodeOk_node4388 : periodNodeOk periodBounds137 4388 = true := by
  cega

/-- The node `a = 4389` passes its test. -/
theorem periodNodeOk_node4389 : periodNodeOk periodBounds137 4389 = true := by
  cega

/-- The node `a = 4390` passes its test. -/
theorem periodNodeOk_node4390 : periodNodeOk periodBounds137 4390 = true := by
  cega

/-- The node `a = 4391` passes its test. -/
theorem periodNodeOk_node4391 : periodNodeOk periodBounds137 4391 = true := by
  cega

/-- The node `a = 4392` passes its test. -/
theorem periodNodeOk_node4392 : periodNodeOk periodBounds137 4392 = true := by
  cega

/-- The node `a = 4393` passes its test. -/
theorem periodNodeOk_node4393 : periodNodeOk periodBounds137 4393 = true := by
  cega

/-- The node `a = 4394` passes its test. -/
theorem periodNodeOk_node4394 : periodNodeOk periodBounds137 4394 = true := by
  cega

/-- The node `a = 4395` passes its test. -/
theorem periodNodeOk_node4395 : periodNodeOk periodBounds137 4395 = true := by
  cega

/-- The node `a = 4396` passes its test. -/
theorem periodNodeOk_node4396 : periodNodeOk periodBounds137 4396 = true := by
  cega

/-- The node `a = 4397` passes its test. -/
theorem periodNodeOk_node4397 : periodNodeOk periodBounds137 4397 = true := by
  cega

/-- The node `a = 4398` passes its test. -/
theorem periodNodeOk_node4398 : periodNodeOk periodBounds137 4398 = true := by
  cega

/-- The node `a = 4399` passes its test. -/
theorem periodNodeOk_node4399 : periodNodeOk periodBounds137 4399 = true := by
  cega

/-- The node `a = 4400` passes its test. -/
theorem periodNodeOk_node4400 : periodNodeOk periodBounds137 4400 = true := by
  cega

/-- The node `a = 4401` passes its test. -/
theorem periodNodeOk_node4401 : periodNodeOk periodBounds137 4401 = true := by
  cega

/-- The node `a = 4402` passes its test. -/
theorem periodNodeOk_node4402 : periodNodeOk periodBounds137 4402 = true := by
  cega

/-- The node `a = 4403` passes its test. -/
theorem periodNodeOk_node4403 : periodNodeOk periodBounds137 4403 = true := by
  cega

/-- The node `a = 4404` passes its test. -/
theorem periodNodeOk_node4404 : periodNodeOk periodBounds137 4404 = true := by
  cega

/-- The node `a = 4405` passes its test. -/
theorem periodNodeOk_node4405 : periodNodeOk periodBounds137 4405 = true := by
  cega

/-- The node `a = 4406` passes its test. -/
theorem periodNodeOk_node4406 : periodNodeOk periodBounds137 4406 = true := by
  cega

/-- The node `a = 4407` passes its test. -/
theorem periodNodeOk_node4407 : periodNodeOk periodBounds137 4407 = true := by
  cega

/-- The node `a = 4408` passes its test. -/
theorem periodNodeOk_node4408 : periodNodeOk periodBounds137 4408 = true := by
  cega

/-- The node `a = 4409` passes its test. -/
theorem periodNodeOk_node4409 : periodNodeOk periodBounds137 4409 = true := by
  cega

/-- The node `a = 4410` passes its test. -/
theorem periodNodeOk_node4410 : periodNodeOk periodBounds137 4410 = true := by
  cega

/-- The node `a = 4411` passes its test. -/
theorem periodNodeOk_node4411 : periodNodeOk periodBounds137 4411 = true := by
  cega

/-- The node `a = 4412` passes its test. -/
theorem periodNodeOk_node4412 : periodNodeOk periodBounds137 4412 = true := by
  cega

/-- The node `a = 4413` passes its test. -/
theorem periodNodeOk_node4413 : periodNodeOk periodBounds137 4413 = true := by
  cega

/-- The node `a = 4414` passes its test. -/
theorem periodNodeOk_node4414 : periodNodeOk periodBounds137 4414 = true := by
  cega

/-- The node `a = 4415` passes its test. -/
theorem periodNodeOk_node4415 : periodNodeOk periodBounds137 4415 = true := by
  cega

/-- The nodes `4384 ≤ a ≤ 4415` pass their tests. -/
theorem periodNodeOk_block137 (a : ℕ) (h₁ : 4384 ≤ a) (h₂ : a < 4416) :
    periodNodeOk periodBounds137 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4384, periodNodeOk_node4385, periodNodeOk_node4386, periodNodeOk_node4387,
    periodNodeOk_node4388, periodNodeOk_node4389, periodNodeOk_node4390, periodNodeOk_node4391,
    periodNodeOk_node4392, periodNodeOk_node4393, periodNodeOk_node4394, periodNodeOk_node4395,
    periodNodeOk_node4396, periodNodeOk_node4397, periodNodeOk_node4398, periodNodeOk_node4399,
    periodNodeOk_node4400, periodNodeOk_node4401, periodNodeOk_node4402, periodNodeOk_node4403,
    periodNodeOk_node4404, periodNodeOk_node4405, periodNodeOk_node4406, periodNodeOk_node4407,
    periodNodeOk_node4408, periodNodeOk_node4409, periodNodeOk_node4410, periodNodeOk_node4411,
    periodNodeOk_node4412, periodNodeOk_node4413, periodNodeOk_node4414, periodNodeOk_node4415]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
