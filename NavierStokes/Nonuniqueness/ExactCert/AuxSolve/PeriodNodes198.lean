/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes186
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6336 to 6367 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6336 ≤ a ≤ 6367`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `186` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds198`: the stored words of the 32 nodes.
* `periodNodeOk_node6336` to `periodNodeOk_node6367`: one node each.
* `periodNodeOk_block198`: the 32 nodes together.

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

/-- The stored words of the nodes `6336` to `6367`: four words of 64 bits a node, a node a line. -/
def periodBounds198 : List ℕ := [
  0x0000001a3f034ae8, 0x0000001a3f0fde80, 0x000000000168aa0e, 0x00000000003ee1f4,
  0x0000001ac87f0df8, 0x0000001ac88ba190, 0x00000000016ebde0, 0x00000000003ee1f4,
  0x0000001b543384e6, 0x0000001b5440187e, 0x000000000174e998, 0x00000000003ee1f4,
  0x0000001be27ddb3f, 0x0000001be28a6ed7, 0x00000000017b2e48, 0x00000000003ee1f4,
  0x0000001c73b9c19a, 0x0000001c73c65532, 0x0000000001818da7, 0x00000000003ee1f4,
  0x0000001d082f4bd9, 0x0000001d083bdf71, 0x00000000018809cd, 0x00000000003ee1f4,
  0x0000001da00496fe, 0x0000001da0112a96, 0x00000000018ea4d4, 0x00000000003ee1f4,
  0x0000001e3b367918, 0x0000001e3b430cb0, 0x000000000195607d, 0x00000000003ee1f4,
  0x0000001ed99a11b4, 0x0000001ed9a6a54c, 0x00000000019c3de0, 0x00000000003ee1f4,
  0x0000001f7ae733f6, 0x0000001f7af3c78e, 0x0000000001a33d47, 0x00000000003ee1f4,
  0x000000201ec9b253, 0x000000201ed645eb, 0x0000000001aa5e33, 0x00000000003ee1f4,
  0x00000020c4f5f7c4, 0x00000020c5028b5c, 0x0000000001b19f8d, 0x00000000003ee1f4,
  0x000000216d3c75f8, 0x000000216d490990, 0x0000000001b8fffa, 0x00000000003ee1f4,
  0x00000022179784eb, 0x0000002217a41883, 0x0000000001c07e46, 0x00000000003ee1f4,
  0x00000022c43068f1, 0x00000022c43cfc89, 0x0000000001c819bd, 0x00000000003ee1f4,
  0x00000023735a1963, 0x000000237366acfb, 0x0000000001cfd277, 0x00000000003ee1f4,
  0x000000242582a69c, 0x00000024258f3a34, 0x0000000001d7a971, 0x00000000003ee1f4,
  0x00000024db1e3b25, 0x00000024db2acebd, 0x0000000001dfa075, 0x00000000003ee1f4,
  0x0000002594902eaf, 0x00000025949cc247, 0x0000000001e7b9d6, 0x00000000003ee1f4,
  0x0000002652172782, 0x000000265223bb1a, 0x0000000001eff80b, 0x00000000003ee1f4,
  0x0000002713c0bc6b, 0x0000002713cd5003, 0x0000000001f85d40, 0x00000000003ee1f4,
  0x00000027d967894d, 0x00000027d9741ce5, 0x000000000200eafd, 0x00000000003ee1f4,
  0x00000028a2bc7c00, 0x00000028a2c90f98, 0x000000000209a1e2, 0x00000000003ee1f4,
  0x000000296f59b249, 0x000000296f6645e1, 0x00000000021281a4, 0x00000000003ee1f4,
  0x0000002a3edb13cf, 0x0000002a3ee7a767, 0x00000000021b8938, 0x00000000003ee1f4,
  0x0000002b10f7635e, 0x0000002b1103f6f6, 0x000000000224b726, 0x00000000003ee1f4,
  0x0000002be59431fb, 0x0000002be5a0c593, 0x00000000022e0a00, 0x00000000003ee1f4,
  0x0000002cbcd0112e, 0x0000002cbcdca4c6, 0x00000000023780cb, 0x00000000003ee1f4,
  0x0000002d97006f69, 0x0000002d970d0301, 0x0000000002411b63, 0x00000000003ee1f4,
  0x0000002e74a33e4a, 0x0000002e74afd1e2, 0x00000000024adaa3, 0x00000000003ee1f4,
  0x0000002f56473f17, 0x0000002f5653d2af, 0x000000000254c05e, 0x00000000003ee1f4,
  0x000000303c6ff588, 0x000000303c7c8920, 0x00000000025ecf1b, 0x00000000003ee1f4]

/-- The node `a = 6336` passes its test. -/
theorem periodNodeOk_node6336 : periodNodeOk periodBounds198 6336 = true := by
  cega

/-- The node `a = 6337` passes its test. -/
theorem periodNodeOk_node6337 : periodNodeOk periodBounds198 6337 = true := by
  cega

/-- The node `a = 6338` passes its test. -/
theorem periodNodeOk_node6338 : periodNodeOk periodBounds198 6338 = true := by
  cega

/-- The node `a = 6339` passes its test. -/
theorem periodNodeOk_node6339 : periodNodeOk periodBounds198 6339 = true := by
  cega

/-- The node `a = 6340` passes its test. -/
theorem periodNodeOk_node6340 : periodNodeOk periodBounds198 6340 = true := by
  cega

/-- The node `a = 6341` passes its test. -/
theorem periodNodeOk_node6341 : periodNodeOk periodBounds198 6341 = true := by
  cega

/-- The node `a = 6342` passes its test. -/
theorem periodNodeOk_node6342 : periodNodeOk periodBounds198 6342 = true := by
  cega

/-- The node `a = 6343` passes its test. -/
theorem periodNodeOk_node6343 : periodNodeOk periodBounds198 6343 = true := by
  cega

/-- The node `a = 6344` passes its test. -/
theorem periodNodeOk_node6344 : periodNodeOk periodBounds198 6344 = true := by
  cega

/-- The node `a = 6345` passes its test. -/
theorem periodNodeOk_node6345 : periodNodeOk periodBounds198 6345 = true := by
  cega

/-- The node `a = 6346` passes its test. -/
theorem periodNodeOk_node6346 : periodNodeOk periodBounds198 6346 = true := by
  cega

/-- The node `a = 6347` passes its test. -/
theorem periodNodeOk_node6347 : periodNodeOk periodBounds198 6347 = true := by
  cega

/-- The node `a = 6348` passes its test. -/
theorem periodNodeOk_node6348 : periodNodeOk periodBounds198 6348 = true := by
  cega

/-- The node `a = 6349` passes its test. -/
theorem periodNodeOk_node6349 : periodNodeOk periodBounds198 6349 = true := by
  cega

/-- The node `a = 6350` passes its test. -/
theorem periodNodeOk_node6350 : periodNodeOk periodBounds198 6350 = true := by
  cega

/-- The node `a = 6351` passes its test. -/
theorem periodNodeOk_node6351 : periodNodeOk periodBounds198 6351 = true := by
  cega

/-- The node `a = 6352` passes its test. -/
theorem periodNodeOk_node6352 : periodNodeOk periodBounds198 6352 = true := by
  cega

/-- The node `a = 6353` passes its test. -/
theorem periodNodeOk_node6353 : periodNodeOk periodBounds198 6353 = true := by
  cega

/-- The node `a = 6354` passes its test. -/
theorem periodNodeOk_node6354 : periodNodeOk periodBounds198 6354 = true := by
  cega

/-- The node `a = 6355` passes its test. -/
theorem periodNodeOk_node6355 : periodNodeOk periodBounds198 6355 = true := by
  cega

/-- The node `a = 6356` passes its test. -/
theorem periodNodeOk_node6356 : periodNodeOk periodBounds198 6356 = true := by
  cega

/-- The node `a = 6357` passes its test. -/
theorem periodNodeOk_node6357 : periodNodeOk periodBounds198 6357 = true := by
  cega

/-- The node `a = 6358` passes its test. -/
theorem periodNodeOk_node6358 : periodNodeOk periodBounds198 6358 = true := by
  cega

/-- The node `a = 6359` passes its test. -/
theorem periodNodeOk_node6359 : periodNodeOk periodBounds198 6359 = true := by
  cega

/-- The node `a = 6360` passes its test. -/
theorem periodNodeOk_node6360 : periodNodeOk periodBounds198 6360 = true := by
  cega

/-- The node `a = 6361` passes its test. -/
theorem periodNodeOk_node6361 : periodNodeOk periodBounds198 6361 = true := by
  cega

/-- The node `a = 6362` passes its test. -/
theorem periodNodeOk_node6362 : periodNodeOk periodBounds198 6362 = true := by
  cega

/-- The node `a = 6363` passes its test. -/
theorem periodNodeOk_node6363 : periodNodeOk periodBounds198 6363 = true := by
  cega

/-- The node `a = 6364` passes its test. -/
theorem periodNodeOk_node6364 : periodNodeOk periodBounds198 6364 = true := by
  cega

/-- The node `a = 6365` passes its test. -/
theorem periodNodeOk_node6365 : periodNodeOk periodBounds198 6365 = true := by
  cega

/-- The node `a = 6366` passes its test. -/
theorem periodNodeOk_node6366 : periodNodeOk periodBounds198 6366 = true := by
  cega

/-- The node `a = 6367` passes its test. -/
theorem periodNodeOk_node6367 : periodNodeOk periodBounds198 6367 = true := by
  cega

/-- The nodes `6336 ≤ a ≤ 6367` pass their tests. -/
theorem periodNodeOk_block198 (a : ℕ) (h₁ : 6336 ≤ a) (h₂ : a < 6368) :
    periodNodeOk periodBounds198 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6336, periodNodeOk_node6337, periodNodeOk_node6338, periodNodeOk_node6339,
    periodNodeOk_node6340, periodNodeOk_node6341, periodNodeOk_node6342, periodNodeOk_node6343,
    periodNodeOk_node6344, periodNodeOk_node6345, periodNodeOk_node6346, periodNodeOk_node6347,
    periodNodeOk_node6348, periodNodeOk_node6349, periodNodeOk_node6350, periodNodeOk_node6351,
    periodNodeOk_node6352, periodNodeOk_node6353, periodNodeOk_node6354, periodNodeOk_node6355,
    periodNodeOk_node6356, periodNodeOk_node6357, periodNodeOk_node6358, periodNodeOk_node6359,
    periodNodeOk_node6360, periodNodeOk_node6361, periodNodeOk_node6362, periodNodeOk_node6363,
    periodNodeOk_node6364, periodNodeOk_node6365, periodNodeOk_node6366, periodNodeOk_node6367]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
