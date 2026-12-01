/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes187
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6368 to 6399 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6368 ≤ a ≤ 6399`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `187` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds199`: the stored words of the 32 nodes.
* `periodNodeOk_node6368` to `periodNodeOk_node6399`: one node each.
* `periodNodeOk_block199`: the 32 nodes together.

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

/-- The stored words of the nodes `6368` to `6399`: four words of 64 bits a node, a node a line. -/
def periodBounds199 : List ℕ := [
  0x00000031277b5185, 0x000000312787e51d, 0x00000000026909b1, 0x00000000003ee1f4,
  0x00000032178ee490, 0x00000032179b7828, 0x00000000027372c6, 0x00000000003ee1f4,
  0x000000330c90fad2, 0x000000330c9d8e6a, 0x00000000027e0c5d, 0x00000000003ee1f4,
  0x00000034062f7bc7, 0x00000034063c0f5f, 0x000000000288d784, 0x00000000003ee1f4,
  0x0000003503f38507, 0x000000350400189f, 0x000000000293d43e, 0x00000000003ee1f4,
  0x00000036055dda65, 0x00000036056a6dfd, 0x00000000029f019c, 0x00000000003ee1f4,
  0x000000370a062924, 0x000000370a12bcbc, 0x0000000002aa5e15, 0x00000000003ee1f4,
  0x0000003811b63de7, 0x0000003811c2d17f, 0x0000000002b5e805, 0x00000000003ee1f4,
  0x000000391c7af58e, 0x000000391c878926, 0x0000000002c19e28, 0x00000000003ee1f4,
  0x0000003a2aa6cddd, 0x0000003a2ab36175, 0x0000000002cd8012, 0x00000000003ee1f4,
  0x0000003b3cc51a17, 0x0000003b3cd1adaf, 0x0000000002d98e70, 0x00000000003ee1f4,
  0x0000003c53804bb5, 0x0000003c538cdf4d, 0x0000000002e5cb0e, 0x00000000003ee1f4,
  0x0000003d6f80ae18, 0x0000003d6f8d41b0, 0x0000000002f238a6, 0x00000000003ee1f4,
  0x0000003e914abc05, 0x0000003e91574f9d, 0x0000000002feda6a, 0x00000000003ee1f4,
  0x0000003fb92473f1, 0x0000003fb9310789, 0x00000000030bb382, 0x00000000003ee1f4,
  0x00000040e707b7b7, 0x00000040e7144b4f, 0x000000000318c682, 0x00000000003ee1f4,
  0x000000421aa518d7, 0x000000421ab1ac6f, 0x00000000032614ff, 0x00000000003ee1f4,
  0x000000435376f8ed, 0x0000004353838c85, 0x0000000003339f5e, 0x00000000003ee1f4,
  0x0000004490e14fa4, 0x0000004490ede33c, 0x00000000034164e6, 0x00000000003ee1f4,
  0x00000045d2577794, 0x00000045d2640b2c, 0x00000000034f6410, 0x00000000003ee1f4,
  0x00000047177fcab0, 0x00000047178c5e48, 0x00000000035d9b09, 0x00000000003ee1f4,
  0x00000048604d07c4, 0x0000004860599b5c, 0x00000000036c0842, 0x00000000003ee1f4,
  0x00000049ad078314, 0x00000049ad1416ac, 0x00000000037aab00, 0x00000000003ee1f4,
  0x0000004afe439e39, 0x0000004afe5031d1, 0x00000000038983b3, 0x00000000003ee1f4,
  0x0000004c54c727b6, 0x0000004c54d3bb4e, 0x0000000003989417, 0x00000000003ee1f4,
  0x0000004db1631dd8, 0x0000004db16fb170, 0x0000000003a7df07, 0x00000000003ee1f4,
  0x0000004f14ca0056, 0x0000004f14d693ee, 0x0000000003b76815, 0x00000000003ee1f4,
  0x000000507f6bc97d, 0x000000507f785d15, 0x0000000003c732f3, 0x00000000003ee1f4,
  0x00000051f15f9fdd, 0x00000051f16c3375, 0x0000000003d742d4, 0x00000000003ee1f4,
  0x000000536a608916, 0x000000536a6d1caf, 0x0000000003e799ed, 0x00000000003ee1f4,
  0x00000054e9de6988, 0x00000054e9eafd20, 0x0000000003f83926, 0x00000000003ee1f4,
  0x000000566f203523, 0x000000566f2cc8bb, 0x0000000004092016, 0x00000000003ee1f4]

/-- The node `a = 6368` passes its test. -/
theorem periodNodeOk_node6368 : periodNodeOk periodBounds199 6368 = true := by
  cega

/-- The node `a = 6369` passes its test. -/
theorem periodNodeOk_node6369 : periodNodeOk periodBounds199 6369 = true := by
  cega

/-- The node `a = 6370` passes its test. -/
theorem periodNodeOk_node6370 : periodNodeOk periodBounds199 6370 = true := by
  cega

/-- The node `a = 6371` passes its test. -/
theorem periodNodeOk_node6371 : periodNodeOk periodBounds199 6371 = true := by
  cega

/-- The node `a = 6372` passes its test. -/
theorem periodNodeOk_node6372 : periodNodeOk periodBounds199 6372 = true := by
  cega

/-- The node `a = 6373` passes its test. -/
theorem periodNodeOk_node6373 : periodNodeOk periodBounds199 6373 = true := by
  cega

/-- The node `a = 6374` passes its test. -/
theorem periodNodeOk_node6374 : periodNodeOk periodBounds199 6374 = true := by
  cega

/-- The node `a = 6375` passes its test. -/
theorem periodNodeOk_node6375 : periodNodeOk periodBounds199 6375 = true := by
  cega

/-- The node `a = 6376` passes its test. -/
theorem periodNodeOk_node6376 : periodNodeOk periodBounds199 6376 = true := by
  cega

/-- The node `a = 6377` passes its test. -/
theorem periodNodeOk_node6377 : periodNodeOk periodBounds199 6377 = true := by
  cega

/-- The node `a = 6378` passes its test. -/
theorem periodNodeOk_node6378 : periodNodeOk periodBounds199 6378 = true := by
  cega

/-- The node `a = 6379` passes its test. -/
theorem periodNodeOk_node6379 : periodNodeOk periodBounds199 6379 = true := by
  cega

/-- The node `a = 6380` passes its test. -/
theorem periodNodeOk_node6380 : periodNodeOk periodBounds199 6380 = true := by
  cega

/-- The node `a = 6381` passes its test. -/
theorem periodNodeOk_node6381 : periodNodeOk periodBounds199 6381 = true := by
  cega

/-- The node `a = 6382` passes its test. -/
theorem periodNodeOk_node6382 : periodNodeOk periodBounds199 6382 = true := by
  cega

/-- The node `a = 6383` passes its test. -/
theorem periodNodeOk_node6383 : periodNodeOk periodBounds199 6383 = true := by
  cega

/-- The node `a = 6384` passes its test. -/
theorem periodNodeOk_node6384 : periodNodeOk periodBounds199 6384 = true := by
  cega

/-- The node `a = 6385` passes its test. -/
theorem periodNodeOk_node6385 : periodNodeOk periodBounds199 6385 = true := by
  cega

/-- The node `a = 6386` passes its test. -/
theorem periodNodeOk_node6386 : periodNodeOk periodBounds199 6386 = true := by
  cega

/-- The node `a = 6387` passes its test. -/
theorem periodNodeOk_node6387 : periodNodeOk periodBounds199 6387 = true := by
  cega

/-- The node `a = 6388` passes its test. -/
theorem periodNodeOk_node6388 : periodNodeOk periodBounds199 6388 = true := by
  cega

/-- The node `a = 6389` passes its test. -/
theorem periodNodeOk_node6389 : periodNodeOk periodBounds199 6389 = true := by
  cega

/-- The node `a = 6390` passes its test. -/
theorem periodNodeOk_node6390 : periodNodeOk periodBounds199 6390 = true := by
  cega

/-- The node `a = 6391` passes its test. -/
theorem periodNodeOk_node6391 : periodNodeOk periodBounds199 6391 = true := by
  cega

/-- The node `a = 6392` passes its test. -/
theorem periodNodeOk_node6392 : periodNodeOk periodBounds199 6392 = true := by
  cega

/-- The node `a = 6393` passes its test. -/
theorem periodNodeOk_node6393 : periodNodeOk periodBounds199 6393 = true := by
  cega

/-- The node `a = 6394` passes its test. -/
theorem periodNodeOk_node6394 : periodNodeOk periodBounds199 6394 = true := by
  cega

/-- The node `a = 6395` passes its test. -/
theorem periodNodeOk_node6395 : periodNodeOk periodBounds199 6395 = true := by
  cega

/-- The node `a = 6396` passes its test. -/
theorem periodNodeOk_node6396 : periodNodeOk periodBounds199 6396 = true := by
  cega

/-- The node `a = 6397` passes its test. -/
theorem periodNodeOk_node6397 : periodNodeOk periodBounds199 6397 = true := by
  cega

/-- The node `a = 6398` passes its test. -/
theorem periodNodeOk_node6398 : periodNodeOk periodBounds199 6398 = true := by
  cega

/-- The node `a = 6399` passes its test. -/
theorem periodNodeOk_node6399 : periodNodeOk periodBounds199 6399 = true := by
  cega

/-- The nodes `6368 ≤ a ≤ 6399` pass their tests. -/
theorem periodNodeOk_block199 (a : ℕ) (h₁ : 6368 ≤ a) (h₂ : a < 6400) :
    periodNodeOk periodBounds199 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6368, periodNodeOk_node6369, periodNodeOk_node6370, periodNodeOk_node6371,
    periodNodeOk_node6372, periodNodeOk_node6373, periodNodeOk_node6374, periodNodeOk_node6375,
    periodNodeOk_node6376, periodNodeOk_node6377, periodNodeOk_node6378, periodNodeOk_node6379,
    periodNodeOk_node6380, periodNodeOk_node6381, periodNodeOk_node6382, periodNodeOk_node6383,
    periodNodeOk_node6384, periodNodeOk_node6385, periodNodeOk_node6386, periodNodeOk_node6387,
    periodNodeOk_node6388, periodNodeOk_node6389, periodNodeOk_node6390, periodNodeOk_node6391,
    periodNodeOk_node6392, periodNodeOk_node6393, periodNodeOk_node6394, periodNodeOk_node6395,
    periodNodeOk_node6396, periodNodeOk_node6397, periodNodeOk_node6398, periodNodeOk_node6399]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
