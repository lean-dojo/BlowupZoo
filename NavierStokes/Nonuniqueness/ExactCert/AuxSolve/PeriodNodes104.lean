/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes92
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3328 to 3359 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3328 ≤ a ≤ 3359`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `92` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds104`: the stored words of the 32 nodes.
* `periodNodeOk_node3328` to `periodNodeOk_node3359`: one node each.
* `periodNodeOk_block104`: the 32 nodes together.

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

/-- The stored words of the nodes `3328` to `3359`: four words of 64 bits a node, a node a line. -/
def periodBounds104 : List ℕ := [
  0x000d4a9075883ecd, 0x000d4a907594d265, 0x000014d85a2aa529, 0x0000014961178125,
  0x000d4ad558c40e7a, 0x000d4ad558d0a212, 0x0000146c784c2211, 0x00000140e4a35bee,
  0x000d4b159b0b1445, 0x000d4b159b17a7dd, 0x00001402dd6f4266, 0x000001389efc7b28,
  0x000d4b4fe387be46, 0x000d4b4fe39451de, 0x0000139b7b1ea2be, 0x000001308eebe359,
  0x000d4b82de3530d4, 0x000d4b82de41c46c, 0x00001336436ce616, 0x00000128b33ddf24,
  0x000d4bad3d8c109e, 0x000d4bad3d98a436, 0x000012d328edc15e, 0x000001210ac24c07,
  0x000d4bcdc173c6fc, 0x000d4bcdc1805a94, 0x000012721eaf928d, 0x00000119944ceb76,
  0x000d4be3420bcd4d, 0x000d4be3421860e5, 0x00001213183559f5, 0x000001124eb5b087,
  0x000d4becbbd4eb19, 0x000d4becbbe17eb1, 0x000011b60970ef30, 0x0000010b38d9025e,
  0x000d4be95a564ea6, 0x000d4be95a62e23e, 0x0000115ae6bd5455, 0x000001045197ed20,
  0x000d4bd87eb2a570, 0x000d4bd87ebf3908, 0x00001101a4d9191c, 0x000000fd97d83e52,
  0x000d4bb9c0a42c15, 0x000d4bb9c0b0bfad, 0x000010aa38e0d0b5, 0x000000f70a848d24,
  0x000d4b8ce9b6582b, 0x000d4b8ce9c2ebc3, 0x000010549849ad03, 0x000000f0a88c32d4,
  0x000d4b51ebee6b99, 0x000d4b51ebfaff31, 0x00001000b8dc5ccb, 0x000000ea70e339ce,
  0x000d4b08d616d6e7, 0x000d4b08d6236a7f, 0x00000fae90b04ddf, 0x000000e462824b5f,
  0x000d4ab1c85b830a, 0x000d4ab1c86816a2, 0x00000f5e16276f27, 0x000000de7c66a32b,
  0x000d4a4cebc9aa37, 0x000d4a4cebd63dcf, 0x00000f0f3fea81ed, 0x000000d8bd920d85,
  0x000d49da6ea06b2a, 0x000d49da6eacfec2, 0x00000ec204e5f8c2, 0x000000d3250af294,
  0x000d495a864cf84e, 0x000d495a86598be6, 0x00000e765c475037, 0x000000cdb1dc6cd3,
  0x000d48cd769e7436, 0x000d48cd76ab07ce, 0x00000e2c3d7abee0, 0x000000c863166659,
  0x000d48339c77f769, 0x000d48339c848b01, 0x00000de3a029119e, 0x000000c337cdb6a4,
  0x000d478d795da97e, 0x000d478d796a3d16, 0x00000d9c7c358955, 0x000000be2f1c3a0f,
  0x000d46dbbcf378fe, 0x000d46dbbd000c96, 0x00000d56c9bb982f, 0x000000b94820dd57,
  0x000d461f49fe029d, 0x000d461f4a0a9635, 0x00000d12810c6c90, 0x000000b481ff99f5,
  0x000d45593591b42c, 0x000d4559359e47c4, 0x00000ccf9aac4ba9, 0x000000afdbe1630b,
  0x000d448ac0869e0c, 0x000d448ac09331a4, 0x00000c8e0f4fd09e, 0x000000ab54f405d6,
  0x000d43b54c9abf40, 0x000d43b54ca752d8, 0x00000c4dd7d93359, 0x000000a6ec6a02cf,
  0x000d42da4f957f37, 0x000d42da4fa212cf, 0x00000c0eed55c029, 0x000000a2a17a65e9,
  0x000d41fb4714341f, 0x000d41fb4720c7b7, 0x00000bd148fba5f2, 0x0000009e7360a41b,
  0x000d4119af696ed9, 0x000d4119af760271, 0x00000b94e428346d, 0x0000009a615c82ce,
  0x000d4036ff41e40f, 0x000d4036ff4e77a7, 0x00000b59b85e91b3, 0x000000966ab20b51,
  0x000d3f54a8b7afc5, 0x000d3f54a8c4435d, 0x00000b1fbf46d9a8, 0x000000928ea98992]

/-- The node `a = 3328` passes its test. -/
theorem periodNodeOk_node3328 : periodNodeOk periodBounds104 3328 = true := by
  cega

/-- The node `a = 3329` passes its test. -/
theorem periodNodeOk_node3329 : periodNodeOk periodBounds104 3329 = true := by
  cega

/-- The node `a = 3330` passes its test. -/
theorem periodNodeOk_node3330 : periodNodeOk periodBounds104 3330 = true := by
  cega

/-- The node `a = 3331` passes its test. -/
theorem periodNodeOk_node3331 : periodNodeOk periodBounds104 3331 = true := by
  cega

/-- The node `a = 3332` passes its test. -/
theorem periodNodeOk_node3332 : periodNodeOk periodBounds104 3332 = true := by
  cega

/-- The node `a = 3333` passes its test. -/
theorem periodNodeOk_node3333 : periodNodeOk periodBounds104 3333 = true := by
  cega

/-- The node `a = 3334` passes its test. -/
theorem periodNodeOk_node3334 : periodNodeOk periodBounds104 3334 = true := by
  cega

/-- The node `a = 3335` passes its test. -/
theorem periodNodeOk_node3335 : periodNodeOk periodBounds104 3335 = true := by
  cega

/-- The node `a = 3336` passes its test. -/
theorem periodNodeOk_node3336 : periodNodeOk periodBounds104 3336 = true := by
  cega

/-- The node `a = 3337` passes its test. -/
theorem periodNodeOk_node3337 : periodNodeOk periodBounds104 3337 = true := by
  cega

/-- The node `a = 3338` passes its test. -/
theorem periodNodeOk_node3338 : periodNodeOk periodBounds104 3338 = true := by
  cega

/-- The node `a = 3339` passes its test. -/
theorem periodNodeOk_node3339 : periodNodeOk periodBounds104 3339 = true := by
  cega

/-- The node `a = 3340` passes its test. -/
theorem periodNodeOk_node3340 : periodNodeOk periodBounds104 3340 = true := by
  cega

/-- The node `a = 3341` passes its test. -/
theorem periodNodeOk_node3341 : periodNodeOk periodBounds104 3341 = true := by
  cega

/-- The node `a = 3342` passes its test. -/
theorem periodNodeOk_node3342 : periodNodeOk periodBounds104 3342 = true := by
  cega

/-- The node `a = 3343` passes its test. -/
theorem periodNodeOk_node3343 : periodNodeOk periodBounds104 3343 = true := by
  cega

/-- The node `a = 3344` passes its test. -/
theorem periodNodeOk_node3344 : periodNodeOk periodBounds104 3344 = true := by
  cega

/-- The node `a = 3345` passes its test. -/
theorem periodNodeOk_node3345 : periodNodeOk periodBounds104 3345 = true := by
  cega

/-- The node `a = 3346` passes its test. -/
theorem periodNodeOk_node3346 : periodNodeOk periodBounds104 3346 = true := by
  cega

/-- The node `a = 3347` passes its test. -/
theorem periodNodeOk_node3347 : periodNodeOk periodBounds104 3347 = true := by
  cega

/-- The node `a = 3348` passes its test. -/
theorem periodNodeOk_node3348 : periodNodeOk periodBounds104 3348 = true := by
  cega

/-- The node `a = 3349` passes its test. -/
theorem periodNodeOk_node3349 : periodNodeOk periodBounds104 3349 = true := by
  cega

/-- The node `a = 3350` passes its test. -/
theorem periodNodeOk_node3350 : periodNodeOk periodBounds104 3350 = true := by
  cega

/-- The node `a = 3351` passes its test. -/
theorem periodNodeOk_node3351 : periodNodeOk periodBounds104 3351 = true := by
  cega

/-- The node `a = 3352` passes its test. -/
theorem periodNodeOk_node3352 : periodNodeOk periodBounds104 3352 = true := by
  cega

/-- The node `a = 3353` passes its test. -/
theorem periodNodeOk_node3353 : periodNodeOk periodBounds104 3353 = true := by
  cega

/-- The node `a = 3354` passes its test. -/
theorem periodNodeOk_node3354 : periodNodeOk periodBounds104 3354 = true := by
  cega

/-- The node `a = 3355` passes its test. -/
theorem periodNodeOk_node3355 : periodNodeOk periodBounds104 3355 = true := by
  cega

/-- The node `a = 3356` passes its test. -/
theorem periodNodeOk_node3356 : periodNodeOk periodBounds104 3356 = true := by
  cega

/-- The node `a = 3357` passes its test. -/
theorem periodNodeOk_node3357 : periodNodeOk periodBounds104 3357 = true := by
  cega

/-- The node `a = 3358` passes its test. -/
theorem periodNodeOk_node3358 : periodNodeOk periodBounds104 3358 = true := by
  cega

/-- The node `a = 3359` passes its test. -/
theorem periodNodeOk_node3359 : periodNodeOk periodBounds104 3359 = true := by
  cega

/-- The nodes `3328 ≤ a ≤ 3359` pass their tests. -/
theorem periodNodeOk_block104 (a : ℕ) (h₁ : 3328 ≤ a) (h₂ : a < 3360) :
    periodNodeOk periodBounds104 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3328, periodNodeOk_node3329, periodNodeOk_node3330, periodNodeOk_node3331,
    periodNodeOk_node3332, periodNodeOk_node3333, periodNodeOk_node3334, periodNodeOk_node3335,
    periodNodeOk_node3336, periodNodeOk_node3337, periodNodeOk_node3338, periodNodeOk_node3339,
    periodNodeOk_node3340, periodNodeOk_node3341, periodNodeOk_node3342, periodNodeOk_node3343,
    periodNodeOk_node3344, periodNodeOk_node3345, periodNodeOk_node3346, periodNodeOk_node3347,
    periodNodeOk_node3348, periodNodeOk_node3349, periodNodeOk_node3350, periodNodeOk_node3351,
    periodNodeOk_node3352, periodNodeOk_node3353, periodNodeOk_node3354, periodNodeOk_node3355,
    periodNodeOk_node3356, periodNodeOk_node3357, periodNodeOk_node3358, periodNodeOk_node3359]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
