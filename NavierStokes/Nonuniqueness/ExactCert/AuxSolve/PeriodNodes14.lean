/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes2
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 448 to 479 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `448 ≤ a ≤ 479`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `2` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds14`: the stored words of the 32 nodes.
* `periodNodeOk_node448` to `periodNodeOk_node479`: one node each.
* `periodNodeOk_block14`: the 32 nodes together.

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

/-- The stored words of the nodes `448` to `479`: four words of 64 bits a node, a node a line. -/
def periodBounds14 : List ℕ := [
  0x000610f1bfcf2798, 0x000610f1bfdbbb31, 0x0000004ac93a6774, 0x00000000517b6596,
  0x00060fe7a711b33c, 0x00060fe7a71e46d4, 0x0000004bcf8dd329, 0x0000000054af92c6,
  0x00060ed76409e6e7, 0x00060ed764167a7f, 0x0000004cda406dc1, 0x0000000058086ad7,
  0x00060dbeaee4d6a6, 0x00060dbeaef16a3e, 0x0000004de9656934, 0x000000005b86e504,
  0x00060c9c59b8d82c, 0x00060c9c59c56bc4, 0x0000004efd0f0fe0, 0x000000005f2bf506,
  0x00060b6f93bd59fa, 0x00060b6f93c9ed92, 0x00000050154f758d, 0x0000000062f88e16,
  0x00060a3719e48930, 0x00060a3719f11cc8, 0x0000005132394d38, 0x0000000066eda74e,
  0x000608f08343f17d, 0x000608f083508515, 0x0000005253e0b536, 0x000000006b0c406a,
  0x00060797d15bbddf, 0x00060797d1685177, 0x000000537a5bcd2b, 0x000000006f5565fa,
  0x000606275d4376e6, 0x000606275d500a7e, 0x00000054a5c2f536, 0x0000000073ca3402,
  0x00060498266c1e98, 0x000604982678b230, 0x00000055d630a8b1, 0x00000000786bd697,
  0x000602e2725c8ca4, 0x000602e27269203d, 0x000000570bc0fd0b, 0x000000007d3b8843,
  0x000600fe9b0d96ff, 0x000600fe9b1a2a97, 0x000000584690e17e, 0x00000000823a8eac,
  0x0005fee5df2a989e, 0x0005fee5df372c36, 0x0000005986bd4a71, 0x00000000876a3625,
  0x0005fc9306da771a, 0x0005fc9306e70ab2, 0x0000005acc6277e3, 0x000000008ccbcd48,
  0x0005fa02b92c2bd9, 0x0005fa02b938bf71, 0x0000005c179b8079, 0x000000009260a186,
  0x0005f7336fdc47c5, 0x0005f7336fe8db5d, 0x0000005d68823bbf, 0x000000009829fd7c,
  0x0005f4250cf79ebd, 0x0005f4250d043255, 0x0000005ebf2f9146, 0x000000009e29296e,
  0x0005f0d82add89b1, 0x0005f0d82aea1d49, 0x000000601bbc1c37, 0x00000000a45f6de2,
  0x0005ed4d4e7c2ba6, 0x0005ed4d4e88bf3e, 0x000000617e410029, 0x00000000aace17c8,
  0x0005e98429e610a7, 0x0005e98429f2a43f, 0x00000062e6d8c144, 0x00000000b1767d56,
  0x0005e57b19581e21, 0x0005e57b1964b1b9, 0x00000064559ff0bb, 0x00000000b85a0291,
  0x0005e12ef7902b3f, 0x0005e12ef79cbed7, 0x00000065cab58852, 0x00000000bf7a1c8d,
  0x0005dc9b52fc9e64, 0x0005dc9b530931fc, 0x00000067463ae147, 0x00000000c6d852ab,
  0x0005d7baf80cb688, 0x0005d7baf8194a20, 0x00000068c853491e, 0x00000000ce763da6,
  0x0005d288b245f145, 0x0005d288b25284dd, 0x0000006a51234c8c, 0x00000000d655849f,
  0x0005cd0019b8d948, 0x0005cd0019c56ce0, 0x0000006be0cfe0f0, 0x00000000de77d8e2,
  0x0005c71e3faa2e2f, 0x0005c71e3fb6c1c7, 0x0000006d777d9c5b, 0x00000000e6def15e,
  0x0005c0e214830e8a, 0x0005c0e2148fa222, 0x0000006f1550291d, 0x00000000ef8c86d1,
  0x0005ba4c70df293a, 0x0005ba4c70ebbcd2, 0x00000070ba6a14b2, 0x00000000f882519b,
  0x0005b35fc0572ac8, 0x0005b35fc063be60, 0x0000007266ed0607, 0x0000000101c209a8,
  0x0005ac1f61a9b3cd, 0x0005ac1f61b64765, 0x000000741afa504a, 0x000000010b4d689b]

/-- The node `a = 448` passes its test. -/
theorem periodNodeOk_node448 : periodNodeOk periodBounds14 448 = true := by
  cega

/-- The node `a = 449` passes its test. -/
theorem periodNodeOk_node449 : periodNodeOk periodBounds14 449 = true := by
  cega

/-- The node `a = 450` passes its test. -/
theorem periodNodeOk_node450 : periodNodeOk periodBounds14 450 = true := by
  cega

/-- The node `a = 451` passes its test. -/
theorem periodNodeOk_node451 : periodNodeOk periodBounds14 451 = true := by
  cega

/-- The node `a = 452` passes its test. -/
theorem periodNodeOk_node452 : periodNodeOk periodBounds14 452 = true := by
  cega

/-- The node `a = 453` passes its test. -/
theorem periodNodeOk_node453 : periodNodeOk periodBounds14 453 = true := by
  cega

/-- The node `a = 454` passes its test. -/
theorem periodNodeOk_node454 : periodNodeOk periodBounds14 454 = true := by
  cega

/-- The node `a = 455` passes its test. -/
theorem periodNodeOk_node455 : periodNodeOk periodBounds14 455 = true := by
  cega

/-- The node `a = 456` passes its test. -/
theorem periodNodeOk_node456 : periodNodeOk periodBounds14 456 = true := by
  cega

/-- The node `a = 457` passes its test. -/
theorem periodNodeOk_node457 : periodNodeOk periodBounds14 457 = true := by
  cega

/-- The node `a = 458` passes its test. -/
theorem periodNodeOk_node458 : periodNodeOk periodBounds14 458 = true := by
  cega

/-- The node `a = 459` passes its test. -/
theorem periodNodeOk_node459 : periodNodeOk periodBounds14 459 = true := by
  cega

/-- The node `a = 460` passes its test. -/
theorem periodNodeOk_node460 : periodNodeOk periodBounds14 460 = true := by
  cega

/-- The node `a = 461` passes its test. -/
theorem periodNodeOk_node461 : periodNodeOk periodBounds14 461 = true := by
  cega

/-- The node `a = 462` passes its test. -/
theorem periodNodeOk_node462 : periodNodeOk periodBounds14 462 = true := by
  cega

/-- The node `a = 463` passes its test. -/
theorem periodNodeOk_node463 : periodNodeOk periodBounds14 463 = true := by
  cega

/-- The node `a = 464` passes its test. -/
theorem periodNodeOk_node464 : periodNodeOk periodBounds14 464 = true := by
  cega

/-- The node `a = 465` passes its test. -/
theorem periodNodeOk_node465 : periodNodeOk periodBounds14 465 = true := by
  cega

/-- The node `a = 466` passes its test. -/
theorem periodNodeOk_node466 : periodNodeOk periodBounds14 466 = true := by
  cega

/-- The node `a = 467` passes its test. -/
theorem periodNodeOk_node467 : periodNodeOk periodBounds14 467 = true := by
  cega

/-- The node `a = 468` passes its test. -/
theorem periodNodeOk_node468 : periodNodeOk periodBounds14 468 = true := by
  cega

/-- The node `a = 469` passes its test. -/
theorem periodNodeOk_node469 : periodNodeOk periodBounds14 469 = true := by
  cega

/-- The node `a = 470` passes its test. -/
theorem periodNodeOk_node470 : periodNodeOk periodBounds14 470 = true := by
  cega

/-- The node `a = 471` passes its test. -/
theorem periodNodeOk_node471 : periodNodeOk periodBounds14 471 = true := by
  cega

/-- The node `a = 472` passes its test. -/
theorem periodNodeOk_node472 : periodNodeOk periodBounds14 472 = true := by
  cega

/-- The node `a = 473` passes its test. -/
theorem periodNodeOk_node473 : periodNodeOk periodBounds14 473 = true := by
  cega

/-- The node `a = 474` passes its test. -/
theorem periodNodeOk_node474 : periodNodeOk periodBounds14 474 = true := by
  cega

/-- The node `a = 475` passes its test. -/
theorem periodNodeOk_node475 : periodNodeOk periodBounds14 475 = true := by
  cega

/-- The node `a = 476` passes its test. -/
theorem periodNodeOk_node476 : periodNodeOk periodBounds14 476 = true := by
  cega

/-- The node `a = 477` passes its test. -/
theorem periodNodeOk_node477 : periodNodeOk periodBounds14 477 = true := by
  cega

/-- The node `a = 478` passes its test. -/
theorem periodNodeOk_node478 : periodNodeOk periodBounds14 478 = true := by
  cega

/-- The node `a = 479` passes its test. -/
theorem periodNodeOk_node479 : periodNodeOk periodBounds14 479 = true := by
  cega

/-- The nodes `448 ≤ a ≤ 479` pass their tests. -/
theorem periodNodeOk_block14 (a : ℕ) (h₁ : 448 ≤ a) (h₂ : a < 480) :
    periodNodeOk periodBounds14 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node448, periodNodeOk_node449, periodNodeOk_node450, periodNodeOk_node451,
    periodNodeOk_node452, periodNodeOk_node453, periodNodeOk_node454, periodNodeOk_node455,
    periodNodeOk_node456, periodNodeOk_node457, periodNodeOk_node458, periodNodeOk_node459,
    periodNodeOk_node460, periodNodeOk_node461, periodNodeOk_node462, periodNodeOk_node463,
    periodNodeOk_node464, periodNodeOk_node465, periodNodeOk_node466, periodNodeOk_node467,
    periodNodeOk_node468, periodNodeOk_node469, periodNodeOk_node470, periodNodeOk_node471,
    periodNodeOk_node472, periodNodeOk_node473, periodNodeOk_node474, periodNodeOk_node475,
    periodNodeOk_node476, periodNodeOk_node477, periodNodeOk_node478, periodNodeOk_node479]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
