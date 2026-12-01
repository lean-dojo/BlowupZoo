/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes128
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4480 to 4511 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4480 ≤ a ≤ 4511`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `128` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds140`: the stored words of the 32 nodes.
* `periodNodeOk_node4480` to `periodNodeOk_node4511`: one node each.
* `periodNodeOk_block140`: the 32 nodes together.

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

/-- The stored words of the nodes `4480` to `4511`: four words of 64 bits a node, a node a line. -/
def periodBounds140 : List ℕ := [
  0x0014ca045cbfb4f2, 0x0014ca045ccc488a, 0x000000310df8721c, 0x000000009829fd7c,
  0x0014be4468210f16, 0x0014be44682da2ae, 0x0000003205cc91ac, 0x000000009e29296e,
  0x0014b26dd332fd49, 0x0014b26dd33f90e1, 0x0000003304869637, 0x00000000a45f6de2,
  0x0014a683808bea5d, 0x0014a68380987df5, 0x000000340a528ca5, 0x00000000aace17c8,
  0x00149a8721bfdd1f, 0x00149a8721cc70b7, 0x00000035175cabb7, 0x00000000b1767d56,
  0x00148e7899aaab54, 0x00148e7899b73eec, 0x000000362bd16710, 0x00000000b85a0291,
  0x00148255c7e279c4, 0x00148255c7ef0d5c, 0x0000003747ddacc2, 0x00000000bf7a1c8d,
  0x0014761ac8acc5ba, 0x0014761ac8b95952, 0x000000386baf41e5, 0x00000000c6d852ab,
  0x001469c29b48d36c, 0x001469c29b556704, 0x0000003997752bc0, 0x00000000ce763da6,
  0x00145d480a057dea, 0x00145d480a121182, 0x0000003acb600ffa, 0x00000000d655849f,
  0x001450a6a1314207, 0x001450a6a13dd59f, 0x0000003c07a277fd, 0x00000000de77d8e2,
  0x001443db7eb08b36, 0x001443db7ebd1ece, 0x0000003d4c70e9b8, 0x00000000e6def15e,
  0x001436e5ccbfcdba, 0x001436e5cccc6152, 0x0000003e9a01d10b, 0x00000000ef8c86d1,
  0x001429c6cd4bc5ef, 0x001429c6cd585987, 0x0000003ff08d3f8d, 0x00000000f882519b,
  0x00141c8174263714, 0x00141c817432caac, 0x00000041504c9199, 0x0000000101c209a8,
  0x00140f19a785d1e5, 0x00140f19a792657d, 0x00000042b97a0dc9, 0x000000010b4d689b,
  0x0014019351f3fb92, 0x0014019352008f2a, 0x000000442c509592, 0x0000000115262dbf,
  0x0013f3f17aa33766, 0x0013f3f17aafcafe, 0x00000045a90b7a69, 0x000000011f4e22fa,
  0x0013e635971f1cc5, 0x0013e635972bb05d, 0x000000472fe68339, 0x0000000129c721b1,
  0x0013d85f3c12d7c1, 0x0013d85f3c1f6b59, 0x00000048c11e2377, 0x000000013493169c,
  0x0013ca6c3da5b37d, 0x0013ca6c3db24715, 0x0000004a5cefda6f, 0x000000013fb403bb,
  0x0013bc59375ebd19, 0x0013bc59376b50b1, 0x0000004c039aa862, 0x000000014b2c0006,
  0x0013ae225ceaab44, 0x0013ae225cf73edc, 0x0000004db55f8204, 0x0000000156fd34fd,
  0x00139fc465529435, 0x00139fc4655f27cd, 0x0000004f7281aafb, 0x000000016329daa3,
  0x0013913d5c98033f, 0x0013913d5ca496d7, 0x000000513b46e50a, 0x000000016fb432e3,
  0x0013828d2d8b590c, 0x0013828d2d97eca4, 0x000000530ff76b01, 0x000000017c9e856a,
  0x001373b5c5d1d2a4, 0x001373b5c5de663c, 0x00000054f0ddb9c3, 0x0000000189eb1cf1,
  0x001364baccdb3332, 0x001364bacce7c6ca, 0x00000056de4634ec, 0x00000001979c46a7,
  0x001355a0fecc45e2, 0x001355a0fed8d97a, 0x00000058d87ebcbb, 0x00000001a5b453e4,
  0x0013466d509735c1, 0x0013466d50a3c959, 0x0000005adfd64ecc, 0x00000001b4359dec,
  0x001337240e150cc2, 0x001337240e21a05a, 0x0000005cf49cc90c, 0x00000001c3228aed,
  0x001327c82386eefb, 0x001327c823938293, 0x0000005f1722df81, 0x00000001d27d934c]

/-- The node `a = 4480` passes its test. -/
theorem periodNodeOk_node4480 : periodNodeOk periodBounds140 4480 = true := by
  cega

/-- The node `a = 4481` passes its test. -/
theorem periodNodeOk_node4481 : periodNodeOk periodBounds140 4481 = true := by
  cega

/-- The node `a = 4482` passes its test. -/
theorem periodNodeOk_node4482 : periodNodeOk periodBounds140 4482 = true := by
  cega

/-- The node `a = 4483` passes its test. -/
theorem periodNodeOk_node4483 : periodNodeOk periodBounds140 4483 = true := by
  cega

/-- The node `a = 4484` passes its test. -/
theorem periodNodeOk_node4484 : periodNodeOk periodBounds140 4484 = true := by
  cega

/-- The node `a = 4485` passes its test. -/
theorem periodNodeOk_node4485 : periodNodeOk periodBounds140 4485 = true := by
  cega

/-- The node `a = 4486` passes its test. -/
theorem periodNodeOk_node4486 : periodNodeOk periodBounds140 4486 = true := by
  cega

/-- The node `a = 4487` passes its test. -/
theorem periodNodeOk_node4487 : periodNodeOk periodBounds140 4487 = true := by
  cega

/-- The node `a = 4488` passes its test. -/
theorem periodNodeOk_node4488 : periodNodeOk periodBounds140 4488 = true := by
  cega

/-- The node `a = 4489` passes its test. -/
theorem periodNodeOk_node4489 : periodNodeOk periodBounds140 4489 = true := by
  cega

/-- The node `a = 4490` passes its test. -/
theorem periodNodeOk_node4490 : periodNodeOk periodBounds140 4490 = true := by
  cega

/-- The node `a = 4491` passes its test. -/
theorem periodNodeOk_node4491 : periodNodeOk periodBounds140 4491 = true := by
  cega

/-- The node `a = 4492` passes its test. -/
theorem periodNodeOk_node4492 : periodNodeOk periodBounds140 4492 = true := by
  cega

/-- The node `a = 4493` passes its test. -/
theorem periodNodeOk_node4493 : periodNodeOk periodBounds140 4493 = true := by
  cega

/-- The node `a = 4494` passes its test. -/
theorem periodNodeOk_node4494 : periodNodeOk periodBounds140 4494 = true := by
  cega

/-- The node `a = 4495` passes its test. -/
theorem periodNodeOk_node4495 : periodNodeOk periodBounds140 4495 = true := by
  cega

/-- The node `a = 4496` passes its test. -/
theorem periodNodeOk_node4496 : periodNodeOk periodBounds140 4496 = true := by
  cega

/-- The node `a = 4497` passes its test. -/
theorem periodNodeOk_node4497 : periodNodeOk periodBounds140 4497 = true := by
  cega

/-- The node `a = 4498` passes its test. -/
theorem periodNodeOk_node4498 : periodNodeOk periodBounds140 4498 = true := by
  cega

/-- The node `a = 4499` passes its test. -/
theorem periodNodeOk_node4499 : periodNodeOk periodBounds140 4499 = true := by
  cega

/-- The node `a = 4500` passes its test. -/
theorem periodNodeOk_node4500 : periodNodeOk periodBounds140 4500 = true := by
  cega

/-- The node `a = 4501` passes its test. -/
theorem periodNodeOk_node4501 : periodNodeOk periodBounds140 4501 = true := by
  cega

/-- The node `a = 4502` passes its test. -/
theorem periodNodeOk_node4502 : periodNodeOk periodBounds140 4502 = true := by
  cega

/-- The node `a = 4503` passes its test. -/
theorem periodNodeOk_node4503 : periodNodeOk periodBounds140 4503 = true := by
  cega

/-- The node `a = 4504` passes its test. -/
theorem periodNodeOk_node4504 : periodNodeOk periodBounds140 4504 = true := by
  cega

/-- The node `a = 4505` passes its test. -/
theorem periodNodeOk_node4505 : periodNodeOk periodBounds140 4505 = true := by
  cega

/-- The node `a = 4506` passes its test. -/
theorem periodNodeOk_node4506 : periodNodeOk periodBounds140 4506 = true := by
  cega

/-- The node `a = 4507` passes its test. -/
theorem periodNodeOk_node4507 : periodNodeOk periodBounds140 4507 = true := by
  cega

/-- The node `a = 4508` passes its test. -/
theorem periodNodeOk_node4508 : periodNodeOk periodBounds140 4508 = true := by
  cega

/-- The node `a = 4509` passes its test. -/
theorem periodNodeOk_node4509 : periodNodeOk periodBounds140 4509 = true := by
  cega

/-- The node `a = 4510` passes its test. -/
theorem periodNodeOk_node4510 : periodNodeOk periodBounds140 4510 = true := by
  cega

/-- The node `a = 4511` passes its test. -/
theorem periodNodeOk_node4511 : periodNodeOk periodBounds140 4511 = true := by
  cega

/-- The nodes `4480 ≤ a ≤ 4511` pass their tests. -/
theorem periodNodeOk_block140 (a : ℕ) (h₁ : 4480 ≤ a) (h₂ : a < 4512) :
    periodNodeOk periodBounds140 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4480, periodNodeOk_node4481, periodNodeOk_node4482, periodNodeOk_node4483,
    periodNodeOk_node4484, periodNodeOk_node4485, periodNodeOk_node4486, periodNodeOk_node4487,
    periodNodeOk_node4488, periodNodeOk_node4489, periodNodeOk_node4490, periodNodeOk_node4491,
    periodNodeOk_node4492, periodNodeOk_node4493, periodNodeOk_node4494, periodNodeOk_node4495,
    periodNodeOk_node4496, periodNodeOk_node4497, periodNodeOk_node4498, periodNodeOk_node4499,
    periodNodeOk_node4500, periodNodeOk_node4501, periodNodeOk_node4502, periodNodeOk_node4503,
    periodNodeOk_node4504, periodNodeOk_node4505, periodNodeOk_node4506, periodNodeOk_node4507,
    periodNodeOk_node4508, periodNodeOk_node4509, periodNodeOk_node4510, periodNodeOk_node4511]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
