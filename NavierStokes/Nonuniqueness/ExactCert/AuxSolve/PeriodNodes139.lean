/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes127
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4448 to 4479 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4448 ≤ a ≤ 4479`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `127` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds139`: the stored words of the 32 nodes.
* `periodNodeOk_node4448` to `periodNodeOk_node4479`: one node each.
* `periodNodeOk_block139`: the 32 nodes together.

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

/-- The stored words of the nodes `4448` to `4479`: four words of 64 bits a node, a node a line. -/
def periodBounds139 : List ℕ := [
  0x00162887d9b8013b, 0x00162887d9c494d3, 0x0000001cf62c24ab, 0x000000002ec4c962,
  0x00161ddc822619a9, 0x00161ddc8232ad41, 0x0000001d58b79539, 0x000000003026b6e7,
  0x00161327e2c949ff, 0x00161327e2d5dd97, 0x0000001dbe4419e9, 0x0000000031a0041e,
  0x001608680c0e8a2f, 0x001608680c1b1dc7, 0x0000001e26e7c110, 0x00000000333175e7,
  0x0015fd9cf15f9232, 0x0015fd9cf16c25ca, 0x0000001e92b9995a, 0x0000000034dbce6e,
  0x0015f2c88954fac6, 0x0015f2c889618e5e, 0x0000001f01d17f0c, 0x00000000369fcaa5,
  0x0015e7ee77572881, 0x0015e7ee7763bc19, 0x0000001f7447d731, 0x00000000387e21b3,
  0x0015dd1351a1e0f1, 0x0015dd1351ae7489, 0x0000001fea3547f0, 0x000000003a77869c,
  0x0015d23bac99f021, 0x0015d23baca683ba, 0x0000002063b27e46, 0x000000003c8cabb0,
  0x0015c76b212ef400, 0x0015c76b213b8798, 0x00000020e0d80ebb, 0x000000003ebe4715,
  0x0015bca384e21489, 0x0015bca384eea821, 0x0000002161be78f7, 0x00000000410d1771,
  0x0015b1e47f01cadd, 0x0015b1e47f0e5e75, 0x00000021e67e4ea1, 0x000000004379e7ad,
  0x0015a72b924f7857, 0x0015a72b925c0bef, 0x000000226f307651, 0x0000000046059106,
  0x00159c749904c5bf, 0x00159c7499115957, 0x00000022fbee7d06, 0x0000000048b0faff,
  0x001591ba986244c2, 0x001591ba986ed85a, 0x000000238cd2e554, 0x000000004b7d192e,
  0x001586f8bdd163a3, 0x001586f8bdddf73b, 0x0000002421f96392, 0x000000004e6ae77a,
  0x00157c2b4e5865ab, 0x00157c2b4e64f943, 0x00000024bb7efa54, 0x00000000517b6596,
  0x0015715053dba1e8, 0x0015715053e83580, 0x000000255981f125, 0x0000000054af92c6,
  0x00156667e20f6c5b, 0x00156667e21bfff3, 0x00000025fc21a7a7, 0x0000000058086ad7,
  0x00155b73e4082c67, 0x00155b73e414c000, 0x00000026a37e4f1c, 0x000000005b86e504,
  0x001550777ddc7fc8, 0x001550777de91360, 0x000000274fb89a15, 0x000000005f2bf506,
  0x0015457625c2795a, 0x0015457625cf0cf2, 0x0000002800f17496, 0x0000000062f88e16,
  0x00153a72a8033d44, 0x00153a72a80fd0dc, 0x00000028b749d54b, 0x0000000066eda74e,
  0x00152f6e4d901556, 0x00152f6e4d9ca8ee, 0x0000002972e2b36e, 0x000000006b0c406a,
  0x0015246855262540, 0x001524685532b8d8, 0x0000002a33dd24f9, 0x000000006f5565fa,
  0x0015195ddcb00f85, 0x0015195ddcbca31d, 0x0000002afa5aa025, 0x0000000073ca3402,
  0x00150e4a400837fb, 0x00150e4a4014cb93, 0x0000002bc67d5355, 0x00000000786bd697,
  0x00150327d8a85f7a, 0x00150327d8b4f312, 0x0000002c98688189, 0x000000007d3b8843,
  0x0014f7f0f4a31c33, 0x0014f7f0f4afafcb, 0x0000002d7040d017, 0x00000000823a8eac,
  0x0014eca0cf0b083f, 0x0014eca0cf179bd7, 0x0000002e4e2c756b, 0x00000000876a3625,
  0x0014e13453720a4e, 0x0014e134537e9de6, 0x0000002f32533f18, 0x000000008ccbcd48,
  0x0014d5aa81bd8991, 0x0014d5aa81ca1d29, 0x000000301cde6e30, 0x000000009260a186]

/-- The node `a = 4448` passes its test. -/
theorem periodNodeOk_node4448 : periodNodeOk periodBounds139 4448 = true := by
  cega

/-- The node `a = 4449` passes its test. -/
theorem periodNodeOk_node4449 : periodNodeOk periodBounds139 4449 = true := by
  cega

/-- The node `a = 4450` passes its test. -/
theorem periodNodeOk_node4450 : periodNodeOk periodBounds139 4450 = true := by
  cega

/-- The node `a = 4451` passes its test. -/
theorem periodNodeOk_node4451 : periodNodeOk periodBounds139 4451 = true := by
  cega

/-- The node `a = 4452` passes its test. -/
theorem periodNodeOk_node4452 : periodNodeOk periodBounds139 4452 = true := by
  cega

/-- The node `a = 4453` passes its test. -/
theorem periodNodeOk_node4453 : periodNodeOk periodBounds139 4453 = true := by
  cega

/-- The node `a = 4454` passes its test. -/
theorem periodNodeOk_node4454 : periodNodeOk periodBounds139 4454 = true := by
  cega

/-- The node `a = 4455` passes its test. -/
theorem periodNodeOk_node4455 : periodNodeOk periodBounds139 4455 = true := by
  cega

/-- The node `a = 4456` passes its test. -/
theorem periodNodeOk_node4456 : periodNodeOk periodBounds139 4456 = true := by
  cega

/-- The node `a = 4457` passes its test. -/
theorem periodNodeOk_node4457 : periodNodeOk periodBounds139 4457 = true := by
  cega

/-- The node `a = 4458` passes its test. -/
theorem periodNodeOk_node4458 : periodNodeOk periodBounds139 4458 = true := by
  cega

/-- The node `a = 4459` passes its test. -/
theorem periodNodeOk_node4459 : periodNodeOk periodBounds139 4459 = true := by
  cega

/-- The node `a = 4460` passes its test. -/
theorem periodNodeOk_node4460 : periodNodeOk periodBounds139 4460 = true := by
  cega

/-- The node `a = 4461` passes its test. -/
theorem periodNodeOk_node4461 : periodNodeOk periodBounds139 4461 = true := by
  cega

/-- The node `a = 4462` passes its test. -/
theorem periodNodeOk_node4462 : periodNodeOk periodBounds139 4462 = true := by
  cega

/-- The node `a = 4463` passes its test. -/
theorem periodNodeOk_node4463 : periodNodeOk periodBounds139 4463 = true := by
  cega

/-- The node `a = 4464` passes its test. -/
theorem periodNodeOk_node4464 : periodNodeOk periodBounds139 4464 = true := by
  cega

/-- The node `a = 4465` passes its test. -/
theorem periodNodeOk_node4465 : periodNodeOk periodBounds139 4465 = true := by
  cega

/-- The node `a = 4466` passes its test. -/
theorem periodNodeOk_node4466 : periodNodeOk periodBounds139 4466 = true := by
  cega

/-- The node `a = 4467` passes its test. -/
theorem periodNodeOk_node4467 : periodNodeOk periodBounds139 4467 = true := by
  cega

/-- The node `a = 4468` passes its test. -/
theorem periodNodeOk_node4468 : periodNodeOk periodBounds139 4468 = true := by
  cega

/-- The node `a = 4469` passes its test. -/
theorem periodNodeOk_node4469 : periodNodeOk periodBounds139 4469 = true := by
  cega

/-- The node `a = 4470` passes its test. -/
theorem periodNodeOk_node4470 : periodNodeOk periodBounds139 4470 = true := by
  cega

/-- The node `a = 4471` passes its test. -/
theorem periodNodeOk_node4471 : periodNodeOk periodBounds139 4471 = true := by
  cega

/-- The node `a = 4472` passes its test. -/
theorem periodNodeOk_node4472 : periodNodeOk periodBounds139 4472 = true := by
  cega

/-- The node `a = 4473` passes its test. -/
theorem periodNodeOk_node4473 : periodNodeOk periodBounds139 4473 = true := by
  cega

/-- The node `a = 4474` passes its test. -/
theorem periodNodeOk_node4474 : periodNodeOk periodBounds139 4474 = true := by
  cega

/-- The node `a = 4475` passes its test. -/
theorem periodNodeOk_node4475 : periodNodeOk periodBounds139 4475 = true := by
  cega

/-- The node `a = 4476` passes its test. -/
theorem periodNodeOk_node4476 : periodNodeOk periodBounds139 4476 = true := by
  cega

/-- The node `a = 4477` passes its test. -/
theorem periodNodeOk_node4477 : periodNodeOk periodBounds139 4477 = true := by
  cega

/-- The node `a = 4478` passes its test. -/
theorem periodNodeOk_node4478 : periodNodeOk periodBounds139 4478 = true := by
  cega

/-- The node `a = 4479` passes its test. -/
theorem periodNodeOk_node4479 : periodNodeOk periodBounds139 4479 = true := by
  cega

/-- The nodes `4448 ≤ a ≤ 4479` pass their tests. -/
theorem periodNodeOk_block139 (a : ℕ) (h₁ : 4448 ≤ a) (h₂ : a < 4480) :
    periodNodeOk periodBounds139 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4448, periodNodeOk_node4449, periodNodeOk_node4450, periodNodeOk_node4451,
    periodNodeOk_node4452, periodNodeOk_node4453, periodNodeOk_node4454, periodNodeOk_node4455,
    periodNodeOk_node4456, periodNodeOk_node4457, periodNodeOk_node4458, periodNodeOk_node4459,
    periodNodeOk_node4460, periodNodeOk_node4461, periodNodeOk_node4462, periodNodeOk_node4463,
    periodNodeOk_node4464, periodNodeOk_node4465, periodNodeOk_node4466, periodNodeOk_node4467,
    periodNodeOk_node4468, periodNodeOk_node4469, periodNodeOk_node4470, periodNodeOk_node4471,
    periodNodeOk_node4472, periodNodeOk_node4473, periodNodeOk_node4474, periodNodeOk_node4475,
    periodNodeOk_node4476, periodNodeOk_node4477, periodNodeOk_node4478, periodNodeOk_node4479]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
