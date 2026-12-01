/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes132
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4608 to 4639 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4608 ≤ a ≤ 4639`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `132` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds144`: the stored words of the 32 nodes.
* `periodNodeOk_node4608` to `periodNodeOk_node4639`: one node each.
* `periodNodeOk_block144`: the 32 nodes together.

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

/-- The stored words of the nodes `4608` to `4639`: four words of 64 bits a node, a node a line. -/
def periodBounds144 : List ℕ := [
  0x000d8a689af7d82d, 0x000d8a689b046bc5, 0x000003c44292b9ed, 0x0000001be055a723,
  0x000d7ecccfbce7a5, 0x000d7ecccfc97b3d, 0x000003dc585ce185, 0x0000001c97f3d0e2,
  0x000d73392e7f0ad3, 0x000d73392e8b9e6b, 0x000003f50f8b65b7, 0x0000001d5434664e,
  0x000d67ac10d77274, 0x000d67ac10e4060c, 0x0000040e6cb97b93, 0x0000001e1536cf89,
  0x000d5c24da3cf40b, 0x000d5c24da4987a3, 0x0000042874a9c4c0, 0x0000001edb1b425e,
  0x000d50a3e6379e74, 0x000d50a3e644320c, 0x000004432c46bd57, 0x0000001fa602c7dd,
  0x000d452a3fa59ef2, 0x000d452a3fb2328a, 0x0000045e98a2e404, 0x00000020760f474b,
  0x000d39b931d7035a, 0x000d39b931e396f2, 0x0000047abef8dbfb, 0x000000214b63958a,
  0x000d2e51cc9276d7, 0x000d2e51cc9f0a6f, 0x00000497a4abcdd5, 0x0000002226238746,
  0x000d22f476b2c6c1, 0x000d22f476bf5a59, 0x000004b54f48428f, 0x0000002306740378,
  0x000d17a0a7865fbc, 0x000d17a0a792f355, 0x000004d3c4859d3b, 0x00000023ec7b13c8,
  0x000d0c54d6592e3a, 0x000d0c54d665c1d2, 0x000004f30a483891, 0x00000024d85ff0b8,
  0x000d010ea396129a, 0x000d010ea3a2a632, 0x0000051326a40c8b, 0x00000025ca4b0899,
  0x000cf5cb32535075, 0x000cf5cb325fe40d, 0x000005341fdfa466, 0x00000026c2660146,
  0x000cea879e94dce3, 0x000cea879ea1707b, 0x00000555fc771d83, 0x00000027c0dbb61b,
  0x000cdf4176588f93, 0x000cdf417665232b, 0x00000578c31ee6ed, 0x00000028c5d83452,
  0x000cd3f71af9500f, 0x000cd3f71b05e3a7, 0x0000059c7ac608eb, 0x00000029d188b8a0,
  0x000cc8a7f5c929e4, 0x000cc8a7f5d5bd7c, 0x000005c12a97d847, 0x0000002ae41bb08c,
  0x000cbd5474c97e7c, 0x000cbd5474d61214, 0x000005e6d9fd1c91, 0x0000002bfdc0c17a,
  0x000cb1fdd0e34682, 0x000cb1fdd0efda1a, 0x0000060d909cd337, 0x0000002d1ea8d604,
  0x000ca6a5ab150f56, 0x000ca6a5ab21a2ee, 0x00000635565cd3f4, 0x0000002e47063100,
  0x000c9b4d96f8d90c, 0x000c9b4d97056ca4, 0x0000065e3362a72a, 0x0000002f770c844a,
  0x000c8ff6acd19877, 0x000c8ff6acde2c0f, 0x000006883014d9aa, 0x00000030aef10897,
  0x000c84a13b4324f8, 0x000c84a13b4fb890, 0x000006b3551d0399, 0x00000031eeea9344,
  0x000c794ca98a37a9, 0x000c794ca996cb41, 0x000006dfab6a960f, 0x000000333731a79b,
  0x000c6df790344d0e, 0x000c6df79040e0a6, 0x0000070d3c365bd6, 0x00000034880081f7,
  0x000c62a0025e28f1, 0x000c62a0026abc89, 0x0000073c110675d6, 0x00000035e1931c9b,
  0x000c5743f6f4614d, 0x000c5743f700f4e5, 0x0000076c33b28393, 0x0000003744272f95,
  0x000c4be1ba90ea50, 0x000c4be1ba9d7de8, 0x0000079dae67a0c0, 0x00000038affc2e28,
  0x000c407850d5f5a4, 0x000c407850e2893c, 0x000007d08babecda, 0x0000003a2553450d,
  0x000c3507aff71634, 0x000c3507b003a9cc, 0x00000804d6616e84, 0x0000003ba46f5ca2,
  0x000c2990c9aa7c25, 0x000c2990c9b70fbd, 0x0000083a99c84c1d, 0x0000003d2d952195]

/-- The node `a = 4608` passes its test. -/
theorem periodNodeOk_node4608 : periodNodeOk periodBounds144 4608 = true := by
  cega

/-- The node `a = 4609` passes its test. -/
theorem periodNodeOk_node4609 : periodNodeOk periodBounds144 4609 = true := by
  cega

/-- The node `a = 4610` passes its test. -/
theorem periodNodeOk_node4610 : periodNodeOk periodBounds144 4610 = true := by
  cega

/-- The node `a = 4611` passes its test. -/
theorem periodNodeOk_node4611 : periodNodeOk periodBounds144 4611 = true := by
  cega

/-- The node `a = 4612` passes its test. -/
theorem periodNodeOk_node4612 : periodNodeOk periodBounds144 4612 = true := by
  cega

/-- The node `a = 4613` passes its test. -/
theorem periodNodeOk_node4613 : periodNodeOk periodBounds144 4613 = true := by
  cega

/-- The node `a = 4614` passes its test. -/
theorem periodNodeOk_node4614 : periodNodeOk periodBounds144 4614 = true := by
  cega

/-- The node `a = 4615` passes its test. -/
theorem periodNodeOk_node4615 : periodNodeOk periodBounds144 4615 = true := by
  cega

/-- The node `a = 4616` passes its test. -/
theorem periodNodeOk_node4616 : periodNodeOk periodBounds144 4616 = true := by
  cega

/-- The node `a = 4617` passes its test. -/
theorem periodNodeOk_node4617 : periodNodeOk periodBounds144 4617 = true := by
  cega

/-- The node `a = 4618` passes its test. -/
theorem periodNodeOk_node4618 : periodNodeOk periodBounds144 4618 = true := by
  cega

/-- The node `a = 4619` passes its test. -/
theorem periodNodeOk_node4619 : periodNodeOk periodBounds144 4619 = true := by
  cega

/-- The node `a = 4620` passes its test. -/
theorem periodNodeOk_node4620 : periodNodeOk periodBounds144 4620 = true := by
  cega

/-- The node `a = 4621` passes its test. -/
theorem periodNodeOk_node4621 : periodNodeOk periodBounds144 4621 = true := by
  cega

/-- The node `a = 4622` passes its test. -/
theorem periodNodeOk_node4622 : periodNodeOk periodBounds144 4622 = true := by
  cega

/-- The node `a = 4623` passes its test. -/
theorem periodNodeOk_node4623 : periodNodeOk periodBounds144 4623 = true := by
  cega

/-- The node `a = 4624` passes its test. -/
theorem periodNodeOk_node4624 : periodNodeOk periodBounds144 4624 = true := by
  cega

/-- The node `a = 4625` passes its test. -/
theorem periodNodeOk_node4625 : periodNodeOk periodBounds144 4625 = true := by
  cega

/-- The node `a = 4626` passes its test. -/
theorem periodNodeOk_node4626 : periodNodeOk periodBounds144 4626 = true := by
  cega

/-- The node `a = 4627` passes its test. -/
theorem periodNodeOk_node4627 : periodNodeOk periodBounds144 4627 = true := by
  cega

/-- The node `a = 4628` passes its test. -/
theorem periodNodeOk_node4628 : periodNodeOk periodBounds144 4628 = true := by
  cega

/-- The node `a = 4629` passes its test. -/
theorem periodNodeOk_node4629 : periodNodeOk periodBounds144 4629 = true := by
  cega

/-- The node `a = 4630` passes its test. -/
theorem periodNodeOk_node4630 : periodNodeOk periodBounds144 4630 = true := by
  cega

/-- The node `a = 4631` passes its test. -/
theorem periodNodeOk_node4631 : periodNodeOk periodBounds144 4631 = true := by
  cega

/-- The node `a = 4632` passes its test. -/
theorem periodNodeOk_node4632 : periodNodeOk periodBounds144 4632 = true := by
  cega

/-- The node `a = 4633` passes its test. -/
theorem periodNodeOk_node4633 : periodNodeOk periodBounds144 4633 = true := by
  cega

/-- The node `a = 4634` passes its test. -/
theorem periodNodeOk_node4634 : periodNodeOk periodBounds144 4634 = true := by
  cega

/-- The node `a = 4635` passes its test. -/
theorem periodNodeOk_node4635 : periodNodeOk periodBounds144 4635 = true := by
  cega

/-- The node `a = 4636` passes its test. -/
theorem periodNodeOk_node4636 : periodNodeOk periodBounds144 4636 = true := by
  cega

/-- The node `a = 4637` passes its test. -/
theorem periodNodeOk_node4637 : periodNodeOk periodBounds144 4637 = true := by
  cega

/-- The node `a = 4638` passes its test. -/
theorem periodNodeOk_node4638 : periodNodeOk periodBounds144 4638 = true := by
  cega

/-- The node `a = 4639` passes its test. -/
theorem periodNodeOk_node4639 : periodNodeOk periodBounds144 4639 = true := by
  cega

/-- The nodes `4608 ≤ a ≤ 4639` pass their tests. -/
theorem periodNodeOk_block144 (a : ℕ) (h₁ : 4608 ≤ a) (h₂ : a < 4640) :
    periodNodeOk periodBounds144 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4608, periodNodeOk_node4609, periodNodeOk_node4610, periodNodeOk_node4611,
    periodNodeOk_node4612, periodNodeOk_node4613, periodNodeOk_node4614, periodNodeOk_node4615,
    periodNodeOk_node4616, periodNodeOk_node4617, periodNodeOk_node4618, periodNodeOk_node4619,
    periodNodeOk_node4620, periodNodeOk_node4621, periodNodeOk_node4622, periodNodeOk_node4623,
    periodNodeOk_node4624, periodNodeOk_node4625, periodNodeOk_node4626, periodNodeOk_node4627,
    periodNodeOk_node4628, periodNodeOk_node4629, periodNodeOk_node4630, periodNodeOk_node4631,
    periodNodeOk_node4632, periodNodeOk_node4633, periodNodeOk_node4634, periodNodeOk_node4635,
    periodNodeOk_node4636, periodNodeOk_node4637, periodNodeOk_node4638, periodNodeOk_node4639]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
