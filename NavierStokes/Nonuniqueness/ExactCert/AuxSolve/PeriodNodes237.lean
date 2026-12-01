/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes225
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7584 to 7615 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7584 ≤ a ≤ 7615`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `225` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds237`: the stored words of the 32 nodes.
* `periodNodeOk_node7584` to `periodNodeOk_node7615`: one node each.
* `periodNodeOk_block237`: the 32 nodes together.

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

/-- The stored words of the nodes `7584` to `7615`: four words of 64 bits a node, a node a line. -/
def periodBounds237 : List ℕ := [
  0x000444fe4f7977a0, 0x000444fe4f860b38, 0x00000024bb7efa54, 0x00000000517b6596,
  0x0004485f07b88202, 0x0004485f07c5159a, 0x0000002421f96392, 0x000000004e6ae77a,
  0x00044bec82dfd7be, 0x00044bec82ec6b56, 0x000000238cd2e554, 0x000000004b7d192e,
  0x00044fa8972178bb, 0x00044fa8972e0c53, 0x00000022fbee7d06, 0x0000000048b0faff,
  0x000453951e4d60ed, 0x000453951e59f486, 0x000000226f307651, 0x0000000046059106,
  0x000457b40506e2bb, 0x000457b405137653, 0x00000021e67e4ea1, 0x000000004379e7ad,
  0x00045c075463eda1, 0x00045c0754708139, 0x0000002161be78f7, 0x00000000410d1771,
  0x000460913345e06d, 0x0004609133527405, 0x00000020e0d80ebb, 0x000000003ebe4715,
  0x00046553de7e9722, 0x00046553de8b2aba, 0x0000002063b27e46, 0x000000003c8cabb0,
  0x00046a5199176559, 0x00046a519923f8f1, 0x0000001fea3547f0, 0x000000003a77869c,
  0x00046f8c983c4bb8, 0x00046f8c9848df50, 0x0000001f7447d731, 0x00000000387e21b3,
  0x00047506efa7613a, 0x00047506efb3f4d2, 0x0000001f01d17f0c, 0x00000000369fcaa5,
  0x00047ac28365c001, 0x00047ac283725399, 0x0000001e92b9995a, 0x0000000034dbce6e,
  0x000480c102654f5b, 0x000480c10271e2f3, 0x0000001e26e7c110, 0x00000000333175e7,
  0x00048703eae56a65, 0x00048703eaf1fdfd, 0x0000001dbe4419e9, 0x0000000031a0041e,
  0x00048d8c97666057, 0x00048d8c9772f3ef, 0x0000001d58b79539, 0x000000003026b6e7,
  0x0004945c50baf391, 0x0004945c50c78729, 0x0000001cf62c24ab, 0x000000002ec4c962,
  0x00049b7460c95b53, 0x00049b7460d5eeeb, 0x0000001c968ccfac, 0x000000002d797801,
  0x0004a2d62167fdb6, 0x0004a2d62174914e, 0x0000001c39c5a6f0, 0x000000002c440517,
  0x0004aa830383e698, 0x0004aa8303907a30, 0x0000001bdfc398bc, 0x000000002b23bcfa,
  0x0004b27c8c501903, 0x0004b27c8c5cac9b, 0x0000001b88742f52, 0x000000002a17f8bd,
  0x0004bac4487b14d3, 0x0004bac44887a86c, 0x0000001b33c54772, 0x0000000029201eea,
  0x0004c35bb7f9bdf2, 0x0004c35bb806518a, 0x0000001ae1a4ce4c, 0x00000000283ba212,
  0x0004cc44373695f7, 0x0004cc443743298f, 0x0000001a92009477, 0x000000002769fd74,
  0x0004d57eeb97dad9, 0x0004d57eeba46e71, 0x0000001a44c63ec6, 0x0000000026aab07d,
  0x0004df0cb8c4805a, 0x0004df0cb8d113f2, 0x00000019f9e3573f, 0x0000000025fd3a1a,
  0x0004e8ee41d5c516, 0x0004e8ee41e258ae, 0x00000019b14579a1, 0x00000000256114de,
  0x0004f323f65e76ce, 0x0004f323f66b0a66, 0x000000196ada9105, 0x0000000024d5b4cf,
  0x0004fdae27eb2144, 0x0004fdae27f7b4dc, 0x00000019269118a1, 0x00000000245a8751,
  0x0005088d22518d26, 0x0005088d225e20be, 0x00000018e458515e, 0x0000000023eef52f,
  0x000513c1405fc150, 0x000513c1406c54e8, 0x00000018a4206085, 0x0000000023926653,
  0x00051f4af745a4fd, 0x00051f4af7523895, 0x0000001865da50ea, 0x0000000023444653]

/-- The node `a = 7584` passes its test. -/
theorem periodNodeOk_node7584 : periodNodeOk periodBounds237 7584 = true := by
  cega

/-- The node `a = 7585` passes its test. -/
theorem periodNodeOk_node7585 : periodNodeOk periodBounds237 7585 = true := by
  cega

/-- The node `a = 7586` passes its test. -/
theorem periodNodeOk_node7586 : periodNodeOk periodBounds237 7586 = true := by
  cega

/-- The node `a = 7587` passes its test. -/
theorem periodNodeOk_node7587 : periodNodeOk periodBounds237 7587 = true := by
  cega

/-- The node `a = 7588` passes its test. -/
theorem periodNodeOk_node7588 : periodNodeOk periodBounds237 7588 = true := by
  cega

/-- The node `a = 7589` passes its test. -/
theorem periodNodeOk_node7589 : periodNodeOk periodBounds237 7589 = true := by
  cega

/-- The node `a = 7590` passes its test. -/
theorem periodNodeOk_node7590 : periodNodeOk periodBounds237 7590 = true := by
  cega

/-- The node `a = 7591` passes its test. -/
theorem periodNodeOk_node7591 : periodNodeOk periodBounds237 7591 = true := by
  cega

/-- The node `a = 7592` passes its test. -/
theorem periodNodeOk_node7592 : periodNodeOk periodBounds237 7592 = true := by
  cega

/-- The node `a = 7593` passes its test. -/
theorem periodNodeOk_node7593 : periodNodeOk periodBounds237 7593 = true := by
  cega

/-- The node `a = 7594` passes its test. -/
theorem periodNodeOk_node7594 : periodNodeOk periodBounds237 7594 = true := by
  cega

/-- The node `a = 7595` passes its test. -/
theorem periodNodeOk_node7595 : periodNodeOk periodBounds237 7595 = true := by
  cega

/-- The node `a = 7596` passes its test. -/
theorem periodNodeOk_node7596 : periodNodeOk periodBounds237 7596 = true := by
  cega

/-- The node `a = 7597` passes its test. -/
theorem periodNodeOk_node7597 : periodNodeOk periodBounds237 7597 = true := by
  cega

/-- The node `a = 7598` passes its test. -/
theorem periodNodeOk_node7598 : periodNodeOk periodBounds237 7598 = true := by
  cega

/-- The node `a = 7599` passes its test. -/
theorem periodNodeOk_node7599 : periodNodeOk periodBounds237 7599 = true := by
  cega

/-- The node `a = 7600` passes its test. -/
theorem periodNodeOk_node7600 : periodNodeOk periodBounds237 7600 = true := by
  cega

/-- The node `a = 7601` passes its test. -/
theorem periodNodeOk_node7601 : periodNodeOk periodBounds237 7601 = true := by
  cega

/-- The node `a = 7602` passes its test. -/
theorem periodNodeOk_node7602 : periodNodeOk periodBounds237 7602 = true := by
  cega

/-- The node `a = 7603` passes its test. -/
theorem periodNodeOk_node7603 : periodNodeOk periodBounds237 7603 = true := by
  cega

/-- The node `a = 7604` passes its test. -/
theorem periodNodeOk_node7604 : periodNodeOk periodBounds237 7604 = true := by
  cega

/-- The node `a = 7605` passes its test. -/
theorem periodNodeOk_node7605 : periodNodeOk periodBounds237 7605 = true := by
  cega

/-- The node `a = 7606` passes its test. -/
theorem periodNodeOk_node7606 : periodNodeOk periodBounds237 7606 = true := by
  cega

/-- The node `a = 7607` passes its test. -/
theorem periodNodeOk_node7607 : periodNodeOk periodBounds237 7607 = true := by
  cega

/-- The node `a = 7608` passes its test. -/
theorem periodNodeOk_node7608 : periodNodeOk periodBounds237 7608 = true := by
  cega

/-- The node `a = 7609` passes its test. -/
theorem periodNodeOk_node7609 : periodNodeOk periodBounds237 7609 = true := by
  cega

/-- The node `a = 7610` passes its test. -/
theorem periodNodeOk_node7610 : periodNodeOk periodBounds237 7610 = true := by
  cega

/-- The node `a = 7611` passes its test. -/
theorem periodNodeOk_node7611 : periodNodeOk periodBounds237 7611 = true := by
  cega

/-- The node `a = 7612` passes its test. -/
theorem periodNodeOk_node7612 : periodNodeOk periodBounds237 7612 = true := by
  cega

/-- The node `a = 7613` passes its test. -/
theorem periodNodeOk_node7613 : periodNodeOk periodBounds237 7613 = true := by
  cega

/-- The node `a = 7614` passes its test. -/
theorem periodNodeOk_node7614 : periodNodeOk periodBounds237 7614 = true := by
  cega

/-- The node `a = 7615` passes its test. -/
theorem periodNodeOk_node7615 : periodNodeOk periodBounds237 7615 = true := by
  cega

/-- The nodes `7584 ≤ a ≤ 7615` pass their tests. -/
theorem periodNodeOk_block237 (a : ℕ) (h₁ : 7584 ≤ a) (h₂ : a < 7616) :
    periodNodeOk periodBounds237 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7584, periodNodeOk_node7585, periodNodeOk_node7586, periodNodeOk_node7587,
    periodNodeOk_node7588, periodNodeOk_node7589, periodNodeOk_node7590, periodNodeOk_node7591,
    periodNodeOk_node7592, periodNodeOk_node7593, periodNodeOk_node7594, periodNodeOk_node7595,
    periodNodeOk_node7596, periodNodeOk_node7597, periodNodeOk_node7598, periodNodeOk_node7599,
    periodNodeOk_node7600, periodNodeOk_node7601, periodNodeOk_node7602, periodNodeOk_node7603,
    periodNodeOk_node7604, periodNodeOk_node7605, periodNodeOk_node7606, periodNodeOk_node7607,
    periodNodeOk_node7608, periodNodeOk_node7609, periodNodeOk_node7610, periodNodeOk_node7611,
    periodNodeOk_node7612, periodNodeOk_node7613, periodNodeOk_node7614, periodNodeOk_node7615]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
