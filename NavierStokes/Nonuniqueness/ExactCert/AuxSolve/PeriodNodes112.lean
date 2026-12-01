/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes100
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3584 to 3615 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3584 ≤ a ≤ 3615`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `100` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds112`: the stored words of the 32 nodes.
* `periodNodeOk_node3584` to `periodNodeOk_node3615`: one node each.
* `periodNodeOk_block112`: the 32 nodes together.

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

/-- The stored words of the nodes `3584` to `3615`: four words of 64 bits a node, a node a line. -/
def periodBounds112 : List ℕ := [
  0x00148625d3df034c, 0x00148625d3eb96e4, 0x0000003c7591f4e9, 0x000000002ec4c962,
  0x001494a8a79ea651, 0x001494a8a7ab39e9, 0x0000003bae01fb0b, 0x000000002d797801,
  0x0014a3251c6920f7, 0x0014a3251c75b48f, 0x0000003ae98b4cda, 0x000000002c440517,
  0x0014b19957470f63, 0x0014b1995753a2fb, 0x0000003a281c85e1, 0x000000002b23bcfa,
  0x0014c00380b99b50, 0x0014c00380c62ee8, 0x0000003969a5de26, 0x000000002a17f8bd,
  0x0014ce61a16b14b9, 0x0014ce61a177a851, 0x00000038ae19814b, 0x0000000029201eea,
  0x0014dcb1843e70b2, 0x0014dcb1844b044a, 0x00000037f56b86fc, 0x00000000283ba212,
  0x0014eaf0a5278376, 0x0014eaf0a534170e, 0x000000373f918e50, 0x000000002769fd74,
  0x0014f91c32173a73, 0x0014f91c3223ce0b, 0x000000368c82123f, 0x0000000026aab07d,
  0x001507311f9a76c1, 0x001507311fa70a59, 0x00000035dc339cc8, 0x0000000025fd3a1a,
  0x0015152c4e37c3bd, 0x0015152c4e445755, 0x000000352e9c05a0, 0x00000000256114de,
  0x0015230ab9437859, 0x0015230ab9500bf1, 0x0000003483afe68c, 0x0000000024d5b4cf,
  0x001530c9a50c820f, 0x001530c9a51915a7, 0x00000033db626396, 0x00000000245a8751,
  0x00153e66c1cf67f7, 0x00153e66c1dbfb8f, 0x0000003335a552d8, 0x0000000023eef52f,
  0x00154be03af262c6, 0x00154be03afef65e, 0x000000329269ba81, 0x0000000023926653,
  0x00155934ae1e09ea, 0x00155934ae2a9d82, 0x00000031f1a088e6, 0x0000000023444653,
  0x001566630ad69362, 0x001566630ae326fa, 0x00000031533b5db2, 0x00000000230408e0,
  0x0015736a603f16cf, 0x0015736a604baa67, 0x00000030b72d37c1, 0x0000000022d12d0a,
  0x00158049a2c74eac, 0x00158049a2d3e244, 0x000000301d6ae146, 0x0000000022ab3ea5,
  0x00158cff75f5dc02, 0x00158cff76026f9a, 0x0000002f85eb0281, 0x000000002291d579,
  0x0015998a06b99f50, 0x0015998a06c632e8, 0x0000002ef0a5d6ef, 0x0000000022849264,
  0x0015a5e70053493c, 0x0015a5e7005fdcd4, 0x0000002e5d94958e, 0x0000000022831b14,
  0x0015b213a11c4e3d, 0x0015b213a128e1d5, 0x0000002dccb0ad85, 0x00000000228d1541,
  0x0015be0cee0372d3, 0x0015be0cee10066b, 0x0000002d3df30221, 0x0000000022a2226d,
  0x0015c9cffd034627, 0x0015c9cffd0fd9bf, 0x0000002cb15350e8, 0x0000000022c1dd23,
  0x0015d55a49d7983a, 0x0015d55a49e42bd2, 0x0000002c26c7e33d, 0x0000000022ebd83c,
  0x0015e0aa062b0233, 0x0015e0aa063795cb, 0x0000002b9e459c53, 0x00000000231fa058,
  0x0015ebbe57dbc2e9, 0x0015ebbe57e85681, 0x0000002b17c05fc8, 0x00000000235cbf37,
  0x0015f6977c4cfcdd, 0x0015f6977c599075, 0x0000002a932bb9ec, 0x0000000023a2c039,
  0x00160136cdc33f45, 0x00160136cdcfd2dd, 0x0000002a107ba44d, 0x0000000023f13505,
  0x00160b9eae105154, 0x00160b9eae1ce4ec, 0x000000298fa53b0a, 0x000000002447b953,
  0x001615d25f022f63, 0x001615d25f0ec2fb, 0x00000029109f3b0c, 0x0000000024a5f4f8]

/-- The node `a = 3584` passes its test. -/
theorem periodNodeOk_node3584 : periodNodeOk periodBounds112 3584 = true := by
  cega

/-- The node `a = 3585` passes its test. -/
theorem periodNodeOk_node3585 : periodNodeOk periodBounds112 3585 = true := by
  cega

/-- The node `a = 3586` passes its test. -/
theorem periodNodeOk_node3586 : periodNodeOk periodBounds112 3586 = true := by
  cega

/-- The node `a = 3587` passes its test. -/
theorem periodNodeOk_node3587 : periodNodeOk periodBounds112 3587 = true := by
  cega

/-- The node `a = 3588` passes its test. -/
theorem periodNodeOk_node3588 : periodNodeOk periodBounds112 3588 = true := by
  cega

/-- The node `a = 3589` passes its test. -/
theorem periodNodeOk_node3589 : periodNodeOk periodBounds112 3589 = true := by
  cega

/-- The node `a = 3590` passes its test. -/
theorem periodNodeOk_node3590 : periodNodeOk periodBounds112 3590 = true := by
  cega

/-- The node `a = 3591` passes its test. -/
theorem periodNodeOk_node3591 : periodNodeOk periodBounds112 3591 = true := by
  cega

/-- The node `a = 3592` passes its test. -/
theorem periodNodeOk_node3592 : periodNodeOk periodBounds112 3592 = true := by
  cega

/-- The node `a = 3593` passes its test. -/
theorem periodNodeOk_node3593 : periodNodeOk periodBounds112 3593 = true := by
  cega

/-- The node `a = 3594` passes its test. -/
theorem periodNodeOk_node3594 : periodNodeOk periodBounds112 3594 = true := by
  cega

/-- The node `a = 3595` passes its test. -/
theorem periodNodeOk_node3595 : periodNodeOk periodBounds112 3595 = true := by
  cega

/-- The node `a = 3596` passes its test. -/
theorem periodNodeOk_node3596 : periodNodeOk periodBounds112 3596 = true := by
  cega

/-- The node `a = 3597` passes its test. -/
theorem periodNodeOk_node3597 : periodNodeOk periodBounds112 3597 = true := by
  cega

/-- The node `a = 3598` passes its test. -/
theorem periodNodeOk_node3598 : periodNodeOk periodBounds112 3598 = true := by
  cega

/-- The node `a = 3599` passes its test. -/
theorem periodNodeOk_node3599 : periodNodeOk periodBounds112 3599 = true := by
  cega

/-- The node `a = 3600` passes its test. -/
theorem periodNodeOk_node3600 : periodNodeOk periodBounds112 3600 = true := by
  cega

/-- The node `a = 3601` passes its test. -/
theorem periodNodeOk_node3601 : periodNodeOk periodBounds112 3601 = true := by
  cega

/-- The node `a = 3602` passes its test. -/
theorem periodNodeOk_node3602 : periodNodeOk periodBounds112 3602 = true := by
  cega

/-- The node `a = 3603` passes its test. -/
theorem periodNodeOk_node3603 : periodNodeOk periodBounds112 3603 = true := by
  cega

/-- The node `a = 3604` passes its test. -/
theorem periodNodeOk_node3604 : periodNodeOk periodBounds112 3604 = true := by
  cega

/-- The node `a = 3605` passes its test. -/
theorem periodNodeOk_node3605 : periodNodeOk periodBounds112 3605 = true := by
  cega

/-- The node `a = 3606` passes its test. -/
theorem periodNodeOk_node3606 : periodNodeOk periodBounds112 3606 = true := by
  cega

/-- The node `a = 3607` passes its test. -/
theorem periodNodeOk_node3607 : periodNodeOk periodBounds112 3607 = true := by
  cega

/-- The node `a = 3608` passes its test. -/
theorem periodNodeOk_node3608 : periodNodeOk periodBounds112 3608 = true := by
  cega

/-- The node `a = 3609` passes its test. -/
theorem periodNodeOk_node3609 : periodNodeOk periodBounds112 3609 = true := by
  cega

/-- The node `a = 3610` passes its test. -/
theorem periodNodeOk_node3610 : periodNodeOk periodBounds112 3610 = true := by
  cega

/-- The node `a = 3611` passes its test. -/
theorem periodNodeOk_node3611 : periodNodeOk periodBounds112 3611 = true := by
  cega

/-- The node `a = 3612` passes its test. -/
theorem periodNodeOk_node3612 : periodNodeOk periodBounds112 3612 = true := by
  cega

/-- The node `a = 3613` passes its test. -/
theorem periodNodeOk_node3613 : periodNodeOk periodBounds112 3613 = true := by
  cega

/-- The node `a = 3614` passes its test. -/
theorem periodNodeOk_node3614 : periodNodeOk periodBounds112 3614 = true := by
  cega

/-- The node `a = 3615` passes its test. -/
theorem periodNodeOk_node3615 : periodNodeOk periodBounds112 3615 = true := by
  cega

/-- The nodes `3584 ≤ a ≤ 3615` pass their tests. -/
theorem periodNodeOk_block112 (a : ℕ) (h₁ : 3584 ≤ a) (h₂ : a < 3616) :
    periodNodeOk periodBounds112 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3584, periodNodeOk_node3585, periodNodeOk_node3586, periodNodeOk_node3587,
    periodNodeOk_node3588, periodNodeOk_node3589, periodNodeOk_node3590, periodNodeOk_node3591,
    periodNodeOk_node3592, periodNodeOk_node3593, periodNodeOk_node3594, periodNodeOk_node3595,
    periodNodeOk_node3596, periodNodeOk_node3597, periodNodeOk_node3598, periodNodeOk_node3599,
    periodNodeOk_node3600, periodNodeOk_node3601, periodNodeOk_node3602, periodNodeOk_node3603,
    periodNodeOk_node3604, periodNodeOk_node3605, periodNodeOk_node3606, periodNodeOk_node3607,
    periodNodeOk_node3608, periodNodeOk_node3609, periodNodeOk_node3610, periodNodeOk_node3611,
    periodNodeOk_node3612, periodNodeOk_node3613, periodNodeOk_node3614, periodNodeOk_node3615]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
