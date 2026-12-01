/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes101
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3616 to 3647 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3616 ≤ a ≤ 3647`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `101` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds113`: the stored words of the 32 nodes.
* `periodNodeOk_node3616` to `periodNodeOk_node3647`: one node each.
* `periodNodeOk_block113`: the 32 nodes together.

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

/-- The stored words of the nodes `3616` to `3647`: four words of 64 bits a node, a node a line. -/
def periodBounds113 : List ℕ := [
  0x00161fd5d4277798, 0x00161fd5d4340b30, 0x0000002893622d58, 0x00000000250b9bc1,
  0x001629ad89e4492d, 0x001629ad89f0dcc5, 0x0000002817e8362f, 0x0000000025786b26,
  0x0016335e6b47c61a, 0x0016335e6b5459b2, 0x000000279e2c92d0, 0x0000000025ec2641,
  0x00163cedcae89095, 0x00163cedcaf5242d, 0x00000027262ae2a9, 0x0000000026669106,
  0x001646616c5a579e, 0x001646616c66eb36, 0x00000026afde6428, 0x0000000026e76ba9,
  0x00164fbf95558b86, 0x00164fbf95621f1e, 0x000000263b414fe1, 0x00000000276e6f4c,
  0x0016590f197288db, 0x0016590f197f1c73, 0x00000025c84c75ff, 0x0000000027fb4c98,
  0x0016625752f2916c, 0x0016625752ff2504, 0x0000002556f7333a, 0x00000000288dac9b,
  0x00166b9ffeef956e, 0x00166b9ffefc2906, 0x00000024e737bf3a, 0x00000000292533b0,
  0x001674f0fa8f5492, 0x001674f0fa9be82a, 0x000000247903c2b8, 0x0000000029c185d8,
  0x00167e51e796d87f, 0x00167e51e7a36c17, 0x000000240c5113f8, 0x000000002a624b93,
  0x001687c9c6b07f7d, 0x001687c9c6bd1315, 0x00000023a1166ff5, 0x000000002b07361d,
  0x0016915e9adffc78, 0x0016915e9aec9010, 0x00000023374c0767, 0x000000002bb00225,
  0x00169b152aaa3f22, 0x00169b152ab6d2ba, 0x00000022ceebc0c4, 0x000000002c5c7860,
  0x0016a4f0efe040a1, 0x0016a4f0efecd439, 0x0000002267f120ce, 0x000000002d0c6bd2,
  0x0016aef43f14bf38, 0x0016aef43f2152d0, 0x000000220258df25, 0x000000002dbfb621,
  0x0016b920a4bf50f3, 0x0016b920a4cbe48b, 0x000000219e203e93, 0x000000002e7632d3,
  0x0016c3776a004546, 0x0016c3776a0cd8de, 0x000000213b444e1c, 0x000000002f2fba6c,
  0x0016cdfa28a49d20, 0x0016cdfa28b130b8, 0x00000020d9c13cab, 0x000000002fec1e8d,
  0x0016d8ab50499aa3, 0x0016d8ab50562e3b, 0x000000207991e4fe, 0x0000000030ab27de,
  0x0016e38e7f60f9e5, 0x0016e38e7f6d8d7d, 0x000000201aafaafe, 0x00000000316c9640,
  0x0016eea89ac86ea0, 0x0016eea89ad50238, 0x0000001fbd12b19d, 0x0000000032302331,
  0x0016f9ff9c264d72, 0x0016f9ff9c32e10a, 0x0000001f60b25cf2, 0x0000000032f585f0,
  0x0017059a1f368b2e, 0x0017059a1f431ec6, 0x0000001f0586039f, 0x0000000033bc7867,
  0x0017117ec4e977dd, 0x0017117ec4f60b75, 0x0000001eab85a833, 0x000000003484bbda,
  0x00171db38d49d6d9, 0x00171db38d566a71, 0x0000001e52aa91b8, 0x00000000354e1c49,
  0x00172a3d4c51a0ed, 0x00172a3d4c5e3485, 0x0000001dfaefa1f8, 0x00000000361871b7,
  0x0017371f5956292c, 0x0017371f5962bcc4, 0x0000001da451569f, 0x0000000036e39f24,
  0x0017445b8d2f0f0d, 0x0017445b8d3ba2a5, 0x0000001d4ecd754e, 0x0000000037af8f4d,
  0x001751f292b5ae7e, 0x001751f292c24216, 0x0000001cfa62754c, 0x00000000387c3007,
  0x00175fe47ae7c253, 0x00175fe47af455eb, 0x0000001ca70ec7f8, 0x0000000039496d24,
  0x00176e3175d143b2, 0x00176e3175ddd74a, 0x0000001c54d02873, 0x000000003a172c08]

/-- The node `a = 3616` passes its test. -/
theorem periodNodeOk_node3616 : periodNodeOk periodBounds113 3616 = true := by
  cega

/-- The node `a = 3617` passes its test. -/
theorem periodNodeOk_node3617 : periodNodeOk periodBounds113 3617 = true := by
  cega

/-- The node `a = 3618` passes its test. -/
theorem periodNodeOk_node3618 : periodNodeOk periodBounds113 3618 = true := by
  cega

/-- The node `a = 3619` passes its test. -/
theorem periodNodeOk_node3619 : periodNodeOk periodBounds113 3619 = true := by
  cega

/-- The node `a = 3620` passes its test. -/
theorem periodNodeOk_node3620 : periodNodeOk periodBounds113 3620 = true := by
  cega

/-- The node `a = 3621` passes its test. -/
theorem periodNodeOk_node3621 : periodNodeOk periodBounds113 3621 = true := by
  cega

/-- The node `a = 3622` passes its test. -/
theorem periodNodeOk_node3622 : periodNodeOk periodBounds113 3622 = true := by
  cega

/-- The node `a = 3623` passes its test. -/
theorem periodNodeOk_node3623 : periodNodeOk periodBounds113 3623 = true := by
  cega

/-- The node `a = 3624` passes its test. -/
theorem periodNodeOk_node3624 : periodNodeOk periodBounds113 3624 = true := by
  cega

/-- The node `a = 3625` passes its test. -/
theorem periodNodeOk_node3625 : periodNodeOk periodBounds113 3625 = true := by
  cega

/-- The node `a = 3626` passes its test. -/
theorem periodNodeOk_node3626 : periodNodeOk periodBounds113 3626 = true := by
  cega

/-- The node `a = 3627` passes its test. -/
theorem periodNodeOk_node3627 : periodNodeOk periodBounds113 3627 = true := by
  cega

/-- The node `a = 3628` passes its test. -/
theorem periodNodeOk_node3628 : periodNodeOk periodBounds113 3628 = true := by
  cega

/-- The node `a = 3629` passes its test. -/
theorem periodNodeOk_node3629 : periodNodeOk periodBounds113 3629 = true := by
  cega

/-- The node `a = 3630` passes its test. -/
theorem periodNodeOk_node3630 : periodNodeOk periodBounds113 3630 = true := by
  cega

/-- The node `a = 3631` passes its test. -/
theorem periodNodeOk_node3631 : periodNodeOk periodBounds113 3631 = true := by
  cega

/-- The node `a = 3632` passes its test. -/
theorem periodNodeOk_node3632 : periodNodeOk periodBounds113 3632 = true := by
  cega

/-- The node `a = 3633` passes its test. -/
theorem periodNodeOk_node3633 : periodNodeOk periodBounds113 3633 = true := by
  cega

/-- The node `a = 3634` passes its test. -/
theorem periodNodeOk_node3634 : periodNodeOk periodBounds113 3634 = true := by
  cega

/-- The node `a = 3635` passes its test. -/
theorem periodNodeOk_node3635 : periodNodeOk periodBounds113 3635 = true := by
  cega

/-- The node `a = 3636` passes its test. -/
theorem periodNodeOk_node3636 : periodNodeOk periodBounds113 3636 = true := by
  cega

/-- The node `a = 3637` passes its test. -/
theorem periodNodeOk_node3637 : periodNodeOk periodBounds113 3637 = true := by
  cega

/-- The node `a = 3638` passes its test. -/
theorem periodNodeOk_node3638 : periodNodeOk periodBounds113 3638 = true := by
  cega

/-- The node `a = 3639` passes its test. -/
theorem periodNodeOk_node3639 : periodNodeOk periodBounds113 3639 = true := by
  cega

/-- The node `a = 3640` passes its test. -/
theorem periodNodeOk_node3640 : periodNodeOk periodBounds113 3640 = true := by
  cega

/-- The node `a = 3641` passes its test. -/
theorem periodNodeOk_node3641 : periodNodeOk periodBounds113 3641 = true := by
  cega

/-- The node `a = 3642` passes its test. -/
theorem periodNodeOk_node3642 : periodNodeOk periodBounds113 3642 = true := by
  cega

/-- The node `a = 3643` passes its test. -/
theorem periodNodeOk_node3643 : periodNodeOk periodBounds113 3643 = true := by
  cega

/-- The node `a = 3644` passes its test. -/
theorem periodNodeOk_node3644 : periodNodeOk periodBounds113 3644 = true := by
  cega

/-- The node `a = 3645` passes its test. -/
theorem periodNodeOk_node3645 : periodNodeOk periodBounds113 3645 = true := by
  cega

/-- The node `a = 3646` passes its test. -/
theorem periodNodeOk_node3646 : periodNodeOk periodBounds113 3646 = true := by
  cega

/-- The node `a = 3647` passes its test. -/
theorem periodNodeOk_node3647 : periodNodeOk periodBounds113 3647 = true := by
  cega

/-- The nodes `3616 ≤ a ≤ 3647` pass their tests. -/
theorem periodNodeOk_block113 (a : ℕ) (h₁ : 3616 ≤ a) (h₂ : a < 3648) :
    periodNodeOk periodBounds113 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3616, periodNodeOk_node3617, periodNodeOk_node3618, periodNodeOk_node3619,
    periodNodeOk_node3620, periodNodeOk_node3621, periodNodeOk_node3622, periodNodeOk_node3623,
    periodNodeOk_node3624, periodNodeOk_node3625, periodNodeOk_node3626, periodNodeOk_node3627,
    periodNodeOk_node3628, periodNodeOk_node3629, periodNodeOk_node3630, periodNodeOk_node3631,
    periodNodeOk_node3632, periodNodeOk_node3633, periodNodeOk_node3634, periodNodeOk_node3635,
    periodNodeOk_node3636, periodNodeOk_node3637, periodNodeOk_node3638, periodNodeOk_node3639,
    periodNodeOk_node3640, periodNodeOk_node3641, periodNodeOk_node3642, periodNodeOk_node3643,
    periodNodeOk_node3644, periodNodeOk_node3645, periodNodeOk_node3646, periodNodeOk_node3647]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
