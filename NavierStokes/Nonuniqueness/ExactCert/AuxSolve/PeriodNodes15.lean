/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes3
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 480 to 511 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `480 ≤ a ≤ 511`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `3` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds15`: the stored words of the 32 nodes.
* `periodNodeOk_node480` to `periodNodeOk_node511`: one node each.
* `periodNodeOk_block15`: the 32 nodes together.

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

/-- The stored words of the nodes `480` to `511`: four words of 64 bits a node, a node a line. -/
def periodBounds15 : List ℕ := [
  0x0005a48ee04d36d2, 0x0005a48ee059ca6a, 0x00000075d6b3c31a, 0x0000000115262dbf,
  0x00059cb13390f6a6, 0x00059cb1339d8a3e, 0x000000779a3c8b50, 0x000000011f4e22fa,
  0x000594882d9cd2c3, 0x000594882da9665b, 0x0000007965b9f3f8, 0x0000000129c721b1,
  0x00058c1439817ae5, 0x00058c14398e0e7e, 0x0000007b3953ddd5, 0x000000013493169c,
  0x0005835475cf44f4, 0x0005835475dbd88d, 0x0000007d1534d406, 0x000000013fb403bb,
  0x00057a4724c45849, 0x00057a4724d0ebe1, 0x0000007ef989ba0a, 0x000000014b2c0006,
  0x000570ea58736b52, 0x000570ea587ffeea, 0x00000080e681260b, 0x0000000156fd34fd,
  0x0005673cb441afc4, 0x0005673cb44e435c, 0x00000082dc4a8cd2, 0x000000016329daa3,
  0x00055d3e18931608, 0x00055d3e189fa9a0, 0x00000084db156f1a, 0x000000016fb432e3,
  0x000552f0127d069b, 0x000552f012899a33, 0x00000086e310b7c1, 0x000000017c9e856a,
  0x00054855f6d9623f, 0x00054855f6e5f5d7, 0x00000088f46a6fcc, 0x0000000189eb1cf1,
  0x00053d74a314547d, 0x00053d74a320e815, 0x0000008b0f4fda49, 0x00000001979c46a7,
  0x00053251f234c6ea, 0x00053251f2415a82, 0x0000008d33edf366, 0x00000001a5b453e4,
  0x000526f4054427e1, 0x000526f40550bb79, 0x0000008f62723840, 0x00000001b4359dec,
  0x00051b60879d5d7a, 0x00051b6087a9f112, 0x000000919b0b8cdc, 0x00000001c3228aed,
  0x00050f9c17d95eef, 0x00050f9c17e5f287, 0x00000093ddeb0f10, 0x00000001d27d934c,
  0x000503a9f54649c1, 0x000503a9f552dd59, 0x000000962b44a93a, 0x00000001e2494614,
  0x0004f78c0248b25b, 0x0004f78c025545f3, 0x00000098834f45bf, 0x00000001f2884baa,
  0x0004eb431940acb2, 0x0004eb43194d404a, 0x0000009ae644992b, 0x00000002033d6636,
  0x0004decf9f9c0b34, 0x0004decf9fa89ecc, 0x0000009d54609013, 0x00000002146b6fbb,
  0x0004d232356dba61, 0x0004d232357a4df9, 0x0000009fcde0821e, 0x0000000226155666,
  0x0004c56c59fd7352, 0x0004c56c5a0a06ea, 0x000000a2530258cf, 0x00000002383e17e8,
  0x0004b880e092338a, 0x0004b880e09ec722, 0x000000a4e403db48, 0x000000024ae8bd03,
  0x0004ab741ba72174, 0x0004ab741bb3b50c, 0x000000a78122486b, 0x000000025e185662,
  0x00049e4bb55852b6, 0x00049e4bb564e64e, 0x000000aa2a9a5778, 0x0000000271cffb74,
  0x0004910e3e58e487, 0x0004910e3e65781f, 0x000000ace0a8a0e7, 0x000000028612cbb7,
  0x000483c28ceb86db, 0x000483c28cf81a73, 0x000000afa38a5a46, 0x000000029ae3f248,
  0x0004766f0f7abc3c, 0x0004766f0f874fd4, 0x000000b2737e3db8, 0x00000002b046ab01,
  0x00046919386b2efe, 0x000469193877c296, 0x000000b550c56bee, 0x00000002c63e482c,
  0x00045bc5226c8810, 0x00045bc522791ba8, 0x000000b83ba418c3, 0x00000002dcce37a7,
  0x00044e757f95673d, 0x00044e757fa1fad5, 0x000000bb3461de2a, 0x00000002f3fa0664,
  0x0004412bd5031ea1, 0x0004412bd50fb239, 0x000000be3b49a4ff, 0x000000030bc561a2]

/-- The node `a = 480` passes its test. -/
theorem periodNodeOk_node480 : periodNodeOk periodBounds15 480 = true := by
  cega

/-- The node `a = 481` passes its test. -/
theorem periodNodeOk_node481 : periodNodeOk periodBounds15 481 = true := by
  cega

/-- The node `a = 482` passes its test. -/
theorem periodNodeOk_node482 : periodNodeOk periodBounds15 482 = true := by
  cega

/-- The node `a = 483` passes its test. -/
theorem periodNodeOk_node483 : periodNodeOk periodBounds15 483 = true := by
  cega

/-- The node `a = 484` passes its test. -/
theorem periodNodeOk_node484 : periodNodeOk periodBounds15 484 = true := by
  cega

/-- The node `a = 485` passes its test. -/
theorem periodNodeOk_node485 : periodNodeOk periodBounds15 485 = true := by
  cega

/-- The node `a = 486` passes its test. -/
theorem periodNodeOk_node486 : periodNodeOk periodBounds15 486 = true := by
  cega

/-- The node `a = 487` passes its test. -/
theorem periodNodeOk_node487 : periodNodeOk periodBounds15 487 = true := by
  cega

/-- The node `a = 488` passes its test. -/
theorem periodNodeOk_node488 : periodNodeOk periodBounds15 488 = true := by
  cega

/-- The node `a = 489` passes its test. -/
theorem periodNodeOk_node489 : periodNodeOk periodBounds15 489 = true := by
  cega

/-- The node `a = 490` passes its test. -/
theorem periodNodeOk_node490 : periodNodeOk periodBounds15 490 = true := by
  cega

/-- The node `a = 491` passes its test. -/
theorem periodNodeOk_node491 : periodNodeOk periodBounds15 491 = true := by
  cega

/-- The node `a = 492` passes its test. -/
theorem periodNodeOk_node492 : periodNodeOk periodBounds15 492 = true := by
  cega

/-- The node `a = 493` passes its test. -/
theorem periodNodeOk_node493 : periodNodeOk periodBounds15 493 = true := by
  cega

/-- The node `a = 494` passes its test. -/
theorem periodNodeOk_node494 : periodNodeOk periodBounds15 494 = true := by
  cega

/-- The node `a = 495` passes its test. -/
theorem periodNodeOk_node495 : periodNodeOk periodBounds15 495 = true := by
  cega

/-- The node `a = 496` passes its test. -/
theorem periodNodeOk_node496 : periodNodeOk periodBounds15 496 = true := by
  cega

/-- The node `a = 497` passes its test. -/
theorem periodNodeOk_node497 : periodNodeOk periodBounds15 497 = true := by
  cega

/-- The node `a = 498` passes its test. -/
theorem periodNodeOk_node498 : periodNodeOk periodBounds15 498 = true := by
  cega

/-- The node `a = 499` passes its test. -/
theorem periodNodeOk_node499 : periodNodeOk periodBounds15 499 = true := by
  cega

/-- The node `a = 500` passes its test. -/
theorem periodNodeOk_node500 : periodNodeOk periodBounds15 500 = true := by
  cega

/-- The node `a = 501` passes its test. -/
theorem periodNodeOk_node501 : periodNodeOk periodBounds15 501 = true := by
  cega

/-- The node `a = 502` passes its test. -/
theorem periodNodeOk_node502 : periodNodeOk periodBounds15 502 = true := by
  cega

/-- The node `a = 503` passes its test. -/
theorem periodNodeOk_node503 : periodNodeOk periodBounds15 503 = true := by
  cega

/-- The node `a = 504` passes its test. -/
theorem periodNodeOk_node504 : periodNodeOk periodBounds15 504 = true := by
  cega

/-- The node `a = 505` passes its test. -/
theorem periodNodeOk_node505 : periodNodeOk periodBounds15 505 = true := by
  cega

/-- The node `a = 506` passes its test. -/
theorem periodNodeOk_node506 : periodNodeOk periodBounds15 506 = true := by
  cega

/-- The node `a = 507` passes its test. -/
theorem periodNodeOk_node507 : periodNodeOk periodBounds15 507 = true := by
  cega

/-- The node `a = 508` passes its test. -/
theorem periodNodeOk_node508 : periodNodeOk periodBounds15 508 = true := by
  cega

/-- The node `a = 509` passes its test. -/
theorem periodNodeOk_node509 : periodNodeOk periodBounds15 509 = true := by
  cega

/-- The node `a = 510` passes its test. -/
theorem periodNodeOk_node510 : periodNodeOk periodBounds15 510 = true := by
  cega

/-- The node `a = 511` passes its test. -/
theorem periodNodeOk_node511 : periodNodeOk periodBounds15 511 = true := by
  cega

/-- The nodes `480 ≤ a ≤ 511` pass their tests. -/
theorem periodNodeOk_block15 (a : ℕ) (h₁ : 480 ≤ a) (h₂ : a < 512) :
    periodNodeOk periodBounds15 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node480, periodNodeOk_node481, periodNodeOk_node482, periodNodeOk_node483,
    periodNodeOk_node484, periodNodeOk_node485, periodNodeOk_node486, periodNodeOk_node487,
    periodNodeOk_node488, periodNodeOk_node489, periodNodeOk_node490, periodNodeOk_node491,
    periodNodeOk_node492, periodNodeOk_node493, periodNodeOk_node494, periodNodeOk_node495,
    periodNodeOk_node496, periodNodeOk_node497, periodNodeOk_node498, periodNodeOk_node499,
    periodNodeOk_node500, periodNodeOk_node501, periodNodeOk_node502, periodNodeOk_node503,
    periodNodeOk_node504, periodNodeOk_node505, periodNodeOk_node506, periodNodeOk_node507,
    periodNodeOk_node508, periodNodeOk_node509, periodNodeOk_node510, periodNodeOk_node511]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
