/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes223
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7520 to 7551 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7520 ≤ a ≤ 7551`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `223` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds235`: the stored words of the 32 nodes.
* `periodNodeOk_node7520` to `periodNodeOk_node7551`: one node each.
* `periodNodeOk_block235`: the 32 nodes together.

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

/-- The stored words of the nodes `7520` to `7551`: four words of 64 bits a node, a node a line. -/
def periodBounds235 : List ℕ := [
  0x0003b5fab19266da, 0x0003b5fab19efa72, 0x0000008cf1c1d7fd, 0x00000003243415b1,
  0x0003b8ef29e6ef20, 0x0003b8ef29f382b8, 0x00000089ad324761, 0x000000030bc561a2,
  0x0003bbdf09acc990, 0x0003bbdf09b95d28, 0x000000867d0ee38e, 0x00000002f3fa0664,
  0x0003bec96740a6a0, 0x0003bec9674d3a38, 0x0000008360e0d25f, 0x00000002dcce37a7,
  0x0003c1ad951d1972, 0x0003c1ad9529ad0a, 0x00000080583456cd, 0x00000002c63e482c,
  0x0003c48b32809d66, 0x0003c48b328d30fe, 0x0000007d629833eb, 0x00000002b046ab01,
  0x0003c76229800ac8, 0x0003c762298c9e60, 0x0000007a7f9d2231, 0x000000029ae3f248,
  0x0003ca329b7fa171, 0x0003ca329b8c3509, 0x00000077aed570a0, 0x000000028612cbb7,
  0x0003ccfcc1315fb6, 0x0003ccfcc13df34e, 0x00000074efd4e1ad, 0x0000000271cffb74,
  0x0003cfc0c6006f66, 0x0003cfc0c60d02fe, 0x000000724230c6d1, 0x000000025e185662,
  0x0003d27ea78fb3cf, 0x0003d27ea79c4767, 0x0000006fa5804fee, 0x000000024ae8bd03,
  0x0003d5362095b285, 0x0003d53620a2461d, 0x0000006d195cf911, 0x00000002383e17e8,
  0x0003d7e6a370267c, 0x0003d7e6a37cba14, 0x0000006a9d62faba, 0x0000000226155666,
  0x0003da8f651dfd46, 0x0003da8f652a90de, 0x000000683131a10b, 0x00000002146b6fbb,
  0x0003dd2f75c296f7, 0x0003dd2f75cf2a8f, 0x00000065d46b7418, 0x00000002033d6636,
  0x0003dfc5e1144170, 0x0003dfc5e120d508, 0x0000006386b62648, 0x00000001f2884baa,
  0x0003e251cf93269e, 0x0003e251cf9fba36, 0x0000006147ba4a6b, 0x00000001e2494614,
  0x0003e4d2a15d08ff, 0x0003e4d2a1699c97, 0x0000005f1722df81, 0x00000001d27d934c,
  0x0003e747fcf1fe44, 0x0003e747fcfe91dc, 0x0000005cf49cc90c, 0x00000001c3228aed,
  0x0003e9b1cf0bdbe2, 0x0003e9b1cf186f7a, 0x0000005adfd64ecc, 0x00000001b4359dec,
  0x0003ec103c2fd692, 0x0003ec103c3c6a2a, 0x00000058d87ebcbb, 0x00000001a5b453e4,
  0x0003ee638800c49b, 0x0003ee63880d5833, 0x00000056de4634ec, 0x00000001979c46a7,
  0x0003f0abf8a7717c, 0x0003f0abf8b40514, 0x00000054f0ddb9c3, 0x0000000189eb1cf1,
  0x0003f2e9bd48f62b, 0x0003f2e9bd5589c3, 0x000000530ff76b01, 0x000000017c9e856a,
  0x0003f51cdd65cf62, 0x0003f51cdd7262fa, 0x000000513b46e50a, 0x000000016fb432e3,
  0x0003f7453494286f, 0x0003f74534a0bc07, 0x0000004f7281aafb, 0x000000016329daa3,
  0x0003f9627b1449f8, 0x0003f9627b20dd90, 0x0000004db55f8204, 0x0000000156fd34fd,
  0x0003fb7458fa0103, 0x0003fb745906949b, 0x0000004c039aa862, 0x000000014b2c0006,
  0x0003fd7a7f925956, 0x0003fd7a7f9eecee, 0x0000004a5cefda6f, 0x000000013fb403bb,
  0x0003ff74c38d68b5, 0x0003ff74c399fc4d, 0x00000048c11e2377, 0x000000013493169c,
  0x000401633265abab, 0x0004016332723f43, 0x000000472fe68339, 0x0000000129c721b1,
  0x000403461e897ae7, 0x000403461e960e7f, 0x00000045a90b7a69, 0x000000011f4e22fa]

/-- The node `a = 7520` passes its test. -/
theorem periodNodeOk_node7520 : periodNodeOk periodBounds235 7520 = true := by
  cega

/-- The node `a = 7521` passes its test. -/
theorem periodNodeOk_node7521 : periodNodeOk periodBounds235 7521 = true := by
  cega

/-- The node `a = 7522` passes its test. -/
theorem periodNodeOk_node7522 : periodNodeOk periodBounds235 7522 = true := by
  cega

/-- The node `a = 7523` passes its test. -/
theorem periodNodeOk_node7523 : periodNodeOk periodBounds235 7523 = true := by
  cega

/-- The node `a = 7524` passes its test. -/
theorem periodNodeOk_node7524 : periodNodeOk periodBounds235 7524 = true := by
  cega

/-- The node `a = 7525` passes its test. -/
theorem periodNodeOk_node7525 : periodNodeOk periodBounds235 7525 = true := by
  cega

/-- The node `a = 7526` passes its test. -/
theorem periodNodeOk_node7526 : periodNodeOk periodBounds235 7526 = true := by
  cega

/-- The node `a = 7527` passes its test. -/
theorem periodNodeOk_node7527 : periodNodeOk periodBounds235 7527 = true := by
  cega

/-- The node `a = 7528` passes its test. -/
theorem periodNodeOk_node7528 : periodNodeOk periodBounds235 7528 = true := by
  cega

/-- The node `a = 7529` passes its test. -/
theorem periodNodeOk_node7529 : periodNodeOk periodBounds235 7529 = true := by
  cega

/-- The node `a = 7530` passes its test. -/
theorem periodNodeOk_node7530 : periodNodeOk periodBounds235 7530 = true := by
  cega

/-- The node `a = 7531` passes its test. -/
theorem periodNodeOk_node7531 : periodNodeOk periodBounds235 7531 = true := by
  cega

/-- The node `a = 7532` passes its test. -/
theorem periodNodeOk_node7532 : periodNodeOk periodBounds235 7532 = true := by
  cega

/-- The node `a = 7533` passes its test. -/
theorem periodNodeOk_node7533 : periodNodeOk periodBounds235 7533 = true := by
  cega

/-- The node `a = 7534` passes its test. -/
theorem periodNodeOk_node7534 : periodNodeOk periodBounds235 7534 = true := by
  cega

/-- The node `a = 7535` passes its test. -/
theorem periodNodeOk_node7535 : periodNodeOk periodBounds235 7535 = true := by
  cega

/-- The node `a = 7536` passes its test. -/
theorem periodNodeOk_node7536 : periodNodeOk periodBounds235 7536 = true := by
  cega

/-- The node `a = 7537` passes its test. -/
theorem periodNodeOk_node7537 : periodNodeOk periodBounds235 7537 = true := by
  cega

/-- The node `a = 7538` passes its test. -/
theorem periodNodeOk_node7538 : periodNodeOk periodBounds235 7538 = true := by
  cega

/-- The node `a = 7539` passes its test. -/
theorem periodNodeOk_node7539 : periodNodeOk periodBounds235 7539 = true := by
  cega

/-- The node `a = 7540` passes its test. -/
theorem periodNodeOk_node7540 : periodNodeOk periodBounds235 7540 = true := by
  cega

/-- The node `a = 7541` passes its test. -/
theorem periodNodeOk_node7541 : periodNodeOk periodBounds235 7541 = true := by
  cega

/-- The node `a = 7542` passes its test. -/
theorem periodNodeOk_node7542 : periodNodeOk periodBounds235 7542 = true := by
  cega

/-- The node `a = 7543` passes its test. -/
theorem periodNodeOk_node7543 : periodNodeOk periodBounds235 7543 = true := by
  cega

/-- The node `a = 7544` passes its test. -/
theorem periodNodeOk_node7544 : periodNodeOk periodBounds235 7544 = true := by
  cega

/-- The node `a = 7545` passes its test. -/
theorem periodNodeOk_node7545 : periodNodeOk periodBounds235 7545 = true := by
  cega

/-- The node `a = 7546` passes its test. -/
theorem periodNodeOk_node7546 : periodNodeOk periodBounds235 7546 = true := by
  cega

/-- The node `a = 7547` passes its test. -/
theorem periodNodeOk_node7547 : periodNodeOk periodBounds235 7547 = true := by
  cega

/-- The node `a = 7548` passes its test. -/
theorem periodNodeOk_node7548 : periodNodeOk periodBounds235 7548 = true := by
  cega

/-- The node `a = 7549` passes its test. -/
theorem periodNodeOk_node7549 : periodNodeOk periodBounds235 7549 = true := by
  cega

/-- The node `a = 7550` passes its test. -/
theorem periodNodeOk_node7550 : periodNodeOk periodBounds235 7550 = true := by
  cega

/-- The node `a = 7551` passes its test. -/
theorem periodNodeOk_node7551 : periodNodeOk periodBounds235 7551 = true := by
  cega

/-- The nodes `7520 ≤ a ≤ 7551` pass their tests. -/
theorem periodNodeOk_block235 (a : ℕ) (h₁ : 7520 ≤ a) (h₂ : a < 7552) :
    periodNodeOk periodBounds235 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7520, periodNodeOk_node7521, periodNodeOk_node7522, periodNodeOk_node7523,
    periodNodeOk_node7524, periodNodeOk_node7525, periodNodeOk_node7526, periodNodeOk_node7527,
    periodNodeOk_node7528, periodNodeOk_node7529, periodNodeOk_node7530, periodNodeOk_node7531,
    periodNodeOk_node7532, periodNodeOk_node7533, periodNodeOk_node7534, periodNodeOk_node7535,
    periodNodeOk_node7536, periodNodeOk_node7537, periodNodeOk_node7538, periodNodeOk_node7539,
    periodNodeOk_node7540, periodNodeOk_node7541, periodNodeOk_node7542, periodNodeOk_node7543,
    periodNodeOk_node7544, periodNodeOk_node7545, periodNodeOk_node7546, periodNodeOk_node7547,
    periodNodeOk_node7548, periodNodeOk_node7549, periodNodeOk_node7550, periodNodeOk_node7551]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
