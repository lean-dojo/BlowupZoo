/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes66
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2496 to 2527 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2496 ≤ a ≤ 2527`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `66` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds78`: the stored words of the 32 nodes.
* `periodNodeOk_node2496` to `periodNodeOk_node2527`: one node each.
* `periodNodeOk_block78`: the 32 nodes together.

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

/-- The stored words of the nodes `2496` to `2527`: four words of 64 bits a node, a node a line. -/
def periodBounds78 : List ℕ := [
  0x000002f1fad4dc73, 0x000002f1fae1700b, 0x0000000018120644, 0x00000000003ee225,
  0x000002fac6441eb3, 0x000002fac650b24b, 0x0000000018718488, 0x00000000003ee226,
  0x00000303b52c95c2, 0x00000303b539295a, 0x0000000018d280db, 0x00000000003ee228,
  0x0000030cc8de3321, 0x0000030cc8eac6b9, 0x0000000019350847, 0x00000000003ee229,
  0x0000031600b6abf2, 0x0000031600c33f8a, 0x00000000199925f4, 0x00000000003ee22b,
  0x0000031f5a4e543a, 0x0000031f5a5ae7d2, 0x0000000019fee208, 0x00000000003ee22d,
  0x00000328d209bc8f, 0x00000328d2165027, 0x000000001a664142, 0x00000000003ee22f,
  0x0000033263f245f1, 0x0000033263fed989, 0x000000001acf4551, 0x00000000003ee231,
  0x0000033c0ca7a036, 0x0000033c0cb433ce, 0x000000001b39ede3, 0x00000000003ee233,
  0x00000345ca3589ed, 0x00000345ca421d85, 0x000000001ba63a30, 0x00000000003ee236,
  0x0000034f9c9dfdbd, 0x0000034f9caa9155, 0x000000001c142ab3, 0x00000000003ee238,
  0x0000035985f799bd, 0x0000035986042d55, 0x000000001c83c29c, 0x00000000003ee23b,
  0x000003638a174c43, 0x000003638a23dfdb, 0x000000001cf508c5, 0x00000000003ee23d,
  0x0000036dadd616e9, 0x0000036dade2aa81, 0x000000001d6807da, 0x00000000003ee23f,
  0x00000377f61a318e, 0x00000377f626c526, 0x000000001ddccdb1, 0x00000000003ee241,
  0x0000038266d8e38d, 0x0000038266e57725, 0x000000001e5369f3, 0x00000000003ee244,
  0x0000038d0248d969, 0x0000038d02556d01, 0x000000001ecbec69, 0x00000000003ee246,
  0x00000397c872fd6a, 0x00000397c87f9102, 0x000000001f466335, 0x00000000003ee248,
  0x000003a2b73bf95e, 0x000003a2b7488cf6, 0x000000001fc2d977, 0x00000000003ee24b,
  0x000003adcae6afc2, 0x000003adcaf3435a, 0x0000000020415697, 0x00000000003ee24e,
  0x000003b8fef590a8, 0x000003b8ff022440, 0x0000000020c1de70, 0x00000000003ee251,
  0x000003c44f3b508a, 0x000003c44f47e422, 0x0000000021447247, 0x00000000003ee255,
  0x000003cfb8dff789, 0x000003cfb8ec8b21, 0x0000000021c91263, 0x00000000003ee259,
  0x000003db3b20610b, 0x000003db3b2cf4a3, 0x00000000224fbff0, 0x00000000003ee25c,
  0x000003e6d79c4e16, 0x000003e6d7a8e1ae, 0x0000000022d87ebe, 0x00000000003ee260,
  0x000003f2921f670f, 0x000003f2922bfaa7, 0x0000000023635677, 0x00000000003ee264,
  0x000003fe6feebb06, 0x000003fe6ffb4e9e, 0x0000000023f05316, 0x00000000003ee267,
  0x0000040a76bfe665, 0x0000040a76cc79fd, 0x00000000247f8462, 0x00000000003ee26b,
  0x00000416ab92c887, 0x00000416ab9f5c1f, 0x000000002510fcaf, 0x00000000003ee26e,
  0x0000042311ae120c, 0x0000042311baa5a4, 0x0000000025a4cf02, 0x00000000003ee271,
  0x0000042fa9f84e9f, 0x0000042faa04e237, 0x00000000263b0d19, 0x00000000003ee275,
  0x0000043c72d3c16c, 0x0000043c72e05504, 0x0000000026d3c5c3, 0x00000000003ee279]

/-- The node `a = 2496` passes its test. -/
theorem periodNodeOk_node2496 : periodNodeOk periodBounds78 2496 = true := by
  cega

/-- The node `a = 2497` passes its test. -/
theorem periodNodeOk_node2497 : periodNodeOk periodBounds78 2497 = true := by
  cega

/-- The node `a = 2498` passes its test. -/
theorem periodNodeOk_node2498 : periodNodeOk periodBounds78 2498 = true := by
  cega

/-- The node `a = 2499` passes its test. -/
theorem periodNodeOk_node2499 : periodNodeOk periodBounds78 2499 = true := by
  cega

/-- The node `a = 2500` passes its test. -/
theorem periodNodeOk_node2500 : periodNodeOk periodBounds78 2500 = true := by
  cega

/-- The node `a = 2501` passes its test. -/
theorem periodNodeOk_node2501 : periodNodeOk periodBounds78 2501 = true := by
  cega

/-- The node `a = 2502` passes its test. -/
theorem periodNodeOk_node2502 : periodNodeOk periodBounds78 2502 = true := by
  cega

/-- The node `a = 2503` passes its test. -/
theorem periodNodeOk_node2503 : periodNodeOk periodBounds78 2503 = true := by
  cega

/-- The node `a = 2504` passes its test. -/
theorem periodNodeOk_node2504 : periodNodeOk periodBounds78 2504 = true := by
  cega

/-- The node `a = 2505` passes its test. -/
theorem periodNodeOk_node2505 : periodNodeOk periodBounds78 2505 = true := by
  cega

/-- The node `a = 2506` passes its test. -/
theorem periodNodeOk_node2506 : periodNodeOk periodBounds78 2506 = true := by
  cega

/-- The node `a = 2507` passes its test. -/
theorem periodNodeOk_node2507 : periodNodeOk periodBounds78 2507 = true := by
  cega

/-- The node `a = 2508` passes its test. -/
theorem periodNodeOk_node2508 : periodNodeOk periodBounds78 2508 = true := by
  cega

/-- The node `a = 2509` passes its test. -/
theorem periodNodeOk_node2509 : periodNodeOk periodBounds78 2509 = true := by
  cega

/-- The node `a = 2510` passes its test. -/
theorem periodNodeOk_node2510 : periodNodeOk periodBounds78 2510 = true := by
  cega

/-- The node `a = 2511` passes its test. -/
theorem periodNodeOk_node2511 : periodNodeOk periodBounds78 2511 = true := by
  cega

/-- The node `a = 2512` passes its test. -/
theorem periodNodeOk_node2512 : periodNodeOk periodBounds78 2512 = true := by
  cega

/-- The node `a = 2513` passes its test. -/
theorem periodNodeOk_node2513 : periodNodeOk periodBounds78 2513 = true := by
  cega

/-- The node `a = 2514` passes its test. -/
theorem periodNodeOk_node2514 : periodNodeOk periodBounds78 2514 = true := by
  cega

/-- The node `a = 2515` passes its test. -/
theorem periodNodeOk_node2515 : periodNodeOk periodBounds78 2515 = true := by
  cega

/-- The node `a = 2516` passes its test. -/
theorem periodNodeOk_node2516 : periodNodeOk periodBounds78 2516 = true := by
  cega

/-- The node `a = 2517` passes its test. -/
theorem periodNodeOk_node2517 : periodNodeOk periodBounds78 2517 = true := by
  cega

/-- The node `a = 2518` passes its test. -/
theorem periodNodeOk_node2518 : periodNodeOk periodBounds78 2518 = true := by
  cega

/-- The node `a = 2519` passes its test. -/
theorem periodNodeOk_node2519 : periodNodeOk periodBounds78 2519 = true := by
  cega

/-- The node `a = 2520` passes its test. -/
theorem periodNodeOk_node2520 : periodNodeOk periodBounds78 2520 = true := by
  cega

/-- The node `a = 2521` passes its test. -/
theorem periodNodeOk_node2521 : periodNodeOk periodBounds78 2521 = true := by
  cega

/-- The node `a = 2522` passes its test. -/
theorem periodNodeOk_node2522 : periodNodeOk periodBounds78 2522 = true := by
  cega

/-- The node `a = 2523` passes its test. -/
theorem periodNodeOk_node2523 : periodNodeOk periodBounds78 2523 = true := by
  cega

/-- The node `a = 2524` passes its test. -/
theorem periodNodeOk_node2524 : periodNodeOk periodBounds78 2524 = true := by
  cega

/-- The node `a = 2525` passes its test. -/
theorem periodNodeOk_node2525 : periodNodeOk periodBounds78 2525 = true := by
  cega

/-- The node `a = 2526` passes its test. -/
theorem periodNodeOk_node2526 : periodNodeOk periodBounds78 2526 = true := by
  cega

/-- The node `a = 2527` passes its test. -/
theorem periodNodeOk_node2527 : periodNodeOk periodBounds78 2527 = true := by
  cega

/-- The nodes `2496 ≤ a ≤ 2527` pass their tests. -/
theorem periodNodeOk_block78 (a : ℕ) (h₁ : 2496 ≤ a) (h₂ : a < 2528) :
    periodNodeOk periodBounds78 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2496, periodNodeOk_node2497, periodNodeOk_node2498, periodNodeOk_node2499,
    periodNodeOk_node2500, periodNodeOk_node2501, periodNodeOk_node2502, periodNodeOk_node2503,
    periodNodeOk_node2504, periodNodeOk_node2505, periodNodeOk_node2506, periodNodeOk_node2507,
    periodNodeOk_node2508, periodNodeOk_node2509, periodNodeOk_node2510, periodNodeOk_node2511,
    periodNodeOk_node2512, periodNodeOk_node2513, periodNodeOk_node2514, periodNodeOk_node2515,
    periodNodeOk_node2516, periodNodeOk_node2517, periodNodeOk_node2518, periodNodeOk_node2519,
    periodNodeOk_node2520, periodNodeOk_node2521, periodNodeOk_node2522, periodNodeOk_node2523,
    periodNodeOk_node2524, periodNodeOk_node2525, periodNodeOk_node2526, periodNodeOk_node2527]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
