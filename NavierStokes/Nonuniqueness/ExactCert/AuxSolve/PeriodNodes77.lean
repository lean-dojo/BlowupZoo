/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes65
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2464 to 2495 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2464 ≤ a ≤ 2495`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `65` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds77`: the stored words of the 32 nodes.
* `periodNodeOk_node2464` to `periodNodeOk_node2495`: one node each.
* `periodNodeOk_block77`: the 32 nodes together.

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

/-- The stored words of the nodes `2464` to `2495`: four words of 64 bits a node, a node a line. -/
def periodBounds77 : List ℕ := [
  0x00000208ea4f7d7d, 0x00000208ea5c1115, 0x000000000eaf66f0, 0x00000000003ee204,
  0x0000020eed6f979b, 0x0000020eed7c2b33, 0x000000000eea44f8, 0x00000000003ee205,
  0x00000214fcdc8240, 0x00000214fce915d8, 0x000000000f25ff89, 0x00000000003ee206,
  0x0000021b19feeeba, 0x0000021b1a0b8252, 0x000000000f6296e3, 0x00000000003ee206,
  0x0000022147684726, 0x000002214774dabe, 0x000000000fa00dd6, 0x00000000003ee207,
  0x000002278854f8e5, 0x0000022788618c7d, 0x000000000fde6a01, 0x00000000003ee208,
  0x0000022de006cdf3, 0x0000022de013618b, 0x00000000101db368, 0x00000000003ee208,
  0x00000234511b11b4, 0x000002345127a54c, 0x00000000105df38e, 0x00000000003ee209,
  0x0000023add01bb80, 0x0000023add0e4f18, 0x00000000109f3438, 0x00000000003ee209,
  0x0000024183b4366a, 0x0000024183c0ca02, 0x0000000010e17e1e, 0x00000000003ee20a,
  0x0000024843bd0317, 0x0000024843c996af, 0x000000001124d7d9, 0x00000000003ee20b,
  0x0000024f1a90297f, 0x0000024f1a9cbd17, 0x0000000011694544, 0x00000000003ee20b,
  0x000002560522d56c, 0x00000256052f6905, 0x0000000011aec784, 0x00000000003ee20c,
  0x0000025d00a24372, 0x0000025d00aed70a, 0x0000000011f55d9f, 0x00000000003ee20d,
  0x000002640b227b4c, 0x000002640b2f0ee4, 0x00000000123d05a2, 0x00000000003ee20f,
  0x0000026b241e2301, 0x0000026b242ab69a, 0x000000001285bdf9, 0x00000000003ee210,
  0x000002724caa21e0, 0x000002724cb6b578, 0x0000000012cf86c3, 0x00000000003ee211,
  0x000002798750056a, 0x00000279875c9902, 0x00000000131a62ce, 0x00000000003ee212,
  0x00000280d795a7de, 0x00000280d7a23b76, 0x0000000013665803, 0x00000000003ee213,
  0x00000288414b1597, 0x000002884157a92f, 0x0000000013b36f27, 0x00000000003ee213,
  0x0000028fc7c4e3fe, 0x0000028fc7d17796, 0x000000001401b301, 0x00000000003ee214,
  0x000002976d2e1815, 0x000002976d3aabad, 0x0000000014512f0a, 0x00000000003ee215,
  0x0000029f32183d6d, 0x0000029f3224d105, 0x0000000014a1edfa, 0x00000000003ee216,
  0x000002a715635b75, 0x000002a7156fef0d, 0x0000000014f3f879, 0x00000000003ee217,
  0x000002af1484c787, 0x000002af14915b1f, 0x000000001547544f, 0x00000000003ee219,
  0x000002b72c1f49c3, 0x000002b72c2bdd5b, 0x00000000159c042b, 0x00000000003ee21a,
  0x000002bf58ccfa4e, 0x000002bf58d98de6, 0x0000000015f2082c, 0x00000000003ee21c,
  0x000002c797ef9290, 0x000002c797fc2628, 0x0000000016495ef9, 0x00000000003ee21d,
  0x000002cfe8596d29, 0x000002cfe86600c1, 0x0000000016a20739, 0x00000000003ee21f,
  0x000002d84aa8ff13, 0x000002d84ab592ab, 0x0000000016fc0115, 0x00000000003ee220,
  0x000002e0c140e219, 0x000002e0c14d75b1, 0x0000000017574f75, 0x00000000003ee222,
  0x000002e94fdc2924, 0x000002e94fe8bcbc, 0x0000000017b3f8a3, 0x00000000003ee223]

/-- The node `a = 2464` passes its test. -/
theorem periodNodeOk_node2464 : periodNodeOk periodBounds77 2464 = true := by
  cega

/-- The node `a = 2465` passes its test. -/
theorem periodNodeOk_node2465 : periodNodeOk periodBounds77 2465 = true := by
  cega

/-- The node `a = 2466` passes its test. -/
theorem periodNodeOk_node2466 : periodNodeOk periodBounds77 2466 = true := by
  cega

/-- The node `a = 2467` passes its test. -/
theorem periodNodeOk_node2467 : periodNodeOk periodBounds77 2467 = true := by
  cega

/-- The node `a = 2468` passes its test. -/
theorem periodNodeOk_node2468 : periodNodeOk periodBounds77 2468 = true := by
  cega

/-- The node `a = 2469` passes its test. -/
theorem periodNodeOk_node2469 : periodNodeOk periodBounds77 2469 = true := by
  cega

/-- The node `a = 2470` passes its test. -/
theorem periodNodeOk_node2470 : periodNodeOk periodBounds77 2470 = true := by
  cega

/-- The node `a = 2471` passes its test. -/
theorem periodNodeOk_node2471 : periodNodeOk periodBounds77 2471 = true := by
  cega

/-- The node `a = 2472` passes its test. -/
theorem periodNodeOk_node2472 : periodNodeOk periodBounds77 2472 = true := by
  cega

/-- The node `a = 2473` passes its test. -/
theorem periodNodeOk_node2473 : periodNodeOk periodBounds77 2473 = true := by
  cega

/-- The node `a = 2474` passes its test. -/
theorem periodNodeOk_node2474 : periodNodeOk periodBounds77 2474 = true := by
  cega

/-- The node `a = 2475` passes its test. -/
theorem periodNodeOk_node2475 : periodNodeOk periodBounds77 2475 = true := by
  cega

/-- The node `a = 2476` passes its test. -/
theorem periodNodeOk_node2476 : periodNodeOk periodBounds77 2476 = true := by
  cega

/-- The node `a = 2477` passes its test. -/
theorem periodNodeOk_node2477 : periodNodeOk periodBounds77 2477 = true := by
  cega

/-- The node `a = 2478` passes its test. -/
theorem periodNodeOk_node2478 : periodNodeOk periodBounds77 2478 = true := by
  cega

/-- The node `a = 2479` passes its test. -/
theorem periodNodeOk_node2479 : periodNodeOk periodBounds77 2479 = true := by
  cega

/-- The node `a = 2480` passes its test. -/
theorem periodNodeOk_node2480 : periodNodeOk periodBounds77 2480 = true := by
  cega

/-- The node `a = 2481` passes its test. -/
theorem periodNodeOk_node2481 : periodNodeOk periodBounds77 2481 = true := by
  cega

/-- The node `a = 2482` passes its test. -/
theorem periodNodeOk_node2482 : periodNodeOk periodBounds77 2482 = true := by
  cega

/-- The node `a = 2483` passes its test. -/
theorem periodNodeOk_node2483 : periodNodeOk periodBounds77 2483 = true := by
  cega

/-- The node `a = 2484` passes its test. -/
theorem periodNodeOk_node2484 : periodNodeOk periodBounds77 2484 = true := by
  cega

/-- The node `a = 2485` passes its test. -/
theorem periodNodeOk_node2485 : periodNodeOk periodBounds77 2485 = true := by
  cega

/-- The node `a = 2486` passes its test. -/
theorem periodNodeOk_node2486 : periodNodeOk periodBounds77 2486 = true := by
  cega

/-- The node `a = 2487` passes its test. -/
theorem periodNodeOk_node2487 : periodNodeOk periodBounds77 2487 = true := by
  cega

/-- The node `a = 2488` passes its test. -/
theorem periodNodeOk_node2488 : periodNodeOk periodBounds77 2488 = true := by
  cega

/-- The node `a = 2489` passes its test. -/
theorem periodNodeOk_node2489 : periodNodeOk periodBounds77 2489 = true := by
  cega

/-- The node `a = 2490` passes its test. -/
theorem periodNodeOk_node2490 : periodNodeOk periodBounds77 2490 = true := by
  cega

/-- The node `a = 2491` passes its test. -/
theorem periodNodeOk_node2491 : periodNodeOk periodBounds77 2491 = true := by
  cega

/-- The node `a = 2492` passes its test. -/
theorem periodNodeOk_node2492 : periodNodeOk periodBounds77 2492 = true := by
  cega

/-- The node `a = 2493` passes its test. -/
theorem periodNodeOk_node2493 : periodNodeOk periodBounds77 2493 = true := by
  cega

/-- The node `a = 2494` passes its test. -/
theorem periodNodeOk_node2494 : periodNodeOk periodBounds77 2494 = true := by
  cega

/-- The node `a = 2495` passes its test. -/
theorem periodNodeOk_node2495 : periodNodeOk periodBounds77 2495 = true := by
  cega

/-- The nodes `2464 ≤ a ≤ 2495` pass their tests. -/
theorem periodNodeOk_block77 (a : ℕ) (h₁ : 2464 ≤ a) (h₂ : a < 2496) :
    periodNodeOk periodBounds77 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2464, periodNodeOk_node2465, periodNodeOk_node2466, periodNodeOk_node2467,
    periodNodeOk_node2468, periodNodeOk_node2469, periodNodeOk_node2470, periodNodeOk_node2471,
    periodNodeOk_node2472, periodNodeOk_node2473, periodNodeOk_node2474, periodNodeOk_node2475,
    periodNodeOk_node2476, periodNodeOk_node2477, periodNodeOk_node2478, periodNodeOk_node2479,
    periodNodeOk_node2480, periodNodeOk_node2481, periodNodeOk_node2482, periodNodeOk_node2483,
    periodNodeOk_node2484, periodNodeOk_node2485, periodNodeOk_node2486, periodNodeOk_node2487,
    periodNodeOk_node2488, periodNodeOk_node2489, periodNodeOk_node2490, periodNodeOk_node2491,
    periodNodeOk_node2492, periodNodeOk_node2493, periodNodeOk_node2494, periodNodeOk_node2495]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
