/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes159
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5472 to 5503 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5472 ≤ a ≤ 5503`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `159` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds171`: the stored words of the 32 nodes.
* `periodNodeOk_node5472` to `periodNodeOk_node5503`: one node each.
* `periodNodeOk_block171`: the 32 nodes together.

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

/-- The stored words of the nodes `5472` to `5503`: four words of 64 bits a node, a node a line. -/
def periodBounds171 : List ℕ := [
  0x00000147a9f9f0e7, 0x00000147aa06847f, 0x0000000040eccb7f, 0x00000000003ee379,
  0x000001460e5e5dd0, 0x000001460e6af168, 0x000000003fe81371, 0x00000000003ee36b,
  0x0000014473b06a67, 0x0000014473bcfdff, 0x000000003ee7940d, 0x00000000003ee35f,
  0x00000142d8eca9f5, 0x00000142d8f93d8d, 0x000000003deb3fff, 0x00000000003ee352,
  0x000001413d7d0666, 0x000001413d8999fe, 0x000000003cf30de2, 0x00000000003ee346,
  0x0000013fa157da29, 0x0000013fa1646dc1, 0x000000003bfef5ec, 0x00000000003ee33b,
  0x0000013e04ffffa4, 0x0000013e050c933c, 0x000000003b0eef6d, 0x00000000003ee331,
  0x0000013c6966703d, 0x0000013c697303d5, 0x000000003a22ee91, 0x00000000003ee327,
  0x0000013acfb4865f, 0x0000013acfc119f7, 0x00000000393ae2fb, 0x00000000003ee31e,
  0x00000139390aa864, 0x0000013939173bfc, 0x000000003856b76c, 0x00000000003ee316,
  0x00000137a6415482, 0x00000137a64de81a, 0x000000003776529e, 0x00000000003ee30e,
  0x0000013617b9f479, 0x0000013617c68811, 0x00000000369998ff, 0x00000000003ee306,
  0x000001348d49a36c, 0x000001348d563704, 0x0000000035c06f0d, 0x00000000003ee2fe,
  0x000001330642a1cf, 0x00000133064f3567, 0x0000000034eabba7, 0x00000000003ee2f5,
  0x00000131819a86d9, 0x0000013181a71a71, 0x00000000341869ef, 0x00000000003ee2ed,
  0x0000012ffe24c20f, 0x0000012ffe3155a7, 0x0000000033496a45, 0x00000000003ee2e4,
  0x0000012e7ad44e9b, 0x0000012e7ae0e233, 0x00000000327db228, 0x00000000003ee2dc,
  0x0000012cf6f5dc9e, 0x0000012cf7027036, 0x0000000031b53b0d, 0x00000000003ee2d4,
  0x0000012b72559c6b, 0x0000012b72623003, 0x0000000030f00074, 0x00000000003ee2cc,
  0x00000129ed48b26f, 0x00000129ed554607, 0x00000000302dfd98, 0x00000000003ee2c5,
  0x000001286898cffe, 0x0000012868a56396, 0x000000002f6f2b53, 0x00000000003ee2be,
  0x00000126e556e3df, 0x00000126e5637777, 0x000000002eb37e92, 0x00000000003ee2b9,
  0x00000125649ef0d7, 0x0000012564ab8470, 0x000000002dfae7ca, 0x00000000003ee2b3,
  0x00000123e759fbb9, 0x00000123e7668f51, 0x000000002d455365, 0x00000000003ee2ae,
  0x000001226e0b49ba, 0x000001226e17dd52, 0x000000002c92ab2c, 0x00000000003ee2a9,
  0x00000120f8b3d0d7, 0x00000120f8c0646f, 0x000000002be2d849, 0x00000000003ee2a3,
  0x0000011f86d21d82, 0x0000011f86deb11a, 0x000000002b35c56f, 0x00000000003ee29e,
  0x0000011e177ed215, 0x0000011e178b65ad, 0x000000002a8b60bb, 0x00000000003ee298,
  0x0000011ca99f82b7, 0x0000011ca9ac164f, 0x0000000029e39cd0, 0x00000000003ee293,
  0x0000011b3c2490c2, 0x0000011b3c31245a, 0x00000000293e710c, 0x00000000003ee28d,
  0x00000119ce442509, 0x00000119ce50b8a1, 0x00000000289bd8ba, 0x00000000003ee287,
  0x000001185fa5328e, 0x000001185fb1c626, 0x0000000027fbd178, 0x00000000003ee282]

/-- The node `a = 5472` passes its test. -/
theorem periodNodeOk_node5472 : periodNodeOk periodBounds171 5472 = true := by
  cega

/-- The node `a = 5473` passes its test. -/
theorem periodNodeOk_node5473 : periodNodeOk periodBounds171 5473 = true := by
  cega

/-- The node `a = 5474` passes its test. -/
theorem periodNodeOk_node5474 : periodNodeOk periodBounds171 5474 = true := by
  cega

/-- The node `a = 5475` passes its test. -/
theorem periodNodeOk_node5475 : periodNodeOk periodBounds171 5475 = true := by
  cega

/-- The node `a = 5476` passes its test. -/
theorem periodNodeOk_node5476 : periodNodeOk periodBounds171 5476 = true := by
  cega

/-- The node `a = 5477` passes its test. -/
theorem periodNodeOk_node5477 : periodNodeOk periodBounds171 5477 = true := by
  cega

/-- The node `a = 5478` passes its test. -/
theorem periodNodeOk_node5478 : periodNodeOk periodBounds171 5478 = true := by
  cega

/-- The node `a = 5479` passes its test. -/
theorem periodNodeOk_node5479 : periodNodeOk periodBounds171 5479 = true := by
  cega

/-- The node `a = 5480` passes its test. -/
theorem periodNodeOk_node5480 : periodNodeOk periodBounds171 5480 = true := by
  cega

/-- The node `a = 5481` passes its test. -/
theorem periodNodeOk_node5481 : periodNodeOk periodBounds171 5481 = true := by
  cega

/-- The node `a = 5482` passes its test. -/
theorem periodNodeOk_node5482 : periodNodeOk periodBounds171 5482 = true := by
  cega

/-- The node `a = 5483` passes its test. -/
theorem periodNodeOk_node5483 : periodNodeOk periodBounds171 5483 = true := by
  cega

/-- The node `a = 5484` passes its test. -/
theorem periodNodeOk_node5484 : periodNodeOk periodBounds171 5484 = true := by
  cega

/-- The node `a = 5485` passes its test. -/
theorem periodNodeOk_node5485 : periodNodeOk periodBounds171 5485 = true := by
  cega

/-- The node `a = 5486` passes its test. -/
theorem periodNodeOk_node5486 : periodNodeOk periodBounds171 5486 = true := by
  cega

/-- The node `a = 5487` passes its test. -/
theorem periodNodeOk_node5487 : periodNodeOk periodBounds171 5487 = true := by
  cega

/-- The node `a = 5488` passes its test. -/
theorem periodNodeOk_node5488 : periodNodeOk periodBounds171 5488 = true := by
  cega

/-- The node `a = 5489` passes its test. -/
theorem periodNodeOk_node5489 : periodNodeOk periodBounds171 5489 = true := by
  cega

/-- The node `a = 5490` passes its test. -/
theorem periodNodeOk_node5490 : periodNodeOk periodBounds171 5490 = true := by
  cega

/-- The node `a = 5491` passes its test. -/
theorem periodNodeOk_node5491 : periodNodeOk periodBounds171 5491 = true := by
  cega

/-- The node `a = 5492` passes its test. -/
theorem periodNodeOk_node5492 : periodNodeOk periodBounds171 5492 = true := by
  cega

/-- The node `a = 5493` passes its test. -/
theorem periodNodeOk_node5493 : periodNodeOk periodBounds171 5493 = true := by
  cega

/-- The node `a = 5494` passes its test. -/
theorem periodNodeOk_node5494 : periodNodeOk periodBounds171 5494 = true := by
  cega

/-- The node `a = 5495` passes its test. -/
theorem periodNodeOk_node5495 : periodNodeOk periodBounds171 5495 = true := by
  cega

/-- The node `a = 5496` passes its test. -/
theorem periodNodeOk_node5496 : periodNodeOk periodBounds171 5496 = true := by
  cega

/-- The node `a = 5497` passes its test. -/
theorem periodNodeOk_node5497 : periodNodeOk periodBounds171 5497 = true := by
  cega

/-- The node `a = 5498` passes its test. -/
theorem periodNodeOk_node5498 : periodNodeOk periodBounds171 5498 = true := by
  cega

/-- The node `a = 5499` passes its test. -/
theorem periodNodeOk_node5499 : periodNodeOk periodBounds171 5499 = true := by
  cega

/-- The node `a = 5500` passes its test. -/
theorem periodNodeOk_node5500 : periodNodeOk periodBounds171 5500 = true := by
  cega

/-- The node `a = 5501` passes its test. -/
theorem periodNodeOk_node5501 : periodNodeOk periodBounds171 5501 = true := by
  cega

/-- The node `a = 5502` passes its test. -/
theorem periodNodeOk_node5502 : periodNodeOk periodBounds171 5502 = true := by
  cega

/-- The node `a = 5503` passes its test. -/
theorem periodNodeOk_node5503 : periodNodeOk periodBounds171 5503 = true := by
  cega

/-- The nodes `5472 ≤ a ≤ 5503` pass their tests. -/
theorem periodNodeOk_block171 (a : ℕ) (h₁ : 5472 ≤ a) (h₂ : a < 5504) :
    periodNodeOk periodBounds171 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5472, periodNodeOk_node5473, periodNodeOk_node5474, periodNodeOk_node5475,
    periodNodeOk_node5476, periodNodeOk_node5477, periodNodeOk_node5478, periodNodeOk_node5479,
    periodNodeOk_node5480, periodNodeOk_node5481, periodNodeOk_node5482, periodNodeOk_node5483,
    periodNodeOk_node5484, periodNodeOk_node5485, periodNodeOk_node5486, periodNodeOk_node5487,
    periodNodeOk_node5488, periodNodeOk_node5489, periodNodeOk_node5490, periodNodeOk_node5491,
    periodNodeOk_node5492, periodNodeOk_node5493, periodNodeOk_node5494, periodNodeOk_node5495,
    periodNodeOk_node5496, periodNodeOk_node5497, periodNodeOk_node5498, periodNodeOk_node5499,
    periodNodeOk_node5500, periodNodeOk_node5501, periodNodeOk_node5502, periodNodeOk_node5503]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
