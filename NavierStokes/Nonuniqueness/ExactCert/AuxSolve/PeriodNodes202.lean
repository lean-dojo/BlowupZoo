/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes190
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6464 to 6495 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6464 ≤ a ≤ 6495`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `190` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds202`: the stored words of the 32 nodes.
* `periodNodeOk_node6464` to `periodNodeOk_node6495`: one node each.
* `periodNodeOk_block202`: the 32 nodes together.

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

/-- The stored words of the nodes `6464` to `6495`: four words of 64 bits a node, a node a line. -/
def periodBounds202 : List ℕ := [
  0x000000fcc73c275e, 0x000000fcc748baf6, 0x000000000b6e9681, 0x00000000003ee1fd,
  0x00000100c85616d1, 0x00000100c862aa69, 0x000000000b9cc4a0, 0x00000000003ee1fd,
  0x00000104d69b2e6d, 0x00000104d6a7c205, 0x000000000bcbab87, 0x00000000003ee1fe,
  0x00000108f07b0650, 0x00000108f08799e8, 0x000000000bfb491d, 0x00000000003ee1fe,
  0x0000010d14ffa22c, 0x0000010d150c35c4, 0x000000000c2b9b08, 0x00000000003ee1ff,
  0x0000011144128096, 0x00000111441f142e, 0x000000000c5c9fce, 0x00000000003ee1ff,
  0x000001157e91d3e8, 0x000001157e9e6780, 0x000000000c8e57ca, 0x00000000003ee200,
  0x00000119c62ffe50, 0x00000119c63c91e8, 0x000000000cc0c5c1, 0x00000000003ee200,
  0x0000011e1d23538d, 0x0000011e1d2fe725, 0x000000000cf3eef7, 0x00000000003ee200,
  0x0000012285b6e7da, 0x0000012285c37b72, 0x000000000d27dab2, 0x00000000003ee201,
  0x0000012701d460d0, 0x0000012701e0f468, 0x000000000d5c9152, 0x00000000003ee201,
  0x0000012b92a0b7c1, 0x0000012b92ad4b59, 0x000000000d921b27, 0x00000000003ee201,
  0x0000013038423619, 0x00000130384ec9b1, 0x000000000dc87f47, 0x00000000003ee202,
  0x00000134f1dd6a31, 0x00000134f1e9fdc9, 0x000000000dffc2ae, 0x00000000003ee202,
  0x00000139bdcb2159, 0x00000139bdd7b4f1, 0x000000000e37e7cf, 0x00000000003ee203,
  0x0000013e99fcfdd7, 0x0000013e9a09916f, 0x000000000e70eeb8, 0x00000000003ee204,
  0x00000143847ba899, 0x0000014384883c31, 0x000000000eaad5c3, 0x00000000003ee204,
  0x000001487be34ba5, 0x000001487befdf3d, 0x000000000ee59aa7, 0x00000000003ee205,
  0x0000014d7fc2926a, 0x0000014d7fcf2602, 0x000000000f213bbd, 0x00000000003ee206,
  0x0000015290c63e46, 0x0000015290d2d1de, 0x000000000f5db926, 0x00000000003ee206,
  0x00000157b0a656f5, 0x00000157b0b2ea8d, 0x000000000f9b158e, 0x00000000003ee207,
  0x0000015ce1d7bb03, 0x0000015ce1e44e9b, 0x000000000fd95674, 0x00000000003ee208,
  0x00000162271234f9, 0x00000162271ec891, 0x00000000101883c6, 0x00000000003ee208,
  0x0000016782c530b7, 0x0000016782d1c450, 0x000000001058a702, 0x00000000003ee209,
  0x0000016cf6997ac1, 0x0000016cf6a60e59, 0x000000001099c9f4, 0x00000000003ee209,
  0x00000172831c2609, 0x000001728328b9a1, 0x0000000010dbf56e, 0x00000000003ee20a,
  0x0000017827a643a5, 0x0000017827b2d73d, 0x00000000111f3025, 0x00000000003ee20b,
  0x0000017de2883b72, 0x0000017de294cf0a, 0x0000000011637e18, 0x00000000003ee20b,
  0x00000183b170ec75, 0x00000183b17d800d, 0x0000000011a8e086, 0x00000000003ee20c,
  0x0000018991fb588c, 0x000001899207ec24, 0x0000000011ef5683, 0x00000000003ee20d,
  0x0000018f8244757e, 0x0000018f82510916, 0x000000001236de1a, 0x00000000003ee20f,
  0x000001958168079b, 0x0000019581749b33, 0x00000000127f75a3, 0x00000000003ee210]

/-- The node `a = 6464` passes its test. -/
theorem periodNodeOk_node6464 : periodNodeOk periodBounds202 6464 = true := by
  cega

/-- The node `a = 6465` passes its test. -/
theorem periodNodeOk_node6465 : periodNodeOk periodBounds202 6465 = true := by
  cega

/-- The node `a = 6466` passes its test. -/
theorem periodNodeOk_node6466 : periodNodeOk periodBounds202 6466 = true := by
  cega

/-- The node `a = 6467` passes its test. -/
theorem periodNodeOk_node6467 : periodNodeOk periodBounds202 6467 = true := by
  cega

/-- The node `a = 6468` passes its test. -/
theorem periodNodeOk_node6468 : periodNodeOk periodBounds202 6468 = true := by
  cega

/-- The node `a = 6469` passes its test. -/
theorem periodNodeOk_node6469 : periodNodeOk periodBounds202 6469 = true := by
  cega

/-- The node `a = 6470` passes its test. -/
theorem periodNodeOk_node6470 : periodNodeOk periodBounds202 6470 = true := by
  cega

/-- The node `a = 6471` passes its test. -/
theorem periodNodeOk_node6471 : periodNodeOk periodBounds202 6471 = true := by
  cega

/-- The node `a = 6472` passes its test. -/
theorem periodNodeOk_node6472 : periodNodeOk periodBounds202 6472 = true := by
  cega

/-- The node `a = 6473` passes its test. -/
theorem periodNodeOk_node6473 : periodNodeOk periodBounds202 6473 = true := by
  cega

/-- The node `a = 6474` passes its test. -/
theorem periodNodeOk_node6474 : periodNodeOk periodBounds202 6474 = true := by
  cega

/-- The node `a = 6475` passes its test. -/
theorem periodNodeOk_node6475 : periodNodeOk periodBounds202 6475 = true := by
  cega

/-- The node `a = 6476` passes its test. -/
theorem periodNodeOk_node6476 : periodNodeOk periodBounds202 6476 = true := by
  cega

/-- The node `a = 6477` passes its test. -/
theorem periodNodeOk_node6477 : periodNodeOk periodBounds202 6477 = true := by
  cega

/-- The node `a = 6478` passes its test. -/
theorem periodNodeOk_node6478 : periodNodeOk periodBounds202 6478 = true := by
  cega

/-- The node `a = 6479` passes its test. -/
theorem periodNodeOk_node6479 : periodNodeOk periodBounds202 6479 = true := by
  cega

/-- The node `a = 6480` passes its test. -/
theorem periodNodeOk_node6480 : periodNodeOk periodBounds202 6480 = true := by
  cega

/-- The node `a = 6481` passes its test. -/
theorem periodNodeOk_node6481 : periodNodeOk periodBounds202 6481 = true := by
  cega

/-- The node `a = 6482` passes its test. -/
theorem periodNodeOk_node6482 : periodNodeOk periodBounds202 6482 = true := by
  cega

/-- The node `a = 6483` passes its test. -/
theorem periodNodeOk_node6483 : periodNodeOk periodBounds202 6483 = true := by
  cega

/-- The node `a = 6484` passes its test. -/
theorem periodNodeOk_node6484 : periodNodeOk periodBounds202 6484 = true := by
  cega

/-- The node `a = 6485` passes its test. -/
theorem periodNodeOk_node6485 : periodNodeOk periodBounds202 6485 = true := by
  cega

/-- The node `a = 6486` passes its test. -/
theorem periodNodeOk_node6486 : periodNodeOk periodBounds202 6486 = true := by
  cega

/-- The node `a = 6487` passes its test. -/
theorem periodNodeOk_node6487 : periodNodeOk periodBounds202 6487 = true := by
  cega

/-- The node `a = 6488` passes its test. -/
theorem periodNodeOk_node6488 : periodNodeOk periodBounds202 6488 = true := by
  cega

/-- The node `a = 6489` passes its test. -/
theorem periodNodeOk_node6489 : periodNodeOk periodBounds202 6489 = true := by
  cega

/-- The node `a = 6490` passes its test. -/
theorem periodNodeOk_node6490 : periodNodeOk periodBounds202 6490 = true := by
  cega

/-- The node `a = 6491` passes its test. -/
theorem periodNodeOk_node6491 : periodNodeOk periodBounds202 6491 = true := by
  cega

/-- The node `a = 6492` passes its test. -/
theorem periodNodeOk_node6492 : periodNodeOk periodBounds202 6492 = true := by
  cega

/-- The node `a = 6493` passes its test. -/
theorem periodNodeOk_node6493 : periodNodeOk periodBounds202 6493 = true := by
  cega

/-- The node `a = 6494` passes its test. -/
theorem periodNodeOk_node6494 : periodNodeOk periodBounds202 6494 = true := by
  cega

/-- The node `a = 6495` passes its test. -/
theorem periodNodeOk_node6495 : periodNodeOk periodBounds202 6495 = true := by
  cega

/-- The nodes `6464 ≤ a ≤ 6495` pass their tests. -/
theorem periodNodeOk_block202 (a : ℕ) (h₁ : 6464 ≤ a) (h₂ : a < 6496) :
    periodNodeOk periodBounds202 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6464, periodNodeOk_node6465, periodNodeOk_node6466, periodNodeOk_node6467,
    periodNodeOk_node6468, periodNodeOk_node6469, periodNodeOk_node6470, periodNodeOk_node6471,
    periodNodeOk_node6472, periodNodeOk_node6473, periodNodeOk_node6474, periodNodeOk_node6475,
    periodNodeOk_node6476, periodNodeOk_node6477, periodNodeOk_node6478, periodNodeOk_node6479,
    periodNodeOk_node6480, periodNodeOk_node6481, periodNodeOk_node6482, periodNodeOk_node6483,
    periodNodeOk_node6484, periodNodeOk_node6485, periodNodeOk_node6486, periodNodeOk_node6487,
    periodNodeOk_node6488, periodNodeOk_node6489, periodNodeOk_node6490, periodNodeOk_node6491,
    periodNodeOk_node6492, periodNodeOk_node6493, periodNodeOk_node6494, periodNodeOk_node6495]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
