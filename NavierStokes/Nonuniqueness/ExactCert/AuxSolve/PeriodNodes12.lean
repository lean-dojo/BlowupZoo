/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes0
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 384 to 415 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `384 ≤ a ≤ 415`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `0` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds12`: the stored words of the 32 nodes.
* `periodNodeOk_node384` to `periodNodeOk_node415`: one node each.
* `periodNodeOk_block12`: the 32 nodes together.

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

/-- The stored words of the nodes `384` to `415`: four words of 64 bits a node, a node a line. -/
def periodBounds12 : List ℕ := [
  0x00085f885e250b0b, 0x00085f885e319ea3, 0x000000219e203e93, 0x000000002e7632d3,
  0x00084dc35f528508, 0x00084dc35f5f18a0, 0x000000220258df25, 0x000000002dbfb621,
  0x00083c09b11bbeaf, 0x00083c09b1285247, 0x0000002267f120ce, 0x000000002d0c6bd2,
  0x00082a64cbaf8ad4, 0x00082a64cbbc1e6c, 0x00000022ceebc0c4, 0x000000002c5c7860,
  0x000818dd152531e7, 0x000818dd1531c57f, 0x00000023374c0767, 0x000000002bb00225,
  0x0008077938f9e800, 0x0008077939067b98, 0x00000023a1166ff5, 0x000000002b07361d,
  0x0007f63ddb178a44, 0x0007f63ddb241ddc, 0x000000240c5113f8, 0x000000002a624b93,
  0x0007e52db56431fa, 0x0007e52db570c592, 0x000000247903c2b8, 0x0000000029c185d8,
  0x0007d44a17d23f89, 0x0007d44a17ded321, 0x00000024e737bf3a, 0x00000000292533b0,
  0x0007c393addea5fc, 0x0007c393adeb3994, 0x0000002556f7333a, 0x00000000288dac9b,
  0x0007b30b5da77c58, 0x0007b30b5db40ff0, 0x00000025c84c75ff, 0x0000000027fb4c98,
  0x0007a2b30f60556e, 0x0007a2b30f6ce906, 0x000000263b414fe1, 0x00000000276e6f4c,
  0x0007928e312f46d3, 0x0007928e313bda6b, 0x00000026afde6428, 0x0000000026e76ba9,
  0x000782a1da77c020, 0x000782a1da8453b8, 0x00000027262ae2a9, 0x0000000026669106,
  0x000772f4870f38c8, 0x000772f4871bcc60, 0x000000279e2c92d0, 0x0000000025ec2641,
  0x0007638d79ee8b8a, 0x0007638d79fb1f22, 0x0000002817e8362f, 0x0000000025786b26,
  0x00075473ea59a36d, 0x00075473ea663705, 0x0000002893622d58, 0x00000000250b9bc1,
  0x000745ae29d066f1, 0x000745ae29dcfa89, 0x00000029109f3b0c, 0x0000000024a5f4f8,
  0x00073740f214563f, 0x00073740f220e9d7, 0x000000298fa53b0a, 0x000000002447b953,
  0x0007292f0149e61a, 0x0007292f015679b2, 0x0000002a107ba44d, 0x0000000023f13505,
  0x00071b79190efca9, 0x00071b79191b9041, 0x0000002a932bb9ec, 0x0000000023a2c039,
  0x00070e1e60132135, 0x00070e1e601fb4cd, 0x0000002b17c05fc8, 0x00000000235cbf37,
  0x0007011d10bafa8f, 0x0007011d10c78e27, 0x0000002b9e459c53, 0x00000000231fa058,
  0x0006f4734ee373ba, 0x0006f4734ef00752, 0x0000002c26c7e33d, 0x0000000022ebd83c,
  0x0006e81ff66086c7, 0x0006e81ff66d1a5f, 0x0000002cb15350e8, 0x0000000022c1dd23,
  0x0006dc23354c0144, 0x0006dc23355894dc, 0x0000002d3df30221, 0x0000000022a2226d,
  0x0006d07ed08dbf2e, 0x0006d07ed09a52c6, 0x0000002dccb0ad85, 0x00000000228d1541,
  0x0006c53603e6ab85, 0x0006c53603f33f1d, 0x0000002e5d94958e, 0x0000000022831b14,
  0x0006ba4d04fee6c0, 0x0006ba4d050b7a58, 0x0000002ef0a5d6ef, 0x0000000022849264,
  0x0006afc8456c74a2, 0x0006afc84579083a, 0x0000002f85eb0281, 0x000000002291d579,
  0x0006a5ab9daff7fb, 0x0006a5ab9dbc8b93, 0x000000301d6ae146, 0x0000000022ab3ea5,
  0x00069bf98fb84db2, 0x00069bf98fc4e14a, 0x00000030b72d37c1, 0x0000000022d12d0a]

/-- The node `a = 384` passes its test. -/
theorem periodNodeOk_node384 : periodNodeOk periodBounds12 384 = true := by
  cega

/-- The node `a = 385` passes its test. -/
theorem periodNodeOk_node385 : periodNodeOk periodBounds12 385 = true := by
  cega

/-- The node `a = 386` passes its test. -/
theorem periodNodeOk_node386 : periodNodeOk periodBounds12 386 = true := by
  cega

/-- The node `a = 387` passes its test. -/
theorem periodNodeOk_node387 : periodNodeOk periodBounds12 387 = true := by
  cega

/-- The node `a = 388` passes its test. -/
theorem periodNodeOk_node388 : periodNodeOk periodBounds12 388 = true := by
  cega

/-- The node `a = 389` passes its test. -/
theorem periodNodeOk_node389 : periodNodeOk periodBounds12 389 = true := by
  cega

/-- The node `a = 390` passes its test. -/
theorem periodNodeOk_node390 : periodNodeOk periodBounds12 390 = true := by
  cega

/-- The node `a = 391` passes its test. -/
theorem periodNodeOk_node391 : periodNodeOk periodBounds12 391 = true := by
  cega

/-- The node `a = 392` passes its test. -/
theorem periodNodeOk_node392 : periodNodeOk periodBounds12 392 = true := by
  cega

/-- The node `a = 393` passes its test. -/
theorem periodNodeOk_node393 : periodNodeOk periodBounds12 393 = true := by
  cega

/-- The node `a = 394` passes its test. -/
theorem periodNodeOk_node394 : periodNodeOk periodBounds12 394 = true := by
  cega

/-- The node `a = 395` passes its test. -/
theorem periodNodeOk_node395 : periodNodeOk periodBounds12 395 = true := by
  cega

/-- The node `a = 396` passes its test. -/
theorem periodNodeOk_node396 : periodNodeOk periodBounds12 396 = true := by
  cega

/-- The node `a = 397` passes its test. -/
theorem periodNodeOk_node397 : periodNodeOk periodBounds12 397 = true := by
  cega

/-- The node `a = 398` passes its test. -/
theorem periodNodeOk_node398 : periodNodeOk periodBounds12 398 = true := by
  cega

/-- The node `a = 399` passes its test. -/
theorem periodNodeOk_node399 : periodNodeOk periodBounds12 399 = true := by
  cega

/-- The node `a = 400` passes its test. -/
theorem periodNodeOk_node400 : periodNodeOk periodBounds12 400 = true := by
  cega

/-- The node `a = 401` passes its test. -/
theorem periodNodeOk_node401 : periodNodeOk periodBounds12 401 = true := by
  cega

/-- The node `a = 402` passes its test. -/
theorem periodNodeOk_node402 : periodNodeOk periodBounds12 402 = true := by
  cega

/-- The node `a = 403` passes its test. -/
theorem periodNodeOk_node403 : periodNodeOk periodBounds12 403 = true := by
  cega

/-- The node `a = 404` passes its test. -/
theorem periodNodeOk_node404 : periodNodeOk periodBounds12 404 = true := by
  cega

/-- The node `a = 405` passes its test. -/
theorem periodNodeOk_node405 : periodNodeOk periodBounds12 405 = true := by
  cega

/-- The node `a = 406` passes its test. -/
theorem periodNodeOk_node406 : periodNodeOk periodBounds12 406 = true := by
  cega

/-- The node `a = 407` passes its test. -/
theorem periodNodeOk_node407 : periodNodeOk periodBounds12 407 = true := by
  cega

/-- The node `a = 408` passes its test. -/
theorem periodNodeOk_node408 : periodNodeOk periodBounds12 408 = true := by
  cega

/-- The node `a = 409` passes its test. -/
theorem periodNodeOk_node409 : periodNodeOk periodBounds12 409 = true := by
  cega

/-- The node `a = 410` passes its test. -/
theorem periodNodeOk_node410 : periodNodeOk periodBounds12 410 = true := by
  cega

/-- The node `a = 411` passes its test. -/
theorem periodNodeOk_node411 : periodNodeOk periodBounds12 411 = true := by
  cega

/-- The node `a = 412` passes its test. -/
theorem periodNodeOk_node412 : periodNodeOk periodBounds12 412 = true := by
  cega

/-- The node `a = 413` passes its test. -/
theorem periodNodeOk_node413 : periodNodeOk periodBounds12 413 = true := by
  cega

/-- The node `a = 414` passes its test. -/
theorem periodNodeOk_node414 : periodNodeOk periodBounds12 414 = true := by
  cega

/-- The node `a = 415` passes its test. -/
theorem periodNodeOk_node415 : periodNodeOk periodBounds12 415 = true := by
  cega

/-- The nodes `384 ≤ a ≤ 415` pass their tests. -/
theorem periodNodeOk_block12 (a : ℕ) (h₁ : 384 ≤ a) (h₂ : a < 416) :
    periodNodeOk periodBounds12 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node384, periodNodeOk_node385, periodNodeOk_node386, periodNodeOk_node387,
    periodNodeOk_node388, periodNodeOk_node389, periodNodeOk_node390, periodNodeOk_node391,
    periodNodeOk_node392, periodNodeOk_node393, periodNodeOk_node394, periodNodeOk_node395,
    periodNodeOk_node396, periodNodeOk_node397, periodNodeOk_node398, periodNodeOk_node399,
    periodNodeOk_node400, periodNodeOk_node401, periodNodeOk_node402, periodNodeOk_node403,
    periodNodeOk_node404, periodNodeOk_node405, periodNodeOk_node406, periodNodeOk_node407,
    periodNodeOk_node408, periodNodeOk_node409, periodNodeOk_node410, periodNodeOk_node411,
    periodNodeOk_node412, periodNodeOk_node413, periodNodeOk_node414, periodNodeOk_node415]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
