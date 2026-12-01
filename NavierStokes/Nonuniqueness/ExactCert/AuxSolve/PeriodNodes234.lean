/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes222
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7488 to 7519 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7488 ≤ a ≤ 7519`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `222` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds234`: the stored words of the 32 nodes.
* `periodNodeOk_node7488` to `periodNodeOk_node7519`: one node each.
* `periodNodeOk_block234`: the 32 nodes together.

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

/-- The stored words of the nodes `7488` to `7519`: four words of 64 bits a node, a node a line. -/
def periodBounds234 : List ℕ := [
  0x000354b40c942349, 0x000354b40ca0b6e1, 0x0000012d85676434, 0x00000007ef5d7146,
  0x000357b2b15105ce, 0x000357b2b15d9966, 0x000001266328c658, 0x00000007b84bded9,
  0x00035ab57845ee84, 0x00035ab57852821d, 0x0000011f6cb702e0, 0x0000000782926f67,
  0x00035dbc852dcabe, 0x00035dbc853a5e56, 0x00000118a10085a5, 0x000000074e292626,
  0x000360c79c3ba286, 0x000360c79c48361e, 0x00000111fefb5c2b, 0x000000071b082b72,
  0x000363d61d6ea051, 0x000363d61d7b33e9, 0x0000010b85a5919b, 0x00000006e927cc8a,
  0x000366e71752d861, 0x000366e7175f6bf9, 0x0000010534054a0f, 0x00000006b8807e15,
  0x000369f96d01fb2d, 0x000369f96d0e8ec5, 0x000000ff09288d74, 0x00000006890ae07f,
  0x00036d0c06e7fad0, 0x00036d0c06f48e68, 0x000000f90424c40d, 0x000000065abfc4f7,
  0x0003701e034bf9b3, 0x0003701e03588d4b, 0x000000f32415f817, 0x000000062d9831a3,
  0x0003732edb893720, 0x0003732edb95cab8, 0x000000ed681dfc9e, 0x00000006018d63d9,
  0x0003763e75632eec, 0x0003763e756fc284, 0x000000e7cf639f44, 0x00000005d698cfaa,
  0x0003794d1c75cb3c, 0x0003794d1c825ed4, 0x000000e2591207ec, 0x00000005acb41c98,
  0x00037c5b6557d83b, 0x00037c5b65646bd3, 0x000000dd04585f0f, 0x0000000583d91ffb,
  0x00037f6a0132c44d, 0x00037f6a013f57e5, 0x000000d7d069c414, 0x000000055c01d626,
  0x000382798c0b30a0, 0x000382798c17c438, 0x000000d2bc7d8bcc, 0x0000000535285b88,
  0x0003858a60ef71a5, 0x0003858a60fc053d, 0x000000cdc7cfb005, 0x000000050f46e71b,
  0x0003889c7da332f6, 0x0003889c7dafc68e, 0x000000c8f1a14f2e, 0x00000004ea57c718,
  0x00038baf7bb1694e, 0x00038baf7bbdfce6, 0x000000c439391866, 0x00000004c655606a,
  0x00038ec29ff9cc6e, 0x00038ec2a0066006, 0x000000bf9de38567, 0x00000004a33a30c7,
  0x000391d4fcdfdc03, 0x000391d4fcec6f9b, 0x000000bb1ef2cf50, 0x000000048100d2ba,
  0x000394e59f33a28d, 0x000394e59f403625, 0x000000b6bbbe9ae8, 0x000000045fa4027f,
  0x000397f3bb9280e7, 0x000397f3bb9f147f, 0x000000b273a368d9, 0x000000043f1ea27d,
  0x00039afed1e43914, 0x00039afed1f0ccac, 0x000000ae4601e363, 0x000000041f6bbe20,
  0x00039e06bedd492b, 0x00039e06bee9dcc3, 0x000000aa323e2a4a, 0x0000000400868a56,
  0x0003a10bb7a43811, 0x0003a10bb7b0cba9, 0x000000a637bf3dc9, 0x00000003e26a6365,
  0x0003a40e30e02a9b, 0x0003a40e30ecbe33, 0x000000a255eea237, 0x00000003c512c878,
  0x0003a70eb745f5b7, 0x0003a70eb752894f, 0x0000009e8c384990, 0x00000003a87b55b5,
  0x0003aa0dc2f3339b, 0x0003aa0dc2ffc733, 0x0000009ada0ac0ec, 0x000000038c9fbe03,
  0x0003ad0b8fcaeda3, 0x0003ad0b8fd7813b, 0x000000973ed79163, 0x00000003717bc5c3,
  0x0003b00803820af5, 0x0003b008038e9e8d, 0x00000093ba13b944, 0x00000003570b3f67,
  0x0003b302a6a67277, 0x0003b302a6b3060f, 0x000000904b381dd1, 0x000000033d4a0a92]

/-- The node `a = 7488` passes its test. -/
theorem periodNodeOk_node7488 : periodNodeOk periodBounds234 7488 = true := by
  cega

/-- The node `a = 7489` passes its test. -/
theorem periodNodeOk_node7489 : periodNodeOk periodBounds234 7489 = true := by
  cega

/-- The node `a = 7490` passes its test. -/
theorem periodNodeOk_node7490 : periodNodeOk periodBounds234 7490 = true := by
  cega

/-- The node `a = 7491` passes its test. -/
theorem periodNodeOk_node7491 : periodNodeOk periodBounds234 7491 = true := by
  cega

/-- The node `a = 7492` passes its test. -/
theorem periodNodeOk_node7492 : periodNodeOk periodBounds234 7492 = true := by
  cega

/-- The node `a = 7493` passes its test. -/
theorem periodNodeOk_node7493 : periodNodeOk periodBounds234 7493 = true := by
  cega

/-- The node `a = 7494` passes its test. -/
theorem periodNodeOk_node7494 : periodNodeOk periodBounds234 7494 = true := by
  cega

/-- The node `a = 7495` passes its test. -/
theorem periodNodeOk_node7495 : periodNodeOk periodBounds234 7495 = true := by
  cega

/-- The node `a = 7496` passes its test. -/
theorem periodNodeOk_node7496 : periodNodeOk periodBounds234 7496 = true := by
  cega

/-- The node `a = 7497` passes its test. -/
theorem periodNodeOk_node7497 : periodNodeOk periodBounds234 7497 = true := by
  cega

/-- The node `a = 7498` passes its test. -/
theorem periodNodeOk_node7498 : periodNodeOk periodBounds234 7498 = true := by
  cega

/-- The node `a = 7499` passes its test. -/
theorem periodNodeOk_node7499 : periodNodeOk periodBounds234 7499 = true := by
  cega

/-- The node `a = 7500` passes its test. -/
theorem periodNodeOk_node7500 : periodNodeOk periodBounds234 7500 = true := by
  cega

/-- The node `a = 7501` passes its test. -/
theorem periodNodeOk_node7501 : periodNodeOk periodBounds234 7501 = true := by
  cega

/-- The node `a = 7502` passes its test. -/
theorem periodNodeOk_node7502 : periodNodeOk periodBounds234 7502 = true := by
  cega

/-- The node `a = 7503` passes its test. -/
theorem periodNodeOk_node7503 : periodNodeOk periodBounds234 7503 = true := by
  cega

/-- The node `a = 7504` passes its test. -/
theorem periodNodeOk_node7504 : periodNodeOk periodBounds234 7504 = true := by
  cega

/-- The node `a = 7505` passes its test. -/
theorem periodNodeOk_node7505 : periodNodeOk periodBounds234 7505 = true := by
  cega

/-- The node `a = 7506` passes its test. -/
theorem periodNodeOk_node7506 : periodNodeOk periodBounds234 7506 = true := by
  cega

/-- The node `a = 7507` passes its test. -/
theorem periodNodeOk_node7507 : periodNodeOk periodBounds234 7507 = true := by
  cega

/-- The node `a = 7508` passes its test. -/
theorem periodNodeOk_node7508 : periodNodeOk periodBounds234 7508 = true := by
  cega

/-- The node `a = 7509` passes its test. -/
theorem periodNodeOk_node7509 : periodNodeOk periodBounds234 7509 = true := by
  cega

/-- The node `a = 7510` passes its test. -/
theorem periodNodeOk_node7510 : periodNodeOk periodBounds234 7510 = true := by
  cega

/-- The node `a = 7511` passes its test. -/
theorem periodNodeOk_node7511 : periodNodeOk periodBounds234 7511 = true := by
  cega

/-- The node `a = 7512` passes its test. -/
theorem periodNodeOk_node7512 : periodNodeOk periodBounds234 7512 = true := by
  cega

/-- The node `a = 7513` passes its test. -/
theorem periodNodeOk_node7513 : periodNodeOk periodBounds234 7513 = true := by
  cega

/-- The node `a = 7514` passes its test. -/
theorem periodNodeOk_node7514 : periodNodeOk periodBounds234 7514 = true := by
  cega

/-- The node `a = 7515` passes its test. -/
theorem periodNodeOk_node7515 : periodNodeOk periodBounds234 7515 = true := by
  cega

/-- The node `a = 7516` passes its test. -/
theorem periodNodeOk_node7516 : periodNodeOk periodBounds234 7516 = true := by
  cega

/-- The node `a = 7517` passes its test. -/
theorem periodNodeOk_node7517 : periodNodeOk periodBounds234 7517 = true := by
  cega

/-- The node `a = 7518` passes its test. -/
theorem periodNodeOk_node7518 : periodNodeOk periodBounds234 7518 = true := by
  cega

/-- The node `a = 7519` passes its test. -/
theorem periodNodeOk_node7519 : periodNodeOk periodBounds234 7519 = true := by
  cega

/-- The nodes `7488 ≤ a ≤ 7519` pass their tests. -/
theorem periodNodeOk_block234 (a : ℕ) (h₁ : 7488 ≤ a) (h₂ : a < 7520) :
    periodNodeOk periodBounds234 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7488, periodNodeOk_node7489, periodNodeOk_node7490, periodNodeOk_node7491,
    periodNodeOk_node7492, periodNodeOk_node7493, periodNodeOk_node7494, periodNodeOk_node7495,
    periodNodeOk_node7496, periodNodeOk_node7497, periodNodeOk_node7498, periodNodeOk_node7499,
    periodNodeOk_node7500, periodNodeOk_node7501, periodNodeOk_node7502, periodNodeOk_node7503,
    periodNodeOk_node7504, periodNodeOk_node7505, periodNodeOk_node7506, periodNodeOk_node7507,
    periodNodeOk_node7508, periodNodeOk_node7509, periodNodeOk_node7510, periodNodeOk_node7511,
    periodNodeOk_node7512, periodNodeOk_node7513, periodNodeOk_node7514, periodNodeOk_node7515,
    periodNodeOk_node7516, periodNodeOk_node7517, periodNodeOk_node7518, periodNodeOk_node7519]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
