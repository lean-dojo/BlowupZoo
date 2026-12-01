/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes129
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4512 to 4543 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4512 ≤ a ≤ 4543`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `129` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds141`: the stored words of the 32 nodes.
* `periodNodeOk_node4512` to `periodNodeOk_node4543`: one node each.
* `periodNodeOk_block141`: the 32 nodes together.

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

/-- The stored words of the nodes `4512` to `4543`: four words of 64 bits a node, a node a line. -/
def periodBounds141 : List ℕ := [
  0x0013185ab999c632, 0x0013185ab9a659ca, 0x0000006147ba4a6b, 0x00000001e2494614,
  0x001308db3866feb8, 0x001308db38739250, 0x0000006386b62648, 0x00000001f2884baa,
  0x0012f947af3086ac, 0x0012f947af3d1a44, 0x00000065d46b7418, 0x00000002033d6636,
  0x0012e99d88ab696a, 0x0012e99d88b7fd03, 0x000000683131a10b, 0x00000002146b6fbb,
  0x0012d9da633a31c1, 0x0012d9da6346c559, 0x0000006a9d62faba, 0x0000000226155666,
  0x0012c9fcdcfb78ba, 0x0012c9fcdd080c52, 0x0000006d195cf911, 0x00000002383e17e8,
  0x0012ba0526a899df, 0x0012ba0526b52d77, 0x0000006fa5804fee, 0x000000024ae8bd03,
  0x0012a9f53d44f143, 0x0012a9f53d5184db, 0x000000724230c6d1, 0x000000025e185662,
  0x001299d0beab50d5, 0x001299d0beb7e46d, 0x00000074efd4e1ad, 0x0000000271cffb74,
  0x0012899c6391593f, 0x0012899c639decd7, 0x00000077aed570a0, 0x000000028612cbb7,
  0x0012795d3d7ae28f, 0x0012795d3d877627, 0x0000007a7f9d2231, 0x000000029ae3f248,
  0x00126917e3dab0d7, 0x00126917e3e7446f, 0x0000007d629833eb, 0x00000002b046ab01,
  0x001258cfbe8c18cd, 0x001258cfbe98ac65, 0x00000080583456cd, 0x00000002c63e482c,
  0x00124886948ba02d, 0x00124886949833c5, 0x0000008360e0d25f, 0x00000002dcce37a7,
  0x0012383c76426cfb, 0x0012383c764f0093, 0x000000867d0ee38e, 0x00000002f3fa0664,
  0x001227f006726477, 0x001227f0067ef80f, 0x00000089ad324761, 0x000000030bc561a2,
  0x0012179f104504b3, 0x0012179f1051984b, 0x0000008cf1c1d7fd, 0x00000003243415b1,
  0x0012074748866d47, 0x00120747489300df, 0x000000904b381dd1, 0x000000033d4a0a92,
  0x0011f6e70f2307fe, 0x0011f6e70f2f9b96, 0x00000093ba13b944, 0x00000003570b3f67,
  0x0011e67e0672d46f, 0x0011e67e067f6807, 0x000000973ed79163, 0x00000003717bc5c3,
  0x0011d60d5f9ea824, 0x0011d60d5fab3bbc, 0x0000009ada0ac0ec, 0x000000038c9fbe03,
  0x0011c597cc5142d3, 0x0011c597cc5dd66b, 0x0000009e8c384990, 0x00000003a87b55b5,
  0x0011b5211a20e56e, 0x0011b5211a2d7906, 0x000000a255eea237, 0x00000003c512c878,
  0x0011a4ad8f14ce84, 0x0011a4ad8f21621c, 0x000000a637bf3dc9, 0x00000003e26a6365,
  0x001194412c184875, 0x001194412c24dc0d, 0x000000aa323e2a4a, 0x0000000400868a56,
  0x001183deff2f73b6, 0x001183deff3c074e, 0x000000ae4601e363, 0x000000041f6bbe20,
  0x00117388aafbabd4, 0x00117388ab083f6c, 0x000000b273a368d9, 0x000000043f1ea27d,
  0x0011633e3ccb9b0a, 0x0011633e3cd82ea2, 0x000000b6bbbe9ae8, 0x000000045fa4027f,
  0x001152fe58fec635, 0x001152fe590b59cd, 0x000000bb1ef2cf50, 0x000000048100d2ba,
  0x001142c6b2c5bce9, 0x001142c6b2d25081, 0x000000bf9de38567, 0x00000004a33a30c7,
  0x00113294b435c674, 0x00113294b4425a0c, 0x000000c439391866, 0x00000004c655606a,
  0x001122663196a934, 0x0011226631a33ccc, 0x000000c8f1a14f2e, 0x00000004ea57c718]

/-- The node `a = 4512` passes its test. -/
theorem periodNodeOk_node4512 : periodNodeOk periodBounds141 4512 = true := by
  cega

/-- The node `a = 4513` passes its test. -/
theorem periodNodeOk_node4513 : periodNodeOk periodBounds141 4513 = true := by
  cega

/-- The node `a = 4514` passes its test. -/
theorem periodNodeOk_node4514 : periodNodeOk periodBounds141 4514 = true := by
  cega

/-- The node `a = 4515` passes its test. -/
theorem periodNodeOk_node4515 : periodNodeOk periodBounds141 4515 = true := by
  cega

/-- The node `a = 4516` passes its test. -/
theorem periodNodeOk_node4516 : periodNodeOk periodBounds141 4516 = true := by
  cega

/-- The node `a = 4517` passes its test. -/
theorem periodNodeOk_node4517 : periodNodeOk periodBounds141 4517 = true := by
  cega

/-- The node `a = 4518` passes its test. -/
theorem periodNodeOk_node4518 : periodNodeOk periodBounds141 4518 = true := by
  cega

/-- The node `a = 4519` passes its test. -/
theorem periodNodeOk_node4519 : periodNodeOk periodBounds141 4519 = true := by
  cega

/-- The node `a = 4520` passes its test. -/
theorem periodNodeOk_node4520 : periodNodeOk periodBounds141 4520 = true := by
  cega

/-- The node `a = 4521` passes its test. -/
theorem periodNodeOk_node4521 : periodNodeOk periodBounds141 4521 = true := by
  cega

/-- The node `a = 4522` passes its test. -/
theorem periodNodeOk_node4522 : periodNodeOk periodBounds141 4522 = true := by
  cega

/-- The node `a = 4523` passes its test. -/
theorem periodNodeOk_node4523 : periodNodeOk periodBounds141 4523 = true := by
  cega

/-- The node `a = 4524` passes its test. -/
theorem periodNodeOk_node4524 : periodNodeOk periodBounds141 4524 = true := by
  cega

/-- The node `a = 4525` passes its test. -/
theorem periodNodeOk_node4525 : periodNodeOk periodBounds141 4525 = true := by
  cega

/-- The node `a = 4526` passes its test. -/
theorem periodNodeOk_node4526 : periodNodeOk periodBounds141 4526 = true := by
  cega

/-- The node `a = 4527` passes its test. -/
theorem periodNodeOk_node4527 : periodNodeOk periodBounds141 4527 = true := by
  cega

/-- The node `a = 4528` passes its test. -/
theorem periodNodeOk_node4528 : periodNodeOk periodBounds141 4528 = true := by
  cega

/-- The node `a = 4529` passes its test. -/
theorem periodNodeOk_node4529 : periodNodeOk periodBounds141 4529 = true := by
  cega

/-- The node `a = 4530` passes its test. -/
theorem periodNodeOk_node4530 : periodNodeOk periodBounds141 4530 = true := by
  cega

/-- The node `a = 4531` passes its test. -/
theorem periodNodeOk_node4531 : periodNodeOk periodBounds141 4531 = true := by
  cega

/-- The node `a = 4532` passes its test. -/
theorem periodNodeOk_node4532 : periodNodeOk periodBounds141 4532 = true := by
  cega

/-- The node `a = 4533` passes its test. -/
theorem periodNodeOk_node4533 : periodNodeOk periodBounds141 4533 = true := by
  cega

/-- The node `a = 4534` passes its test. -/
theorem periodNodeOk_node4534 : periodNodeOk periodBounds141 4534 = true := by
  cega

/-- The node `a = 4535` passes its test. -/
theorem periodNodeOk_node4535 : periodNodeOk periodBounds141 4535 = true := by
  cega

/-- The node `a = 4536` passes its test. -/
theorem periodNodeOk_node4536 : periodNodeOk periodBounds141 4536 = true := by
  cega

/-- The node `a = 4537` passes its test. -/
theorem periodNodeOk_node4537 : periodNodeOk periodBounds141 4537 = true := by
  cega

/-- The node `a = 4538` passes its test. -/
theorem periodNodeOk_node4538 : periodNodeOk periodBounds141 4538 = true := by
  cega

/-- The node `a = 4539` passes its test. -/
theorem periodNodeOk_node4539 : periodNodeOk periodBounds141 4539 = true := by
  cega

/-- The node `a = 4540` passes its test. -/
theorem periodNodeOk_node4540 : periodNodeOk periodBounds141 4540 = true := by
  cega

/-- The node `a = 4541` passes its test. -/
theorem periodNodeOk_node4541 : periodNodeOk periodBounds141 4541 = true := by
  cega

/-- The node `a = 4542` passes its test. -/
theorem periodNodeOk_node4542 : periodNodeOk periodBounds141 4542 = true := by
  cega

/-- The node `a = 4543` passes its test. -/
theorem periodNodeOk_node4543 : periodNodeOk periodBounds141 4543 = true := by
  cega

/-- The nodes `4512 ≤ a ≤ 4543` pass their tests. -/
theorem periodNodeOk_block141 (a : ℕ) (h₁ : 4512 ≤ a) (h₂ : a < 4544) :
    periodNodeOk periodBounds141 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4512, periodNodeOk_node4513, periodNodeOk_node4514, periodNodeOk_node4515,
    periodNodeOk_node4516, periodNodeOk_node4517, periodNodeOk_node4518, periodNodeOk_node4519,
    periodNodeOk_node4520, periodNodeOk_node4521, periodNodeOk_node4522, periodNodeOk_node4523,
    periodNodeOk_node4524, periodNodeOk_node4525, periodNodeOk_node4526, periodNodeOk_node4527,
    periodNodeOk_node4528, periodNodeOk_node4529, periodNodeOk_node4530, periodNodeOk_node4531,
    periodNodeOk_node4532, periodNodeOk_node4533, periodNodeOk_node4534, periodNodeOk_node4535,
    periodNodeOk_node4536, periodNodeOk_node4537, periodNodeOk_node4538, periodNodeOk_node4539,
    periodNodeOk_node4540, periodNodeOk_node4541, periodNodeOk_node4542, periodNodeOk_node4543]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
