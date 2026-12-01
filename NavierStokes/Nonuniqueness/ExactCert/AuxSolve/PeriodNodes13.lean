/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes1
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 416 to 447 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `416 ≤ a ≤ 447`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `1` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds13`: the stored words of the 32 nodes.
* `periodNodeOk_node416` to `periodNodeOk_node447`: one node each.
* `periodNodeOk_block13`: the 32 nodes together.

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

/-- The stored words of the nodes `416` to `447`: four words of 64 bits a node, a node a line. -/
def periodBounds13 : List ℕ := [
  0x000692b2c9df94b1, 0x000692b2c9ec2849, 0x00000031533b5db2, 0x00000000230408e0,
  0x000689d6050aa95e, 0x000689d605173cf6, 0x00000031f1a088e6, 0x0000000023444653,
  0x0006816044d93c60, 0x0006816044e5cff8, 0x000000329269ba81, 0x0000000023926653,
  0x0006794d6bce0381, 0x0006794d6bda9719, 0x0000003335a552d8, 0x0000000023eef52f,
  0x00067199034fc2dc, 0x00067199035c5674, 0x00000033db626396, 0x00000000245a8751,
  0x00066a3f0c1aa578, 0x00066a3f0c273910, 0x0000003483afe68c, 0x0000000024d5b4cf,
  0x0006633ca9b0b6ac, 0x0006633ca9bd4a44, 0x000000352e9c05a0, 0x00000000256114de,
  0x00065c90833d7cfd, 0x00065c90834a1095, 0x00000035dc339cc8, 0x0000000025fd3a1a,
  0x0006563ac4b057a9, 0x0006563ac4bceb41, 0x000000368c82123f, 0x0000000026aab07d,
  0x0006503cbffdfab2, 0x0006503cc00a8e4a, 0x000000373f918e50, 0x000000002769fd74,
  0x00064a9843b14869, 0x00064a9843bddc01, 0x00000037f56b86fc, 0x00000000283ba212,
  0x0006454ecc591ffe, 0x0006454ecc65b396, 0x00000038ae19814b, 0x0000000029201eea,
  0x00064060be4d291e, 0x00064060be59bcb6, 0x0000003969a5de26, 0x000000002a17f8bd,
  0x00063bccd323c514, 0x00063bccd33058ac, 0x0000003a281c85e1, 0x000000002b23bcfa,
  0x0006378fdabe3003, 0x0006378fdacac39b, 0x0000003ae98b4cda, 0x000000002c440517,
  0x000633a4dda99010, 0x000633a4ddb623a8, 0x0000003bae01fb0b, 0x000000002d797801,
  0x00063005999c0801, 0x0006300599a89b99, 0x0000003c7591f4e9, 0x000000002ec4c962,
  0x00062cab3d61c7ae, 0x00062cab3d6e5b46, 0x0000003d404d98c5, 0x000000003026b6e7,
  0x0006298f3bacf56c, 0x0006298f3bb98904, 0x0000003e0e47749b, 0x0000000031a0041e,
  0x000626ac06f86e7b, 0x000626ac07050213, 0x0000003edf918113, 0x00000000333175e7,
  0x000623fd8d66d208, 0x000623fd8d7365a1, 0x0000003fb43c8d78, 0x0000000034dbce6e,
  0x000621815973b77b, 0x0006218159804b13, 0x000000408c57fdbe, 0x00000000369fcaa5,
  0x00061f3650752e1d, 0x00061f365081c1b5, 0x0000004167f1e9c1, 0x00000000387e21b3,
  0x00061d1c1dc1bd2b, 0x00061d1c1dce50c3, 0x0000004247179784, 0x000000003a77869c,
  0x00061b326bccc521, 0x00061b326bd958b9, 0x0000004329d6362b, 0x000000003c8cabb0,
  0x00061978177e794d, 0x00061978178b0ce5, 0x00000044103bb10d, 0x000000003ebe4715,
  0x000617ea8b1fd4ed, 0x000617ea8b2c6885, 0x00000044fa576cdd, 0x00000000410d1771,
  0x00061685655e6350, 0x00061685656af6e8, 0x00000045e83ac57d, 0x000000004379e7ad,
  0x000615428049147f, 0x000615428055a817, 0x00000046d9f9310b, 0x0000000046059106,
  0x0006141a5756dfa9, 0x0006141a57637341, 0x00000047cfa80076, 0x0000000048b0faff,
  0x00061304b6e92847, 0x00061304b6f5bbdf, 0x00000048c95dcbd5, 0x000000004b7d192e,
  0x000611f98fa1c800, 0x000611f98fae5b98, 0x00000049c731ab1c, 0x000000004e6ae77a]

/-- The node `a = 416` passes its test. -/
theorem periodNodeOk_node416 : periodNodeOk periodBounds13 416 = true := by
  cega

/-- The node `a = 417` passes its test. -/
theorem periodNodeOk_node417 : periodNodeOk periodBounds13 417 = true := by
  cega

/-- The node `a = 418` passes its test. -/
theorem periodNodeOk_node418 : periodNodeOk periodBounds13 418 = true := by
  cega

/-- The node `a = 419` passes its test. -/
theorem periodNodeOk_node419 : periodNodeOk periodBounds13 419 = true := by
  cega

/-- The node `a = 420` passes its test. -/
theorem periodNodeOk_node420 : periodNodeOk periodBounds13 420 = true := by
  cega

/-- The node `a = 421` passes its test. -/
theorem periodNodeOk_node421 : periodNodeOk periodBounds13 421 = true := by
  cega

/-- The node `a = 422` passes its test. -/
theorem periodNodeOk_node422 : periodNodeOk periodBounds13 422 = true := by
  cega

/-- The node `a = 423` passes its test. -/
theorem periodNodeOk_node423 : periodNodeOk periodBounds13 423 = true := by
  cega

/-- The node `a = 424` passes its test. -/
theorem periodNodeOk_node424 : periodNodeOk periodBounds13 424 = true := by
  cega

/-- The node `a = 425` passes its test. -/
theorem periodNodeOk_node425 : periodNodeOk periodBounds13 425 = true := by
  cega

/-- The node `a = 426` passes its test. -/
theorem periodNodeOk_node426 : periodNodeOk periodBounds13 426 = true := by
  cega

/-- The node `a = 427` passes its test. -/
theorem periodNodeOk_node427 : periodNodeOk periodBounds13 427 = true := by
  cega

/-- The node `a = 428` passes its test. -/
theorem periodNodeOk_node428 : periodNodeOk periodBounds13 428 = true := by
  cega

/-- The node `a = 429` passes its test. -/
theorem periodNodeOk_node429 : periodNodeOk periodBounds13 429 = true := by
  cega

/-- The node `a = 430` passes its test. -/
theorem periodNodeOk_node430 : periodNodeOk periodBounds13 430 = true := by
  cega

/-- The node `a = 431` passes its test. -/
theorem periodNodeOk_node431 : periodNodeOk periodBounds13 431 = true := by
  cega

/-- The node `a = 432` passes its test. -/
theorem periodNodeOk_node432 : periodNodeOk periodBounds13 432 = true := by
  cega

/-- The node `a = 433` passes its test. -/
theorem periodNodeOk_node433 : periodNodeOk periodBounds13 433 = true := by
  cega

/-- The node `a = 434` passes its test. -/
theorem periodNodeOk_node434 : periodNodeOk periodBounds13 434 = true := by
  cega

/-- The node `a = 435` passes its test. -/
theorem periodNodeOk_node435 : periodNodeOk periodBounds13 435 = true := by
  cega

/-- The node `a = 436` passes its test. -/
theorem periodNodeOk_node436 : periodNodeOk periodBounds13 436 = true := by
  cega

/-- The node `a = 437` passes its test. -/
theorem periodNodeOk_node437 : periodNodeOk periodBounds13 437 = true := by
  cega

/-- The node `a = 438` passes its test. -/
theorem periodNodeOk_node438 : periodNodeOk periodBounds13 438 = true := by
  cega

/-- The node `a = 439` passes its test. -/
theorem periodNodeOk_node439 : periodNodeOk periodBounds13 439 = true := by
  cega

/-- The node `a = 440` passes its test. -/
theorem periodNodeOk_node440 : periodNodeOk periodBounds13 440 = true := by
  cega

/-- The node `a = 441` passes its test. -/
theorem periodNodeOk_node441 : periodNodeOk periodBounds13 441 = true := by
  cega

/-- The node `a = 442` passes its test. -/
theorem periodNodeOk_node442 : periodNodeOk periodBounds13 442 = true := by
  cega

/-- The node `a = 443` passes its test. -/
theorem periodNodeOk_node443 : periodNodeOk periodBounds13 443 = true := by
  cega

/-- The node `a = 444` passes its test. -/
theorem periodNodeOk_node444 : periodNodeOk periodBounds13 444 = true := by
  cega

/-- The node `a = 445` passes its test. -/
theorem periodNodeOk_node445 : periodNodeOk periodBounds13 445 = true := by
  cega

/-- The node `a = 446` passes its test. -/
theorem periodNodeOk_node446 : periodNodeOk periodBounds13 446 = true := by
  cega

/-- The node `a = 447` passes its test. -/
theorem periodNodeOk_node447 : periodNodeOk periodBounds13 447 = true := by
  cega

/-- The nodes `416 ≤ a ≤ 447` pass their tests. -/
theorem periodNodeOk_block13 (a : ℕ) (h₁ : 416 ≤ a) (h₂ : a < 448) :
    periodNodeOk periodBounds13 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node416, periodNodeOk_node417, periodNodeOk_node418, periodNodeOk_node419,
    periodNodeOk_node420, periodNodeOk_node421, periodNodeOk_node422, periodNodeOk_node423,
    periodNodeOk_node424, periodNodeOk_node425, periodNodeOk_node426, periodNodeOk_node427,
    periodNodeOk_node428, periodNodeOk_node429, periodNodeOk_node430, periodNodeOk_node431,
    periodNodeOk_node432, periodNodeOk_node433, periodNodeOk_node434, periodNodeOk_node435,
    periodNodeOk_node436, periodNodeOk_node437, periodNodeOk_node438, periodNodeOk_node439,
    periodNodeOk_node440, periodNodeOk_node441, periodNodeOk_node442, periodNodeOk_node443,
    periodNodeOk_node444, periodNodeOk_node445, periodNodeOk_node446, periodNodeOk_node447]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
