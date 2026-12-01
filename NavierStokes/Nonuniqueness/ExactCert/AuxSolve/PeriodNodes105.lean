/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes93
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3360 to 3391 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3360 ≤ a ≤ 3391`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `93` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds105`: the stored words of the 32 nodes.
* `periodNodeOk_node3360` to `periodNodeOk_node3391`: one node each.
* `periodNodeOk_block105`: the 32 nodes together.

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

/-- The stored words of the nodes `3360` to `3391`: four words of 64 bits a node, a node a line. -/
def periodBounds105 : List ℕ := [
  0x000d3e741f4c4f03, 0x000d3e741f58e29b, 0x00000ae6f2ad877c, 0x0000008ecc8f92ae,
  0x000d3d96e1233d5f, 0x000d3d96e12fd0f7, 0x00000aaf4c82fd81, 0x0000008b23b50e47,
  0x000d3cbe810cf45c, 0x000d3cbe811987f4, 0x00000a78c6dafce3, 0x00000087936f3cc7,
  0x000d3becaeb81a82, 0x000d3becaec4ae1a, 0x00000a435bebe61b, 0x000000841b17b5a5,
  0x000d3b233ad04b2b, 0x000d3b233adcdec3, 0x00000a0f060daa86, 0x00000080ba0c5a5a,
  0x000d3a6415d5d047, 0x000d3a6415e263df, 0x000009dbbfb86c7d, 0x0000007d6faf3d6d,
  0x000d39b149c564de, 0x000d39b149d1f876, 0x000009a98382e05c, 0x0000007a3b667f4b,
  0x000d390cefdb1d2a, 0x000d390cefe7b0c2, 0x000009784c20923d, 0x000000771c9c2507,
  0x000d3879248946ad, 0x000d38792495da45, 0x0000094814603d53, 0x0000007412bdee13,
  0x000d37f7fbff8926, 0x000d37f7fc0c1cbe, 0x00000918d72a6148, 0x000000711d3d2e33,
  0x000d378b795f678e, 0x000d378b796bfb26, 0x000008ea8f80374c, 0x0000006e3b8eafc8,
  0x000d37358a19feb7, 0x000d37358a269250, 0x000008bd387b1639, 0x0000006b6d2aa08e,
  0x000d36f8061484e8, 0x000d36f806211880, 0x00000890cd4c3f1f, 0x00000068b18c88a9,
  0x000d36d4b437b98e, 0x000d36d4b4444d26, 0x00000865493cf69c, 0x0000006608334983,
  0x000d36cd521fbe3e, 0x000d36cd522c51d6, 0x0000083aa7aec058, 0x0000006370a12063,
  0x000d36e39ced61ca, 0x000d36e39cf9f562, 0x00000810e41b8c07, 0x00000060ea5ba7fe,
  0x000d371958f28620, 0x000d371958ff19b8, 0x000007e7fa15a7fa, 0x0000005e74ebd494,
  0x000d37705638f36e, 0x000d377056458706, 0x000007bfe5475b4e, 0x0000005c0fdde79a,
  0x000d37ea70ac07f1, 0x000d37ea70b89b89, 0x00000798a1721e91, 0x00000059bac159cf,
  0x000d38898bc24120, 0x000d38898bced4b8, 0x000007722a6d8048, 0x000000577528bcea,
  0x000d394f8a91b8a6, 0x000d394f8a9e4c3e, 0x0000074c7c25d6ca, 0x000000553ea997cc,
  0x000d3a3e45f9a8cb, 0x000d3a3e46063c63, 0x00000727929aed3d, 0x0000005316dc4153,
  0x000d3b5782d754d9, 0x000d3b5782e3e871, 0x0000070369dedc20, 0x00000050fd5bbe32,
  0x000d3c9cea1bed79, 0x000d3c9cea288111, 0x000006dffe153577, 0x0000004ef1c5a560,
  0x000d3e1004285ec1, 0x000d3e100434f259, 0x000006bd4b729b61, 0x0000004cf3ba0d46,
  0x000d3fb23830ebb3, 0x000d3fb2383d7f4b, 0x0000069b4e3cc1c4, 0x0000004b02db81d6,
  0x000d4184cfa97047, 0x000d4184cfb603df, 0x0000067a02cac4e9, 0x000000491ecf01e2,
  0x000d4388fcef922e, 0x000d4388fcfc25c6, 0x000006596585ad33, 0x00000047473c0077,
  0x000d45bfe3b27b40, 0x000d45bfe3bf0ed8, 0x0000063972e8eea0, 0x000000457bcc6657,
  0x000d482aa126fe7c, 0x000d482aa1339214, 0x0000061a2782b45f, 0x00000043bc2c8fc4,
  0x000d4aca521707a7, 0x000d4aca52239b3f, 0x000005fb7ff3d45a, 0x00000042080b43d7,
  0x000d4da01559aeef, 0x000d4da015664287, 0x000005dd78ef5aa5, 0x000000405f19a420]

/-- The node `a = 3360` passes its test. -/
theorem periodNodeOk_node3360 : periodNodeOk periodBounds105 3360 = true := by
  cega

/-- The node `a = 3361` passes its test. -/
theorem periodNodeOk_node3361 : periodNodeOk periodBounds105 3361 = true := by
  cega

/-- The node `a = 3362` passes its test. -/
theorem periodNodeOk_node3362 : periodNodeOk periodBounds105 3362 = true := by
  cega

/-- The node `a = 3363` passes its test. -/
theorem periodNodeOk_node3363 : periodNodeOk periodBounds105 3363 = true := by
  cega

/-- The node `a = 3364` passes its test. -/
theorem periodNodeOk_node3364 : periodNodeOk periodBounds105 3364 = true := by
  cega

/-- The node `a = 3365` passes its test. -/
theorem periodNodeOk_node3365 : periodNodeOk periodBounds105 3365 = true := by
  cega

/-- The node `a = 3366` passes its test. -/
theorem periodNodeOk_node3366 : periodNodeOk periodBounds105 3366 = true := by
  cega

/-- The node `a = 3367` passes its test. -/
theorem periodNodeOk_node3367 : periodNodeOk periodBounds105 3367 = true := by
  cega

/-- The node `a = 3368` passes its test. -/
theorem periodNodeOk_node3368 : periodNodeOk periodBounds105 3368 = true := by
  cega

/-- The node `a = 3369` passes its test. -/
theorem periodNodeOk_node3369 : periodNodeOk periodBounds105 3369 = true := by
  cega

/-- The node `a = 3370` passes its test. -/
theorem periodNodeOk_node3370 : periodNodeOk periodBounds105 3370 = true := by
  cega

/-- The node `a = 3371` passes its test. -/
theorem periodNodeOk_node3371 : periodNodeOk periodBounds105 3371 = true := by
  cega

/-- The node `a = 3372` passes its test. -/
theorem periodNodeOk_node3372 : periodNodeOk periodBounds105 3372 = true := by
  cega

/-- The node `a = 3373` passes its test. -/
theorem periodNodeOk_node3373 : periodNodeOk periodBounds105 3373 = true := by
  cega

/-- The node `a = 3374` passes its test. -/
theorem periodNodeOk_node3374 : periodNodeOk periodBounds105 3374 = true := by
  cega

/-- The node `a = 3375` passes its test. -/
theorem periodNodeOk_node3375 : periodNodeOk periodBounds105 3375 = true := by
  cega

/-- The node `a = 3376` passes its test. -/
theorem periodNodeOk_node3376 : periodNodeOk periodBounds105 3376 = true := by
  cega

/-- The node `a = 3377` passes its test. -/
theorem periodNodeOk_node3377 : periodNodeOk periodBounds105 3377 = true := by
  cega

/-- The node `a = 3378` passes its test. -/
theorem periodNodeOk_node3378 : periodNodeOk periodBounds105 3378 = true := by
  cega

/-- The node `a = 3379` passes its test. -/
theorem periodNodeOk_node3379 : periodNodeOk periodBounds105 3379 = true := by
  cega

/-- The node `a = 3380` passes its test. -/
theorem periodNodeOk_node3380 : periodNodeOk periodBounds105 3380 = true := by
  cega

/-- The node `a = 3381` passes its test. -/
theorem periodNodeOk_node3381 : periodNodeOk periodBounds105 3381 = true := by
  cega

/-- The node `a = 3382` passes its test. -/
theorem periodNodeOk_node3382 : periodNodeOk periodBounds105 3382 = true := by
  cega

/-- The node `a = 3383` passes its test. -/
theorem periodNodeOk_node3383 : periodNodeOk periodBounds105 3383 = true := by
  cega

/-- The node `a = 3384` passes its test. -/
theorem periodNodeOk_node3384 : periodNodeOk periodBounds105 3384 = true := by
  cega

/-- The node `a = 3385` passes its test. -/
theorem periodNodeOk_node3385 : periodNodeOk periodBounds105 3385 = true := by
  cega

/-- The node `a = 3386` passes its test. -/
theorem periodNodeOk_node3386 : periodNodeOk periodBounds105 3386 = true := by
  cega

/-- The node `a = 3387` passes its test. -/
theorem periodNodeOk_node3387 : periodNodeOk periodBounds105 3387 = true := by
  cega

/-- The node `a = 3388` passes its test. -/
theorem periodNodeOk_node3388 : periodNodeOk periodBounds105 3388 = true := by
  cega

/-- The node `a = 3389` passes its test. -/
theorem periodNodeOk_node3389 : periodNodeOk periodBounds105 3389 = true := by
  cega

/-- The node `a = 3390` passes its test. -/
theorem periodNodeOk_node3390 : periodNodeOk periodBounds105 3390 = true := by
  cega

/-- The node `a = 3391` passes its test. -/
theorem periodNodeOk_node3391 : periodNodeOk periodBounds105 3391 = true := by
  cega

/-- The nodes `3360 ≤ a ≤ 3391` pass their tests. -/
theorem periodNodeOk_block105 (a : ℕ) (h₁ : 3360 ≤ a) (h₂ : a < 3392) :
    periodNodeOk periodBounds105 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3360, periodNodeOk_node3361, periodNodeOk_node3362, periodNodeOk_node3363,
    periodNodeOk_node3364, periodNodeOk_node3365, periodNodeOk_node3366, periodNodeOk_node3367,
    periodNodeOk_node3368, periodNodeOk_node3369, periodNodeOk_node3370, periodNodeOk_node3371,
    periodNodeOk_node3372, periodNodeOk_node3373, periodNodeOk_node3374, periodNodeOk_node3375,
    periodNodeOk_node3376, periodNodeOk_node3377, periodNodeOk_node3378, periodNodeOk_node3379,
    periodNodeOk_node3380, periodNodeOk_node3381, periodNodeOk_node3382, periodNodeOk_node3383,
    periodNodeOk_node3384, periodNodeOk_node3385, periodNodeOk_node3386, periodNodeOk_node3387,
    periodNodeOk_node3388, periodNodeOk_node3389, periodNodeOk_node3390, periodNodeOk_node3391]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
