/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes96
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3456 to 3487 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3456 ≤ a ≤ 3487`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `96` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds108`: the stored words of the 32 nodes.
* `periodNodeOk_node3456` to `periodNodeOk_node3487`: one node each.
* `periodNodeOk_block108`: the 32 nodes together.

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

/-- The stored words of the nodes `3456` to `3487`: four words of 64 bits a node, a node a line. -/
def periodBounds108 : List ℕ := [
  0x000fbd73bb651208, 0x000fbd73bb71a5a0, 0x000001b5bbbbef77, 0x0000000c341ad93d,
  0x000fca4dace4cb62, 0x000fca4dacf15efa, 0x000001adf65cfe56, 0x0000000be28d570d,
  0x000fd71192c499b2, 0x000fd71192d12d4a, 0x000001a658381ee9, 0x0000000b92f82a7f,
  0x000fe3bdb53608b1, 0x000fe3bdb5429c49, 0x0000019ee07eb70c, 0x0000000b454f5db0,
  0x000ff05074ac8d0e, 0x000ff05074b920a6, 0x000001978e66af9d, 0x0000000af98747f0,
  0x000ffcc82bf07a8a, 0x000ffcc82bfd0e22, 0x0000019061297867, 0x0000000aaf9484e2,
  0x00100923172fe54f, 0x00100923173c78e7, 0x0000018958033f15, 0x0000000a676bedd3,
  0x0010155f45f0ac58, 0x0010155f45fd3ff0, 0x0000018272328026, 0x0000000a2102963e,
  0x0010217a9b629f00, 0x0010217a9b6f3298, 0x0000017baef80514, 0x00000009dc4dcbb5,
  0x00102d72dd6fdc1c, 0x00102d72dd7c6fb4, 0x000001750d974b05, 0x00000009994318b6,
  0x00103945cfa78301, 0x00103945cfb41699, 0x0000016e8d57368f, 0x0000000957d8494e,
  0x001044f15461911d, 0x001044f1546e24b5, 0x000001682d82e83a, 0x000000091803700f,
  0x001050738ce2f547, 0x001050738cef88df, 0x00000161ed6a7e65, 0x00000008d9bae9d5,
  0x00105bcaf14f9262, 0x00105bcaf15c25fa, 0x0000015bcc63956b, 0x000000089cf55f2d,
  0x001066f65afe748e, 0x001066f65b0b0826, 0x00000155c9c96562, 0x0000000861a9c29d,
  0x001071f4fef19c6c, 0x001071f4fefe3004, 0x0000014fe4fc7295, 0x0000000827cf4bf3,
  0x00107cc659fb3a50, 0x00107cc65a07cde8, 0x0000014a1d61ddde, 0x00000007ef5d7146,
  0x0010876a137c8d24, 0x0010876a138920bc, 0x000001447262774e, 0x00000007b84bded9,
  0x001091dfddc6606f, 0x001091dfddd2f407, 0x0000013ee369c2ff, 0x0000000782926f67,
  0x00109c275b808d61, 0x00109c275b8d20f9, 0x000001396fe52330, 0x000000074e292626,
  0x0010a64010251505, 0x0010a6401031a89d, 0x000001341743526d, 0x000000071b082b72,
  0x0010b0295efa71d3, 0x0010b0295f07056b, 0x0000012ed8f44721, 0x00000006e927cc8a,
  0x0010b9e298b15a92, 0x0010b9e298bdee2a, 0x00000129b46982d3, 0x00000006b8807e15,
  0x0010c36b14889908, 0x0010c36b14952ca0, 0x00000124a916b7b5, 0x00000006890ae07f,
  0x0010ccc24f3fdbb5, 0x0010ccc24f4c6f4d, 0x0000011fb6729c63, 0x000000065abfc4f7,
  0x0010d5e808bd8557, 0x0010d5e808ca18ef, 0x0000011adbf7bb9d, 0x000000062d9831a3,
  0x0010dedc597d8993, 0x0010dedc598a1d2b, 0x0000011619250ecb, 0x00000006018d63d9,
  0x0010e79fbabade70, 0x0010e79fbac77208, 0x000001116d7e3ddf, 0x00000005d698cfaa,
  0x0010f032ff6d1644, 0x0010f032ff79a9dc, 0x0000010cd88b734f, 0x00000005acb41c98,
  0x0010f8973fdfd1fb, 0x0010f8973fec6593, 0x0000010859d8ca6f, 0x0000000583d91ffb,
  0x001100cdbcdc54dd, 0x001100cdbce8e875, 0x00000103f0f5751a, 0x000000055c01d626,
  0x001108d7c13a3394, 0x001108d7c146c72c, 0x000000ff9d72c556, 0x0000000535285b88]

/-- The node `a = 3456` passes its test. -/
theorem periodNodeOk_node3456 : periodNodeOk periodBounds108 3456 = true := by
  cega

/-- The node `a = 3457` passes its test. -/
theorem periodNodeOk_node3457 : periodNodeOk periodBounds108 3457 = true := by
  cega

/-- The node `a = 3458` passes its test. -/
theorem periodNodeOk_node3458 : periodNodeOk periodBounds108 3458 = true := by
  cega

/-- The node `a = 3459` passes its test. -/
theorem periodNodeOk_node3459 : periodNodeOk periodBounds108 3459 = true := by
  cega

/-- The node `a = 3460` passes its test. -/
theorem periodNodeOk_node3460 : periodNodeOk periodBounds108 3460 = true := by
  cega

/-- The node `a = 3461` passes its test. -/
theorem periodNodeOk_node3461 : periodNodeOk periodBounds108 3461 = true := by
  cega

/-- The node `a = 3462` passes its test. -/
theorem periodNodeOk_node3462 : periodNodeOk periodBounds108 3462 = true := by
  cega

/-- The node `a = 3463` passes its test. -/
theorem periodNodeOk_node3463 : periodNodeOk periodBounds108 3463 = true := by
  cega

/-- The node `a = 3464` passes its test. -/
theorem periodNodeOk_node3464 : periodNodeOk periodBounds108 3464 = true := by
  cega

/-- The node `a = 3465` passes its test. -/
theorem periodNodeOk_node3465 : periodNodeOk periodBounds108 3465 = true := by
  cega

/-- The node `a = 3466` passes its test. -/
theorem periodNodeOk_node3466 : periodNodeOk periodBounds108 3466 = true := by
  cega

/-- The node `a = 3467` passes its test. -/
theorem periodNodeOk_node3467 : periodNodeOk periodBounds108 3467 = true := by
  cega

/-- The node `a = 3468` passes its test. -/
theorem periodNodeOk_node3468 : periodNodeOk periodBounds108 3468 = true := by
  cega

/-- The node `a = 3469` passes its test. -/
theorem periodNodeOk_node3469 : periodNodeOk periodBounds108 3469 = true := by
  cega

/-- The node `a = 3470` passes its test. -/
theorem periodNodeOk_node3470 : periodNodeOk periodBounds108 3470 = true := by
  cega

/-- The node `a = 3471` passes its test. -/
theorem periodNodeOk_node3471 : periodNodeOk periodBounds108 3471 = true := by
  cega

/-- The node `a = 3472` passes its test. -/
theorem periodNodeOk_node3472 : periodNodeOk periodBounds108 3472 = true := by
  cega

/-- The node `a = 3473` passes its test. -/
theorem periodNodeOk_node3473 : periodNodeOk periodBounds108 3473 = true := by
  cega

/-- The node `a = 3474` passes its test. -/
theorem periodNodeOk_node3474 : periodNodeOk periodBounds108 3474 = true := by
  cega

/-- The node `a = 3475` passes its test. -/
theorem periodNodeOk_node3475 : periodNodeOk periodBounds108 3475 = true := by
  cega

/-- The node `a = 3476` passes its test. -/
theorem periodNodeOk_node3476 : periodNodeOk periodBounds108 3476 = true := by
  cega

/-- The node `a = 3477` passes its test. -/
theorem periodNodeOk_node3477 : periodNodeOk periodBounds108 3477 = true := by
  cega

/-- The node `a = 3478` passes its test. -/
theorem periodNodeOk_node3478 : periodNodeOk periodBounds108 3478 = true := by
  cega

/-- The node `a = 3479` passes its test. -/
theorem periodNodeOk_node3479 : periodNodeOk periodBounds108 3479 = true := by
  cega

/-- The node `a = 3480` passes its test. -/
theorem periodNodeOk_node3480 : periodNodeOk periodBounds108 3480 = true := by
  cega

/-- The node `a = 3481` passes its test. -/
theorem periodNodeOk_node3481 : periodNodeOk periodBounds108 3481 = true := by
  cega

/-- The node `a = 3482` passes its test. -/
theorem periodNodeOk_node3482 : periodNodeOk periodBounds108 3482 = true := by
  cega

/-- The node `a = 3483` passes its test. -/
theorem periodNodeOk_node3483 : periodNodeOk periodBounds108 3483 = true := by
  cega

/-- The node `a = 3484` passes its test. -/
theorem periodNodeOk_node3484 : periodNodeOk periodBounds108 3484 = true := by
  cega

/-- The node `a = 3485` passes its test. -/
theorem periodNodeOk_node3485 : periodNodeOk periodBounds108 3485 = true := by
  cega

/-- The node `a = 3486` passes its test. -/
theorem periodNodeOk_node3486 : periodNodeOk periodBounds108 3486 = true := by
  cega

/-- The node `a = 3487` passes its test. -/
theorem periodNodeOk_node3487 : periodNodeOk periodBounds108 3487 = true := by
  cega

/-- The nodes `3456 ≤ a ≤ 3487` pass their tests. -/
theorem periodNodeOk_block108 (a : ℕ) (h₁ : 3456 ≤ a) (h₂ : a < 3488) :
    periodNodeOk periodBounds108 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3456, periodNodeOk_node3457, periodNodeOk_node3458, periodNodeOk_node3459,
    periodNodeOk_node3460, periodNodeOk_node3461, periodNodeOk_node3462, periodNodeOk_node3463,
    periodNodeOk_node3464, periodNodeOk_node3465, periodNodeOk_node3466, periodNodeOk_node3467,
    periodNodeOk_node3468, periodNodeOk_node3469, periodNodeOk_node3470, periodNodeOk_node3471,
    periodNodeOk_node3472, periodNodeOk_node3473, periodNodeOk_node3474, periodNodeOk_node3475,
    periodNodeOk_node3476, periodNodeOk_node3477, periodNodeOk_node3478, periodNodeOk_node3479,
    periodNodeOk_node3480, periodNodeOk_node3481, periodNodeOk_node3482, periodNodeOk_node3483,
    periodNodeOk_node3484, periodNodeOk_node3485, periodNodeOk_node3486, periodNodeOk_node3487]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
