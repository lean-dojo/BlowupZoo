/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes97
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3488 to 3519 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3488 ≤ a ≤ 3519`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `97` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds109`: the stored words of the 32 nodes.
* `periodNodeOk_node3488` to `periodNodeOk_node3519`: one node each.
* `periodNodeOk_block109`: the 32 nodes together.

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

/-- The stored words of the nodes `3488` to `3519`: four words of 64 bits a node, a node a line. -/
def periodBounds109 : List ℕ := [
  0x001110b688c4aa1e, 0x001110b688d13db6, 0x000000fb5ee34df7, 0x000000050f46e71b,
  0x0011186b31d20900, 0x0011186b31de9c98, 0x000000f734da480f, 0x00000004ea57c718,
  0x00111ff6bc395d41, 0x00111ff6bc45f0d9, 0x000000f31eeb5c14, 0x00000004c655606a,
  0x0011275a153576ae, 0x0011275a15420a46, 0x000000ef1caad78e, 0x00000004a33a30c7,
  0x00112e962ce7e3ff, 0x00112e962cf47797, 0x000000eb2dae4080, 0x000000048100d2ba,
  0x001135ac101b1d04, 0x001135ac1027b09c, 0x000000e7518d2338, 0x000000045fa4027f,
  0x00113c9cfffb5f02, 0x00113c9d0007f29a, 0x000000e387e1ea60, 0x000000043f1ea27d,
  0x0011436a81fa349e, 0x0011436a8206c836, 0x000000dfd04a8f32, 0x000000041f6bbe20,
  0x00114a1663ec78fc, 0x00114a1663f90c94, 0x000000dc2a68f873, 0x0000000400868a56,
  0x001150a2b352a0e2, 0x001150a2b35f347a, 0x000000d895e2f0cf, 0x00000003e26a6365,
  0x00115711a9ebdbee, 0x00115711a9f86f86, 0x000000d51261b45e, 0x00000003c512c878,
  0x00115d6594557374, 0x00115d659462070c, 0x000000d19f912c01, 0x00000003a87b55b5,
  0x001163a0b8c84c24, 0x001163a0b8d4dfbc, 0x000000ce3d1eff82, 0x000000038c9fbe03,
  0x001169c543b1bd24, 0x001169c543be50bc, 0x000000caeab9b048, 0x00000003717bc5c3,
  0x00116fd53e1efb07, 0x00116fd53e2b8e9f, 0x000000c7a80fecb1, 0x00000003570b3f67,
  0x001175d28f57c95e, 0x001175d28f645cf6, 0x000000c474d03f76, 0x000000033d4a0a92,
  0x00117bbf0854b490, 0x00117bbf08614828, 0x000000c150a92a89, 0x00000003243415b1,
  0x0011819c759483cc, 0x0011819c75a11764, 0x000000be3b49a4ff, 0x000000030bc561a2,
  0x0011876cb2932992, 0x0011876cb29fbd2a, 0x000000bb3461de2a, 0x00000002f3fa0664,
  0x00118d31b9f1eaef, 0x00118d31b9fe7e87, 0x000000b83ba418c3, 0x00000002dcce37a7,
  0x001192edae3ed60c, 0x001192edae4b69a4, 0x000000b550c56bee, 0x00000002c63e482c,
  0x001198a2d9173f4b, 0x001198a2d923d2e3, 0x000000b2737e3db8, 0x00000002b046ab01,
  0x00119e53a0c944b0, 0x00119e53a0d5d848, 0x000000afa38a5a46, 0x000000029ae3f248,
  0x0011a402770b9d19, 0x0011a402771830b1, 0x000000ace0a8a0e7, 0x000000028612cbb7,
  0x0011a9b1c530ac6e, 0x0011a9b1c53d4006, 0x000000aa2a9a5778, 0x0000000271cffb74,
  0x0011af63dace6935, 0x0011af63dadafccd, 0x000000a78122486b, 0x000000025e185662,
  0x0011b51ae2fd9138, 0x0011b51ae30a24d0, 0x000000a4e403db48, 0x000000024ae8bd03,
  0x0011bad8e25b9dff, 0x0011bad8e2683197, 0x000000a2530258cf, 0x00000002383e17e8,
  0x0011c09fbd8ed6a2, 0x0011c09fbd9b6a3a, 0x0000009fcde0821e, 0x0000000226155666,
  0x0011c67145e93e45, 0x0011c67145f5d1dd, 0x0000009d54609013, 0x00000002146b6fbb,
  0x0011cc4f4875a391, 0x0011cc4f48823729, 0x0000009ae644992b, 0x00000002033d6636,
  0x0011d23b9b695f64, 0x0011d23b9b75f2fc, 0x00000098834f45bf, 0x00000001f2884baa]

/-- The node `a = 3488` passes its test. -/
theorem periodNodeOk_node3488 : periodNodeOk periodBounds109 3488 = true := by
  cega

/-- The node `a = 3489` passes its test. -/
theorem periodNodeOk_node3489 : periodNodeOk periodBounds109 3489 = true := by
  cega

/-- The node `a = 3490` passes its test. -/
theorem periodNodeOk_node3490 : periodNodeOk periodBounds109 3490 = true := by
  cega

/-- The node `a = 3491` passes its test. -/
theorem periodNodeOk_node3491 : periodNodeOk periodBounds109 3491 = true := by
  cega

/-- The node `a = 3492` passes its test. -/
theorem periodNodeOk_node3492 : periodNodeOk periodBounds109 3492 = true := by
  cega

/-- The node `a = 3493` passes its test. -/
theorem periodNodeOk_node3493 : periodNodeOk periodBounds109 3493 = true := by
  cega

/-- The node `a = 3494` passes its test. -/
theorem periodNodeOk_node3494 : periodNodeOk periodBounds109 3494 = true := by
  cega

/-- The node `a = 3495` passes its test. -/
theorem periodNodeOk_node3495 : periodNodeOk periodBounds109 3495 = true := by
  cega

/-- The node `a = 3496` passes its test. -/
theorem periodNodeOk_node3496 : periodNodeOk periodBounds109 3496 = true := by
  cega

/-- The node `a = 3497` passes its test. -/
theorem periodNodeOk_node3497 : periodNodeOk periodBounds109 3497 = true := by
  cega

/-- The node `a = 3498` passes its test. -/
theorem periodNodeOk_node3498 : periodNodeOk periodBounds109 3498 = true := by
  cega

/-- The node `a = 3499` passes its test. -/
theorem periodNodeOk_node3499 : periodNodeOk periodBounds109 3499 = true := by
  cega

/-- The node `a = 3500` passes its test. -/
theorem periodNodeOk_node3500 : periodNodeOk periodBounds109 3500 = true := by
  cega

/-- The node `a = 3501` passes its test. -/
theorem periodNodeOk_node3501 : periodNodeOk periodBounds109 3501 = true := by
  cega

/-- The node `a = 3502` passes its test. -/
theorem periodNodeOk_node3502 : periodNodeOk periodBounds109 3502 = true := by
  cega

/-- The node `a = 3503` passes its test. -/
theorem periodNodeOk_node3503 : periodNodeOk periodBounds109 3503 = true := by
  cega

/-- The node `a = 3504` passes its test. -/
theorem periodNodeOk_node3504 : periodNodeOk periodBounds109 3504 = true := by
  cega

/-- The node `a = 3505` passes its test. -/
theorem periodNodeOk_node3505 : periodNodeOk periodBounds109 3505 = true := by
  cega

/-- The node `a = 3506` passes its test. -/
theorem periodNodeOk_node3506 : periodNodeOk periodBounds109 3506 = true := by
  cega

/-- The node `a = 3507` passes its test. -/
theorem periodNodeOk_node3507 : periodNodeOk periodBounds109 3507 = true := by
  cega

/-- The node `a = 3508` passes its test. -/
theorem periodNodeOk_node3508 : periodNodeOk periodBounds109 3508 = true := by
  cega

/-- The node `a = 3509` passes its test. -/
theorem periodNodeOk_node3509 : periodNodeOk periodBounds109 3509 = true := by
  cega

/-- The node `a = 3510` passes its test. -/
theorem periodNodeOk_node3510 : periodNodeOk periodBounds109 3510 = true := by
  cega

/-- The node `a = 3511` passes its test. -/
theorem periodNodeOk_node3511 : periodNodeOk periodBounds109 3511 = true := by
  cega

/-- The node `a = 3512` passes its test. -/
theorem periodNodeOk_node3512 : periodNodeOk periodBounds109 3512 = true := by
  cega

/-- The node `a = 3513` passes its test. -/
theorem periodNodeOk_node3513 : periodNodeOk periodBounds109 3513 = true := by
  cega

/-- The node `a = 3514` passes its test. -/
theorem periodNodeOk_node3514 : periodNodeOk periodBounds109 3514 = true := by
  cega

/-- The node `a = 3515` passes its test. -/
theorem periodNodeOk_node3515 : periodNodeOk periodBounds109 3515 = true := by
  cega

/-- The node `a = 3516` passes its test. -/
theorem periodNodeOk_node3516 : periodNodeOk periodBounds109 3516 = true := by
  cega

/-- The node `a = 3517` passes its test. -/
theorem periodNodeOk_node3517 : periodNodeOk periodBounds109 3517 = true := by
  cega

/-- The node `a = 3518` passes its test. -/
theorem periodNodeOk_node3518 : periodNodeOk periodBounds109 3518 = true := by
  cega

/-- The node `a = 3519` passes its test. -/
theorem periodNodeOk_node3519 : periodNodeOk periodBounds109 3519 = true := by
  cega

/-- The nodes `3488 ≤ a ≤ 3519` pass their tests. -/
theorem periodNodeOk_block109 (a : ℕ) (h₁ : 3488 ≤ a) (h₂ : a < 3520) :
    periodNodeOk periodBounds109 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3488, periodNodeOk_node3489, periodNodeOk_node3490, periodNodeOk_node3491,
    periodNodeOk_node3492, periodNodeOk_node3493, periodNodeOk_node3494, periodNodeOk_node3495,
    periodNodeOk_node3496, periodNodeOk_node3497, periodNodeOk_node3498, periodNodeOk_node3499,
    periodNodeOk_node3500, periodNodeOk_node3501, periodNodeOk_node3502, periodNodeOk_node3503,
    periodNodeOk_node3504, periodNodeOk_node3505, periodNodeOk_node3506, periodNodeOk_node3507,
    periodNodeOk_node3508, periodNodeOk_node3509, periodNodeOk_node3510, periodNodeOk_node3511,
    periodNodeOk_node3512, periodNodeOk_node3513, periodNodeOk_node3514, periodNodeOk_node3515,
    periodNodeOk_node3516, periodNodeOk_node3517, periodNodeOk_node3518, periodNodeOk_node3519]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
