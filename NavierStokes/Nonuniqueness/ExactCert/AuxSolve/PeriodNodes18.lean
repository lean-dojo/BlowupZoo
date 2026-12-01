/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes6
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 576 to 607 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `576 ≤ a ≤ 607`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `6` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds18`: the stored words of the 32 nodes.
* `periodNodeOk_node576` to `periodNodeOk_node607`: one node each.
* `periodNodeOk_block18`: the 32 nodes together.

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

/-- The stored words of the nodes `576` to `607`: four words of 64 bits a node, a node a line. -/
def periodBounds18 : List ℕ := [
  0x000248b1c3601f86, 0x000248b1c36cb31e, 0x00000249d3b9411f, 0x0000001284c029fc,
  0x0002469a21cdddea, 0x0002469a21da7182, 0x00000254c5066f03, 0x000000130064ab6f,
  0x00024491dfaf9934, 0x00024491dfbc2ccc, 0x0000025fefd79bc1, 0x000000137f1c44fb,
  0x0002429511191ef7, 0x000242951125b28f, 0x0000026b556d8110, 0x0000001400fb38d3,
  0x0002409ff115ff96, 0x0002409ff122932e, 0x00000276f70f8e3c, 0x0000001486165965,
  0x00023eaf3a82713f, 0x00023eaf3a8f04d7, 0x00000282d60b2608, 0x000000150e8304ab,
  0x00023cc0639d288e, 0x00023cc063a9bc26, 0x0000028ef3b311fb, 0x000000159a572121,
  0x00023ad1af961e94, 0x00023ad1afa2b22c, 0x0000029b515f5175, 0x0000001629a91dfe,
  0x000238e212b949a3, 0x000238e212c5dd3b, 0x000002a7f06d56d3, 0x00000016bc8ff7cc,
  0x000236f0efeea263, 0x000236f0effb35fb, 0x000002b4d240ad1a, 0x0000001753234167,
  0x000234fdbece5e6f, 0x000234fdbedaf207, 0x000002c1f843e993, 0x00000017ed7b309f,
  0x00023307ae8ab944, 0x00023307ae974cdc, 0x000002cf63e9bc79, 0x000000188bb0acb9,
  0x0002310d5a625185, 0x0002310d5a6ee51d, 0x000002dd16aded02, 0x000000192ddd5cd7,
  0x00022f0ca0369c30, 0x00022f0ca0432fc8, 0x000002eb121611b5, 0x00000019d41bb41a,
  0x00022d02a2459c2b, 0x00022d02a2522fc3, 0x000002f957b1e50a, 0x0000001a7e86f9f4,
  0x00022aebf3986217, 0x00022aebf3a4f5af, 0x00000307e91b2c32, 0x0000001b2d3b4dec,
  0x000228c4e5797150, 0x000228c4e58604e8, 0x00000316c7f53e3c, 0x0000001be055a723,
  0x00022689e5250338, 0x00022689e53196d0, 0x00000325f5ec4ecc, 0x0000001c97f3d0e2,
  0x00022437d5658331, 0x00022437d57216c9, 0x0000033574b4ad03, 0x0000001d5434664e,
  0x000221cc50bdc5f2, 0x000221cc50ca598a, 0x00000345460a29cb, 0x0000001e1536cf89,
  0x00021f45c5fe2a55, 0x00021f45c60abded, 0x000003556bafd05a, 0x0000001edb1b425e,
  0x00021ca3698b331d, 0x00021ca36997c6b5, 0x00000365e77009a7, 0x0000001fa602c7dd,
  0x000219e4ff4b67ae, 0x000219e4ff57fb46, 0x00000376bb1d2c6f, 0x00000020760f474b,
  0x0002170a89e9bcea, 0x0002170a89f65082, 0x00000387e89263ad, 0x000000214b63958a,
  0x00021413f1d9bf88, 0x00021413f1e65320, 0x0000039971b4c28c, 0x0000002226238746,
  0x00021100b813ecc1, 0x00021100b8208059, 0x000003ab5874532f, 0x0000002306740378,
  0x00020dcfc599d3fc, 0x00020dcfc5a66794, 0x000003bd9ecceed9, 0x00000023ec7b13c8,
  0x00020a7f624146ba, 0x00020a7f624dda52, 0x000003d046c6ba43, 0x00000024d85ff0b8,
  0x0002070d54902938, 0x0002070d549cbcd0, 0x000003e352763532, 0x00000025ca4b0899,
  0x00020377237aff41, 0x00020377238792d9, 0x000003f6c3fbe457, 0x00000026c2660146,
  0x0001ffba6b824a8e, 0x0001ffba6b8ede26, 0x0000040a9d83b2fc, 0x00000027c0dbb61b,
  0x0001fbd534829465, 0x0001fbd5348f27fd, 0x0000041ee14439db, 0x00000028c5d83452]

/-- The node `a = 576` passes its test. -/
theorem periodNodeOk_node576 : periodNodeOk periodBounds18 576 = true := by
  cega

/-- The node `a = 577` passes its test. -/
theorem periodNodeOk_node577 : periodNodeOk periodBounds18 577 = true := by
  cega

/-- The node `a = 578` passes its test. -/
theorem periodNodeOk_node578 : periodNodeOk periodBounds18 578 = true := by
  cega

/-- The node `a = 579` passes its test. -/
theorem periodNodeOk_node579 : periodNodeOk periodBounds18 579 = true := by
  cega

/-- The node `a = 580` passes its test. -/
theorem periodNodeOk_node580 : periodNodeOk periodBounds18 580 = true := by
  cega

/-- The node `a = 581` passes its test. -/
theorem periodNodeOk_node581 : periodNodeOk periodBounds18 581 = true := by
  cega

/-- The node `a = 582` passes its test. -/
theorem periodNodeOk_node582 : periodNodeOk periodBounds18 582 = true := by
  cega

/-- The node `a = 583` passes its test. -/
theorem periodNodeOk_node583 : periodNodeOk periodBounds18 583 = true := by
  cega

/-- The node `a = 584` passes its test. -/
theorem periodNodeOk_node584 : periodNodeOk periodBounds18 584 = true := by
  cega

/-- The node `a = 585` passes its test. -/
theorem periodNodeOk_node585 : periodNodeOk periodBounds18 585 = true := by
  cega

/-- The node `a = 586` passes its test. -/
theorem periodNodeOk_node586 : periodNodeOk periodBounds18 586 = true := by
  cega

/-- The node `a = 587` passes its test. -/
theorem periodNodeOk_node587 : periodNodeOk periodBounds18 587 = true := by
  cega

/-- The node `a = 588` passes its test. -/
theorem periodNodeOk_node588 : periodNodeOk periodBounds18 588 = true := by
  cega

/-- The node `a = 589` passes its test. -/
theorem periodNodeOk_node589 : periodNodeOk periodBounds18 589 = true := by
  cega

/-- The node `a = 590` passes its test. -/
theorem periodNodeOk_node590 : periodNodeOk periodBounds18 590 = true := by
  cega

/-- The node `a = 591` passes its test. -/
theorem periodNodeOk_node591 : periodNodeOk periodBounds18 591 = true := by
  cega

/-- The node `a = 592` passes its test. -/
theorem periodNodeOk_node592 : periodNodeOk periodBounds18 592 = true := by
  cega

/-- The node `a = 593` passes its test. -/
theorem periodNodeOk_node593 : periodNodeOk periodBounds18 593 = true := by
  cega

/-- The node `a = 594` passes its test. -/
theorem periodNodeOk_node594 : periodNodeOk periodBounds18 594 = true := by
  cega

/-- The node `a = 595` passes its test. -/
theorem periodNodeOk_node595 : periodNodeOk periodBounds18 595 = true := by
  cega

/-- The node `a = 596` passes its test. -/
theorem periodNodeOk_node596 : periodNodeOk periodBounds18 596 = true := by
  cega

/-- The node `a = 597` passes its test. -/
theorem periodNodeOk_node597 : periodNodeOk periodBounds18 597 = true := by
  cega

/-- The node `a = 598` passes its test. -/
theorem periodNodeOk_node598 : periodNodeOk periodBounds18 598 = true := by
  cega

/-- The node `a = 599` passes its test. -/
theorem periodNodeOk_node599 : periodNodeOk periodBounds18 599 = true := by
  cega

/-- The node `a = 600` passes its test. -/
theorem periodNodeOk_node600 : periodNodeOk periodBounds18 600 = true := by
  cega

/-- The node `a = 601` passes its test. -/
theorem periodNodeOk_node601 : periodNodeOk periodBounds18 601 = true := by
  cega

/-- The node `a = 602` passes its test. -/
theorem periodNodeOk_node602 : periodNodeOk periodBounds18 602 = true := by
  cega

/-- The node `a = 603` passes its test. -/
theorem periodNodeOk_node603 : periodNodeOk periodBounds18 603 = true := by
  cega

/-- The node `a = 604` passes its test. -/
theorem periodNodeOk_node604 : periodNodeOk periodBounds18 604 = true := by
  cega

/-- The node `a = 605` passes its test. -/
theorem periodNodeOk_node605 : periodNodeOk periodBounds18 605 = true := by
  cega

/-- The node `a = 606` passes its test. -/
theorem periodNodeOk_node606 : periodNodeOk periodBounds18 606 = true := by
  cega

/-- The node `a = 607` passes its test. -/
theorem periodNodeOk_node607 : periodNodeOk periodBounds18 607 = true := by
  cega

/-- The nodes `576 ≤ a ≤ 607` pass their tests. -/
theorem periodNodeOk_block18 (a : ℕ) (h₁ : 576 ≤ a) (h₂ : a < 608) :
    periodNodeOk periodBounds18 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node576, periodNodeOk_node577, periodNodeOk_node578, periodNodeOk_node579,
    periodNodeOk_node580, periodNodeOk_node581, periodNodeOk_node582, periodNodeOk_node583,
    periodNodeOk_node584, periodNodeOk_node585, periodNodeOk_node586, periodNodeOk_node587,
    periodNodeOk_node588, periodNodeOk_node589, periodNodeOk_node590, periodNodeOk_node591,
    periodNodeOk_node592, periodNodeOk_node593, periodNodeOk_node594, periodNodeOk_node595,
    periodNodeOk_node596, periodNodeOk_node597, periodNodeOk_node598, periodNodeOk_node599,
    periodNodeOk_node600, periodNodeOk_node601, periodNodeOk_node602, periodNodeOk_node603,
    periodNodeOk_node604, periodNodeOk_node605, periodNodeOk_node606, periodNodeOk_node607]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
