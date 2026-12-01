/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes95
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3424 to 3455 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3424 ≤ a ≤ 3455`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `95` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds107`: the stored words of the 32 nodes.
* `periodNodeOk_node3424` to `periodNodeOk_node3455`: one node each.
* `periodNodeOk_block107`: the 32 nodes together.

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

/-- The stored words of the nodes `3424` to `3455`: four words of 64 bits a node, a node a line. -/
def periodBounds107 : List ℕ := [
  0x000e2e6186f0fdc4, 0x000e2e6186fd915c, 0x00000316c7f53e3c, 0x0000001be055a723,
  0x000e390b89d2b83d, 0x000e390b89df4bd5, 0x00000307e91b2c32, 0x0000001b2d3b4dec,
  0x000e43e654607d2e, 0x000e43e6546d10c6, 0x000002f957b1e50a, 0x0000001a7e86f9f4,
  0x000e4ef0240f8d8d, 0x000e4ef0241c2125, 0x000002eb121611b5, 0x00000019d41bb41a,
  0x000e5a2729eef1d3, 0x000e5a2729fb856b, 0x000002dd16aded02, 0x000000192ddd5cd7,
  0x000e65899c95f9c6, 0x000e65899ca28d5e, 0x000002cf63e9bc79, 0x000000188bb0acb9,
  0x000e7115c5a8a267, 0x000e7115c5b535ff, 0x000002c1f843e993, 0x00000017ed7b309f,
  0x000e7cca07a9ede1, 0x000e7cca07b68179, 0x000002b4d240ad1a, 0x0000001753234167,
  0x000e88a4da9824de, 0x000e88a4daa4b876, 0x000002a7f06d56d3, 0x00000016bc8ff7cc,
  0x000e94a4bff89a0f, 0x000e94a4c0052da7, 0x0000029b515f5175, 0x0000001629a91dfe,
  0x000ea0c830f6ae82, 0x000ea0c83103421a, 0x0000028ef3b311fb, 0x000000159a572121,
  0x000ead0d8a9631aa, 0x000ead0d8aa2c542, 0x00000282d60b2608, 0x000000150e8304ab,
  0x000eb972fc733e18, 0x000eb972fc7fd1b0, 0x00000276f70f8e3c, 0x0000001486165965,
  0x000ec5f67e14579e, 0x000ec5f67e20eb36, 0x0000026b556d8110, 0x0000001400fb38d3,
  0x000ed295cd85d4bc, 0x000ed295cd926854, 0x0000025fefd79bc1, 0x000000137f1c44fb,
  0x000edf4e78020ac9, 0x000edf4e780e9e61, 0x00000254c5066f03, 0x000000130064ab6f,
  0x000eec1deb23cde0, 0x000eec1deb306178, 0x00000249d3b9411f, 0x0000001284c029fc,
  0x000ef9018b01c533, 0x000ef9018b0e58cb, 0x0000023f1ab6d369, 0x000000120c1b12f4,
  0x000f05f6c8283a2f, 0x000f05f6c834cdc7, 0x0000023498cdf88d, 0x0000001196624f36,
  0x000f12fb302e37ef, 0x000f12fb303acb87, 0x0000022a4cd5d373, 0x0000001123835cbe,
  0x000f200c74c8e6b8, 0x000f200c74d57a50, 0x0000022035ada9ed, 0x00000010b36c4933,
  0x000f2d2867889d9a, 0x000f2d2867953132, 0x00000216523c4e2d, 0x00000010460ba8f6,
  0x000f3a4ceb3bb3b5, 0x000f3a4ceb48474d, 0x0000020ca16f392d, 0x0000000fdb508be6,
  0x000f4777de893ccb, 0x000f4777de95d063, 0x00000203223981ad, 0x0000000f732a71a0,
  0x000f54a7050adf23, 0x000f54a7051772bb, 0x000001f9d392e33a, 0x0000000f0d893f08,
  0x000f61d7f4a35027, 0x000f61d7f4afe3bf, 0x000001f0b4770555, 0x0000000eaa5d36a5,
  0x000f6f080bfbbe96, 0x000f6f080c08522e, 0x000001e7c3e524c2, 0x0000000e4996f4c3,
  0x000f7c34752a267e, 0x000f7c347536ba16, 0x000001df00e02bb9, 0x0000000deb276f5c,
  0x000f895a34e3945d, 0x000f895a34f027f5, 0x000001d66a6f2d4a, 0x0000000d8efff925,
  0x000f967643c4b9e3, 0x000f967643d14d7b, 0x000001cdff9e22d5, 0x0000000d35124650,
  0x000fa385acbf4b61, 0x000fa385accbdef9, 0x000001c5bf7ebbd4, 0x0000000cdd507149,
  0x000fb085aa39a608, 0x000fb085aa4639a0, 0x000001bda9290c8c, 0x0000000c87acfdd4]

/-- The node `a = 3424` passes its test. -/
theorem periodNodeOk_node3424 : periodNodeOk periodBounds107 3424 = true := by
  cega

/-- The node `a = 3425` passes its test. -/
theorem periodNodeOk_node3425 : periodNodeOk periodBounds107 3425 = true := by
  cega

/-- The node `a = 3426` passes its test. -/
theorem periodNodeOk_node3426 : periodNodeOk periodBounds107 3426 = true := by
  cega

/-- The node `a = 3427` passes its test. -/
theorem periodNodeOk_node3427 : periodNodeOk periodBounds107 3427 = true := by
  cega

/-- The node `a = 3428` passes its test. -/
theorem periodNodeOk_node3428 : periodNodeOk periodBounds107 3428 = true := by
  cega

/-- The node `a = 3429` passes its test. -/
theorem periodNodeOk_node3429 : periodNodeOk periodBounds107 3429 = true := by
  cega

/-- The node `a = 3430` passes its test. -/
theorem periodNodeOk_node3430 : periodNodeOk periodBounds107 3430 = true := by
  cega

/-- The node `a = 3431` passes its test. -/
theorem periodNodeOk_node3431 : periodNodeOk periodBounds107 3431 = true := by
  cega

/-- The node `a = 3432` passes its test. -/
theorem periodNodeOk_node3432 : periodNodeOk periodBounds107 3432 = true := by
  cega

/-- The node `a = 3433` passes its test. -/
theorem periodNodeOk_node3433 : periodNodeOk periodBounds107 3433 = true := by
  cega

/-- The node `a = 3434` passes its test. -/
theorem periodNodeOk_node3434 : periodNodeOk periodBounds107 3434 = true := by
  cega

/-- The node `a = 3435` passes its test. -/
theorem periodNodeOk_node3435 : periodNodeOk periodBounds107 3435 = true := by
  cega

/-- The node `a = 3436` passes its test. -/
theorem periodNodeOk_node3436 : periodNodeOk periodBounds107 3436 = true := by
  cega

/-- The node `a = 3437` passes its test. -/
theorem periodNodeOk_node3437 : periodNodeOk periodBounds107 3437 = true := by
  cega

/-- The node `a = 3438` passes its test. -/
theorem periodNodeOk_node3438 : periodNodeOk periodBounds107 3438 = true := by
  cega

/-- The node `a = 3439` passes its test. -/
theorem periodNodeOk_node3439 : periodNodeOk periodBounds107 3439 = true := by
  cega

/-- The node `a = 3440` passes its test. -/
theorem periodNodeOk_node3440 : periodNodeOk periodBounds107 3440 = true := by
  cega

/-- The node `a = 3441` passes its test. -/
theorem periodNodeOk_node3441 : periodNodeOk periodBounds107 3441 = true := by
  cega

/-- The node `a = 3442` passes its test. -/
theorem periodNodeOk_node3442 : periodNodeOk periodBounds107 3442 = true := by
  cega

/-- The node `a = 3443` passes its test. -/
theorem periodNodeOk_node3443 : periodNodeOk periodBounds107 3443 = true := by
  cega

/-- The node `a = 3444` passes its test. -/
theorem periodNodeOk_node3444 : periodNodeOk periodBounds107 3444 = true := by
  cega

/-- The node `a = 3445` passes its test. -/
theorem periodNodeOk_node3445 : periodNodeOk periodBounds107 3445 = true := by
  cega

/-- The node `a = 3446` passes its test. -/
theorem periodNodeOk_node3446 : periodNodeOk periodBounds107 3446 = true := by
  cega

/-- The node `a = 3447` passes its test. -/
theorem periodNodeOk_node3447 : periodNodeOk periodBounds107 3447 = true := by
  cega

/-- The node `a = 3448` passes its test. -/
theorem periodNodeOk_node3448 : periodNodeOk periodBounds107 3448 = true := by
  cega

/-- The node `a = 3449` passes its test. -/
theorem periodNodeOk_node3449 : periodNodeOk periodBounds107 3449 = true := by
  cega

/-- The node `a = 3450` passes its test. -/
theorem periodNodeOk_node3450 : periodNodeOk periodBounds107 3450 = true := by
  cega

/-- The node `a = 3451` passes its test. -/
theorem periodNodeOk_node3451 : periodNodeOk periodBounds107 3451 = true := by
  cega

/-- The node `a = 3452` passes its test. -/
theorem periodNodeOk_node3452 : periodNodeOk periodBounds107 3452 = true := by
  cega

/-- The node `a = 3453` passes its test. -/
theorem periodNodeOk_node3453 : periodNodeOk periodBounds107 3453 = true := by
  cega

/-- The node `a = 3454` passes its test. -/
theorem periodNodeOk_node3454 : periodNodeOk periodBounds107 3454 = true := by
  cega

/-- The node `a = 3455` passes its test. -/
theorem periodNodeOk_node3455 : periodNodeOk periodBounds107 3455 = true := by
  cega

/-- The nodes `3424 ≤ a ≤ 3455` pass their tests. -/
theorem periodNodeOk_block107 (a : ℕ) (h₁ : 3424 ≤ a) (h₂ : a < 3456) :
    periodNodeOk periodBounds107 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3424, periodNodeOk_node3425, periodNodeOk_node3426, periodNodeOk_node3427,
    periodNodeOk_node3428, periodNodeOk_node3429, periodNodeOk_node3430, periodNodeOk_node3431,
    periodNodeOk_node3432, periodNodeOk_node3433, periodNodeOk_node3434, periodNodeOk_node3435,
    periodNodeOk_node3436, periodNodeOk_node3437, periodNodeOk_node3438, periodNodeOk_node3439,
    periodNodeOk_node3440, periodNodeOk_node3441, periodNodeOk_node3442, periodNodeOk_node3443,
    periodNodeOk_node3444, periodNodeOk_node3445, periodNodeOk_node3446, periodNodeOk_node3447,
    periodNodeOk_node3448, periodNodeOk_node3449, periodNodeOk_node3450, periodNodeOk_node3451,
    periodNodeOk_node3452, periodNodeOk_node3453, periodNodeOk_node3454, periodNodeOk_node3455]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
