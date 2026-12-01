/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes63
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2400 to 2431 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2400 ≤ a ≤ 2431`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `63` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds75`: the stored words of the 32 nodes.
* `periodNodeOk_node2400` to `periodNodeOk_node2431`: one node each.
* `periodNodeOk_block75`: the 32 nodes together.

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

/-- The stored words of the nodes `2400` to `2431`: four words of 64 bits a node, a node a line. -/
def periodBounds75 : List ℕ := [
  0x000000fdd0e59063, 0x000000fdd0f223fb, 0x000000000554eed2, 0x00000000003ee1f5,
  0x00000100966f1df9, 0x00000100967bb191, 0x00000000056b3cfe, 0x00000000003ee1f5,
  0x000001036443d476, 0x000001036450680e, 0x000000000581dca8, 0x00000000003ee1f5,
  0x000001063c0cdeda, 0x000001063c197273, 0x000000000598d0da, 0x00000000003ee1f5,
  0x000001091f30bc3f, 0x000001091f3d4fd7, 0x0000000005b01dd5, 0x00000000003ee1f6,
  0x0000010c0e897064, 0x0000010c0e9603fc, 0x0000000005c7c868, 0x00000000003ee1f6,
  0x0000010f0a380d5d, 0x0000010f0a44a0f5, 0x0000000005dfd537, 0x00000000003ee1f6,
  0x00000112119fd504, 0x0000011211ac689c, 0x0000000005f847f6, 0x00000000003ee1f6,
  0x00000115238aca52, 0x0000011523975dea, 0x00000000061122e7, 0x00000000003ee1f6,
  0x000001183e7099df, 0x000001183e7d2d77, 0x00000000062a66a2, 0x00000000003ee1f6,
  0x0000011b60d12375, 0x0000011b60ddb70d, 0x0000000006441239, 0x00000000003ee1f6,
  0x0000011e898f4a74, 0x0000011e899bde0c, 0x00000000065e23bd, 0x00000000003ee1f6,
  0x00000121b83822e1, 0x00000121b844b679, 0x00000000067898f4, 0x00000000003ee1f6,
  0x00000124ed265f50, 0x00000124ed32f2e8, 0x000000000693702c, 0x00000000003ee1f6,
  0x00000128297963ce, 0x000001282985f766, 0x0000000006aea8f4, 0x00000000003ee1f7,
  0x0000012b6ee102c7, 0x0000012b6eed965f, 0x0000000006ca448f, 0x00000000003ee1f7,
  0x0000012ebf4887c3, 0x0000012ebf551b5b, 0x0000000006e6460a, 0x00000000003ee1f7,
  0x000001321c731f55, 0x000001321c7fb2ed, 0x000000000702b1f6, 0x00000000003ee1f7,
  0x00000135879f3100, 0x0000013587abc498, 0x00000000071f8dbd, 0x00000000003ee1f7,
  0x0000013901451139, 0x000001390151a4d1, 0x00000000073cded6, 0x00000000003ee1f7,
  0x0000013c88ffcfe5, 0x0000013c890c637e, 0x00000000075aa9e7, 0x00000000003ee1f7,
  0x000001401da6042c, 0x000001401db297c4, 0x000000000778f21d, 0x00000000003ee1f7,
  0x00000143bd8e2b6e, 0x00000143bd9abf06, 0x000000000797b8ce, 0x00000000003ee1f7,
  0x0000014766f0a2ba, 0x0000014766fd3652, 0x0000000007b6fd8b, 0x00000000003ee1f8,
  0x0000014b185278cd, 0x0000014b185f0c65, 0x0000000007d6be90, 0x00000000003ee1f8,
  0x0000014ed0e1dee0, 0x0000014ed0ee7278, 0x0000000007f6f98c, 0x00000000003ee1f8,
  0x0000015290af8d84, 0x0000015290bc211d, 0x000000000817ac84, 0x00000000003ee1f8,
  0x0000015658b7ab92, 0x0000015658c43f2a, 0x000000000838d6ad, 0x00000000003ee1f8,
  0x0000015a2ab732aa, 0x0000015a2ac3c642, 0x00000000085a7909, 0x00000000003ee1f8,
  0x0000015e08d62851, 0x0000015e08e2bbe9, 0x00000000087c96a0, 0x00000000003ee1f9,
  0x00000161f538b973, 0x00000161f5454d0b, 0x00000000089f3449, 0x00000000003ee1f9,
  0x00000165f18f1f12, 0x00000165f19bb2aa, 0x0000000008c2580e, 0x00000000003ee1f9]

/-- The node `a = 2400` passes its test. -/
theorem periodNodeOk_node2400 : periodNodeOk periodBounds75 2400 = true := by
  cega

/-- The node `a = 2401` passes its test. -/
theorem periodNodeOk_node2401 : periodNodeOk periodBounds75 2401 = true := by
  cega

/-- The node `a = 2402` passes its test. -/
theorem periodNodeOk_node2402 : periodNodeOk periodBounds75 2402 = true := by
  cega

/-- The node `a = 2403` passes its test. -/
theorem periodNodeOk_node2403 : periodNodeOk periodBounds75 2403 = true := by
  cega

/-- The node `a = 2404` passes its test. -/
theorem periodNodeOk_node2404 : periodNodeOk periodBounds75 2404 = true := by
  cega

/-- The node `a = 2405` passes its test. -/
theorem periodNodeOk_node2405 : periodNodeOk periodBounds75 2405 = true := by
  cega

/-- The node `a = 2406` passes its test. -/
theorem periodNodeOk_node2406 : periodNodeOk periodBounds75 2406 = true := by
  cega

/-- The node `a = 2407` passes its test. -/
theorem periodNodeOk_node2407 : periodNodeOk periodBounds75 2407 = true := by
  cega

/-- The node `a = 2408` passes its test. -/
theorem periodNodeOk_node2408 : periodNodeOk periodBounds75 2408 = true := by
  cega

/-- The node `a = 2409` passes its test. -/
theorem periodNodeOk_node2409 : periodNodeOk periodBounds75 2409 = true := by
  cega

/-- The node `a = 2410` passes its test. -/
theorem periodNodeOk_node2410 : periodNodeOk periodBounds75 2410 = true := by
  cega

/-- The node `a = 2411` passes its test. -/
theorem periodNodeOk_node2411 : periodNodeOk periodBounds75 2411 = true := by
  cega

/-- The node `a = 2412` passes its test. -/
theorem periodNodeOk_node2412 : periodNodeOk periodBounds75 2412 = true := by
  cega

/-- The node `a = 2413` passes its test. -/
theorem periodNodeOk_node2413 : periodNodeOk periodBounds75 2413 = true := by
  cega

/-- The node `a = 2414` passes its test. -/
theorem periodNodeOk_node2414 : periodNodeOk periodBounds75 2414 = true := by
  cega

/-- The node `a = 2415` passes its test. -/
theorem periodNodeOk_node2415 : periodNodeOk periodBounds75 2415 = true := by
  cega

/-- The node `a = 2416` passes its test. -/
theorem periodNodeOk_node2416 : periodNodeOk periodBounds75 2416 = true := by
  cega

/-- The node `a = 2417` passes its test. -/
theorem periodNodeOk_node2417 : periodNodeOk periodBounds75 2417 = true := by
  cega

/-- The node `a = 2418` passes its test. -/
theorem periodNodeOk_node2418 : periodNodeOk periodBounds75 2418 = true := by
  cega

/-- The node `a = 2419` passes its test. -/
theorem periodNodeOk_node2419 : periodNodeOk periodBounds75 2419 = true := by
  cega

/-- The node `a = 2420` passes its test. -/
theorem periodNodeOk_node2420 : periodNodeOk periodBounds75 2420 = true := by
  cega

/-- The node `a = 2421` passes its test. -/
theorem periodNodeOk_node2421 : periodNodeOk periodBounds75 2421 = true := by
  cega

/-- The node `a = 2422` passes its test. -/
theorem periodNodeOk_node2422 : periodNodeOk periodBounds75 2422 = true := by
  cega

/-- The node `a = 2423` passes its test. -/
theorem periodNodeOk_node2423 : periodNodeOk periodBounds75 2423 = true := by
  cega

/-- The node `a = 2424` passes its test. -/
theorem periodNodeOk_node2424 : periodNodeOk periodBounds75 2424 = true := by
  cega

/-- The node `a = 2425` passes its test. -/
theorem periodNodeOk_node2425 : periodNodeOk periodBounds75 2425 = true := by
  cega

/-- The node `a = 2426` passes its test. -/
theorem periodNodeOk_node2426 : periodNodeOk periodBounds75 2426 = true := by
  cega

/-- The node `a = 2427` passes its test. -/
theorem periodNodeOk_node2427 : periodNodeOk periodBounds75 2427 = true := by
  cega

/-- The node `a = 2428` passes its test. -/
theorem periodNodeOk_node2428 : periodNodeOk periodBounds75 2428 = true := by
  cega

/-- The node `a = 2429` passes its test. -/
theorem periodNodeOk_node2429 : periodNodeOk periodBounds75 2429 = true := by
  cega

/-- The node `a = 2430` passes its test. -/
theorem periodNodeOk_node2430 : periodNodeOk periodBounds75 2430 = true := by
  cega

/-- The node `a = 2431` passes its test. -/
theorem periodNodeOk_node2431 : periodNodeOk periodBounds75 2431 = true := by
  cega

/-- The nodes `2400 ≤ a ≤ 2431` pass their tests. -/
theorem periodNodeOk_block75 (a : ℕ) (h₁ : 2400 ≤ a) (h₂ : a < 2432) :
    periodNodeOk periodBounds75 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2400, periodNodeOk_node2401, periodNodeOk_node2402, periodNodeOk_node2403,
    periodNodeOk_node2404, periodNodeOk_node2405, periodNodeOk_node2406, periodNodeOk_node2407,
    periodNodeOk_node2408, periodNodeOk_node2409, periodNodeOk_node2410, periodNodeOk_node2411,
    periodNodeOk_node2412, periodNodeOk_node2413, periodNodeOk_node2414, periodNodeOk_node2415,
    periodNodeOk_node2416, periodNodeOk_node2417, periodNodeOk_node2418, periodNodeOk_node2419,
    periodNodeOk_node2420, periodNodeOk_node2421, periodNodeOk_node2422, periodNodeOk_node2423,
    periodNodeOk_node2424, periodNodeOk_node2425, periodNodeOk_node2426, periodNodeOk_node2427,
    periodNodeOk_node2428, periodNodeOk_node2429, periodNodeOk_node2430, periodNodeOk_node2431]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
