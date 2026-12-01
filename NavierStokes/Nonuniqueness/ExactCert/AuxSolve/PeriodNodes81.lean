/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes69
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2592 to 2623 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2592 ≤ a ≤ 2623`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `69` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds81`: the stored words of the 32 nodes.
* `periodNodeOk_node2592` to `periodNodeOk_node2623`: one node each.
* `periodNodeOk_block81`: the 32 nodes together.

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

/-- The stored words of the nodes `2592` to `2623`: four words of 64 bits a node, a node a line. -/
def periodBounds81 : List ℕ := [
  0x0000092e6dfdffa5, 0x0000092e6e0a933d, 0x000000006cd267d6, 0x00000000003ee613,
  0x0000094af293f5e1, 0x0000094af2a08979, 0x000000006e9f1bf9, 0x00000000003ee632,
  0x00000967e02ccdec, 0x00000967e0396184, 0x0000000070743202, 0x00000000003ee653,
  0x000009852ede293b, 0x000009852eeabcd3, 0x000000007251cfd8, 0x00000000003ee676,
  0x000009a2d548db7a, 0x000009a2d5556f12, 0x00000000743815e6, 0x00000000003ee69c,
  0x000009c0cae54583, 0x000009c0caf1d91b, 0x000000007627215b, 0x00000000003ee6c4,
  0x000009df0a2c8645, 0x000009df0a3919dd, 0x00000000781f0f6f, 0x00000000003ee6ee,
  0x000009fd92236398, 0x000009fd922ff730, 0x000000007a2000df, 0x00000000003ee71a,
  0x00000a1c66ec46cc, 0x00000a1c66f8da64, 0x000000007c2a1ced, 0x00000000003ee746,
  0x00000a3b913b2f67, 0x00000a3b9147c2ff, 0x000000007e3d933a, 0x00000000003ee773,
  0x00000a5b1cc56ec7, 0x00000a5b1cd2025f, 0x00000000805a9bfc, 0x00000000003ee7a0,
  0x00000a7b16013c18, 0x00000a7b160dcfb0, 0x0000000082817699, 0x00000000003ee7cc,
  0x00000a9b87b18556, 0x00000a9b87be18ee, 0x0000000084b266d3, 0x00000000003ee7f9,
  0x00000abc78c7ac9f, 0x00000abc78d44037, 0x0000000086edb141, 0x00000000003ee826,
  0x00000addeb140fa0, 0x00000addeb20a338, 0x00000000893397bd, 0x00000000003ee855,
  0x00000affdb12c848, 0x00000affdb1f5be0, 0x000000008b8456ab, 0x00000000003ee886,
  0x00000b2240e52711, 0x00000b2240f1baa9, 0x000000008de023ae, 0x00000000003ee8ba,
  0x00000b451246c87f, 0x00000b4512535c17, 0x0000000090472e19, 0x00000000003ee8f1,
  0x00000b684514da62, 0x00000b6845216dfa, 0x0000000092b9a117, 0x00000000003ee92c,
  0x00000b8bd1dba016, 0x00000b8bd1e833ae, 0x000000009537a70c, 0x00000000003ee96b,
  0x00000bafb5d9ca94, 0x00000bafb5e65e2c, 0x0000000097c16d7e, 0x00000000003ee9ac,
  0x00000bd3f404c14d, 0x00000bd3f41154e5, 0x000000009a5728aa, 0x00000000003ee9ee,
  0x00000bf894cf494f, 0x00000bf894dbdce7, 0x000000009cf915fa, 0x00000000003eea32,
  0x00000c1da4b97361, 0x00000c1da4c606f9, 0x000000009fa77ccf, 0x00000000003eea76,
  0x00000c4331f5e684, 0x00000c4332027a1c, 0x00000000a262ad69, 0x00000000003eeaba,
  0x00000c6949a5d69d, 0x00000c6949b26a35, 0x00000000a52afe30, 0x00000000003eeafe,
  0x00000c8ff5462ee3, 0x00000c8ff552c27b, 0x00000000a800c7df, 0x00000000003eeb43,
  0x00000cb738dfefe2, 0x00000cb738ec837a, 0x00000000aae46181, 0x00000000003eeb8a,
  0x00000cdf126528eb, 0x00000cdf1271bc83, 0x00000000add61d11, 0x00000000003eebd3,
  0x00000d077a63d1c5, 0x00000d077a70655d, 0x00000000b0d6458d, 0x00000000003eec20,
  0x00000d3065ed9584, 0x00000d3065fa291c, 0x00000000b3e51eee, 0x00000000003eec72,
  0x00000d59c94f1b67, 0x00000d59c95baeff, 0x00000000b702e813, 0x00000000003eecca]

/-- The node `a = 2592` passes its test. -/
theorem periodNodeOk_node2592 : periodNodeOk periodBounds81 2592 = true := by
  cega

/-- The node `a = 2593` passes its test. -/
theorem periodNodeOk_node2593 : periodNodeOk periodBounds81 2593 = true := by
  cega

/-- The node `a = 2594` passes its test. -/
theorem periodNodeOk_node2594 : periodNodeOk periodBounds81 2594 = true := by
  cega

/-- The node `a = 2595` passes its test. -/
theorem periodNodeOk_node2595 : periodNodeOk periodBounds81 2595 = true := by
  cega

/-- The node `a = 2596` passes its test. -/
theorem periodNodeOk_node2596 : periodNodeOk periodBounds81 2596 = true := by
  cega

/-- The node `a = 2597` passes its test. -/
theorem periodNodeOk_node2597 : periodNodeOk periodBounds81 2597 = true := by
  cega

/-- The node `a = 2598` passes its test. -/
theorem periodNodeOk_node2598 : periodNodeOk periodBounds81 2598 = true := by
  cega

/-- The node `a = 2599` passes its test. -/
theorem periodNodeOk_node2599 : periodNodeOk periodBounds81 2599 = true := by
  cega

/-- The node `a = 2600` passes its test. -/
theorem periodNodeOk_node2600 : periodNodeOk periodBounds81 2600 = true := by
  cega

/-- The node `a = 2601` passes its test. -/
theorem periodNodeOk_node2601 : periodNodeOk periodBounds81 2601 = true := by
  cega

/-- The node `a = 2602` passes its test. -/
theorem periodNodeOk_node2602 : periodNodeOk periodBounds81 2602 = true := by
  cega

/-- The node `a = 2603` passes its test. -/
theorem periodNodeOk_node2603 : periodNodeOk periodBounds81 2603 = true := by
  cega

/-- The node `a = 2604` passes its test. -/
theorem periodNodeOk_node2604 : periodNodeOk periodBounds81 2604 = true := by
  cega

/-- The node `a = 2605` passes its test. -/
theorem periodNodeOk_node2605 : periodNodeOk periodBounds81 2605 = true := by
  cega

/-- The node `a = 2606` passes its test. -/
theorem periodNodeOk_node2606 : periodNodeOk periodBounds81 2606 = true := by
  cega

/-- The node `a = 2607` passes its test. -/
theorem periodNodeOk_node2607 : periodNodeOk periodBounds81 2607 = true := by
  cega

/-- The node `a = 2608` passes its test. -/
theorem periodNodeOk_node2608 : periodNodeOk periodBounds81 2608 = true := by
  cega

/-- The node `a = 2609` passes its test. -/
theorem periodNodeOk_node2609 : periodNodeOk periodBounds81 2609 = true := by
  cega

/-- The node `a = 2610` passes its test. -/
theorem periodNodeOk_node2610 : periodNodeOk periodBounds81 2610 = true := by
  cega

/-- The node `a = 2611` passes its test. -/
theorem periodNodeOk_node2611 : periodNodeOk periodBounds81 2611 = true := by
  cega

/-- The node `a = 2612` passes its test. -/
theorem periodNodeOk_node2612 : periodNodeOk periodBounds81 2612 = true := by
  cega

/-- The node `a = 2613` passes its test. -/
theorem periodNodeOk_node2613 : periodNodeOk periodBounds81 2613 = true := by
  cega

/-- The node `a = 2614` passes its test. -/
theorem periodNodeOk_node2614 : periodNodeOk periodBounds81 2614 = true := by
  cega

/-- The node `a = 2615` passes its test. -/
theorem periodNodeOk_node2615 : periodNodeOk periodBounds81 2615 = true := by
  cega

/-- The node `a = 2616` passes its test. -/
theorem periodNodeOk_node2616 : periodNodeOk periodBounds81 2616 = true := by
  cega

/-- The node `a = 2617` passes its test. -/
theorem periodNodeOk_node2617 : periodNodeOk periodBounds81 2617 = true := by
  cega

/-- The node `a = 2618` passes its test. -/
theorem periodNodeOk_node2618 : periodNodeOk periodBounds81 2618 = true := by
  cega

/-- The node `a = 2619` passes its test. -/
theorem periodNodeOk_node2619 : periodNodeOk periodBounds81 2619 = true := by
  cega

/-- The node `a = 2620` passes its test. -/
theorem periodNodeOk_node2620 : periodNodeOk periodBounds81 2620 = true := by
  cega

/-- The node `a = 2621` passes its test. -/
theorem periodNodeOk_node2621 : periodNodeOk periodBounds81 2621 = true := by
  cega

/-- The node `a = 2622` passes its test. -/
theorem periodNodeOk_node2622 : periodNodeOk periodBounds81 2622 = true := by
  cega

/-- The node `a = 2623` passes its test. -/
theorem periodNodeOk_node2623 : periodNodeOk periodBounds81 2623 = true := by
  cega

/-- The nodes `2592 ≤ a ≤ 2623` pass their tests. -/
theorem periodNodeOk_block81 (a : ℕ) (h₁ : 2592 ≤ a) (h₂ : a < 2624) :
    periodNodeOk periodBounds81 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2592, periodNodeOk_node2593, periodNodeOk_node2594, periodNodeOk_node2595,
    periodNodeOk_node2596, periodNodeOk_node2597, periodNodeOk_node2598, periodNodeOk_node2599,
    periodNodeOk_node2600, periodNodeOk_node2601, periodNodeOk_node2602, periodNodeOk_node2603,
    periodNodeOk_node2604, periodNodeOk_node2605, periodNodeOk_node2606, periodNodeOk_node2607,
    periodNodeOk_node2608, periodNodeOk_node2609, periodNodeOk_node2610, periodNodeOk_node2611,
    periodNodeOk_node2612, periodNodeOk_node2613, periodNodeOk_node2614, periodNodeOk_node2615,
    periodNodeOk_node2616, periodNodeOk_node2617, periodNodeOk_node2618, periodNodeOk_node2619,
    periodNodeOk_node2620, periodNodeOk_node2621, periodNodeOk_node2622, periodNodeOk_node2623]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
