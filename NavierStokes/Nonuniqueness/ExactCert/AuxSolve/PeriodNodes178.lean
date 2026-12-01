/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes166
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5696 to 5727 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5696 ≤ a ≤ 5727`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `166` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds178`: the stored words of the 32 nodes.
* `periodNodeOk_node5696` to `periodNodeOk_node5727`: one node each.
* `periodNodeOk_block178`: the 32 nodes together.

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

/-- The stored words of the nodes `5696` to `5727`: four words of 64 bits a node, a node a line. -/
def periodBounds178 : List ℕ := [
  0x0000005c442c98ab, 0x0000005c44392c43, 0x0000000001d7a971, 0x00000000003ee1f4,
  0x0000005ba4f746bc, 0x0000005ba503da54, 0x0000000001cfd277, 0x00000000003ee1f4,
  0x0000005b072681e0, 0x0000005b07331578, 0x0000000001c819bd, 0x00000000003ee1f4,
  0x0000005a6a4ff630, 0x0000005a6a5c89c8, 0x0000000001c07e46, 0x00000000003ee1f4,
  0x00000059cdfb4981, 0x00000059ce07dd19, 0x0000000001b8fffa, 0x00000000003ee1f4,
  0x0000005931bc562e, 0x0000005931c8e9c6, 0x0000000001b19f8d, 0x00000000003ee1f4,
  0x00000058954a7723, 0x0000005895570abb, 0x0000000001aa5e33, 0x00000000003ee1f4,
  0x00000057f88fd20a, 0x00000057f89c65a2, 0x0000000001a33d47, 0x00000000003ee1f4,
  0x000000575bad6271, 0x000000575bb9f609, 0x00000000019c3de0, 0x00000000003ee1f4,
  0x00000056bef30d57, 0x00000056beffa0ef, 0x000000000195607d, 0x00000000003ee1f4,
  0x0000005622cda1ed, 0x0000005622da3585, 0x00000000018ea4d4, 0x00000000003ee1f4,
  0x0000005587aecfb9, 0x0000005587bb6351, 0x00000000018809cd, 0x00000000003ee1f4,
  0x00000054edf45470, 0x00000054ee00e808, 0x0000000001818da7, 0x00000000003ee1f4,
  0x0000005455d3bc69, 0x0000005455e05001, 0x00000000017b2e48, 0x00000000003ee1f4,
  0x00000053bf4f08cc, 0x00000053bf5b9c64, 0x000000000174e998, 0x00000000003ee1f4,
  0x000000532a349e8e, 0x000000532a413226, 0x00000000016ebde0, 0x00000000003ee1f4,
  0x00000052962a6e97, 0x000000529637022f, 0x000000000168aa0e, 0x00000000003ee1f4,
  0x0000005202c1d548, 0x0000005202ce68e0, 0x000000000162add9, 0x00000000003ee1f4,
  0x000000516f8fc82d, 0x000000516f9c5bc5, 0x00000000015cc9b5, 0x00000000003ee1f4,
  0x00000050dc43fbc5, 0x00000050dc508f5d, 0x000000000156fe9c, 0x00000000003ee1f4,
  0x0000005048b9f1b6, 0x0000005048c6854e, 0x0000000001514dc3, 0x00000000003ee1f4,
  0x0000004fb50047b1, 0x0000004fb50cdb49, 0x00000000014bb83c, 0x00000000003ee1f4,
  0x0000004f2154d1c0, 0x0000004f21616558, 0x0000000001463eaa, 0x00000000003ee1f4,
  0x0000004e8e1682c9, 0x0000004e8e231661, 0x000000000140e106, 0x00000000003ee1f4,
  0x0000004dfbb05605, 0x0000004dfbbce99d, 0x00000000013b9e92, 0x00000000003ee1f4,
  0x0000004d6a81def2, 0x0000004d6a8e728a, 0x00000000013675f0, 0x00000000003ee1f4,
  0x0000004cdaca93f1, 0x0000004cdad72789, 0x000000000131655e, 0x00000000003ee1f4,
  0x0000004c4c9c42ea, 0x0000004c4ca8d682, 0x00000000012c6b01, 0x00000000003ee1f4,
  0x0000004bbfd78cb5, 0x0000004bbfe4204d, 0x000000000127853e, 0x00000000003ee1f4,
  0x0000004b343316b6, 0x0000004b343faa4e, 0x000000000122b2fc, 0x00000000003ee1f4,
  0x0000004aa94bce38, 0x0000004aa95861d0, 0x00000000011df3ca, 0x00000000003ee1f4,
  0x0000004a1eba9f02, 0x0000004a1ec7329a, 0x00000000011947e5, 0x00000000003ee1f4]

/-- The node `a = 5696` passes its test. -/
theorem periodNodeOk_node5696 : periodNodeOk periodBounds178 5696 = true := by
  cega

/-- The node `a = 5697` passes its test. -/
theorem periodNodeOk_node5697 : periodNodeOk periodBounds178 5697 = true := by
  cega

/-- The node `a = 5698` passes its test. -/
theorem periodNodeOk_node5698 : periodNodeOk periodBounds178 5698 = true := by
  cega

/-- The node `a = 5699` passes its test. -/
theorem periodNodeOk_node5699 : periodNodeOk periodBounds178 5699 = true := by
  cega

/-- The node `a = 5700` passes its test. -/
theorem periodNodeOk_node5700 : periodNodeOk periodBounds178 5700 = true := by
  cega

/-- The node `a = 5701` passes its test. -/
theorem periodNodeOk_node5701 : periodNodeOk periodBounds178 5701 = true := by
  cega

/-- The node `a = 5702` passes its test. -/
theorem periodNodeOk_node5702 : periodNodeOk periodBounds178 5702 = true := by
  cega

/-- The node `a = 5703` passes its test. -/
theorem periodNodeOk_node5703 : periodNodeOk periodBounds178 5703 = true := by
  cega

/-- The node `a = 5704` passes its test. -/
theorem periodNodeOk_node5704 : periodNodeOk periodBounds178 5704 = true := by
  cega

/-- The node `a = 5705` passes its test. -/
theorem periodNodeOk_node5705 : periodNodeOk periodBounds178 5705 = true := by
  cega

/-- The node `a = 5706` passes its test. -/
theorem periodNodeOk_node5706 : periodNodeOk periodBounds178 5706 = true := by
  cega

/-- The node `a = 5707` passes its test. -/
theorem periodNodeOk_node5707 : periodNodeOk periodBounds178 5707 = true := by
  cega

/-- The node `a = 5708` passes its test. -/
theorem periodNodeOk_node5708 : periodNodeOk periodBounds178 5708 = true := by
  cega

/-- The node `a = 5709` passes its test. -/
theorem periodNodeOk_node5709 : periodNodeOk periodBounds178 5709 = true := by
  cega

/-- The node `a = 5710` passes its test. -/
theorem periodNodeOk_node5710 : periodNodeOk periodBounds178 5710 = true := by
  cega

/-- The node `a = 5711` passes its test. -/
theorem periodNodeOk_node5711 : periodNodeOk periodBounds178 5711 = true := by
  cega

/-- The node `a = 5712` passes its test. -/
theorem periodNodeOk_node5712 : periodNodeOk periodBounds178 5712 = true := by
  cega

/-- The node `a = 5713` passes its test. -/
theorem periodNodeOk_node5713 : periodNodeOk periodBounds178 5713 = true := by
  cega

/-- The node `a = 5714` passes its test. -/
theorem periodNodeOk_node5714 : periodNodeOk periodBounds178 5714 = true := by
  cega

/-- The node `a = 5715` passes its test. -/
theorem periodNodeOk_node5715 : periodNodeOk periodBounds178 5715 = true := by
  cega

/-- The node `a = 5716` passes its test. -/
theorem periodNodeOk_node5716 : periodNodeOk periodBounds178 5716 = true := by
  cega

/-- The node `a = 5717` passes its test. -/
theorem periodNodeOk_node5717 : periodNodeOk periodBounds178 5717 = true := by
  cega

/-- The node `a = 5718` passes its test. -/
theorem periodNodeOk_node5718 : periodNodeOk periodBounds178 5718 = true := by
  cega

/-- The node `a = 5719` passes its test. -/
theorem periodNodeOk_node5719 : periodNodeOk periodBounds178 5719 = true := by
  cega

/-- The node `a = 5720` passes its test. -/
theorem periodNodeOk_node5720 : periodNodeOk periodBounds178 5720 = true := by
  cega

/-- The node `a = 5721` passes its test. -/
theorem periodNodeOk_node5721 : periodNodeOk periodBounds178 5721 = true := by
  cega

/-- The node `a = 5722` passes its test. -/
theorem periodNodeOk_node5722 : periodNodeOk periodBounds178 5722 = true := by
  cega

/-- The node `a = 5723` passes its test. -/
theorem periodNodeOk_node5723 : periodNodeOk periodBounds178 5723 = true := by
  cega

/-- The node `a = 5724` passes its test. -/
theorem periodNodeOk_node5724 : periodNodeOk periodBounds178 5724 = true := by
  cega

/-- The node `a = 5725` passes its test. -/
theorem periodNodeOk_node5725 : periodNodeOk periodBounds178 5725 = true := by
  cega

/-- The node `a = 5726` passes its test. -/
theorem periodNodeOk_node5726 : periodNodeOk periodBounds178 5726 = true := by
  cega

/-- The node `a = 5727` passes its test. -/
theorem periodNodeOk_node5727 : periodNodeOk periodBounds178 5727 = true := by
  cega

/-- The nodes `5696 ≤ a ≤ 5727` pass their tests. -/
theorem periodNodeOk_block178 (a : ℕ) (h₁ : 5696 ≤ a) (h₂ : a < 5728) :
    periodNodeOk periodBounds178 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5696, periodNodeOk_node5697, periodNodeOk_node5698, periodNodeOk_node5699,
    periodNodeOk_node5700, periodNodeOk_node5701, periodNodeOk_node5702, periodNodeOk_node5703,
    periodNodeOk_node5704, periodNodeOk_node5705, periodNodeOk_node5706, periodNodeOk_node5707,
    periodNodeOk_node5708, periodNodeOk_node5709, periodNodeOk_node5710, periodNodeOk_node5711,
    periodNodeOk_node5712, periodNodeOk_node5713, periodNodeOk_node5714, periodNodeOk_node5715,
    periodNodeOk_node5716, periodNodeOk_node5717, periodNodeOk_node5718, periodNodeOk_node5719,
    periodNodeOk_node5720, periodNodeOk_node5721, periodNodeOk_node5722, periodNodeOk_node5723,
    periodNodeOk_node5724, periodNodeOk_node5725, periodNodeOk_node5726, periodNodeOk_node5727]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
