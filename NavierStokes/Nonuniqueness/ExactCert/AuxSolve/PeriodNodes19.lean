/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes7
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 608 to 639 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `608 ≤ a ≤ 639`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `7` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds19`: the stored words of the 32 nodes.
* `periodNodeOk_node608` to `periodNodeOk_node639`: one node each.
* `periodNodeOk_block19`: the 32 nodes together.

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

/-- The stored words of the nodes `608` to `639`: four words of 64 bits a node, a node a line. -/
def periodBounds19 : List ℕ := [
  0x0001f7c6357ae13d, 0x0001f7c6358774d5, 0x00000433917e1e92, 0x00000029d188b8a0,
  0x0001f38cf7a4a944, 0x0001f38cf7b13cdc, 0x00000448b07bb9cc, 0x0000002ae41bb08c,
  0x0001ef29d196ea54, 0x0001ef29d1a37dec, 0x0000045e40912309, 0x0000002bfdc0c17a,
  0x0001ea9dbc279cb1, 0x0001ea9dbc343049, 0x00000474441caa8f, 0x0000002d1ea8d604,
  0x0001e5ea0b3e21d8, 0x0001e5ea0b4ab570, 0x0000048abd87b265, 0x0000002e47063100,
  0x0001e1101ad7316a, 0x0001e1101ae3c502, 0x000004a1af47c271, 0x0000002f770c844a,
  0x0001dc1102c16487, 0x0001dc1102cdf81f, 0x000004b91bdfa739, 0x00000030aef10897,
  0x0001d6ed61b38eee, 0x0001d6ed61c02286, 0x000004d105e068d2, 0x00000031eeea9344,
  0x0001d1a54ade5278, 0x0001d1a54aeae610, 0x000004e96fe9f080, 0x000000333731a79b,
  0x0001cc385953c661, 0x0001cc38596059f9, 0x000005025cab459c, 0x00000034880081f7,
  0x0001c6a5e44ce0f6, 0x0001c6a5e459748e, 0x0000051bcee2619c, 0x00000035e1931c9b,
  0x0001c0ed4838c30f, 0x0001c0ed484556a8, 0x00000535c95bb23c, 0x0000003744272f95,
  0x0001bb0e341a1511, 0x0001bb0e3426a8a9, 0x000005504ef172fa, 0x00000038affc2e28,
  0x0001b508e9f1a28d, 0x0001b508e9fe3625, 0x0000056b628b1042, 0x0000003a2553450d,
  0x0001aede6401ed77, 0x0001aede640e810f, 0x00000587071cc4a0, 0x0000003ba46f5ca2,
  0x0001a89056ec5380, 0x0001a89056f8e718, 0x000005a33fa793e8, 0x0000003d2d952195,
  0x0001a221109c5323, 0x0001a22110a8e6bb, 0x000005c00f39b3e9, 0x0000003ec10b1516,
  0x00019b933bce6280, 0x00019b933bdaf618, 0x000005dd78ef5aa5, 0x000000405f19a420,
  0x000194e995ea5c1b, 0x000194e995f6efb3, 0x000005fb7ff3d45a, 0x00000042080b43d7,
  0x00018e26a793fdb6, 0x00018e26a7a0914e, 0x0000061a2782b45f, 0x00000043bc2c8fc4,
  0x0001874c8f409dd1, 0x0001874c8f4d3169, 0x0000063972e8eea0, 0x000000457bcc6657,
  0x0001805ce8b730d6, 0x0001805ce8c3c46e, 0x000006596585ad33, 0x00000047473c0077,
  0x00017958d5bd478f, 0x00017958d5c9db27, 0x0000067a02cac4e9, 0x000000491ecf01e2,
  0x0001724124dcaffe, 0x0001724124e94396, 0x0000069b4e3cc1c4, 0x0000004b02db81d6,
  0x00016b168cb3ee14, 0x00016b168cc081ac, 0x000006bd4b729b61, 0x0000004cf3ba0d46,
  0x000163d9edfdc7ff, 0x000163d9ee0a5b97, 0x000006dffe153577, 0x0000004ef1c5a560,
  0x00015c8c8d4928fa, 0x00015c8c8d55bc92, 0x0000070369dedc20, 0x00000050fd5bbe32,
  0x000155303778d257, 0x00015530378565ef, 0x00000727929aed3d, 0x0000005316dc4153,
  0x00014dc74918f29a, 0x00014dc749258632, 0x0000074c7c25d6ca, 0x000000553ea997cc,
  0x000146549745fdbb, 0x0001465497529153, 0x000007722a6d8048, 0x000000577528bcea,
  0x00013edb3fb5494a, 0x00013edb3fc1dce2, 0x00000798a1721e91, 0x00000059bac159cf,
  0x0001375e6ad40c4c, 0x0001375e6ae09fe4, 0x000007bfe5475b4e, 0x0000005c0fdde79a]

/-- The node `a = 608` passes its test. -/
theorem periodNodeOk_node608 : periodNodeOk periodBounds19 608 = true := by
  cega

/-- The node `a = 609` passes its test. -/
theorem periodNodeOk_node609 : periodNodeOk periodBounds19 609 = true := by
  cega

/-- The node `a = 610` passes its test. -/
theorem periodNodeOk_node610 : periodNodeOk periodBounds19 610 = true := by
  cega

/-- The node `a = 611` passes its test. -/
theorem periodNodeOk_node611 : periodNodeOk periodBounds19 611 = true := by
  cega

/-- The node `a = 612` passes its test. -/
theorem periodNodeOk_node612 : periodNodeOk periodBounds19 612 = true := by
  cega

/-- The node `a = 613` passes its test. -/
theorem periodNodeOk_node613 : periodNodeOk periodBounds19 613 = true := by
  cega

/-- The node `a = 614` passes its test. -/
theorem periodNodeOk_node614 : periodNodeOk periodBounds19 614 = true := by
  cega

/-- The node `a = 615` passes its test. -/
theorem periodNodeOk_node615 : periodNodeOk periodBounds19 615 = true := by
  cega

/-- The node `a = 616` passes its test. -/
theorem periodNodeOk_node616 : periodNodeOk periodBounds19 616 = true := by
  cega

/-- The node `a = 617` passes its test. -/
theorem periodNodeOk_node617 : periodNodeOk periodBounds19 617 = true := by
  cega

/-- The node `a = 618` passes its test. -/
theorem periodNodeOk_node618 : periodNodeOk periodBounds19 618 = true := by
  cega

/-- The node `a = 619` passes its test. -/
theorem periodNodeOk_node619 : periodNodeOk periodBounds19 619 = true := by
  cega

/-- The node `a = 620` passes its test. -/
theorem periodNodeOk_node620 : periodNodeOk periodBounds19 620 = true := by
  cega

/-- The node `a = 621` passes its test. -/
theorem periodNodeOk_node621 : periodNodeOk periodBounds19 621 = true := by
  cega

/-- The node `a = 622` passes its test. -/
theorem periodNodeOk_node622 : periodNodeOk periodBounds19 622 = true := by
  cega

/-- The node `a = 623` passes its test. -/
theorem periodNodeOk_node623 : periodNodeOk periodBounds19 623 = true := by
  cega

/-- The node `a = 624` passes its test. -/
theorem periodNodeOk_node624 : periodNodeOk periodBounds19 624 = true := by
  cega

/-- The node `a = 625` passes its test. -/
theorem periodNodeOk_node625 : periodNodeOk periodBounds19 625 = true := by
  cega

/-- The node `a = 626` passes its test. -/
theorem periodNodeOk_node626 : periodNodeOk periodBounds19 626 = true := by
  cega

/-- The node `a = 627` passes its test. -/
theorem periodNodeOk_node627 : periodNodeOk periodBounds19 627 = true := by
  cega

/-- The node `a = 628` passes its test. -/
theorem periodNodeOk_node628 : periodNodeOk periodBounds19 628 = true := by
  cega

/-- The node `a = 629` passes its test. -/
theorem periodNodeOk_node629 : periodNodeOk periodBounds19 629 = true := by
  cega

/-- The node `a = 630` passes its test. -/
theorem periodNodeOk_node630 : periodNodeOk periodBounds19 630 = true := by
  cega

/-- The node `a = 631` passes its test. -/
theorem periodNodeOk_node631 : periodNodeOk periodBounds19 631 = true := by
  cega

/-- The node `a = 632` passes its test. -/
theorem periodNodeOk_node632 : periodNodeOk periodBounds19 632 = true := by
  cega

/-- The node `a = 633` passes its test. -/
theorem periodNodeOk_node633 : periodNodeOk periodBounds19 633 = true := by
  cega

/-- The node `a = 634` passes its test. -/
theorem periodNodeOk_node634 : periodNodeOk periodBounds19 634 = true := by
  cega

/-- The node `a = 635` passes its test. -/
theorem periodNodeOk_node635 : periodNodeOk periodBounds19 635 = true := by
  cega

/-- The node `a = 636` passes its test. -/
theorem periodNodeOk_node636 : periodNodeOk periodBounds19 636 = true := by
  cega

/-- The node `a = 637` passes its test. -/
theorem periodNodeOk_node637 : periodNodeOk periodBounds19 637 = true := by
  cega

/-- The node `a = 638` passes its test. -/
theorem periodNodeOk_node638 : periodNodeOk periodBounds19 638 = true := by
  cega

/-- The node `a = 639` passes its test. -/
theorem periodNodeOk_node639 : periodNodeOk periodBounds19 639 = true := by
  cega

/-- The nodes `608 ≤ a ≤ 639` pass their tests. -/
theorem periodNodeOk_block19 (a : ℕ) (h₁ : 608 ≤ a) (h₂ : a < 640) :
    periodNodeOk periodBounds19 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node608, periodNodeOk_node609, periodNodeOk_node610, periodNodeOk_node611,
    periodNodeOk_node612, periodNodeOk_node613, periodNodeOk_node614, periodNodeOk_node615,
    periodNodeOk_node616, periodNodeOk_node617, periodNodeOk_node618, periodNodeOk_node619,
    periodNodeOk_node620, periodNodeOk_node621, periodNodeOk_node622, periodNodeOk_node623,
    periodNodeOk_node624, periodNodeOk_node625, periodNodeOk_node626, periodNodeOk_node627,
    periodNodeOk_node628, periodNodeOk_node629, periodNodeOk_node630, periodNodeOk_node631,
    periodNodeOk_node632, periodNodeOk_node633, periodNodeOk_node634, periodNodeOk_node635,
    periodNodeOk_node636, periodNodeOk_node637, periodNodeOk_node638, periodNodeOk_node639]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
