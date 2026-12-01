/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes232
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7808 to 7839 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7808 ≤ a ≤ 7839`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `232` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds244`: the stored words of the 32 nodes.
* `periodNodeOk_node7808` to `periodNodeOk_node7839`: one node each.
* `periodNodeOk_block244`: the 32 nodes together.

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

/-- The stored words of the nodes `7808` to `7839`: four words of 64 bits a node, a node a line. -/
def periodBounds244 : List ℕ := [
  0x001eafb2a9651366, 0x001eafb2a971a6fe, 0x00000006b5544b73, 0x000000004d3b6465,
  0x001f15fe124d7ac6, 0x001f15fe125a0e5e, 0x000000069ed916b1, 0x000000004cb0ff60,
  0x001f7ca0f6ce6d89, 0x001f7ca0f6db0121, 0x0000000688788352, 0x000000004c25e14c,
  0x001fe38f64a58ff8, 0x001fe38f64b22390, 0x000000067232f4c6, 0x000000004b9a0c1d,
  0x00204ac176497a11, 0x00204ac176560da9, 0x000000065c0883ae, 0x000000004b0d6fb7,
  0x0020b232c5f301a4, 0x0020b232c5ff953c, 0x0000000645f91def, 0x000000004a7fef26,
  0x002119e124e18fd3, 0x002119e124ee236b, 0x000000063004afcb, 0x0000000049f168b9,
  0x002181cae4179a75, 0x002181cae4242e0d, 0x000000061a2b4d19, 0x000000004961bf40,
  0x0021e9ed13e4274a, 0x0021e9ed13f0bae2, 0x00000006046d51d1, 0x0000000048d0e272,
  0x002252422042f49f, 0x00225242204f8837, 0x00000005eecb72b6, 0x00000000483ed493,
  0x0022bac11a5d8763, 0x0022bac11a6a1afb, 0x00000005d946ba60, 0x0000000047abac08,
  0x0023235dd8d32ba4, 0x0023235dd8dfbf3c, 0x00000005c3e0730a, 0x0000000047179081,
  0x00238c09e9462140, 0x00238c09e952b4d8, 0x00000005ae9a01ce, 0x000000004682b43c,
  0x0023f4b61f9aecda, 0x0023f4b61fa78072, 0x000000059974bb27, 0x0000000045ed4aed,
  0x00245d546be980e1, 0x00245d546bf61479, 0x000000058471ba20, 0x0000000045578045,
  0x0024c5d98f6c84ae, 0x0024c5d98f791846, 0x000000056f91c302, 0x0000000044c17024,
  0x00252e3e4f7da365, 0x00252e3e4f8a36fd, 0x000000055ad537f1, 0x00000000442b2233,
  0x0025967fe360648d, 0x0025967fe36cf825, 0x00000005463c2202, 0x00000000439489ca,
  0x0025fe9f87a6ea5b, 0x0025fe9f87b37df3, 0x0000000531c64cfd, 0x0000000042fd8a4c,
  0x002666a154f35df4, 0x002666a154fff18c, 0x000000051d736ffa, 0x000000004265ff01,
  0x0026ce8aa2cc34f7, 0x0026ce8aa2d8c88f, 0x0000000509435a25, 0x0000000041cdc4dc,
  0x0027366057b7ccea, 0x0027366057c46082, 0x00000004f5361a14, 0x000000004134c3fb,
  0x00279e2588e947a9, 0x00279e2588f5db41, 0x00000004e14c1708, 0x00000000409af6e1,
  0x002805dab6bd7dae, 0x002805dab6ca1146, 0x00000004cd86167c, 0x0000000040006da5,
  0x00286d7dce407228, 0x00286d7dce4d05c0, 0x00000004b9e52c9d, 0x000000003f654c63,
  0x0028d50aeba24094, 0x0028d50aebaed42c, 0x00000004a66a9acf, 0x000000003ec9c531,
  0x00293c7daf1e71dd, 0x00293c7daf2b0575, 0x000000049317a370, 0x000000003e2e0ef6,
  0x0029a3d2d5e297b5, 0x0029a3d2d5ef2b4d, 0x000000047fed5c60, 0x000000003d925b1f,
  0x002a0b09b9cf6b09, 0x002a0b09b9dbfea1, 0x000000046cec8a32, 0x000000003cf6cc6f,
  0x002a72256168039f, 0x002a722561749738, 0x000000045a158c0a, 0x000000003c5b70f2,
  0x002ad92ce44946d4, 0x002ad92ce455da6c, 0x0000000447685c96, 0x000000003bc04060,
  0x002b402b121241d4, 0x002b402b121ed56c, 0x0000000434e4a81d, 0x000000003b251f4c]

/-- The node `a = 7808` passes its test. -/
theorem periodNodeOk_node7808 : periodNodeOk periodBounds244 7808 = true := by
  cega

/-- The node `a = 7809` passes its test. -/
theorem periodNodeOk_node7809 : periodNodeOk periodBounds244 7809 = true := by
  cega

/-- The node `a = 7810` passes its test. -/
theorem periodNodeOk_node7810 : periodNodeOk periodBounds244 7810 = true := by
  cega

/-- The node `a = 7811` passes its test. -/
theorem periodNodeOk_node7811 : periodNodeOk periodBounds244 7811 = true := by
  cega

/-- The node `a = 7812` passes its test. -/
theorem periodNodeOk_node7812 : periodNodeOk periodBounds244 7812 = true := by
  cega

/-- The node `a = 7813` passes its test. -/
theorem periodNodeOk_node7813 : periodNodeOk periodBounds244 7813 = true := by
  cega

/-- The node `a = 7814` passes its test. -/
theorem periodNodeOk_node7814 : periodNodeOk periodBounds244 7814 = true := by
  cega

/-- The node `a = 7815` passes its test. -/
theorem periodNodeOk_node7815 : periodNodeOk periodBounds244 7815 = true := by
  cega

/-- The node `a = 7816` passes its test. -/
theorem periodNodeOk_node7816 : periodNodeOk periodBounds244 7816 = true := by
  cega

/-- The node `a = 7817` passes its test. -/
theorem periodNodeOk_node7817 : periodNodeOk periodBounds244 7817 = true := by
  cega

/-- The node `a = 7818` passes its test. -/
theorem periodNodeOk_node7818 : periodNodeOk periodBounds244 7818 = true := by
  cega

/-- The node `a = 7819` passes its test. -/
theorem periodNodeOk_node7819 : periodNodeOk periodBounds244 7819 = true := by
  cega

/-- The node `a = 7820` passes its test. -/
theorem periodNodeOk_node7820 : periodNodeOk periodBounds244 7820 = true := by
  cega

/-- The node `a = 7821` passes its test. -/
theorem periodNodeOk_node7821 : periodNodeOk periodBounds244 7821 = true := by
  cega

/-- The node `a = 7822` passes its test. -/
theorem periodNodeOk_node7822 : periodNodeOk periodBounds244 7822 = true := by
  cega

/-- The node `a = 7823` passes its test. -/
theorem periodNodeOk_node7823 : periodNodeOk periodBounds244 7823 = true := by
  cega

/-- The node `a = 7824` passes its test. -/
theorem periodNodeOk_node7824 : periodNodeOk periodBounds244 7824 = true := by
  cega

/-- The node `a = 7825` passes its test. -/
theorem periodNodeOk_node7825 : periodNodeOk periodBounds244 7825 = true := by
  cega

/-- The node `a = 7826` passes its test. -/
theorem periodNodeOk_node7826 : periodNodeOk periodBounds244 7826 = true := by
  cega

/-- The node `a = 7827` passes its test. -/
theorem periodNodeOk_node7827 : periodNodeOk periodBounds244 7827 = true := by
  cega

/-- The node `a = 7828` passes its test. -/
theorem periodNodeOk_node7828 : periodNodeOk periodBounds244 7828 = true := by
  cega

/-- The node `a = 7829` passes its test. -/
theorem periodNodeOk_node7829 : periodNodeOk periodBounds244 7829 = true := by
  cega

/-- The node `a = 7830` passes its test. -/
theorem periodNodeOk_node7830 : periodNodeOk periodBounds244 7830 = true := by
  cega

/-- The node `a = 7831` passes its test. -/
theorem periodNodeOk_node7831 : periodNodeOk periodBounds244 7831 = true := by
  cega

/-- The node `a = 7832` passes its test. -/
theorem periodNodeOk_node7832 : periodNodeOk periodBounds244 7832 = true := by
  cega

/-- The node `a = 7833` passes its test. -/
theorem periodNodeOk_node7833 : periodNodeOk periodBounds244 7833 = true := by
  cega

/-- The node `a = 7834` passes its test. -/
theorem periodNodeOk_node7834 : periodNodeOk periodBounds244 7834 = true := by
  cega

/-- The node `a = 7835` passes its test. -/
theorem periodNodeOk_node7835 : periodNodeOk periodBounds244 7835 = true := by
  cega

/-- The node `a = 7836` passes its test. -/
theorem periodNodeOk_node7836 : periodNodeOk periodBounds244 7836 = true := by
  cega

/-- The node `a = 7837` passes its test. -/
theorem periodNodeOk_node7837 : periodNodeOk periodBounds244 7837 = true := by
  cega

/-- The node `a = 7838` passes its test. -/
theorem periodNodeOk_node7838 : periodNodeOk periodBounds244 7838 = true := by
  cega

/-- The node `a = 7839` passes its test. -/
theorem periodNodeOk_node7839 : periodNodeOk periodBounds244 7839 = true := by
  cega

/-- The nodes `7808 ≤ a ≤ 7839` pass their tests. -/
theorem periodNodeOk_block244 (a : ℕ) (h₁ : 7808 ≤ a) (h₂ : a < 7840) :
    periodNodeOk periodBounds244 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7808, periodNodeOk_node7809, periodNodeOk_node7810, periodNodeOk_node7811,
    periodNodeOk_node7812, periodNodeOk_node7813, periodNodeOk_node7814, periodNodeOk_node7815,
    periodNodeOk_node7816, periodNodeOk_node7817, periodNodeOk_node7818, periodNodeOk_node7819,
    periodNodeOk_node7820, periodNodeOk_node7821, periodNodeOk_node7822, periodNodeOk_node7823,
    periodNodeOk_node7824, periodNodeOk_node7825, periodNodeOk_node7826, periodNodeOk_node7827,
    periodNodeOk_node7828, periodNodeOk_node7829, periodNodeOk_node7830, periodNodeOk_node7831,
    periodNodeOk_node7832, periodNodeOk_node7833, periodNodeOk_node7834, periodNodeOk_node7835,
    periodNodeOk_node7836, periodNodeOk_node7837, periodNodeOk_node7838, periodNodeOk_node7839]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
