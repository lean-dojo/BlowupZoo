/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes170
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5824 to 5855 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5824 ≤ a ≤ 5855`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `170` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds182`: the stored words of the 32 nodes.
* `periodNodeOk_node5824` to `periodNodeOk_node5855`: one node each.
* `periodNodeOk_block182`: the 32 nodes together.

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

/-- The stored words of the nodes `5824` to `5855`: four words of 64 bits a node, a node a line. -/
def periodBounds182 : List ℕ := [
  0x0000001ff1f111fd, 0x0000001ff1fda595, 0x000000000051e07d, 0x00000000003ee1f4,
  0x0000001f9c1ba43d, 0x0000001f9c2837d5, 0x0000000000514d94, 0x00000000003ee1f4,
  0x0000001f46b9a5aa, 0x0000001f46c63942, 0x000000000050bf42, 0x00000000003ee1f4,
  0x0000001ef1ff2994, 0x0000001ef20bbd2c, 0x000000000050353e, 0x00000000003ee1f4,
  0x0000001e9e168827, 0x0000001e9e231bbf, 0x00000000004faf1d, 0x00000000003ee1f4,
  0x0000001e4b17568d, 0x0000001e4b23ea25, 0x00000000004f2c65, 0x00000000003ee1f4,
  0x0000001df901906f, 0x0000001df90e2407, 0x00000000004eaca7, 0x00000000003ee1f4,
  0x0000001da7bdebbd, 0x0000001da7ca7f55, 0x00000000004e2f90, 0x00000000003ee1f4,
  0x0000001d572330b4, 0x0000001d572fc44c, 0x00000000004db4f7, 0x00000000003ee1f4,
  0x0000001d06ff5c34, 0x0000001d070befcc, 0x00000000004d3ce0, 0x00000000003ee1f4,
  0x0000001cb722847e, 0x0000001cb72f1816, 0x00000000004cc777, 0x00000000003ee1f4,
  0x0000001c67691cca, 0x0000001c6775b062, 0x00000000004c5502, 0x00000000003ee1f4,
  0x0000001c17c35fae, 0x0000001c17cff346, 0x00000000004be5c8, 0x00000000003ee1f4,
  0x0000001bc838503b, 0x0000001bc844e3d3, 0x00000000004b7a06, 0x00000000003ee1f4,
  0x0000001b78e3bf85, 0x0000001b78f0531d, 0x00000000004b11d6, 0x00000000003ee1f4,
  0x0000001b29efdced, 0x0000001b29fc7085, 0x00000000004aad2e, 0x00000000003ee1f4,
  0x0000001adb8bcc10, 0x0000001adb985fa8, 0x00000000004a4bde, 0x00000000003ee1f4,
  0x0000001a8de1570b, 0x0000001a8dedeaa3, 0x000000000049ed95, 0x00000000003ee1f4,
  0x0000001a410bf8be, 0x0000001a41188c56, 0x00000000004991f4, 0x00000000003ee1f4,
  0x00000019f51324fb, 0x00000019f51fb893, 0x000000000049389c, 0x00000000003ee1f4,
  0x00000019a9e8fa0c, 0x00000019a9f58da4, 0x000000000048e143, 0x00000000003ee1f4,
  0x000000195f6d905e, 0x000000195f7a23f6, 0x0000000000488bbc, 0x00000000003ee1f4,
  0x0000001915761eb0, 0x000000191582b248, 0x0000000000483801, 0x00000000003ee1f4,
  0x00000018cbd658a8, 0x00000018cbe2ec40, 0x000000000047e62d, 0x00000000003ee1f4,
  0x000000188269f794, 0x0000001882768b2c, 0x0000000000479674, 0x00000000003ee1f4,
  0x00000018391c5b92, 0x000000183928ef2a, 0x0000000000474911, 0x00000000003ee1f4,
  0x00000017efeca629, 0x00000017eff939c1, 0x000000000046fe38, 0x00000000003ee1f4,
  0x00000017a6ed7be4, 0x00000017a6fa0f7c, 0x000000000046b608, 0x00000000003ee1f4,
  0x000000175e40912b, 0x000000175e4d24c4, 0x0000000000467081, 0x00000000003ee1f4,
  0x00000017160f0f51, 0x00000017161ba2e9, 0x0000000000462d87, 0x00000000003ee1f4,
  0x00000016ce80869f, 0x00000016ce8d1a37, 0x000000000045ecde, 0x00000000003ee1f4,
  0x0000001687b26767, 0x0000001687befaff, 0x000000000045ae3f, 0x00000000003ee1f4]

/-- The node `a = 5824` passes its test. -/
theorem periodNodeOk_node5824 : periodNodeOk periodBounds182 5824 = true := by
  cega

/-- The node `a = 5825` passes its test. -/
theorem periodNodeOk_node5825 : periodNodeOk periodBounds182 5825 = true := by
  cega

/-- The node `a = 5826` passes its test. -/
theorem periodNodeOk_node5826 : periodNodeOk periodBounds182 5826 = true := by
  cega

/-- The node `a = 5827` passes its test. -/
theorem periodNodeOk_node5827 : periodNodeOk periodBounds182 5827 = true := by
  cega

/-- The node `a = 5828` passes its test. -/
theorem periodNodeOk_node5828 : periodNodeOk periodBounds182 5828 = true := by
  cega

/-- The node `a = 5829` passes its test. -/
theorem periodNodeOk_node5829 : periodNodeOk periodBounds182 5829 = true := by
  cega

/-- The node `a = 5830` passes its test. -/
theorem periodNodeOk_node5830 : periodNodeOk periodBounds182 5830 = true := by
  cega

/-- The node `a = 5831` passes its test. -/
theorem periodNodeOk_node5831 : periodNodeOk periodBounds182 5831 = true := by
  cega

/-- The node `a = 5832` passes its test. -/
theorem periodNodeOk_node5832 : periodNodeOk periodBounds182 5832 = true := by
  cega

/-- The node `a = 5833` passes its test. -/
theorem periodNodeOk_node5833 : periodNodeOk periodBounds182 5833 = true := by
  cega

/-- The node `a = 5834` passes its test. -/
theorem periodNodeOk_node5834 : periodNodeOk periodBounds182 5834 = true := by
  cega

/-- The node `a = 5835` passes its test. -/
theorem periodNodeOk_node5835 : periodNodeOk periodBounds182 5835 = true := by
  cega

/-- The node `a = 5836` passes its test. -/
theorem periodNodeOk_node5836 : periodNodeOk periodBounds182 5836 = true := by
  cega

/-- The node `a = 5837` passes its test. -/
theorem periodNodeOk_node5837 : periodNodeOk periodBounds182 5837 = true := by
  cega

/-- The node `a = 5838` passes its test. -/
theorem periodNodeOk_node5838 : periodNodeOk periodBounds182 5838 = true := by
  cega

/-- The node `a = 5839` passes its test. -/
theorem periodNodeOk_node5839 : periodNodeOk periodBounds182 5839 = true := by
  cega

/-- The node `a = 5840` passes its test. -/
theorem periodNodeOk_node5840 : periodNodeOk periodBounds182 5840 = true := by
  cega

/-- The node `a = 5841` passes its test. -/
theorem periodNodeOk_node5841 : periodNodeOk periodBounds182 5841 = true := by
  cega

/-- The node `a = 5842` passes its test. -/
theorem periodNodeOk_node5842 : periodNodeOk periodBounds182 5842 = true := by
  cega

/-- The node `a = 5843` passes its test. -/
theorem periodNodeOk_node5843 : periodNodeOk periodBounds182 5843 = true := by
  cega

/-- The node `a = 5844` passes its test. -/
theorem periodNodeOk_node5844 : periodNodeOk periodBounds182 5844 = true := by
  cega

/-- The node `a = 5845` passes its test. -/
theorem periodNodeOk_node5845 : periodNodeOk periodBounds182 5845 = true := by
  cega

/-- The node `a = 5846` passes its test. -/
theorem periodNodeOk_node5846 : periodNodeOk periodBounds182 5846 = true := by
  cega

/-- The node `a = 5847` passes its test. -/
theorem periodNodeOk_node5847 : periodNodeOk periodBounds182 5847 = true := by
  cega

/-- The node `a = 5848` passes its test. -/
theorem periodNodeOk_node5848 : periodNodeOk periodBounds182 5848 = true := by
  cega

/-- The node `a = 5849` passes its test. -/
theorem periodNodeOk_node5849 : periodNodeOk periodBounds182 5849 = true := by
  cega

/-- The node `a = 5850` passes its test. -/
theorem periodNodeOk_node5850 : periodNodeOk periodBounds182 5850 = true := by
  cega

/-- The node `a = 5851` passes its test. -/
theorem periodNodeOk_node5851 : periodNodeOk periodBounds182 5851 = true := by
  cega

/-- The node `a = 5852` passes its test. -/
theorem periodNodeOk_node5852 : periodNodeOk periodBounds182 5852 = true := by
  cega

/-- The node `a = 5853` passes its test. -/
theorem periodNodeOk_node5853 : periodNodeOk periodBounds182 5853 = true := by
  cega

/-- The node `a = 5854` passes its test. -/
theorem periodNodeOk_node5854 : periodNodeOk periodBounds182 5854 = true := by
  cega

/-- The node `a = 5855` passes its test. -/
theorem periodNodeOk_node5855 : periodNodeOk periodBounds182 5855 = true := by
  cega

/-- The nodes `5824 ≤ a ≤ 5855` pass their tests. -/
theorem periodNodeOk_block182 (a : ℕ) (h₁ : 5824 ≤ a) (h₂ : a < 5856) :
    periodNodeOk periodBounds182 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5824, periodNodeOk_node5825, periodNodeOk_node5826, periodNodeOk_node5827,
    periodNodeOk_node5828, periodNodeOk_node5829, periodNodeOk_node5830, periodNodeOk_node5831,
    periodNodeOk_node5832, periodNodeOk_node5833, periodNodeOk_node5834, periodNodeOk_node5835,
    periodNodeOk_node5836, periodNodeOk_node5837, periodNodeOk_node5838, periodNodeOk_node5839,
    periodNodeOk_node5840, periodNodeOk_node5841, periodNodeOk_node5842, periodNodeOk_node5843,
    periodNodeOk_node5844, periodNodeOk_node5845, periodNodeOk_node5846, periodNodeOk_node5847,
    periodNodeOk_node5848, periodNodeOk_node5849, periodNodeOk_node5850, periodNodeOk_node5851,
    periodNodeOk_node5852, periodNodeOk_node5853, periodNodeOk_node5854, periodNodeOk_node5855]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
