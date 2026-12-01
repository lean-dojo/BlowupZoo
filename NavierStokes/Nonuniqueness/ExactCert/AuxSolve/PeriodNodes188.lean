/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes176
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6016 to 6047 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6016 ≤ a ≤ 6047`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `176` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds188`: the stored words of the 32 nodes.
* `periodNodeOk_node6016` to `periodNodeOk_node6047`: one node each.
* `periodNodeOk_block188`: the 32 nodes together.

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

/-- The stored words of the nodes `6016` to `6047`: four words of 64 bits a node, a node a line. -/
def periodBounds188 : List ℕ := [
  0x000000000c86aa32, 0x000000000c933dca, 0x00000000003ee212, 0x00000000003ee1f4,
  0x000000000960cfc6, 0x00000000096d635f, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000006ac5cb7, 0x0000000006b8f04f, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x000000000475c877, 0x0000000004825c0f, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000002c23438, 0x0000000002cec7d0, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x00000000018c63c8, 0x000000000198f760, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000000c47031, 0x0000000000d103c9, 0x00000000003ee20f, 0x00000000003ee1f4,
  0x000000000052790e, 0x00000000005f0ca6, 0x00000000003ee210, 0x00000000003ee1f4,
  0x00000000001b793f, 0x0000000000280cd7, 0x00000000003ee211, 0x00000000003ee1f4,
  0x000000000006933d, 0x00000000001326d5, 0x00000000003ee210, 0x00000000003ee1f4,
  0x0000000000010cad, 0x00000000000da045, 0x00000000003ee20f, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000c6942, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000b2013, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000097ed4, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000008932d, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000008e308, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000009ebd0, 0x00000000003ee212, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000aa8e8, 0x00000000003ee217, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000a654c, 0x00000000003ee21b, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000092fff, 0x00000000003ee21f, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007b64d, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ba68, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006936b, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070952, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007942a, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007c37f, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007829e, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000712c5, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006cc8e, 0x00000000003ee221, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006dd51, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000072f34, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000078552, 0x00000000003ee220, 0x00000000003ee1f4]

/-- The node `a = 6016` passes its test. -/
theorem periodNodeOk_node6016 : periodNodeOk periodBounds188 6016 = true := by
  cega

/-- The node `a = 6017` passes its test. -/
theorem periodNodeOk_node6017 : periodNodeOk periodBounds188 6017 = true := by
  cega

/-- The node `a = 6018` passes its test. -/
theorem periodNodeOk_node6018 : periodNodeOk periodBounds188 6018 = true := by
  cega

/-- The node `a = 6019` passes its test. -/
theorem periodNodeOk_node6019 : periodNodeOk periodBounds188 6019 = true := by
  cega

/-- The node `a = 6020` passes its test. -/
theorem periodNodeOk_node6020 : periodNodeOk periodBounds188 6020 = true := by
  cega

/-- The node `a = 6021` passes its test. -/
theorem periodNodeOk_node6021 : periodNodeOk periodBounds188 6021 = true := by
  cega

/-- The node `a = 6022` passes its test. -/
theorem periodNodeOk_node6022 : periodNodeOk periodBounds188 6022 = true := by
  cega

/-- The node `a = 6023` passes its test. -/
theorem periodNodeOk_node6023 : periodNodeOk periodBounds188 6023 = true := by
  cega

/-- The node `a = 6024` passes its test. -/
theorem periodNodeOk_node6024 : periodNodeOk periodBounds188 6024 = true := by
  cega

/-- The node `a = 6025` passes its test. -/
theorem periodNodeOk_node6025 : periodNodeOk periodBounds188 6025 = true := by
  cega

/-- The node `a = 6026` passes its test. -/
theorem periodNodeOk_node6026 : periodNodeOk periodBounds188 6026 = true := by
  cega

/-- The node `a = 6027` passes its test. -/
theorem periodNodeOk_node6027 : periodNodeOk periodBounds188 6027 = true := by
  cega

/-- The node `a = 6028` passes its test. -/
theorem periodNodeOk_node6028 : periodNodeOk periodBounds188 6028 = true := by
  cega

/-- The node `a = 6029` passes its test. -/
theorem periodNodeOk_node6029 : periodNodeOk periodBounds188 6029 = true := by
  cega

/-- The node `a = 6030` passes its test. -/
theorem periodNodeOk_node6030 : periodNodeOk periodBounds188 6030 = true := by
  cega

/-- The node `a = 6031` passes its test. -/
theorem periodNodeOk_node6031 : periodNodeOk periodBounds188 6031 = true := by
  cega

/-- The node `a = 6032` passes its test. -/
theorem periodNodeOk_node6032 : periodNodeOk periodBounds188 6032 = true := by
  cega

/-- The node `a = 6033` passes its test. -/
theorem periodNodeOk_node6033 : periodNodeOk periodBounds188 6033 = true := by
  cega

/-- The node `a = 6034` passes its test. -/
theorem periodNodeOk_node6034 : periodNodeOk periodBounds188 6034 = true := by
  cega

/-- The node `a = 6035` passes its test. -/
theorem periodNodeOk_node6035 : periodNodeOk periodBounds188 6035 = true := by
  cega

/-- The node `a = 6036` passes its test. -/
theorem periodNodeOk_node6036 : periodNodeOk periodBounds188 6036 = true := by
  cega

/-- The node `a = 6037` passes its test. -/
theorem periodNodeOk_node6037 : periodNodeOk periodBounds188 6037 = true := by
  cega

/-- The node `a = 6038` passes its test. -/
theorem periodNodeOk_node6038 : periodNodeOk periodBounds188 6038 = true := by
  cega

/-- The node `a = 6039` passes its test. -/
theorem periodNodeOk_node6039 : periodNodeOk periodBounds188 6039 = true := by
  cega

/-- The node `a = 6040` passes its test. -/
theorem periodNodeOk_node6040 : periodNodeOk periodBounds188 6040 = true := by
  cega

/-- The node `a = 6041` passes its test. -/
theorem periodNodeOk_node6041 : periodNodeOk periodBounds188 6041 = true := by
  cega

/-- The node `a = 6042` passes its test. -/
theorem periodNodeOk_node6042 : periodNodeOk periodBounds188 6042 = true := by
  cega

/-- The node `a = 6043` passes its test. -/
theorem periodNodeOk_node6043 : periodNodeOk periodBounds188 6043 = true := by
  cega

/-- The node `a = 6044` passes its test. -/
theorem periodNodeOk_node6044 : periodNodeOk periodBounds188 6044 = true := by
  cega

/-- The node `a = 6045` passes its test. -/
theorem periodNodeOk_node6045 : periodNodeOk periodBounds188 6045 = true := by
  cega

/-- The node `a = 6046` passes its test. -/
theorem periodNodeOk_node6046 : periodNodeOk periodBounds188 6046 = true := by
  cega

/-- The node `a = 6047` passes its test. -/
theorem periodNodeOk_node6047 : periodNodeOk periodBounds188 6047 = true := by
  cega

/-- The nodes `6016 ≤ a ≤ 6047` pass their tests. -/
theorem periodNodeOk_block188 (a : ℕ) (h₁ : 6016 ≤ a) (h₂ : a < 6048) :
    periodNodeOk periodBounds188 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6016, periodNodeOk_node6017, periodNodeOk_node6018, periodNodeOk_node6019,
    periodNodeOk_node6020, periodNodeOk_node6021, periodNodeOk_node6022, periodNodeOk_node6023,
    periodNodeOk_node6024, periodNodeOk_node6025, periodNodeOk_node6026, periodNodeOk_node6027,
    periodNodeOk_node6028, periodNodeOk_node6029, periodNodeOk_node6030, periodNodeOk_node6031,
    periodNodeOk_node6032, periodNodeOk_node6033, periodNodeOk_node6034, periodNodeOk_node6035,
    periodNodeOk_node6036, periodNodeOk_node6037, periodNodeOk_node6038, periodNodeOk_node6039,
    periodNodeOk_node6040, periodNodeOk_node6041, periodNodeOk_node6042, periodNodeOk_node6043,
    periodNodeOk_node6044, periodNodeOk_node6045, periodNodeOk_node6046, periodNodeOk_node6047]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
