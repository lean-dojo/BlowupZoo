/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes54
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2112 to 2143 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2112 ≤ a ≤ 2143`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `54` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds66`: the stored words of the 32 nodes.
* `periodNodeOk_node2112` to `periodNodeOk_node2143`: one node each.
* `periodNodeOk_block66`: the 32 nodes together.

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

/-- The stored words of the nodes `2112` to `2143`: four words of 64 bits a node, a node a line. -/
def periodBounds66 : List ℕ := [
  0x00000008685bf942, 0x0000000868688cda, 0x00000000003f3aa2, 0x00000000003ee1f4,
  0x0000000893134411, 0x00000008931fd7a9, 0x00000000003f3fd8, 0x00000000003ee1f4,
  0x00000008be3d0428, 0x00000008be4997c0, 0x00000000003f456c, 0x00000000003ee1f4,
  0x00000008e9c75122, 0x00000008e9d3e4ba, 0x00000000003f4b69, 0x00000000003ee1f4,
  0x0000000915a348d0, 0x0000000915afdc68, 0x00000000003f51d0, 0x00000000003ee1f4,
  0x0000000941c87db1, 0x0000000941d51149, 0x00000000003f58a0, 0x00000000003ee1f4,
  0x000000096e3720e6, 0x000000096e43b47e, 0x00000000003f5fcf, 0x00000000003ee1f4,
  0x000000099af860aa, 0x000000099b04f442, 0x00000000003f674f, 0x00000000003ee1f4,
  0x00000009c81cd335, 0x00000009c82966cd, 0x00000000003f6f11, 0x00000000003ee1f4,
  0x00000009f5b932f5, 0x00000009f5c5c68d, 0x00000000003f770a, 0x00000000003ee1f4,
  0x0000000a23e21408, 0x0000000a23eea7a0, 0x00000000003f7f38, 0x00000000003ee1f4,
  0x0000000a52a77bca, 0x0000000a52b40f62, 0x00000000003f87a0, 0x00000000003ee1f4,
  0x0000000a8211521b, 0x0000000a821de5b3, 0x00000000003f9051, 0x00000000003ee1f4,
  0x0000000ab21d7b3e, 0x0000000ab22a0ed6, 0x00000000003f9962, 0x00000000003ee1f4,
  0x0000000ae2c01224, 0x0000000ae2cca5bc, 0x00000000003fa2ea, 0x00000000003ee1f4,
  0x0000000b13e5c77a, 0x0000000b13f25b12, 0x00000000003fad01, 0x00000000003ee1f4,
  0x0000000b4577f316, 0x0000000b458486ae, 0x00000000003fb7b7, 0x00000000003ee1f4,
  0x0000000b776183aa, 0x0000000b776e1742, 0x00000000003fc314, 0x00000000003ee1f4,
  0x0000000ba993c0f9, 0x0000000ba9a05491, 0x00000000003fcf17, 0x00000000003ee1f4,
  0x0000000bdc09d4dc, 0x0000000bdc166874, 0x00000000003fdbb2, 0x00000000003ee1f4,
  0x0000000c0eca4951, 0x0000000c0ed6dce9, 0x00000000003fe8d5, 0x00000000003ee1f4,
  0x0000000c41e6150d, 0x0000000c41f2a8a5, 0x00000000003ff66b, 0x00000000003ee1f4,
  0x0000000c757556a2, 0x0000000c7581ea3a, 0x0000000000400463, 0x00000000003ee1f4,
  0x0000000ca992637b, 0x0000000ca99ef713, 0x00000000004012b4, 0x00000000003ee1f4,
  0x0000000cde543467, 0x0000000cde60c7ff, 0x0000000000402164, 0x00000000003ee1f4,
  0x0000000d13c96556, 0x0000000d13d5f8ee, 0x0000000000403084, 0x00000000003ee1f4,
  0x0000000d49f4e57e, 0x0000000d4a017916, 0x000000000040402f, 0x00000000003ee1f4,
  0x0000000d80cd1d99, 0x0000000d80d9b131, 0x0000000000405087, 0x00000000003ee1f4,
  0x0000000db83dcd1c, 0x0000000db84a60b4, 0x00000000004061ae, 0x00000000003ee1f4,
  0x0000000df02c4a14, 0x0000000df038ddac, 0x00000000004073bd, 0x00000000003ee1f4,
  0x0000000e287d484c, 0x0000000e2889dbe4, 0x00000000004086c4, 0x00000000003ee1f4,
  0x0000000e611af0bd, 0x0000000e61278455, 0x0000000000409ac3, 0x00000000003ee1f4]

/-- The node `a = 2112` passes its test. -/
theorem periodNodeOk_node2112 : periodNodeOk periodBounds66 2112 = true := by
  cega

/-- The node `a = 2113` passes its test. -/
theorem periodNodeOk_node2113 : periodNodeOk periodBounds66 2113 = true := by
  cega

/-- The node `a = 2114` passes its test. -/
theorem periodNodeOk_node2114 : periodNodeOk periodBounds66 2114 = true := by
  cega

/-- The node `a = 2115` passes its test. -/
theorem periodNodeOk_node2115 : periodNodeOk periodBounds66 2115 = true := by
  cega

/-- The node `a = 2116` passes its test. -/
theorem periodNodeOk_node2116 : periodNodeOk periodBounds66 2116 = true := by
  cega

/-- The node `a = 2117` passes its test. -/
theorem periodNodeOk_node2117 : periodNodeOk periodBounds66 2117 = true := by
  cega

/-- The node `a = 2118` passes its test. -/
theorem periodNodeOk_node2118 : periodNodeOk periodBounds66 2118 = true := by
  cega

/-- The node `a = 2119` passes its test. -/
theorem periodNodeOk_node2119 : periodNodeOk periodBounds66 2119 = true := by
  cega

/-- The node `a = 2120` passes its test. -/
theorem periodNodeOk_node2120 : periodNodeOk periodBounds66 2120 = true := by
  cega

/-- The node `a = 2121` passes its test. -/
theorem periodNodeOk_node2121 : periodNodeOk periodBounds66 2121 = true := by
  cega

/-- The node `a = 2122` passes its test. -/
theorem periodNodeOk_node2122 : periodNodeOk periodBounds66 2122 = true := by
  cega

/-- The node `a = 2123` passes its test. -/
theorem periodNodeOk_node2123 : periodNodeOk periodBounds66 2123 = true := by
  cega

/-- The node `a = 2124` passes its test. -/
theorem periodNodeOk_node2124 : periodNodeOk periodBounds66 2124 = true := by
  cega

/-- The node `a = 2125` passes its test. -/
theorem periodNodeOk_node2125 : periodNodeOk periodBounds66 2125 = true := by
  cega

/-- The node `a = 2126` passes its test. -/
theorem periodNodeOk_node2126 : periodNodeOk periodBounds66 2126 = true := by
  cega

/-- The node `a = 2127` passes its test. -/
theorem periodNodeOk_node2127 : periodNodeOk periodBounds66 2127 = true := by
  cega

/-- The node `a = 2128` passes its test. -/
theorem periodNodeOk_node2128 : periodNodeOk periodBounds66 2128 = true := by
  cega

/-- The node `a = 2129` passes its test. -/
theorem periodNodeOk_node2129 : periodNodeOk periodBounds66 2129 = true := by
  cega

/-- The node `a = 2130` passes its test. -/
theorem periodNodeOk_node2130 : periodNodeOk periodBounds66 2130 = true := by
  cega

/-- The node `a = 2131` passes its test. -/
theorem periodNodeOk_node2131 : periodNodeOk periodBounds66 2131 = true := by
  cega

/-- The node `a = 2132` passes its test. -/
theorem periodNodeOk_node2132 : periodNodeOk periodBounds66 2132 = true := by
  cega

/-- The node `a = 2133` passes its test. -/
theorem periodNodeOk_node2133 : periodNodeOk periodBounds66 2133 = true := by
  cega

/-- The node `a = 2134` passes its test. -/
theorem periodNodeOk_node2134 : periodNodeOk periodBounds66 2134 = true := by
  cega

/-- The node `a = 2135` passes its test. -/
theorem periodNodeOk_node2135 : periodNodeOk periodBounds66 2135 = true := by
  cega

/-- The node `a = 2136` passes its test. -/
theorem periodNodeOk_node2136 : periodNodeOk periodBounds66 2136 = true := by
  cega

/-- The node `a = 2137` passes its test. -/
theorem periodNodeOk_node2137 : periodNodeOk periodBounds66 2137 = true := by
  cega

/-- The node `a = 2138` passes its test. -/
theorem periodNodeOk_node2138 : periodNodeOk periodBounds66 2138 = true := by
  cega

/-- The node `a = 2139` passes its test. -/
theorem periodNodeOk_node2139 : periodNodeOk periodBounds66 2139 = true := by
  cega

/-- The node `a = 2140` passes its test. -/
theorem periodNodeOk_node2140 : periodNodeOk periodBounds66 2140 = true := by
  cega

/-- The node `a = 2141` passes its test. -/
theorem periodNodeOk_node2141 : periodNodeOk periodBounds66 2141 = true := by
  cega

/-- The node `a = 2142` passes its test. -/
theorem periodNodeOk_node2142 : periodNodeOk periodBounds66 2142 = true := by
  cega

/-- The node `a = 2143` passes its test. -/
theorem periodNodeOk_node2143 : periodNodeOk periodBounds66 2143 = true := by
  cega

/-- The nodes `2112 ≤ a ≤ 2143` pass their tests. -/
theorem periodNodeOk_block66 (a : ℕ) (h₁ : 2112 ≤ a) (h₂ : a < 2144) :
    periodNodeOk periodBounds66 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2112, periodNodeOk_node2113, periodNodeOk_node2114, periodNodeOk_node2115,
    periodNodeOk_node2116, periodNodeOk_node2117, periodNodeOk_node2118, periodNodeOk_node2119,
    periodNodeOk_node2120, periodNodeOk_node2121, periodNodeOk_node2122, periodNodeOk_node2123,
    periodNodeOk_node2124, periodNodeOk_node2125, periodNodeOk_node2126, periodNodeOk_node2127,
    periodNodeOk_node2128, periodNodeOk_node2129, periodNodeOk_node2130, periodNodeOk_node2131,
    periodNodeOk_node2132, periodNodeOk_node2133, periodNodeOk_node2134, periodNodeOk_node2135,
    periodNodeOk_node2136, periodNodeOk_node2137, periodNodeOk_node2138, periodNodeOk_node2139,
    periodNodeOk_node2140, periodNodeOk_node2141, periodNodeOk_node2142, periodNodeOk_node2143]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
