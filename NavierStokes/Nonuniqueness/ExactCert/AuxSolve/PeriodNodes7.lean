/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 224 to 255 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `224 ≤ a ≤ 255`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds7`: the stored words of the 32 nodes.
* `periodNodeOk_node224` to `periodNodeOk_node255`: one node each.
* `periodNodeOk_block7`: the 32 nodes together.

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

/-- The stored words of the nodes `224` to `255`: four words of 64 bits a node, a node a line. -/
def periodBounds7 : List ℕ := [
  0x001d746680bf19b8, 0x001d746680cbad50, 0x0000000531da1924, 0x000000004d3b6465,
  0x001d072404238380, 0x001d072404301718, 0x00000005447dc845, 0x000000004dc4fb10,
  0x001c9a5729228e0b, 0x001c9a57292f21a3, 0x000000055752399f, 0x000000004e4d9d9f,
  0x001c2e0c9e2f89f8, 0x001c2e0c9e3c1d90, 0x000000056a55ab95, 0x000000004ed51c4a,
  0x001bc25133b3c8e4, 0x001bc25133c05c7c, 0x000000057d864ef3, 0x000000004f5b45cb,
  0x001b5731a9bd0f4c, 0x001b5731a9c9a2e4, 0x0000000590e2bfb3, 0x000000004fdff036,
  0x001aecba88466432, 0x001aecba8852f7ca, 0x00000005a46a6735, 0x000000005063001f,
  0x001a82f809c10f63, 0x001a82f809cda2fb, 0x00000005b81db232, 0x0000000050e46c87,
  0x001a19f61bcb9bc5, 0x001a19f61bd82f5d, 0x00000005cbfe0e1f, 0x0000000051643eb6,
  0x0019b1c0757465bd, 0x0019b1c07580f955, 0x00000005e00dae3a, 0x0000000051e28e0e,
  0x00194a62bd3e1555, 0x00194a62bd4aa8ed, 0x00000005f44f24df, 0x00000000525f78da,
  0x0018e3e8b4343985, 0x0018e3e8b440cd1d, 0x0000000608c4e784, 0x0000000052db1bb7,
  0x00187e5e585b63ab, 0x00187e5e5867f743, 0x000000061d70d88c, 0x0000000053558972,
  0x001819cff16f9e3b, 0x001819cff17c31d3, 0x000000063253f101, 0x0000000053cec52c,
  0x0017b649ffe2c660, 0x0017b649ffef59f8, 0x00000006476e1d62, 0x000000005446bfde,
  0x001753d90e2aeed9, 0x001753d90e378271, 0x000000065cbe55c0, 0x0000000054bd59e2,
  0x0016f2896cea52a7, 0x0016f2896cf6e63f, 0x000000067242ec25, 0x00000000553267fe,
  0x00169266e85305af, 0x00169266e85f9948, 0x0000000687fa0089, 0x0000000055a5baf3,
  0x0016337c86a73ec9, 0x0016337c86b3d261, 0x000000069de200fc, 0x00000000561727de,
  0x0015d5d45d0631c3, 0x0015d5d45d12c55b, 0x00000006b3fa19df, 0x0000000056868f9c,
  0x00157977825cba31, 0x0015797782694dc9, 0x00000006ca427d4c, 0x0000000056f3e38f,
  0x00151e6e22118a9a, 0x00151e6e221e1e32, 0x00000006e0bc71a0, 0x00000000575f26b7,
  0x0014c4bfaa0087ae, 0x0014c4bfaa0d1b46, 0x00000006f76a239c, 0x0000000057c86aed,
  0x00146c730a139da3, 0x00146c730a20313b, 0x000000070e4e45ca, 0x00000000582fcaee,
  0x0014158ef7c0d45d, 0x0014158ef7cd67f5, 0x00000007256b9232, 0x0000000058956280,
  0x0013c01a25e30e2d, 0x0013c01a25efa1c5, 0x000000073cc449fd, 0x0000000058f94687,
  0x00136c1b62ee3255, 0x00136c1b62fac5ed, 0x000000075459cf4f, 0x00000000595b7ea8,
  0x0013199994e513f0, 0x0013199994f1a788, 0x000000076c2c7006, 0x0000000059bc01e2,
  0x0012c89b92be2ad2, 0x0012c89b92cabe6a, 0x00000007843b6d6b, 0x000000005a1ab6ca,
  0x00127927e3a9dee7, 0x00127927e3b6727f, 0x000000079c853f99, 0x000000005a77774a,
  0x00122b4473265e35, 0x00122b447332f1cd, 0x00000007b5080629, 0x000000005ad21725,
  0x0011def64b1b64e5, 0x0011def64b27f87d, 0x00000007cdc20da1, 0x000000005b2a6bc5]

/-- The node `a = 224` passes its test. -/
theorem periodNodeOk_node224 : periodNodeOk periodBounds7 224 = true := by
  cega

/-- The node `a = 225` passes its test. -/
theorem periodNodeOk_node225 : periodNodeOk periodBounds7 225 = true := by
  cega

/-- The node `a = 226` passes its test. -/
theorem periodNodeOk_node226 : periodNodeOk periodBounds7 226 = true := by
  cega

/-- The node `a = 227` passes its test. -/
theorem periodNodeOk_node227 : periodNodeOk periodBounds7 227 = true := by
  cega

/-- The node `a = 228` passes its test. -/
theorem periodNodeOk_node228 : periodNodeOk periodBounds7 228 = true := by
  cega

/-- The node `a = 229` passes its test. -/
theorem periodNodeOk_node229 : periodNodeOk periodBounds7 229 = true := by
  cega

/-- The node `a = 230` passes its test. -/
theorem periodNodeOk_node230 : periodNodeOk periodBounds7 230 = true := by
  cega

/-- The node `a = 231` passes its test. -/
theorem periodNodeOk_node231 : periodNodeOk periodBounds7 231 = true := by
  cega

/-- The node `a = 232` passes its test. -/
theorem periodNodeOk_node232 : periodNodeOk periodBounds7 232 = true := by
  cega

/-- The node `a = 233` passes its test. -/
theorem periodNodeOk_node233 : periodNodeOk periodBounds7 233 = true := by
  cega

/-- The node `a = 234` passes its test. -/
theorem periodNodeOk_node234 : periodNodeOk periodBounds7 234 = true := by
  cega

/-- The node `a = 235` passes its test. -/
theorem periodNodeOk_node235 : periodNodeOk periodBounds7 235 = true := by
  cega

/-- The node `a = 236` passes its test. -/
theorem periodNodeOk_node236 : periodNodeOk periodBounds7 236 = true := by
  cega

/-- The node `a = 237` passes its test. -/
theorem periodNodeOk_node237 : periodNodeOk periodBounds7 237 = true := by
  cega

/-- The node `a = 238` passes its test. -/
theorem periodNodeOk_node238 : periodNodeOk periodBounds7 238 = true := by
  cega

/-- The node `a = 239` passes its test. -/
theorem periodNodeOk_node239 : periodNodeOk periodBounds7 239 = true := by
  cega

/-- The node `a = 240` passes its test. -/
theorem periodNodeOk_node240 : periodNodeOk periodBounds7 240 = true := by
  cega

/-- The node `a = 241` passes its test. -/
theorem periodNodeOk_node241 : periodNodeOk periodBounds7 241 = true := by
  cega

/-- The node `a = 242` passes its test. -/
theorem periodNodeOk_node242 : periodNodeOk periodBounds7 242 = true := by
  cega

/-- The node `a = 243` passes its test. -/
theorem periodNodeOk_node243 : periodNodeOk periodBounds7 243 = true := by
  cega

/-- The node `a = 244` passes its test. -/
theorem periodNodeOk_node244 : periodNodeOk periodBounds7 244 = true := by
  cega

/-- The node `a = 245` passes its test. -/
theorem periodNodeOk_node245 : periodNodeOk periodBounds7 245 = true := by
  cega

/-- The node `a = 246` passes its test. -/
theorem periodNodeOk_node246 : periodNodeOk periodBounds7 246 = true := by
  cega

/-- The node `a = 247` passes its test. -/
theorem periodNodeOk_node247 : periodNodeOk periodBounds7 247 = true := by
  cega

/-- The node `a = 248` passes its test. -/
theorem periodNodeOk_node248 : periodNodeOk periodBounds7 248 = true := by
  cega

/-- The node `a = 249` passes its test. -/
theorem periodNodeOk_node249 : periodNodeOk periodBounds7 249 = true := by
  cega

/-- The node `a = 250` passes its test. -/
theorem periodNodeOk_node250 : periodNodeOk periodBounds7 250 = true := by
  cega

/-- The node `a = 251` passes its test. -/
theorem periodNodeOk_node251 : periodNodeOk periodBounds7 251 = true := by
  cega

/-- The node `a = 252` passes its test. -/
theorem periodNodeOk_node252 : periodNodeOk periodBounds7 252 = true := by
  cega

/-- The node `a = 253` passes its test. -/
theorem periodNodeOk_node253 : periodNodeOk periodBounds7 253 = true := by
  cega

/-- The node `a = 254` passes its test. -/
theorem periodNodeOk_node254 : periodNodeOk periodBounds7 254 = true := by
  cega

/-- The node `a = 255` passes its test. -/
theorem periodNodeOk_node255 : periodNodeOk periodBounds7 255 = true := by
  cega

/-- The nodes `224 ≤ a ≤ 255` pass their tests. -/
theorem periodNodeOk_block7 (a : ℕ) (h₁ : 224 ≤ a) (h₂ : a < 256) :
    periodNodeOk periodBounds7 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node224, periodNodeOk_node225, periodNodeOk_node226, periodNodeOk_node227,
    periodNodeOk_node228, periodNodeOk_node229, periodNodeOk_node230, periodNodeOk_node231,
    periodNodeOk_node232, periodNodeOk_node233, periodNodeOk_node234, periodNodeOk_node235,
    periodNodeOk_node236, periodNodeOk_node237, periodNodeOk_node238, periodNodeOk_node239,
    periodNodeOk_node240, periodNodeOk_node241, periodNodeOk_node242, periodNodeOk_node243,
    periodNodeOk_node244, periodNodeOk_node245, periodNodeOk_node246, periodNodeOk_node247,
    periodNodeOk_node248, periodNodeOk_node249, periodNodeOk_node250, periodNodeOk_node251,
    periodNodeOk_node252, periodNodeOk_node253, periodNodeOk_node254, periodNodeOk_node255]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
