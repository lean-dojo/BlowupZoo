/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes185
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6304 to 6335 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6304 ≤ a ≤ 6335`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `185` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds197`: the stored words of the 32 nodes.
* `periodNodeOk_node6304` to `periodNodeOk_node6335`: one node each.
* `periodNodeOk_block197`: the 32 nodes together.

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

/-- The stored words of the nodes `6304` to `6335`: four words of 64 bits a node, a node a line. -/
def periodBounds197 : List ℕ := [
  0x0000000d3446cfaf, 0x0000000d34536347, 0x0000000000d5ec25, 0x00000000003ee1f4,
  0x0000000d8201a6dd, 0x0000000d820e3a75, 0x0000000000d953d0, 0x00000000003ee1f4,
  0x0000000dd11cbc8c, 0x0000000dd1295024, 0x0000000000dccdf3, 0x00000000003ee1f4,
  0x0000000e2172ef8f, 0x0000000e217f8327, 0x0000000000e059d5, 0x00000000003ee1f4,
  0x0000000e72ee0767, 0x0000000e72fa9aff, 0x0000000000e3f689, 0x00000000003ee1f4,
  0x0000000ec58d9613, 0x0000000ec59a29ab, 0x0000000000e7a331, 0x00000000003ee1f4,
  0x0000000f19694381, 0x0000000f1975d719, 0x0000000000eb5f40, 0x00000000003ee1f4,
  0x0000000f6eadd7c7, 0x0000000f6eba6b5f, 0x0000000000ef2aa7, 0x00000000003ee1f4,
  0x0000000fc5958322, 0x0000000fc5a216ba, 0x0000000000f305f2, 0x00000000003ee1f4,
  0x000000101e5cf53c, 0x000000101e6988d4, 0x0000000000f6f239, 0x00000000003ee1f4,
  0x000000107937923a, 0x00000010794425d2, 0x0000000000faf0f5, 0x00000000003ee1f4,
  0x00000010d645538f, 0x00000010d651e727, 0x0000000000ff03bf, 0x00000000003ee1f4,
  0x00000011358c9889, 0x0000001135992c21, 0x0000000001032c0b, 0x00000000003ee1f4,
  0x0000001196f96468, 0x000000119705f800, 0x0000000001076adf, 0x00000000003ee1f4,
  0x00000011fa6269e9, 0x00000011fa6efd81, 0x00000000010bc0b0, 0x00000000003ee1f4,
  0x000000125f9303b5, 0x000000125f9f974d, 0x0000000001102d51, 0x00000000003ee1f4,
  0x00000012c65817e2, 0x00000012c664ab7a, 0x000000000114b00e, 0x00000000003ee1f4,
  0x000000132e8d254d, 0x000000132e99b8e5, 0x00000000011947e5, 0x00000000003ee1f4,
  0x0000001398269069, 0x0000001398332401, 0x00000000011df3ca, 0x00000000003ee1f4,
  0x000000140336c694, 0x0000001403435a2c, 0x000000000122b2fc, 0x00000000003ee1f4,
  0x000000146fece4df, 0x000000146ff97877, 0x000000000127853e, 0x00000000003ee1f4,
  0x00000014de8cfbe4, 0x00000014de998f7c, 0x00000000012c6b01, 0x00000000003ee1f4,
  0x000000154f637898, 0x000000154f700c30, 0x000000000131655e, 0x00000000003ee1f4,
  0x00000015c2b65633, 0x00000015c2c2e9cb, 0x00000000013675f0, 0x00000000003ee1f4,
  0x0000001638b7490d, 0x0000001638c3dca5, 0x00000000013b9e92, 0x00000000003ee1f4,
  0x00000016b179f110, 0x00000016b18684a8, 0x000000000140e106, 0x00000000003ee1f4,
  0x000000172cf05ac3, 0x000000172cfcee5b, 0x0000000001463eaa, 0x00000000003ee1f4,
  0x00000017aaeeccdd, 0x00000017aafb6075, 0x00000000014bb83c, 0x00000000003ee1f4,
  0x000000182b365321, 0x000000182b42e6b9, 0x0000000001514dc3, 0x00000000003ee1f4,
  0x00000018ad83f571, 0x00000018ad908909, 0x000000000156fe9c, 0x00000000003ee1f4,
  0x0000001931a1679d, 0x0000001931adfb35, 0x00000000015cc9b5, 0x00000000003ee1f4,
  0x00000019b77385e1, 0x00000019b7801979, 0x000000000162add9, 0x00000000003ee1f4]

/-- The node `a = 6304` passes its test. -/
theorem periodNodeOk_node6304 : periodNodeOk periodBounds197 6304 = true := by
  cega

/-- The node `a = 6305` passes its test. -/
theorem periodNodeOk_node6305 : periodNodeOk periodBounds197 6305 = true := by
  cega

/-- The node `a = 6306` passes its test. -/
theorem periodNodeOk_node6306 : periodNodeOk periodBounds197 6306 = true := by
  cega

/-- The node `a = 6307` passes its test. -/
theorem periodNodeOk_node6307 : periodNodeOk periodBounds197 6307 = true := by
  cega

/-- The node `a = 6308` passes its test. -/
theorem periodNodeOk_node6308 : periodNodeOk periodBounds197 6308 = true := by
  cega

/-- The node `a = 6309` passes its test. -/
theorem periodNodeOk_node6309 : periodNodeOk periodBounds197 6309 = true := by
  cega

/-- The node `a = 6310` passes its test. -/
theorem periodNodeOk_node6310 : periodNodeOk periodBounds197 6310 = true := by
  cega

/-- The node `a = 6311` passes its test. -/
theorem periodNodeOk_node6311 : periodNodeOk periodBounds197 6311 = true := by
  cega

/-- The node `a = 6312` passes its test. -/
theorem periodNodeOk_node6312 : periodNodeOk periodBounds197 6312 = true := by
  cega

/-- The node `a = 6313` passes its test. -/
theorem periodNodeOk_node6313 : periodNodeOk periodBounds197 6313 = true := by
  cega

/-- The node `a = 6314` passes its test. -/
theorem periodNodeOk_node6314 : periodNodeOk periodBounds197 6314 = true := by
  cega

/-- The node `a = 6315` passes its test. -/
theorem periodNodeOk_node6315 : periodNodeOk periodBounds197 6315 = true := by
  cega

/-- The node `a = 6316` passes its test. -/
theorem periodNodeOk_node6316 : periodNodeOk periodBounds197 6316 = true := by
  cega

/-- The node `a = 6317` passes its test. -/
theorem periodNodeOk_node6317 : periodNodeOk periodBounds197 6317 = true := by
  cega

/-- The node `a = 6318` passes its test. -/
theorem periodNodeOk_node6318 : periodNodeOk periodBounds197 6318 = true := by
  cega

/-- The node `a = 6319` passes its test. -/
theorem periodNodeOk_node6319 : periodNodeOk periodBounds197 6319 = true := by
  cega

/-- The node `a = 6320` passes its test. -/
theorem periodNodeOk_node6320 : periodNodeOk periodBounds197 6320 = true := by
  cega

/-- The node `a = 6321` passes its test. -/
theorem periodNodeOk_node6321 : periodNodeOk periodBounds197 6321 = true := by
  cega

/-- The node `a = 6322` passes its test. -/
theorem periodNodeOk_node6322 : periodNodeOk periodBounds197 6322 = true := by
  cega

/-- The node `a = 6323` passes its test. -/
theorem periodNodeOk_node6323 : periodNodeOk periodBounds197 6323 = true := by
  cega

/-- The node `a = 6324` passes its test. -/
theorem periodNodeOk_node6324 : periodNodeOk periodBounds197 6324 = true := by
  cega

/-- The node `a = 6325` passes its test. -/
theorem periodNodeOk_node6325 : periodNodeOk periodBounds197 6325 = true := by
  cega

/-- The node `a = 6326` passes its test. -/
theorem periodNodeOk_node6326 : periodNodeOk periodBounds197 6326 = true := by
  cega

/-- The node `a = 6327` passes its test. -/
theorem periodNodeOk_node6327 : periodNodeOk periodBounds197 6327 = true := by
  cega

/-- The node `a = 6328` passes its test. -/
theorem periodNodeOk_node6328 : periodNodeOk periodBounds197 6328 = true := by
  cega

/-- The node `a = 6329` passes its test. -/
theorem periodNodeOk_node6329 : periodNodeOk periodBounds197 6329 = true := by
  cega

/-- The node `a = 6330` passes its test. -/
theorem periodNodeOk_node6330 : periodNodeOk periodBounds197 6330 = true := by
  cega

/-- The node `a = 6331` passes its test. -/
theorem periodNodeOk_node6331 : periodNodeOk periodBounds197 6331 = true := by
  cega

/-- The node `a = 6332` passes its test. -/
theorem periodNodeOk_node6332 : periodNodeOk periodBounds197 6332 = true := by
  cega

/-- The node `a = 6333` passes its test. -/
theorem periodNodeOk_node6333 : periodNodeOk periodBounds197 6333 = true := by
  cega

/-- The node `a = 6334` passes its test. -/
theorem periodNodeOk_node6334 : periodNodeOk periodBounds197 6334 = true := by
  cega

/-- The node `a = 6335` passes its test. -/
theorem periodNodeOk_node6335 : periodNodeOk periodBounds197 6335 = true := by
  cega

/-- The nodes `6304 ≤ a ≤ 6335` pass their tests. -/
theorem periodNodeOk_block197 (a : ℕ) (h₁ : 6304 ≤ a) (h₂ : a < 6336) :
    periodNodeOk periodBounds197 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6304, periodNodeOk_node6305, periodNodeOk_node6306, periodNodeOk_node6307,
    periodNodeOk_node6308, periodNodeOk_node6309, periodNodeOk_node6310, periodNodeOk_node6311,
    periodNodeOk_node6312, periodNodeOk_node6313, periodNodeOk_node6314, periodNodeOk_node6315,
    periodNodeOk_node6316, periodNodeOk_node6317, periodNodeOk_node6318, periodNodeOk_node6319,
    periodNodeOk_node6320, periodNodeOk_node6321, periodNodeOk_node6322, periodNodeOk_node6323,
    periodNodeOk_node6324, periodNodeOk_node6325, periodNodeOk_node6326, periodNodeOk_node6327,
    periodNodeOk_node6328, periodNodeOk_node6329, periodNodeOk_node6330, periodNodeOk_node6331,
    periodNodeOk_node6332, periodNodeOk_node6333, periodNodeOk_node6334, periodNodeOk_node6335]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
