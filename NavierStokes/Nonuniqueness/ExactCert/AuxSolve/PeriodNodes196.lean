/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes184
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6272 to 6303 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6272 ≤ a ≤ 6303`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `184` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds196`: the stored words of the 32 nodes.
* `periodNodeOk_node6272` to `periodNodeOk_node6303`: one node each.
* `periodNodeOk_block196`: the 32 nodes together.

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

/-- The stored words of the nodes `6272` to `6303`: four words of 64 bits a node, a node a line. -/
def periodBounds196 : List ℕ := [
  0x000000062b543985, 0x000000062b60cd1d, 0x0000000000861ba4, 0x00000000003ee1f4,
  0x000000065320998c, 0x00000006532d2d24, 0x000000000087e2aa, 0x00000000003ee1f4,
  0x000000067bfb2ecc, 0x000000067c07c264, 0x000000000089b30d, 0x00000000003ee1f4,
  0x00000006a5f25db7, 0x00000006a5fef14f, 0x00000000008b8dce, 0x00000000003ee1f4,
  0x00000006d1081623, 0x00000006d114a9bb, 0x00000000008d73d6, 0x00000000003ee1f4,
  0x00000006fd31c83d, 0x00000006fd3e5bd6, 0x00000000008f65d2, 0x00000000003ee1f4,
  0x000000072a5b1bf7, 0x000000072a67af8f, 0x0000000000916412, 0x00000000003ee1f4,
  0x00000007586af34a, 0x00000007587786e2, 0x0000000000936e7f, 0x00000000003ee1f4,
  0x000000078749b6d4, 0x0000000787564a6c, 0x00000000009584ab, 0x00000000003ee1f4,
  0x00000007b6e793a1, 0x00000007b6f42739, 0x000000000097a5ef, 0x00000000003ee1f4,
  0x00000007e74142b2, 0x00000007e74dd64a, 0x000000000099d199, 0x00000000003ee1f4,
  0x000000081862381c, 0x00000008186ecbb4, 0x00000000009c071f, 0x00000000003ee1f4,
  0x000000084a63a433, 0x000000084a7037cb, 0x00000000009e464a, 0x00000000003ee1f4,
  0x000000087d686497, 0x000000087d74f82f, 0x0000000000a08f4d, 0x00000000003ee1f4,
  0x00000008b196b292, 0x00000008b1a3462a, 0x0000000000a2e2cc, 0x00000000003ee1f4,
  0x00000008e710e05b, 0x00000008e71d73f3, 0x0000000000a541c1, 0x00000000003ee1f4,
  0x000000091deeb33b, 0x000000091dfb46d3, 0x0000000000a7ad57, 0x00000000003ee1f4,
  0x000000095638d222, 0x00000009564565ba, 0x0000000000aa26ae, 0x00000000003ee1f4,
  0x000000098fe75b72, 0x000000098ff3ef0a, 0x0000000000acaeab, 0x00000000003ee1f4,
  0x00000009cae41291, 0x00000009caf0a629, 0x0000000000af45d0, 0x00000000003ee1f4,
  0x0000000a070fd384, 0x0000000a071c671c, 0x0000000000b1ec29, 0x00000000003ee1f4,
  0x0000000a444a3daf, 0x0000000a4456d147, 0x0000000000b4a150, 0x00000000003ee1f4,
  0x0000000a8279f9d8, 0x0000000a82868d70, 0x0000000000b76493, 0x00000000003ee1f4,
  0x0000000ac193c77d, 0x0000000ac1a05b15, 0x0000000000ba3520, 0x00000000003ee1f4,
  0x0000000b019eafa0, 0x0000000b01ab4339, 0x0000000000bd1246, 0x00000000003ee1f4,
  0x0000000b42b45110, 0x0000000b42c0e4a8, 0x0000000000bffba4, 0x00000000003ee1f4,
  0x0000000b84fd13c8, 0x0000000b8509a760, 0x0000000000c2f153, 0x00000000003ee1f4,
  0x0000000bc8a8fadf, 0x0000000bc8b58e77, 0x0000000000c5f3ee, 0x00000000003ee1f4,
  0x0000000c0de69074, 0x0000000c0df3240c, 0x0000000000c90482, 0x00000000003ee1f4,
  0x0000000c54d9da2f, 0x0000000c54e66dc7, 0x0000000000cc2461, 0x00000000003ee1f4,
  0x0000000c9d954ff6, 0x0000000c9da1e38e, 0x0000000000cf54e9, 0x00000000003ee1f4,
  0x0000000ce8166f7f, 0x0000000ce8230317, 0x0000000000d29740, 0x00000000003ee1f4]

/-- The node `a = 6272` passes its test. -/
theorem periodNodeOk_node6272 : periodNodeOk periodBounds196 6272 = true := by
  cega

/-- The node `a = 6273` passes its test. -/
theorem periodNodeOk_node6273 : periodNodeOk periodBounds196 6273 = true := by
  cega

/-- The node `a = 6274` passes its test. -/
theorem periodNodeOk_node6274 : periodNodeOk periodBounds196 6274 = true := by
  cega

/-- The node `a = 6275` passes its test. -/
theorem periodNodeOk_node6275 : periodNodeOk periodBounds196 6275 = true := by
  cega

/-- The node `a = 6276` passes its test. -/
theorem periodNodeOk_node6276 : periodNodeOk periodBounds196 6276 = true := by
  cega

/-- The node `a = 6277` passes its test. -/
theorem periodNodeOk_node6277 : periodNodeOk periodBounds196 6277 = true := by
  cega

/-- The node `a = 6278` passes its test. -/
theorem periodNodeOk_node6278 : periodNodeOk periodBounds196 6278 = true := by
  cega

/-- The node `a = 6279` passes its test. -/
theorem periodNodeOk_node6279 : periodNodeOk periodBounds196 6279 = true := by
  cega

/-- The node `a = 6280` passes its test. -/
theorem periodNodeOk_node6280 : periodNodeOk periodBounds196 6280 = true := by
  cega

/-- The node `a = 6281` passes its test. -/
theorem periodNodeOk_node6281 : periodNodeOk periodBounds196 6281 = true := by
  cega

/-- The node `a = 6282` passes its test. -/
theorem periodNodeOk_node6282 : periodNodeOk periodBounds196 6282 = true := by
  cega

/-- The node `a = 6283` passes its test. -/
theorem periodNodeOk_node6283 : periodNodeOk periodBounds196 6283 = true := by
  cega

/-- The node `a = 6284` passes its test. -/
theorem periodNodeOk_node6284 : periodNodeOk periodBounds196 6284 = true := by
  cega

/-- The node `a = 6285` passes its test. -/
theorem periodNodeOk_node6285 : periodNodeOk periodBounds196 6285 = true := by
  cega

/-- The node `a = 6286` passes its test. -/
theorem periodNodeOk_node6286 : periodNodeOk periodBounds196 6286 = true := by
  cega

/-- The node `a = 6287` passes its test. -/
theorem periodNodeOk_node6287 : periodNodeOk periodBounds196 6287 = true := by
  cega

/-- The node `a = 6288` passes its test. -/
theorem periodNodeOk_node6288 : periodNodeOk periodBounds196 6288 = true := by
  cega

/-- The node `a = 6289` passes its test. -/
theorem periodNodeOk_node6289 : periodNodeOk periodBounds196 6289 = true := by
  cega

/-- The node `a = 6290` passes its test. -/
theorem periodNodeOk_node6290 : periodNodeOk periodBounds196 6290 = true := by
  cega

/-- The node `a = 6291` passes its test. -/
theorem periodNodeOk_node6291 : periodNodeOk periodBounds196 6291 = true := by
  cega

/-- The node `a = 6292` passes its test. -/
theorem periodNodeOk_node6292 : periodNodeOk periodBounds196 6292 = true := by
  cega

/-- The node `a = 6293` passes its test. -/
theorem periodNodeOk_node6293 : periodNodeOk periodBounds196 6293 = true := by
  cega

/-- The node `a = 6294` passes its test. -/
theorem periodNodeOk_node6294 : periodNodeOk periodBounds196 6294 = true := by
  cega

/-- The node `a = 6295` passes its test. -/
theorem periodNodeOk_node6295 : periodNodeOk periodBounds196 6295 = true := by
  cega

/-- The node `a = 6296` passes its test. -/
theorem periodNodeOk_node6296 : periodNodeOk periodBounds196 6296 = true := by
  cega

/-- The node `a = 6297` passes its test. -/
theorem periodNodeOk_node6297 : periodNodeOk periodBounds196 6297 = true := by
  cega

/-- The node `a = 6298` passes its test. -/
theorem periodNodeOk_node6298 : periodNodeOk periodBounds196 6298 = true := by
  cega

/-- The node `a = 6299` passes its test. -/
theorem periodNodeOk_node6299 : periodNodeOk periodBounds196 6299 = true := by
  cega

/-- The node `a = 6300` passes its test. -/
theorem periodNodeOk_node6300 : periodNodeOk periodBounds196 6300 = true := by
  cega

/-- The node `a = 6301` passes its test. -/
theorem periodNodeOk_node6301 : periodNodeOk periodBounds196 6301 = true := by
  cega

/-- The node `a = 6302` passes its test. -/
theorem periodNodeOk_node6302 : periodNodeOk periodBounds196 6302 = true := by
  cega

/-- The node `a = 6303` passes its test. -/
theorem periodNodeOk_node6303 : periodNodeOk periodBounds196 6303 = true := by
  cega

/-- The nodes `6272 ≤ a ≤ 6303` pass their tests. -/
theorem periodNodeOk_block196 (a : ℕ) (h₁ : 6272 ≤ a) (h₂ : a < 6304) :
    periodNodeOk periodBounds196 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6272, periodNodeOk_node6273, periodNodeOk_node6274, periodNodeOk_node6275,
    periodNodeOk_node6276, periodNodeOk_node6277, periodNodeOk_node6278, periodNodeOk_node6279,
    periodNodeOk_node6280, periodNodeOk_node6281, periodNodeOk_node6282, periodNodeOk_node6283,
    periodNodeOk_node6284, periodNodeOk_node6285, periodNodeOk_node6286, periodNodeOk_node6287,
    periodNodeOk_node6288, periodNodeOk_node6289, periodNodeOk_node6290, periodNodeOk_node6291,
    periodNodeOk_node6292, periodNodeOk_node6293, periodNodeOk_node6294, periodNodeOk_node6295,
    periodNodeOk_node6296, periodNodeOk_node6297, periodNodeOk_node6298, periodNodeOk_node6299,
    periodNodeOk_node6300, periodNodeOk_node6301, periodNodeOk_node6302, periodNodeOk_node6303]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
