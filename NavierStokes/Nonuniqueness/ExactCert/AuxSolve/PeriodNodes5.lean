/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 160 to 191 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `160 ≤ a ≤ 191`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds5`: the stored words of the 32 nodes.
* `periodNodeOk_node160` to `periodNodeOk_node191`: one node each.
* `periodNodeOk_block5`: the 32 nodes together.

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

/-- The stored words of the nodes `160` to `191`: four words of 64 bits a node, a node a line. -/
def periodBounds5 : List ℕ := [
  0x003bf4a37f3a6a32, 0x003bf4a37f46fdca, 0x00000001d3614f41, 0x00000000276d026d,
  0x003b5301ea72bce4, 0x003b5301ea7f507c, 0x00000001dc8afbe8, 0x0000000027ffd4c3,
  0x003ab3d011faabe9, 0x003ab3d012073f81, 0x00000001e5d12a7d, 0x000000002893078b,
  0x003a16f8fd73d9b7, 0x003a16f8fd806d4f, 0x00000001ef32f8c9, 0x00000000292670eb,
  0x00397c6f706c514d, 0x00397c6f7078e4e5, 0x00000001f8b03c1f, 0x0000000029ba0019,
  0x0038e42d36a5bde2, 0x0038e42d36b2517a, 0x000000020249981d, 0x000000002a4dbf96,
  0x00384e30d751aaf0, 0x00384e30d75e3e88, 0x000000020c006828, 0x000000002ae1d15b,
  0x0037ba7a49589404, 0x0037ba7a4965279c, 0x0000000215d68052, 0x000000002b7665f6,
  0x0037290773226fd2, 0x00372907732f036a, 0x000000021fcdd343, 0x000000002c0bb091,
  0x003699d13ef6d635, 0x003699d13f0369cd, 0x0000000229e810da, 0x000000002ca1daa1,
  0x00360cc9de4ae28e, 0x00360cc9de577626, 0x00000002342652c6, 0x000000002d38f9e5,
  0x003581dc893242b9, 0x003581dc893ed651, 0x000000023e88e986, 0x000000002dd10abb,
  0x0034f8eeafaade88, 0x0034f8eeafb77220, 0x00000002490f5542, 0x000000002e69efff,
  0x003471e24408b741, 0x003471e244154ad9, 0x0000000253b86c59, 0x000000002f03785a,
  0x0033ec988f7b5c5a, 0x0033ec988f87eff2, 0x000000025e82a7a9, 0x000000002f9d67db,
  0x003368f4eca97510, 0x003368f4ecb608a8, 0x00000002696c840f, 0x00000000303783cc,
  0x0032e6ded3607714, 0x0032e6ded36d0aac, 0x000000027474e3e7, 0x0000000030d19e2a,
  0x00326642cf32024c, 0x00326642cf3e95e4, 0x000000027f9b5af9, 0x00000000316b9e3a,
  0x0031e7123ea65ab3, 0x0031e7123eb2ee4b, 0x000000028ae053f3, 0x0000000032058459,
  0x00316942014acbfa, 0x0031694201575f92, 0x00000002964506d5, 0x00000000329f683e,
  0x0030ecc876a29367, 0x0030ecc876af26ff, 0x00000002a1cb421f, 0x0000000033397214,
  0x0030719b50b17629, 0x0030719b50be09c1, 0x00000002ad751280, 0x0000000033d3d01b,
  0x002ff7adbc2fdb4d, 0x002ff7adbc3c6ee5, 0x00000002b9445c47, 0x00000000346eab24,
  0x002f7eef41b02a90, 0x002f7eef41bcbe28, 0x00000002c53a7d03, 0x00000000350a1c5f,
  0x002f074b90d6b39d, 0x002f074b90e34735, 0x00000002d1580a21, 0x0000000035a626b1,
  0x002e90ab2f3ae4da, 0x002e90ab2f477872, 0x00000002dd9cbb12, 0x000000003642b4e8,
  0x002e1af4d45e687c, 0x002e1af4d46afc14, 0x00000002ea078426, 0x0000000036df9d15,
  0x002da60f1c3c7de8, 0x002da60f1c491180, 0x00000002f696dc99, 0x00000000377ca85a,
  0x002d31e22eaeae64, 0x002d31e22ebb41fc, 0x00000003034920d2, 0x0000000038199d70,
  0x002cbe5903b9615d, 0x002cbe5903c5f4f5, 0x00000003101cfb65, 0x0000000038b64b9e,
  0x002c4b6208c3b257, 0x002c4b6208d045ef, 0x000000031d11bdc8, 0x00000000395293bf,
  0x002bd8ef12738095, 0x002bd8ef1280142d, 0x000000032a279502, 0x0000000039ee6d56]

/-- The node `a = 160` passes its test. -/
theorem periodNodeOk_node160 : periodNodeOk periodBounds5 160 = true := by
  cega

/-- The node `a = 161` passes its test. -/
theorem periodNodeOk_node161 : periodNodeOk periodBounds5 161 = true := by
  cega

/-- The node `a = 162` passes its test. -/
theorem periodNodeOk_node162 : periodNodeOk periodBounds5 162 = true := by
  cega

/-- The node `a = 163` passes its test. -/
theorem periodNodeOk_node163 : periodNodeOk periodBounds5 163 = true := by
  cega

/-- The node `a = 164` passes its test. -/
theorem periodNodeOk_node164 : periodNodeOk periodBounds5 164 = true := by
  cega

/-- The node `a = 165` passes its test. -/
theorem periodNodeOk_node165 : periodNodeOk periodBounds5 165 = true := by
  cega

/-- The node `a = 166` passes its test. -/
theorem periodNodeOk_node166 : periodNodeOk periodBounds5 166 = true := by
  cega

/-- The node `a = 167` passes its test. -/
theorem periodNodeOk_node167 : periodNodeOk periodBounds5 167 = true := by
  cega

/-- The node `a = 168` passes its test. -/
theorem periodNodeOk_node168 : periodNodeOk periodBounds5 168 = true := by
  cega

/-- The node `a = 169` passes its test. -/
theorem periodNodeOk_node169 : periodNodeOk periodBounds5 169 = true := by
  cega

/-- The node `a = 170` passes its test. -/
theorem periodNodeOk_node170 : periodNodeOk periodBounds5 170 = true := by
  cega

/-- The node `a = 171` passes its test. -/
theorem periodNodeOk_node171 : periodNodeOk periodBounds5 171 = true := by
  cega

/-- The node `a = 172` passes its test. -/
theorem periodNodeOk_node172 : periodNodeOk periodBounds5 172 = true := by
  cega

/-- The node `a = 173` passes its test. -/
theorem periodNodeOk_node173 : periodNodeOk periodBounds5 173 = true := by
  cega

/-- The node `a = 174` passes its test. -/
theorem periodNodeOk_node174 : periodNodeOk periodBounds5 174 = true := by
  cega

/-- The node `a = 175` passes its test. -/
theorem periodNodeOk_node175 : periodNodeOk periodBounds5 175 = true := by
  cega

/-- The node `a = 176` passes its test. -/
theorem periodNodeOk_node176 : periodNodeOk periodBounds5 176 = true := by
  cega

/-- The node `a = 177` passes its test. -/
theorem periodNodeOk_node177 : periodNodeOk periodBounds5 177 = true := by
  cega

/-- The node `a = 178` passes its test. -/
theorem periodNodeOk_node178 : periodNodeOk periodBounds5 178 = true := by
  cega

/-- The node `a = 179` passes its test. -/
theorem periodNodeOk_node179 : periodNodeOk periodBounds5 179 = true := by
  cega

/-- The node `a = 180` passes its test. -/
theorem periodNodeOk_node180 : periodNodeOk periodBounds5 180 = true := by
  cega

/-- The node `a = 181` passes its test. -/
theorem periodNodeOk_node181 : periodNodeOk periodBounds5 181 = true := by
  cega

/-- The node `a = 182` passes its test. -/
theorem periodNodeOk_node182 : periodNodeOk periodBounds5 182 = true := by
  cega

/-- The node `a = 183` passes its test. -/
theorem periodNodeOk_node183 : periodNodeOk periodBounds5 183 = true := by
  cega

/-- The node `a = 184` passes its test. -/
theorem periodNodeOk_node184 : periodNodeOk periodBounds5 184 = true := by
  cega

/-- The node `a = 185` passes its test. -/
theorem periodNodeOk_node185 : periodNodeOk periodBounds5 185 = true := by
  cega

/-- The node `a = 186` passes its test. -/
theorem periodNodeOk_node186 : periodNodeOk periodBounds5 186 = true := by
  cega

/-- The node `a = 187` passes its test. -/
theorem periodNodeOk_node187 : periodNodeOk periodBounds5 187 = true := by
  cega

/-- The node `a = 188` passes its test. -/
theorem periodNodeOk_node188 : periodNodeOk periodBounds5 188 = true := by
  cega

/-- The node `a = 189` passes its test. -/
theorem periodNodeOk_node189 : periodNodeOk periodBounds5 189 = true := by
  cega

/-- The node `a = 190` passes its test. -/
theorem periodNodeOk_node190 : periodNodeOk periodBounds5 190 = true := by
  cega

/-- The node `a = 191` passes its test. -/
theorem periodNodeOk_node191 : periodNodeOk periodBounds5 191 = true := by
  cega

/-- The nodes `160 ≤ a ≤ 191` pass their tests. -/
theorem periodNodeOk_block5 (a : ℕ) (h₁ : 160 ≤ a) (h₂ : a < 192) :
    periodNodeOk periodBounds5 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node160, periodNodeOk_node161, periodNodeOk_node162, periodNodeOk_node163,
    periodNodeOk_node164, periodNodeOk_node165, periodNodeOk_node166, periodNodeOk_node167,
    periodNodeOk_node168, periodNodeOk_node169, periodNodeOk_node170, periodNodeOk_node171,
    periodNodeOk_node172, periodNodeOk_node173, periodNodeOk_node174, periodNodeOk_node175,
    periodNodeOk_node176, periodNodeOk_node177, periodNodeOk_node178, periodNodeOk_node179,
    periodNodeOk_node180, periodNodeOk_node181, periodNodeOk_node182, periodNodeOk_node183,
    periodNodeOk_node184, periodNodeOk_node185, periodNodeOk_node186, periodNodeOk_node187,
    periodNodeOk_node188, periodNodeOk_node189, periodNodeOk_node190, periodNodeOk_node191]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
