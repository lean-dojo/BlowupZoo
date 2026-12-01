/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes151
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5216 to 5247 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5216 ≤ a ≤ 5247`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `151` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds163`: the stored words of the 32 nodes.
* `periodNodeOk_node5216` to `periodNodeOk_node5247`: one node each.
* `periodNodeOk_block163`: the 32 nodes together.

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

/-- The stored words of the nodes `5216` to `5247`: four words of 64 bits a node, a node a line. -/
def periodBounds163 : List ℕ := [
  0x000004ff4c14ae85, 0x000004ff4c21421d, 0x0000002b419dc019, 0x00000000005899b7,
  0x000004f2e7b0bd42, 0x000004f2e7bd50da, 0x0000002a1f9146a6, 0x000000000057a724,
  0x000004e6fb621aad, 0x000004e6fb6eae45, 0x0000002905da8360, 0x000000000056bd7c,
  0x000004db7fda6944, 0x000004db7fe6fcdc, 0x00000027f436602a, 0x000000000055dc9f,
  0x000004d06d340400, 0x000004d06d409798, 0x00000026ea642733, 0x0000000000550479,
  0x000004c5bb972b4a, 0x000004c5bba3bee2, 0x00000025e8257d30, 0x00000000005434f0,
  0x000004bb63e4d3f5, 0x000004bb63f1678d, 0x00000024ed3e51f5, 0x0000000000536dda,
  0x000004b1603e9074, 0x000004b1604b240d, 0x00000023f974c692, 0x000000000052aef2,
  0x000004a7ac4b5c54, 0x000004a7ac57efec, 0x000000230c910a97, 0x000000000051f7d8,
  0x0000049e45297ae0, 0x0000049e45360e78, 0x00000022265d3429, 0x0000000000514814,
  0x0000049529111daa, 0x00000495291db142, 0x0000002146a517cd, 0x0000000000509f21,
  0x0000048c56bce022, 0x0000048c56c973ba, 0x000000206d3624eb, 0x00000000004ffc7c,
  0x00000483ccb8b938, 0x00000483ccc54cd0, 0x0000001f99df4afe, 0x00000000004f5fae,
  0x0000047b88bc7b09, 0x0000047b88c90ea1, 0x0000001ecc70e9a3, 0x00000000004ec85a,
  0x0000047387347f10, 0x00000473874112a8, 0x0000001e04bccb65, 0x00000000004e363f,
  0x0000046bc3125e03, 0x0000046bc31ef19b, 0x0000001d429628ec, 0x00000000004da93b,
  0x0000046435f17317, 0x0000046435fe06af, 0x0000001c85d1b0a3, 0x00000000004d2141,
  0x0000045cd8893a2a, 0x0000045cd895cdc2, 0x0000001bce458e0b, 0x00000000004c9e50,
  0x00000455a355c9d6, 0x00000455a3625d6e, 0x0000001b1bc96c49, 0x00000000004c206c,
  0x0000044e8f518242, 0x0000044e8f5e15da, 0x0000001a6e3670c6, 0x00000000004ba78a,
  0x000004479696e8f3, 0x0000044796a37c8b, 0x00000019c5672c79, 0x00000000004b338f,
  0x00000440b4c85c37, 0x00000440b4d4efcf, 0x00000019213784cc, 0x00000000004ac44c,
  0x00000439e72accb4, 0x00000439e737604c, 0x00000018818496cf, 0x00000000004a597a,
  0x000004332c73eea4, 0x000004332c80823c, 0x00000017e62c98d2, 0x000000000049f2c7,
  0x0000042c845d847d, 0x0000042c846a1815, 0x000000174f0ebeab, 0x0000000000498fdd,
  0x00000425ef1a66ef, 0x00000425ef26fa87, 0x00000016bc0b248d, 0x000000000049306a,
  0x0000041f6ccd82c8, 0x0000041f6cda1660, 0x000000162d02c2b7, 0x000000000048d42c,
  0x00000418fd202a54, 0x00000418fd2cbdec, 0x00000015a1d76a7d, 0x0000000000487af5,
  0x000004129f0d80fb, 0x000004129f1a1493, 0x000000151a6bcb20, 0x00000000004824ac,
  0x0000040c50edc597, 0x0000040c50fa592f, 0x0000001496a37b66, 0x000000000047d14d,
  0x0000040610beda6d, 0x0000040610cb6e05, 0x00000014166303dc, 0x00000000004780de,
  0x000003ffdc995195, 0x000003ffdca5e52d, 0x00000013998fe5dc, 0x000000000047336a]

/-- The node `a = 5216` passes its test. -/
theorem periodNodeOk_node5216 : periodNodeOk periodBounds163 5216 = true := by
  cega

/-- The node `a = 5217` passes its test. -/
theorem periodNodeOk_node5217 : periodNodeOk periodBounds163 5217 = true := by
  cega

/-- The node `a = 5218` passes its test. -/
theorem periodNodeOk_node5218 : periodNodeOk periodBounds163 5218 = true := by
  cega

/-- The node `a = 5219` passes its test. -/
theorem periodNodeOk_node5219 : periodNodeOk periodBounds163 5219 = true := by
  cega

/-- The node `a = 5220` passes its test. -/
theorem periodNodeOk_node5220 : periodNodeOk periodBounds163 5220 = true := by
  cega

/-- The node `a = 5221` passes its test. -/
theorem periodNodeOk_node5221 : periodNodeOk periodBounds163 5221 = true := by
  cega

/-- The node `a = 5222` passes its test. -/
theorem periodNodeOk_node5222 : periodNodeOk periodBounds163 5222 = true := by
  cega

/-- The node `a = 5223` passes its test. -/
theorem periodNodeOk_node5223 : periodNodeOk periodBounds163 5223 = true := by
  cega

/-- The node `a = 5224` passes its test. -/
theorem periodNodeOk_node5224 : periodNodeOk periodBounds163 5224 = true := by
  cega

/-- The node `a = 5225` passes its test. -/
theorem periodNodeOk_node5225 : periodNodeOk periodBounds163 5225 = true := by
  cega

/-- The node `a = 5226` passes its test. -/
theorem periodNodeOk_node5226 : periodNodeOk periodBounds163 5226 = true := by
  cega

/-- The node `a = 5227` passes its test. -/
theorem periodNodeOk_node5227 : periodNodeOk periodBounds163 5227 = true := by
  cega

/-- The node `a = 5228` passes its test. -/
theorem periodNodeOk_node5228 : periodNodeOk periodBounds163 5228 = true := by
  cega

/-- The node `a = 5229` passes its test. -/
theorem periodNodeOk_node5229 : periodNodeOk periodBounds163 5229 = true := by
  cega

/-- The node `a = 5230` passes its test. -/
theorem periodNodeOk_node5230 : periodNodeOk periodBounds163 5230 = true := by
  cega

/-- The node `a = 5231` passes its test. -/
theorem periodNodeOk_node5231 : periodNodeOk periodBounds163 5231 = true := by
  cega

/-- The node `a = 5232` passes its test. -/
theorem periodNodeOk_node5232 : periodNodeOk periodBounds163 5232 = true := by
  cega

/-- The node `a = 5233` passes its test. -/
theorem periodNodeOk_node5233 : periodNodeOk periodBounds163 5233 = true := by
  cega

/-- The node `a = 5234` passes its test. -/
theorem periodNodeOk_node5234 : periodNodeOk periodBounds163 5234 = true := by
  cega

/-- The node `a = 5235` passes its test. -/
theorem periodNodeOk_node5235 : periodNodeOk periodBounds163 5235 = true := by
  cega

/-- The node `a = 5236` passes its test. -/
theorem periodNodeOk_node5236 : periodNodeOk periodBounds163 5236 = true := by
  cega

/-- The node `a = 5237` passes its test. -/
theorem periodNodeOk_node5237 : periodNodeOk periodBounds163 5237 = true := by
  cega

/-- The node `a = 5238` passes its test. -/
theorem periodNodeOk_node5238 : periodNodeOk periodBounds163 5238 = true := by
  cega

/-- The node `a = 5239` passes its test. -/
theorem periodNodeOk_node5239 : periodNodeOk periodBounds163 5239 = true := by
  cega

/-- The node `a = 5240` passes its test. -/
theorem periodNodeOk_node5240 : periodNodeOk periodBounds163 5240 = true := by
  cega

/-- The node `a = 5241` passes its test. -/
theorem periodNodeOk_node5241 : periodNodeOk periodBounds163 5241 = true := by
  cega

/-- The node `a = 5242` passes its test. -/
theorem periodNodeOk_node5242 : periodNodeOk periodBounds163 5242 = true := by
  cega

/-- The node `a = 5243` passes its test. -/
theorem periodNodeOk_node5243 : periodNodeOk periodBounds163 5243 = true := by
  cega

/-- The node `a = 5244` passes its test. -/
theorem periodNodeOk_node5244 : periodNodeOk periodBounds163 5244 = true := by
  cega

/-- The node `a = 5245` passes its test. -/
theorem periodNodeOk_node5245 : periodNodeOk periodBounds163 5245 = true := by
  cega

/-- The node `a = 5246` passes its test. -/
theorem periodNodeOk_node5246 : periodNodeOk periodBounds163 5246 = true := by
  cega

/-- The node `a = 5247` passes its test. -/
theorem periodNodeOk_node5247 : periodNodeOk periodBounds163 5247 = true := by
  cega

/-- The nodes `5216 ≤ a ≤ 5247` pass their tests. -/
theorem periodNodeOk_block163 (a : ℕ) (h₁ : 5216 ≤ a) (h₂ : a < 5248) :
    periodNodeOk periodBounds163 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5216, periodNodeOk_node5217, periodNodeOk_node5218, periodNodeOk_node5219,
    periodNodeOk_node5220, periodNodeOk_node5221, periodNodeOk_node5222, periodNodeOk_node5223,
    periodNodeOk_node5224, periodNodeOk_node5225, periodNodeOk_node5226, periodNodeOk_node5227,
    periodNodeOk_node5228, periodNodeOk_node5229, periodNodeOk_node5230, periodNodeOk_node5231,
    periodNodeOk_node5232, periodNodeOk_node5233, periodNodeOk_node5234, periodNodeOk_node5235,
    periodNodeOk_node5236, periodNodeOk_node5237, periodNodeOk_node5238, periodNodeOk_node5239,
    periodNodeOk_node5240, periodNodeOk_node5241, periodNodeOk_node5242, periodNodeOk_node5243,
    periodNodeOk_node5244, periodNodeOk_node5245, periodNodeOk_node5246, periodNodeOk_node5247]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
