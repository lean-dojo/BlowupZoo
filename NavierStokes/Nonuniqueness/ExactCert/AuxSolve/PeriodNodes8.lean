/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 256 to 287 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `256 ≤ a ≤ 287`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds8`: the stored words of the 32 nodes.
* `periodNodeOk_node256` to `periodNodeOk_node287`: one node each.
* `periodNodeOk_block8`: the 32 nodes together.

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

/-- The stored words of the nodes `256` to `287`: four words of 64 bits a node, a node a line. -/
def periodBounds8 : List ℕ := [
  0x001194416330f085, 0x00119441633d841d, 0x00000007e6b24c65, 0x000000005b8053a4,
  0x00114b288f7e28e8, 0x00114b288f8abc80, 0x00000007ffd8bb89, 0x000000005bd3bbb4,
  0x001103ad92483b65, 0x001103ad9254cefd, 0x00000008193677ab, 0x000000005c24a18c,
  0x0010bdd14e1da7a1, 0x0010bdd14e2a3b39, 0x0000000832cda23c, 0x000000005c7311f7,
  0x001079940fc8c177, 0x001079940fd5550f, 0x000000084ca109a2, 0x000000005cbf242c,
  0x001036f5e2c9c30e, 0x001036f5e2d656a6, 0x0000000866b3ab2e, 0x000000005d08f2d7,
  0x000ff5f6e011281e, 0x000ff5f6e01dbbb6, 0x0000000881082a84, 0x000000005d50947a,
  0x000fb69766b61867, 0x000fb69766c2abff, 0x000000089ba05c77, 0x000000005d9614d8,
  0x000f78d83236ae66, 0x000f78d8324341fe, 0x00000008b67cff4f, 0x000000005dd970bd,
  0x000f3cba49197372, 0x000f3cba4926070a, 0x00000008d19db096, 0x000000005e1a951a,
  0x000f023ec7bfbf07, 0x000f023ec7cc529f, 0x00000008ed01230e, 0x000000005e59618e,
  0x000ec9669347cc3b, 0x000ec96693545fd3, 0x0000000908a58961, 0x000000005e95add3,
  0x000e92320547f260, 0x000e9232055485f8, 0x0000000924891e6a, 0x000000005ecf50da,
  0x000e5ca0a20261fa, 0x000e5ca0a20ef592, 0x0000000940aaad36, 0x000000005f062818,
  0x000e28b0e7e99476, 0x000e28b0e7f6280e, 0x000000095d09fac8, 0x000000005f3a1d55,
  0x000df660421fd04d, 0x000df660422c63e5, 0x0000000979a7fa0f, 0x000000005f6b29cb,
  0x000dc5ab212c778c, 0x000dc5ab21390b24, 0x000000099686be4a, 0x000000005f9955dd,
  0x000d968d362ea459, 0x000d968d363b37f2, 0x00000009b3a92e78, 0x000000005fc4b583,
  0x000d6901c604672e, 0x000d6901c610fac6, 0x00000009d1128a54, 0x000000005fed623d,
  0x000d3d0404409718, 0x000d3d04044d2ab0, 0x00000009eec5dbbf, 0x00000000601373f1,
  0x000d128f62ebb90d, 0x000d128f62f84ca5, 0x0000000a0cc573f0, 0x000000006036fa32,
  0x000ce99fc55e3c9d, 0x000ce99fc56ad035, 0x0000000a2b12914c, 0x000000006057f77d,
  0x000cc2318a66dd1e, 0x000cc2318a7370b6, 0x0000000a49ad4205, 0x0000000060765f4f,
  0x000c9c416b31d3f5, 0x000c9c416b3e678d, 0x0000000a68948a6f, 0x000000006092178c,
  0x000c77cc3683f793, 0x000c77cc36908b2b, 0x0000000a87c6c6f0, 0x0000000060aafcd3,
  0x000c54ce7812367c, 0x000c54ce781eca14, 0x0000000aa7423476, 0x0000000060c0e8e1,
  0x000c3344201956ac, 0x000c33442025ea44, 0x0000000ac7058189, 0x0000000060d3b98a,
  0x000c13283f42ef5d, 0x000c13283f4f82f5, 0x0000000ae710481a, 0x0000000060e356cf,
  0x000bf474e6db40a6, 0x000bf474e6e7d43e, 0x0000000b07635504, 0x0000000060efb6bd,
  0x000bd72336591500, 0x000bd7233665a898, 0x0000000b2800ad2a, 0x0000000060f8de2f,
  0x000bbb2b96479cd2, 0x000bbb2b9654306a, 0x0000000b48eb4ec4, 0x0000000060fede63,
  0x000ba08616f37442, 0x000ba086170007da, 0x0000000b6a26bc33, 0x000000006101cfdf]

/-- The node `a = 256` passes its test. -/
theorem periodNodeOk_node256 : periodNodeOk periodBounds8 256 = true := by
  cega

/-- The node `a = 257` passes its test. -/
theorem periodNodeOk_node257 : periodNodeOk periodBounds8 257 = true := by
  cega

/-- The node `a = 258` passes its test. -/
theorem periodNodeOk_node258 : periodNodeOk periodBounds8 258 = true := by
  cega

/-- The node `a = 259` passes its test. -/
theorem periodNodeOk_node259 : periodNodeOk periodBounds8 259 = true := by
  cega

/-- The node `a = 260` passes its test. -/
theorem periodNodeOk_node260 : periodNodeOk periodBounds8 260 = true := by
  cega

/-- The node `a = 261` passes its test. -/
theorem periodNodeOk_node261 : periodNodeOk periodBounds8 261 = true := by
  cega

/-- The node `a = 262` passes its test. -/
theorem periodNodeOk_node262 : periodNodeOk periodBounds8 262 = true := by
  cega

/-- The node `a = 263` passes its test. -/
theorem periodNodeOk_node263 : periodNodeOk periodBounds8 263 = true := by
  cega

/-- The node `a = 264` passes its test. -/
theorem periodNodeOk_node264 : periodNodeOk periodBounds8 264 = true := by
  cega

/-- The node `a = 265` passes its test. -/
theorem periodNodeOk_node265 : periodNodeOk periodBounds8 265 = true := by
  cega

/-- The node `a = 266` passes its test. -/
theorem periodNodeOk_node266 : periodNodeOk periodBounds8 266 = true := by
  cega

/-- The node `a = 267` passes its test. -/
theorem periodNodeOk_node267 : periodNodeOk periodBounds8 267 = true := by
  cega

/-- The node `a = 268` passes its test. -/
theorem periodNodeOk_node268 : periodNodeOk periodBounds8 268 = true := by
  cega

/-- The node `a = 269` passes its test. -/
theorem periodNodeOk_node269 : periodNodeOk periodBounds8 269 = true := by
  cega

/-- The node `a = 270` passes its test. -/
theorem periodNodeOk_node270 : periodNodeOk periodBounds8 270 = true := by
  cega

/-- The node `a = 271` passes its test. -/
theorem periodNodeOk_node271 : periodNodeOk periodBounds8 271 = true := by
  cega

/-- The node `a = 272` passes its test. -/
theorem periodNodeOk_node272 : periodNodeOk periodBounds8 272 = true := by
  cega

/-- The node `a = 273` passes its test. -/
theorem periodNodeOk_node273 : periodNodeOk periodBounds8 273 = true := by
  cega

/-- The node `a = 274` passes its test. -/
theorem periodNodeOk_node274 : periodNodeOk periodBounds8 274 = true := by
  cega

/-- The node `a = 275` passes its test. -/
theorem periodNodeOk_node275 : periodNodeOk periodBounds8 275 = true := by
  cega

/-- The node `a = 276` passes its test. -/
theorem periodNodeOk_node276 : periodNodeOk periodBounds8 276 = true := by
  cega

/-- The node `a = 277` passes its test. -/
theorem periodNodeOk_node277 : periodNodeOk periodBounds8 277 = true := by
  cega

/-- The node `a = 278` passes its test. -/
theorem periodNodeOk_node278 : periodNodeOk periodBounds8 278 = true := by
  cega

/-- The node `a = 279` passes its test. -/
theorem periodNodeOk_node279 : periodNodeOk periodBounds8 279 = true := by
  cega

/-- The node `a = 280` passes its test. -/
theorem periodNodeOk_node280 : periodNodeOk periodBounds8 280 = true := by
  cega

/-- The node `a = 281` passes its test. -/
theorem periodNodeOk_node281 : periodNodeOk periodBounds8 281 = true := by
  cega

/-- The node `a = 282` passes its test. -/
theorem periodNodeOk_node282 : periodNodeOk periodBounds8 282 = true := by
  cega

/-- The node `a = 283` passes its test. -/
theorem periodNodeOk_node283 : periodNodeOk periodBounds8 283 = true := by
  cega

/-- The node `a = 284` passes its test. -/
theorem periodNodeOk_node284 : periodNodeOk periodBounds8 284 = true := by
  cega

/-- The node `a = 285` passes its test. -/
theorem periodNodeOk_node285 : periodNodeOk periodBounds8 285 = true := by
  cega

/-- The node `a = 286` passes its test. -/
theorem periodNodeOk_node286 : periodNodeOk periodBounds8 286 = true := by
  cega

/-- The node `a = 287` passes its test. -/
theorem periodNodeOk_node287 : periodNodeOk periodBounds8 287 = true := by
  cega

/-- The nodes `256 ≤ a ≤ 287` pass their tests. -/
theorem periodNodeOk_block8 (a : ℕ) (h₁ : 256 ≤ a) (h₂ : a < 288) :
    periodNodeOk periodBounds8 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node256, periodNodeOk_node257, periodNodeOk_node258, periodNodeOk_node259,
    periodNodeOk_node260, periodNodeOk_node261, periodNodeOk_node262, periodNodeOk_node263,
    periodNodeOk_node264, periodNodeOk_node265, periodNodeOk_node266, periodNodeOk_node267,
    periodNodeOk_node268, periodNodeOk_node269, periodNodeOk_node270, periodNodeOk_node271,
    periodNodeOk_node272, periodNodeOk_node273, periodNodeOk_node274, periodNodeOk_node275,
    periodNodeOk_node276, periodNodeOk_node277, periodNodeOk_node278, periodNodeOk_node279,
    periodNodeOk_node280, periodNodeOk_node281, periodNodeOk_node282, periodNodeOk_node283,
    periodNodeOk_node284, periodNodeOk_node285, periodNodeOk_node286, periodNodeOk_node287]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
