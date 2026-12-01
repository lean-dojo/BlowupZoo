/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes90
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3264 to 3295 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3264 ≤ a ≤ 3295`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `90` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds102`: the stored words of the 32 nodes.
* `periodNodeOk_node3264` to `periodNodeOk_node3295`: one node each.
* `periodNodeOk_block102`: the 32 nodes together.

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

/-- The stored words of the nodes `3264` to `3295`: four words of 64 bits a node, a node a line. -/
def periodBounds102 : List ℕ := [
  0x000eb0283f5a2b53, 0x000eb0283f66beeb, 0x00005e88d89682ea, 0x000005da6dd2e95d,
  0x000e9ea1abde45dc, 0x000e9ea1abead974, 0x00005ba8878a897a, 0x000005be0d392e43,
  0x000e8da1725b06bc, 0x000e8da172679a54, 0x000058e7939847bb, 0x000005a1eba5164f,
  0x000e7d26f55e2763, 0x000e7d26f56abafb, 0x00005644586d616c, 0x000005860aed55a0,
  0x000e6d3174100616, 0x000e6d31741c99ae, 0x000053bd4899d904, 0x0000056a6cf33e53,
  0x000e5dbffe2f17a8, 0x000e5dbffe3bab40, 0x00005150ec617630, 0x0000054f139d71da,
  0x000e4ed16fd9abba, 0x000e4ed16fe63f52, 0x00004efde09b62d9, 0x0000053400d31949,
  0x000e406475a46f85, 0x000e406475b1031d, 0x00004cc2d59fa76a, 0x0000051936779239,
  0x000e327797a82749, 0x000e327797b4bae1, 0x00004a9e8e4205f7, 0x000004feb66680e4,
  0x000e250948b88c72, 0x000e250948c5200a, 0x0000488fded9908f, 0x000004e482703ce3,
  0x000e1817f622097a, 0x000e1817f62e9d12, 0x00004695ac544075, 0x000004ca9c5693e2,
  0x000e0ba21443ae2f, 0x000e0ba2145041c7, 0x000044aeeb55ce89, 0x000004b105c9e2f9,
  0x000dffa625211f13, 0x000dffa6252db2ab, 0x000042da9f61195a, 0x00000497c0668b10,
  0x000df422b777e1cf, 0x000df422b7847567, 0x00004117da0b7fa8, 0x0000047ecdb2c5d1,
  0x000de9165ead8878, 0x000de9165eba1c10, 0x00003f65ba39b7b5, 0x000004662f1cdeea,
  0x000dde7fa5a3e870, 0x000dde7fa5b07c08, 0x00003dc36b65cccc, 0x0000044de5f9d17f,
  0x000dd45cffb528ae, 0x000dd45cffc1bc46, 0x00003c3024ee05f0, 0x00000435f3844415,
  0x000dcaacbb79f247, 0x000dcaacbb8685df, 0x00003aab296c86ee, 0x0000041e58dbd7f5,
  0x000dc16cfa733172, 0x000dc16cfa7fc50a, 0x00003933c6177f78, 0x000004071704bcce,
  0x000db89baf6bc080, 0x000db89baf785418, 0x000037c95229b36c, 0x000003f02ee7777d,
  0x000db036a3c227cb, 0x000db036a3cebb63, 0x0000366b2e531800, 0x000003d9a150cbfb,
  0x000da83b823323f2, 0x000da83b823fb78a, 0x00003518c4312f3d, 0x000003c36ef1bddd,
  0x000da0a7e48e13e0, 0x000da0a7e49aa778, 0x000033d185cebac1, 0x000003ad985fa05f,
  0x000d9979612e0a47, 0x000d9979613a9ddf, 0x00003294ed2a550c, 0x000003981e1434e7,
  0x000d92ad9539a044, 0x000d92ad954633dc, 0x000031627bc37f47, 0x00000383006ddc40,
  0x000d8c42297c6339, 0x000d8c422988f6d1, 0x00003039ba2db88f, 0x0000036e3fafe23e,
  0x000d8634d0fc0e9a, 0x000d8634d108a232, 0x00002f1a37a94101, 0x00000359dc02ec33,
  0x000d808341f2154e, 0x000d808341fea8e6, 0x00002e0389c13a28, 0x00000345d57590b7,
  0x000d7b2b2b32c728, 0x000d7b2b2b3f5ac0, 0x00002cf54beee52b, 0x000003322bfd1b20,
  0x000d762a28e9a1fe, 0x000d762a28f63596, 0x00002bef1f41cad2, 0x0000031edf767780,
  0x000d717dbbae5496, 0x000d717dbbbae82e, 0x00002af0aa0ca05f, 0x0000030befa73ee4,
  0x000d6d234446f4c4, 0x000d6d234453885c, 0x000029f99796bedc, 0x000002f95c3ed773]

/-- The node `a = 3264` passes its test. -/
theorem periodNodeOk_node3264 : periodNodeOk periodBounds102 3264 = true := by
  cega

/-- The node `a = 3265` passes its test. -/
theorem periodNodeOk_node3265 : periodNodeOk periodBounds102 3265 = true := by
  cega

/-- The node `a = 3266` passes its test. -/
theorem periodNodeOk_node3266 : periodNodeOk periodBounds102 3266 = true := by
  cega

/-- The node `a = 3267` passes its test. -/
theorem periodNodeOk_node3267 : periodNodeOk periodBounds102 3267 = true := by
  cega

/-- The node `a = 3268` passes its test. -/
theorem periodNodeOk_node3268 : periodNodeOk periodBounds102 3268 = true := by
  cega

/-- The node `a = 3269` passes its test. -/
theorem periodNodeOk_node3269 : periodNodeOk periodBounds102 3269 = true := by
  cega

/-- The node `a = 3270` passes its test. -/
theorem periodNodeOk_node3270 : periodNodeOk periodBounds102 3270 = true := by
  cega

/-- The node `a = 3271` passes its test. -/
theorem periodNodeOk_node3271 : periodNodeOk periodBounds102 3271 = true := by
  cega

/-- The node `a = 3272` passes its test. -/
theorem periodNodeOk_node3272 : periodNodeOk periodBounds102 3272 = true := by
  cega

/-- The node `a = 3273` passes its test. -/
theorem periodNodeOk_node3273 : periodNodeOk periodBounds102 3273 = true := by
  cega

/-- The node `a = 3274` passes its test. -/
theorem periodNodeOk_node3274 : periodNodeOk periodBounds102 3274 = true := by
  cega

/-- The node `a = 3275` passes its test. -/
theorem periodNodeOk_node3275 : periodNodeOk periodBounds102 3275 = true := by
  cega

/-- The node `a = 3276` passes its test. -/
theorem periodNodeOk_node3276 : periodNodeOk periodBounds102 3276 = true := by
  cega

/-- The node `a = 3277` passes its test. -/
theorem periodNodeOk_node3277 : periodNodeOk periodBounds102 3277 = true := by
  cega

/-- The node `a = 3278` passes its test. -/
theorem periodNodeOk_node3278 : periodNodeOk periodBounds102 3278 = true := by
  cega

/-- The node `a = 3279` passes its test. -/
theorem periodNodeOk_node3279 : periodNodeOk periodBounds102 3279 = true := by
  cega

/-- The node `a = 3280` passes its test. -/
theorem periodNodeOk_node3280 : periodNodeOk periodBounds102 3280 = true := by
  cega

/-- The node `a = 3281` passes its test. -/
theorem periodNodeOk_node3281 : periodNodeOk periodBounds102 3281 = true := by
  cega

/-- The node `a = 3282` passes its test. -/
theorem periodNodeOk_node3282 : periodNodeOk periodBounds102 3282 = true := by
  cega

/-- The node `a = 3283` passes its test. -/
theorem periodNodeOk_node3283 : periodNodeOk periodBounds102 3283 = true := by
  cega

/-- The node `a = 3284` passes its test. -/
theorem periodNodeOk_node3284 : periodNodeOk periodBounds102 3284 = true := by
  cega

/-- The node `a = 3285` passes its test. -/
theorem periodNodeOk_node3285 : periodNodeOk periodBounds102 3285 = true := by
  cega

/-- The node `a = 3286` passes its test. -/
theorem periodNodeOk_node3286 : periodNodeOk periodBounds102 3286 = true := by
  cega

/-- The node `a = 3287` passes its test. -/
theorem periodNodeOk_node3287 : periodNodeOk periodBounds102 3287 = true := by
  cega

/-- The node `a = 3288` passes its test. -/
theorem periodNodeOk_node3288 : periodNodeOk periodBounds102 3288 = true := by
  cega

/-- The node `a = 3289` passes its test. -/
theorem periodNodeOk_node3289 : periodNodeOk periodBounds102 3289 = true := by
  cega

/-- The node `a = 3290` passes its test. -/
theorem periodNodeOk_node3290 : periodNodeOk periodBounds102 3290 = true := by
  cega

/-- The node `a = 3291` passes its test. -/
theorem periodNodeOk_node3291 : periodNodeOk periodBounds102 3291 = true := by
  cega

/-- The node `a = 3292` passes its test. -/
theorem periodNodeOk_node3292 : periodNodeOk periodBounds102 3292 = true := by
  cega

/-- The node `a = 3293` passes its test. -/
theorem periodNodeOk_node3293 : periodNodeOk periodBounds102 3293 = true := by
  cega

/-- The node `a = 3294` passes its test. -/
theorem periodNodeOk_node3294 : periodNodeOk periodBounds102 3294 = true := by
  cega

/-- The node `a = 3295` passes its test. -/
theorem periodNodeOk_node3295 : periodNodeOk periodBounds102 3295 = true := by
  cega

/-- The nodes `3264 ≤ a ≤ 3295` pass their tests. -/
theorem periodNodeOk_block102 (a : ℕ) (h₁ : 3264 ≤ a) (h₂ : a < 3296) :
    periodNodeOk periodBounds102 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3264, periodNodeOk_node3265, periodNodeOk_node3266, periodNodeOk_node3267,
    periodNodeOk_node3268, periodNodeOk_node3269, periodNodeOk_node3270, periodNodeOk_node3271,
    periodNodeOk_node3272, periodNodeOk_node3273, periodNodeOk_node3274, periodNodeOk_node3275,
    periodNodeOk_node3276, periodNodeOk_node3277, periodNodeOk_node3278, periodNodeOk_node3279,
    periodNodeOk_node3280, periodNodeOk_node3281, periodNodeOk_node3282, periodNodeOk_node3283,
    periodNodeOk_node3284, periodNodeOk_node3285, periodNodeOk_node3286, periodNodeOk_node3287,
    periodNodeOk_node3288, periodNodeOk_node3289, periodNodeOk_node3290, periodNodeOk_node3291,
    periodNodeOk_node3292, periodNodeOk_node3293, periodNodeOk_node3294, periodNodeOk_node3295]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
