/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes88
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3200 to 3231 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3200 ≤ a ≤ 3231`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `88` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds100`: the stored words of the 32 nodes.
* `periodNodeOk_node3200` to `periodNodeOk_node3231`: one node each.
* `periodNodeOk_block100`: the 32 nodes together.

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

/-- The stored words of the nodes `3200` to `3231`: four words of 64 bits a node, a node a line. -/
def periodBounds100 : List ℕ := [
  0x00199eea859dd549, 0x00199eea85aa68e1, 0x0005768c05fb4913, 0x000016e357d38dd3,
  0x00193e56d03b398b, 0x00193e56d047cd23, 0x000536fcb99ecf5f, 0x0000160758565862,
  0x0018e143b45c6524, 0x0018e143b468f8bc, 0x0004fa2594a86501, 0x00001537ec432069,
  0x0018878b73b84293, 0x0018878b73c4d62b, 0x0004bfef3e0bbd6f, 0x000014746cc2fae7,
  0x00183109046f0da5, 0x00183109047ba13d, 0x0004884292ba7937, 0x000013bc3851f1ad,
  0x0017dd982a18e6a2, 0x0017dd982a257a3a, 0x00045308b3e5e06c, 0x0000130eb2c88008,
  0x00178d1598709ce7, 0x00178d15987d307f, 0x0004202b13a7fcae, 0x0000126b4561ad7b,
  0x00173f5f19b9eb2b, 0x00173f5f19c67ec3, 0x0003ef93802c1ac5, 0x000011d15ebdc2c8,
  0x0016f453b2220a6c, 0x0016f453b22e9e04, 0x0003c12c2d6da3d3, 0x0000114072e18bab,
  0x0016abd3b9ec8d29, 0x0016abd3b9f920c1, 0x000394dfbda3937a, 0x000010b7fb3219eb,
  0x001665c0ea1c8e23, 0x001665c0ea2921bb, 0x00036a99486e9605, 0x00001037766d0b6c,
  0x001621fe5a0a417c, 0x001621fe5a16d514, 0x0003424460dff1f9, 0x00000fbe689d6a53,
  0x0015e0706f5e0e47, 0x0015e0706f6aa1df, 0x00031bcd1a6f9d7b, 0x00000f4c5b0d56e6,
  0x0015a0fcc491ea35, 0x0015a0fcc49e7dcd, 0x0002f7200cf809ac, 0x00000ee0dc34c10a,
  0x0015638a0bcaacc4, 0x0015638a0bd7405c, 0x0002d42a57ce0e0f, 0x00000e7b7fa586c8,
  0x001527fff43bd507, 0x001527fff448689f, 0x0002b2d9a40acb6f, 0x00000e1bddf552d9,
  0x0014ee471750fd35, 0x0014ee47175d90cd, 0x0002931c261c44ca, 0x00000dc194a59177,
  0x0014b648f0d0e167, 0x0014b648f0dd74ff, 0x000274e09eafd9a8, 0x00000d6c4609c446,
  0x00147fefe295549a, 0x00147fefe2a1e832, 0x000258165b07e8bf, 0x00000d1b992c6bb1,
  0x00144b2741dbe659, 0x00144b2741e879f1, 0x00023cad34cbe49b, 0x00000ccf39b2a925,
  0x001417db6a20f8a8, 0x001417db6a2d8c40, 0x000222959160483a, 0x00000c86d7beae06,
  0x0013e5f9d04c3146, 0x0013e5f9d058c4de, 0x000209c060d24d7e, 0x00000c4227d102a2,
  0x0013b57110e51439, 0x0013b57110f1a7d1, 0x0001f21f1c6224cf, 0x00000c00e2a8af8d,
  0x00138630f5115dff, 0x00138630f51df197, 0x0001dba3c4b5bbd8, 0x00000bc2c5225a7a,
  0x0013582a6c0ef5cb, 0x0013582a6c1b8963, 0x0001c640dfbdd131, 0x00000b87901672dc,
  0x00132b4f794a2c9f, 0x00132b4f7956c037, 0x0001b1e97657047b, 0x00000b4f083697ca,
  0x0012ff931996b066, 0x0012ff9319a343fe, 0x00019e9111b096fb, 0x00000b18f5ea6b47,
  0x0012d4e923e3a4ba, 0x0012d4e923f03852, 0x00018c2bb882797e, 0x00000ae5252c0d64,
  0x0012ab462a9925dc, 0x0012ab462aa5b974, 0x00017aadec1bebfd, 0x00000ab36564795a,
  0x0012829f627d2e78, 0x0012829f6289c210, 0x00016a0ca5534a0f, 0x00000a838947f85f,
  0x00125aea92a51292, 0x00125aea92b1a62a, 0x00015a3d515eaa44, 0x00000a5566b2d2e1,
  0x0012341e0eef0774, 0x0012341e0efb9b0c, 0x00014b35ce9bce91, 0x00000a28d6865ba7]

/-- The node `a = 3200` passes its test. -/
theorem periodNodeOk_node3200 : periodNodeOk periodBounds100 3200 = true := by
  cega

/-- The node `a = 3201` passes its test. -/
theorem periodNodeOk_node3201 : periodNodeOk periodBounds100 3201 = true := by
  cega

/-- The node `a = 3202` passes its test. -/
theorem periodNodeOk_node3202 : periodNodeOk periodBounds100 3202 = true := by
  cega

/-- The node `a = 3203` passes its test. -/
theorem periodNodeOk_node3203 : periodNodeOk periodBounds100 3203 = true := by
  cega

/-- The node `a = 3204` passes its test. -/
theorem periodNodeOk_node3204 : periodNodeOk periodBounds100 3204 = true := by
  cega

/-- The node `a = 3205` passes its test. -/
theorem periodNodeOk_node3205 : periodNodeOk periodBounds100 3205 = true := by
  cega

/-- The node `a = 3206` passes its test. -/
theorem periodNodeOk_node3206 : periodNodeOk periodBounds100 3206 = true := by
  cega

/-- The node `a = 3207` passes its test. -/
theorem periodNodeOk_node3207 : periodNodeOk periodBounds100 3207 = true := by
  cega

/-- The node `a = 3208` passes its test. -/
theorem periodNodeOk_node3208 : periodNodeOk periodBounds100 3208 = true := by
  cega

/-- The node `a = 3209` passes its test. -/
theorem periodNodeOk_node3209 : periodNodeOk periodBounds100 3209 = true := by
  cega

/-- The node `a = 3210` passes its test. -/
theorem periodNodeOk_node3210 : periodNodeOk periodBounds100 3210 = true := by
  cega

/-- The node `a = 3211` passes its test. -/
theorem periodNodeOk_node3211 : periodNodeOk periodBounds100 3211 = true := by
  cega

/-- The node `a = 3212` passes its test. -/
theorem periodNodeOk_node3212 : periodNodeOk periodBounds100 3212 = true := by
  cega

/-- The node `a = 3213` passes its test. -/
theorem periodNodeOk_node3213 : periodNodeOk periodBounds100 3213 = true := by
  cega

/-- The node `a = 3214` passes its test. -/
theorem periodNodeOk_node3214 : periodNodeOk periodBounds100 3214 = true := by
  cega

/-- The node `a = 3215` passes its test. -/
theorem periodNodeOk_node3215 : periodNodeOk periodBounds100 3215 = true := by
  cega

/-- The node `a = 3216` passes its test. -/
theorem periodNodeOk_node3216 : periodNodeOk periodBounds100 3216 = true := by
  cega

/-- The node `a = 3217` passes its test. -/
theorem periodNodeOk_node3217 : periodNodeOk periodBounds100 3217 = true := by
  cega

/-- The node `a = 3218` passes its test. -/
theorem periodNodeOk_node3218 : periodNodeOk periodBounds100 3218 = true := by
  cega

/-- The node `a = 3219` passes its test. -/
theorem periodNodeOk_node3219 : periodNodeOk periodBounds100 3219 = true := by
  cega

/-- The node `a = 3220` passes its test. -/
theorem periodNodeOk_node3220 : periodNodeOk periodBounds100 3220 = true := by
  cega

/-- The node `a = 3221` passes its test. -/
theorem periodNodeOk_node3221 : periodNodeOk periodBounds100 3221 = true := by
  cega

/-- The node `a = 3222` passes its test. -/
theorem periodNodeOk_node3222 : periodNodeOk periodBounds100 3222 = true := by
  cega

/-- The node `a = 3223` passes its test. -/
theorem periodNodeOk_node3223 : periodNodeOk periodBounds100 3223 = true := by
  cega

/-- The node `a = 3224` passes its test. -/
theorem periodNodeOk_node3224 : periodNodeOk periodBounds100 3224 = true := by
  cega

/-- The node `a = 3225` passes its test. -/
theorem periodNodeOk_node3225 : periodNodeOk periodBounds100 3225 = true := by
  cega

/-- The node `a = 3226` passes its test. -/
theorem periodNodeOk_node3226 : periodNodeOk periodBounds100 3226 = true := by
  cega

/-- The node `a = 3227` passes its test. -/
theorem periodNodeOk_node3227 : periodNodeOk periodBounds100 3227 = true := by
  cega

/-- The node `a = 3228` passes its test. -/
theorem periodNodeOk_node3228 : periodNodeOk periodBounds100 3228 = true := by
  cega

/-- The node `a = 3229` passes its test. -/
theorem periodNodeOk_node3229 : periodNodeOk periodBounds100 3229 = true := by
  cega

/-- The node `a = 3230` passes its test. -/
theorem periodNodeOk_node3230 : periodNodeOk periodBounds100 3230 = true := by
  cega

/-- The node `a = 3231` passes its test. -/
theorem periodNodeOk_node3231 : periodNodeOk periodBounds100 3231 = true := by
  cega

/-- The nodes `3200 ≤ a ≤ 3231` pass their tests. -/
theorem periodNodeOk_block100 (a : ℕ) (h₁ : 3200 ≤ a) (h₂ : a < 3232) :
    periodNodeOk periodBounds100 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3200, periodNodeOk_node3201, periodNodeOk_node3202, periodNodeOk_node3203,
    periodNodeOk_node3204, periodNodeOk_node3205, periodNodeOk_node3206, periodNodeOk_node3207,
    periodNodeOk_node3208, periodNodeOk_node3209, periodNodeOk_node3210, periodNodeOk_node3211,
    periodNodeOk_node3212, periodNodeOk_node3213, periodNodeOk_node3214, periodNodeOk_node3215,
    periodNodeOk_node3216, periodNodeOk_node3217, periodNodeOk_node3218, periodNodeOk_node3219,
    periodNodeOk_node3220, periodNodeOk_node3221, periodNodeOk_node3222, periodNodeOk_node3223,
    periodNodeOk_node3224, periodNodeOk_node3225, periodNodeOk_node3226, periodNodeOk_node3227,
    periodNodeOk_node3228, periodNodeOk_node3229, periodNodeOk_node3230, periodNodeOk_node3231]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
