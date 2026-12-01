/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes89
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3232 to 3263 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3232 ≤ a ≤ 3263`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `89` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds101`: the stored words of the 32 nodes.
* `periodNodeOk_node3232` to `periodNodeOk_node3263`: one node each.
* `periodNodeOk_block101`: the 32 nodes together.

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

/-- The stored words of the nodes `3232` to `3263`: four words of 64 bits a node, a node a line. -/
def periodBounds101 : List ℕ := [
  0x00120e30bc3a290b, 0x00120e30bc46bca3, 0x00013cec694ca8e7, 0x000009fdb48663fa,
  0x0011e91a1b8a07e1, 0x0011e91a1b969b79, 0x00012f57d84c8e49, 0x000009d3df371ec7,
  0x0011c4d257d89fb2, 0x0011c4d257e5334a, 0x0001226f39c13d6d, 0x000009ab37bb7443,
  0x0011a15251d2ad24, 0x0011a15251df40bc, 0x0001162a0fca3376, 0x00000983a1b3c859,
  0x00117e93a533302e, 0x00117e93a53fc3c6, 0x00010a803d307498, 0x0000095d031d3ac8,
  0x00115c90a4d88f0f, 0x00115c90a4e522a7, 0x0000ff6a0218e5c6, 0x0000093744316ed0,
  0x00113b444cba4ae8, 0x00113b444cc6de80, 0x0000f4dff8bb7fdd, 0x000009124f46ef0d,
  0x00111aaa2b280dc7, 0x00111aaa2b34a15f, 0x0000eadb1221e1c0, 0x000008ee10b246cb,
  0x0010fabe44acdb0a, 0x0010fabe44b96ea2, 0x0000e15492eff5fb, 0x000008ca76a7eb1e,
  0x0010db7cf71e0b4c, 0x0010db7cf72a9ee5, 0x0000d846103967c3, 0x000008a7711f0b27,
  0x0010bce2e081dbe2, 0x0010bce2e08e6f7a, 0x0000cfa96c6676e0, 0x00000884f1b5589c,
  0x00109eeccd9492c8, 0x00109eeccda12660, 0x0000c778d42a587b, 0x00000862eb93d1b4,
  0x00108197b203d728, 0x00108197b2106ac0, 0x0000bfaebb8cc6fa, 0x0000084153548d4f,
  0x001064e0aa63d39e, 0x001064e0aa706736, 0x0000b845db07c0b1, 0x000008201ee98401,
  0x001048c505daa55e, 0x001048c505e738f6, 0x0000b1392cb9d637, 0x000007ff45844d23,
  0x00102d4253eb61ab, 0x00102d4253f7f543, 0x0000aa83e9ace7d9, 0x000007debf7ec73c,
  0x0010125671f8d96d, 0x0010125672056d05, 0x0000a4218730dfda, 0x000007be8644a5f1,
  0x000ff7ff94356fe5, 0x000ff7ff9442037d, 0x00009e0db449dc6b, 0x0000079e943de482,
  0x000fde3c46c1bf06, 0x000fde3c46ce529e, 0x0000984457315258, 0x0000077ee4ba20b4,
  0x000fc50b6585973c, 0x000fc50b65922ad4, 0x000092c18ae9e9bb, 0x0000075f73dce5ae,
  0x000fac6c0b73c031, 0x000fac6c0b8053c9, 0x00008d819ce61cc1, 0x000007403e8aef4f,
  0x000f945d7be86454, 0x000f945d7bf4f7ec, 0x000088810ac1e288, 0x0000072142586ccb,
  0x000f7cdf0a2fc84a, 0x000f7cdf0a3c5be2, 0x000083bc800fdaeb, 0x000007027d7844f7,
  0x000f65f003ab54f1, 0x000f65f003b7e889, 0x00007f30d43a78f2, 0x000006e3eeac58d6,
  0x000f4f8fa06bcdb7, 0x000f4f8fa078614f, 0x00007adb08798bb6, 0x000006c59536bb1a,
  0x000f39bcfca0ec7f, 0x000f39bcfcad8017, 0x000076b845dc4754, 0x000006a770cbcea2,
  0x000f24771b4f1ce7, 0x000f24771b5bb07f, 0x000072c5db679e77, 0x0000068981853bd4,
  0x000f0fbcf0c36a64, 0x000f0fbcf0cffdfc, 0x00006f013c486a95, 0x0000066bc7d5ad61,
  0x000efb8d71a394ed, 0x000efb8d71b02885, 0x00006b67fe189dc0, 0x0000064e447d482a,
  0x000ee7e7a28cbbaf, 0x000ee7e7a2994f47, 0x000067f7d7368fdf, 0x00000630f87ed6dd,
  0x000ed4caa425e0d6, 0x000ed4caa432746e, 0x000064ae9d2d6f49, 0x00000613e515a704,
  0x000ec235b8649ca6, 0x000ec235b871303e, 0x0000618a432df06c, 0x000005f70bac1964]

/-- The node `a = 3232` passes its test. -/
theorem periodNodeOk_node3232 : periodNodeOk periodBounds101 3232 = true := by
  cega

/-- The node `a = 3233` passes its test. -/
theorem periodNodeOk_node3233 : periodNodeOk periodBounds101 3233 = true := by
  cega

/-- The node `a = 3234` passes its test. -/
theorem periodNodeOk_node3234 : periodNodeOk periodBounds101 3234 = true := by
  cega

/-- The node `a = 3235` passes its test. -/
theorem periodNodeOk_node3235 : periodNodeOk periodBounds101 3235 = true := by
  cega

/-- The node `a = 3236` passes its test. -/
theorem periodNodeOk_node3236 : periodNodeOk periodBounds101 3236 = true := by
  cega

/-- The node `a = 3237` passes its test. -/
theorem periodNodeOk_node3237 : periodNodeOk periodBounds101 3237 = true := by
  cega

/-- The node `a = 3238` passes its test. -/
theorem periodNodeOk_node3238 : periodNodeOk periodBounds101 3238 = true := by
  cega

/-- The node `a = 3239` passes its test. -/
theorem periodNodeOk_node3239 : periodNodeOk periodBounds101 3239 = true := by
  cega

/-- The node `a = 3240` passes its test. -/
theorem periodNodeOk_node3240 : periodNodeOk periodBounds101 3240 = true := by
  cega

/-- The node `a = 3241` passes its test. -/
theorem periodNodeOk_node3241 : periodNodeOk periodBounds101 3241 = true := by
  cega

/-- The node `a = 3242` passes its test. -/
theorem periodNodeOk_node3242 : periodNodeOk periodBounds101 3242 = true := by
  cega

/-- The node `a = 3243` passes its test. -/
theorem periodNodeOk_node3243 : periodNodeOk periodBounds101 3243 = true := by
  cega

/-- The node `a = 3244` passes its test. -/
theorem periodNodeOk_node3244 : periodNodeOk periodBounds101 3244 = true := by
  cega

/-- The node `a = 3245` passes its test. -/
theorem periodNodeOk_node3245 : periodNodeOk periodBounds101 3245 = true := by
  cega

/-- The node `a = 3246` passes its test. -/
theorem periodNodeOk_node3246 : periodNodeOk periodBounds101 3246 = true := by
  cega

/-- The node `a = 3247` passes its test. -/
theorem periodNodeOk_node3247 : periodNodeOk periodBounds101 3247 = true := by
  cega

/-- The node `a = 3248` passes its test. -/
theorem periodNodeOk_node3248 : periodNodeOk periodBounds101 3248 = true := by
  cega

/-- The node `a = 3249` passes its test. -/
theorem periodNodeOk_node3249 : periodNodeOk periodBounds101 3249 = true := by
  cega

/-- The node `a = 3250` passes its test. -/
theorem periodNodeOk_node3250 : periodNodeOk periodBounds101 3250 = true := by
  cega

/-- The node `a = 3251` passes its test. -/
theorem periodNodeOk_node3251 : periodNodeOk periodBounds101 3251 = true := by
  cega

/-- The node `a = 3252` passes its test. -/
theorem periodNodeOk_node3252 : periodNodeOk periodBounds101 3252 = true := by
  cega

/-- The node `a = 3253` passes its test. -/
theorem periodNodeOk_node3253 : periodNodeOk periodBounds101 3253 = true := by
  cega

/-- The node `a = 3254` passes its test. -/
theorem periodNodeOk_node3254 : periodNodeOk periodBounds101 3254 = true := by
  cega

/-- The node `a = 3255` passes its test. -/
theorem periodNodeOk_node3255 : periodNodeOk periodBounds101 3255 = true := by
  cega

/-- The node `a = 3256` passes its test. -/
theorem periodNodeOk_node3256 : periodNodeOk periodBounds101 3256 = true := by
  cega

/-- The node `a = 3257` passes its test. -/
theorem periodNodeOk_node3257 : periodNodeOk periodBounds101 3257 = true := by
  cega

/-- The node `a = 3258` passes its test. -/
theorem periodNodeOk_node3258 : periodNodeOk periodBounds101 3258 = true := by
  cega

/-- The node `a = 3259` passes its test. -/
theorem periodNodeOk_node3259 : periodNodeOk periodBounds101 3259 = true := by
  cega

/-- The node `a = 3260` passes its test. -/
theorem periodNodeOk_node3260 : periodNodeOk periodBounds101 3260 = true := by
  cega

/-- The node `a = 3261` passes its test. -/
theorem periodNodeOk_node3261 : periodNodeOk periodBounds101 3261 = true := by
  cega

/-- The node `a = 3262` passes its test. -/
theorem periodNodeOk_node3262 : periodNodeOk periodBounds101 3262 = true := by
  cega

/-- The node `a = 3263` passes its test. -/
theorem periodNodeOk_node3263 : periodNodeOk periodBounds101 3263 = true := by
  cega

/-- The nodes `3232 ≤ a ≤ 3263` pass their tests. -/
theorem periodNodeOk_block101 (a : ℕ) (h₁ : 3232 ≤ a) (h₂ : a < 3264) :
    periodNodeOk periodBounds101 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3232, periodNodeOk_node3233, periodNodeOk_node3234, periodNodeOk_node3235,
    periodNodeOk_node3236, periodNodeOk_node3237, periodNodeOk_node3238, periodNodeOk_node3239,
    periodNodeOk_node3240, periodNodeOk_node3241, periodNodeOk_node3242, periodNodeOk_node3243,
    periodNodeOk_node3244, periodNodeOk_node3245, periodNodeOk_node3246, periodNodeOk_node3247,
    periodNodeOk_node3248, periodNodeOk_node3249, periodNodeOk_node3250, periodNodeOk_node3251,
    periodNodeOk_node3252, periodNodeOk_node3253, periodNodeOk_node3254, periodNodeOk_node3255,
    periodNodeOk_node3256, periodNodeOk_node3257, periodNodeOk_node3258, periodNodeOk_node3259,
    periodNodeOk_node3260, periodNodeOk_node3261, periodNodeOk_node3262, periodNodeOk_node3263]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
