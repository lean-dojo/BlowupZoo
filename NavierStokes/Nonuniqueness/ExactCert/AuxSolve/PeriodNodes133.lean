/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes121
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4256 to 4287 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4256 ≤ a ≤ 4287`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `121` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds133`: the stored words of the 32 nodes.
* `periodNodeOk_node4256` to `periodNodeOk_node4287`: one node each.
* `periodNodeOk_block133`: the 32 nodes together.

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

/-- The stored words of the nodes `4256` to `4287`: four words of 64 bits a node, a node a line. -/
def periodBounds133 : List ℕ := [
  0x002424bc22f53baf, 0x002424bc2301cf47, 0x0000000827fad432, 0x00000000553267fe,
  0x00241bb6e1b0dd5f, 0x00241bb6e1bd70f7, 0x000000083faf5f80, 0x0000000055a5baf3,
  0x002412510ae5712f, 0x002412510af204c7, 0x00000008576e6d81, 0x00000000561727de,
  0x00240884884b02d0, 0x0024088488579668, 0x000000086f369304, 0x0000000056868f9c,
  0x0023fe4a349cdd9c, 0x0023fe4a34a97135, 0x000000088706a216, 0x0000000056f3e38f,
  0x0023f39a1b455c2a, 0x0023f39a1b51efc2, 0x000000089eddbbf7, 0x00000000575f26b7,
  0x0023e86bec57ac95, 0x0023e86bec64402d, 0x00000008b6bb51d9, 0x0000000057c86aed,
  0x0023dcb78d79e5db, 0x0023dcb78d867973, 0x00000008ce9f145a, 0x00000000582fcaee,
  0x0023d075a9fa70a3, 0x0023d075aa07043b, 0x00000008e688d582, 0x0000000058956280,
  0x0023c3a023923645, 0x0023c3a0239ec9dd, 0x00000008fe7863bf, 0x0000000058f94687,
  0x0023b6324b2d4b8b, 0x0023b6324b39df23, 0x00000009166d65ce, 0x00000000595b7ea8,
  0x0023a828d5047315, 0x0023a828d51106ad, 0x000000092e673f2d, 0x0000000059bc01e2,
  0x002399818af25f3d, 0x002399818afef2d5, 0x00000009466502ef, 0x000000005a1ab6ca,
  0x00238a3acf44cf7d, 0x00238a3acf516315, 0x000000095e657796, 0x000000005a77774a,
  0x00237a530d1ed5fc, 0x00237a530d2b6994, 0x0000000976672b0e, 0x000000005ad21725,
  0x002369c8370c26e5, 0x002369c83718ba7d, 0x000000098e689282, 0x000000005b2a6bc5,
  0x00235897703d846e, 0x00235897704a1806, 0x00000009a6682f20, 0x000000005b8053a4,
  0x002346bcf2d24bd7, 0x002346bcf2dedf6f, 0x00000009be64b00d, 0x000000005bd3bbb4,
  0x00233434386e8fc7, 0x00233434387b235f, 0x00000009d65d0a4d, 0x000000005c24a18c,
  0x002320f85cef2dcf, 0x002320f85cfbc167, 0x00000009ee5081ad, 0x000000005c7311f7,
  0x00230d04a77ec175, 0x00230d04a78b550d, 0x0000000a063ea0fa, 0x000000005cbf242c,
  0x0022f8551e4d78f0, 0x0022f8551e5a0c88, 0x0000000a1e27234d, 0x000000005d08f2d7,
  0x0022e2e7063816eb, 0x0022e2e70644aa83, 0x0000000a3609d36f, 0x000000005d50947a,
  0x0022ccb932e516f3, 0x0022ccb932f1aa8b, 0x0000000a4de66842, 0x000000005d9614d8,
  0x0022b5cc1567f32d, 0x0022b5cc157486c5, 0x0000000a65bc65c8, 0x000000005dd970bd,
  0x00229e2185b894fc, 0x00229e2185c52894, 0x0000000a7d8b093a, 0x000000005e1a951a,
  0x002285bc52effd98, 0x002285bc52fc9130, 0x0000000a95514465, 0x000000005e59618e,
  0x00226c9fb3339473, 0x00226c9fb340280b, 0x0000000aad0dc936, 0x000000005e95add3,
  0x002252ceb3347b5d, 0x002252ceb3410ef5, 0x0000000ac4bf22e6, 0x000000005ecf50da,
  0x0022384bc4bedf9c, 0x0022384bc4cb7334, 0x0000000adc63d779, 0x000000005f062818,
  0x00221d1884bd4a69, 0x00221d1884c9de01, 0x0000000af3fa8a62, 0x000000005f3a1d55,
  0x00220135c56da6b9, 0x00220135c57a3a51, 0x0000000b0b821903, 0x000000005f6b29cb]

/-- The node `a = 4256` passes its test. -/
theorem periodNodeOk_node4256 : periodNodeOk periodBounds133 4256 = true := by
  cega

/-- The node `a = 4257` passes its test. -/
theorem periodNodeOk_node4257 : periodNodeOk periodBounds133 4257 = true := by
  cega

/-- The node `a = 4258` passes its test. -/
theorem periodNodeOk_node4258 : periodNodeOk periodBounds133 4258 = true := by
  cega

/-- The node `a = 4259` passes its test. -/
theorem periodNodeOk_node4259 : periodNodeOk periodBounds133 4259 = true := by
  cega

/-- The node `a = 4260` passes its test. -/
theorem periodNodeOk_node4260 : periodNodeOk periodBounds133 4260 = true := by
  cega

/-- The node `a = 4261` passes its test. -/
theorem periodNodeOk_node4261 : periodNodeOk periodBounds133 4261 = true := by
  cega

/-- The node `a = 4262` passes its test. -/
theorem periodNodeOk_node4262 : periodNodeOk periodBounds133 4262 = true := by
  cega

/-- The node `a = 4263` passes its test. -/
theorem periodNodeOk_node4263 : periodNodeOk periodBounds133 4263 = true := by
  cega

/-- The node `a = 4264` passes its test. -/
theorem periodNodeOk_node4264 : periodNodeOk periodBounds133 4264 = true := by
  cega

/-- The node `a = 4265` passes its test. -/
theorem periodNodeOk_node4265 : periodNodeOk periodBounds133 4265 = true := by
  cega

/-- The node `a = 4266` passes its test. -/
theorem periodNodeOk_node4266 : periodNodeOk periodBounds133 4266 = true := by
  cega

/-- The node `a = 4267` passes its test. -/
theorem periodNodeOk_node4267 : periodNodeOk periodBounds133 4267 = true := by
  cega

/-- The node `a = 4268` passes its test. -/
theorem periodNodeOk_node4268 : periodNodeOk periodBounds133 4268 = true := by
  cega

/-- The node `a = 4269` passes its test. -/
theorem periodNodeOk_node4269 : periodNodeOk periodBounds133 4269 = true := by
  cega

/-- The node `a = 4270` passes its test. -/
theorem periodNodeOk_node4270 : periodNodeOk periodBounds133 4270 = true := by
  cega

/-- The node `a = 4271` passes its test. -/
theorem periodNodeOk_node4271 : periodNodeOk periodBounds133 4271 = true := by
  cega

/-- The node `a = 4272` passes its test. -/
theorem periodNodeOk_node4272 : periodNodeOk periodBounds133 4272 = true := by
  cega

/-- The node `a = 4273` passes its test. -/
theorem periodNodeOk_node4273 : periodNodeOk periodBounds133 4273 = true := by
  cega

/-- The node `a = 4274` passes its test. -/
theorem periodNodeOk_node4274 : periodNodeOk periodBounds133 4274 = true := by
  cega

/-- The node `a = 4275` passes its test. -/
theorem periodNodeOk_node4275 : periodNodeOk periodBounds133 4275 = true := by
  cega

/-- The node `a = 4276` passes its test. -/
theorem periodNodeOk_node4276 : periodNodeOk periodBounds133 4276 = true := by
  cega

/-- The node `a = 4277` passes its test. -/
theorem periodNodeOk_node4277 : periodNodeOk periodBounds133 4277 = true := by
  cega

/-- The node `a = 4278` passes its test. -/
theorem periodNodeOk_node4278 : periodNodeOk periodBounds133 4278 = true := by
  cega

/-- The node `a = 4279` passes its test. -/
theorem periodNodeOk_node4279 : periodNodeOk periodBounds133 4279 = true := by
  cega

/-- The node `a = 4280` passes its test. -/
theorem periodNodeOk_node4280 : periodNodeOk periodBounds133 4280 = true := by
  cega

/-- The node `a = 4281` passes its test. -/
theorem periodNodeOk_node4281 : periodNodeOk periodBounds133 4281 = true := by
  cega

/-- The node `a = 4282` passes its test. -/
theorem periodNodeOk_node4282 : periodNodeOk periodBounds133 4282 = true := by
  cega

/-- The node `a = 4283` passes its test. -/
theorem periodNodeOk_node4283 : periodNodeOk periodBounds133 4283 = true := by
  cega

/-- The node `a = 4284` passes its test. -/
theorem periodNodeOk_node4284 : periodNodeOk periodBounds133 4284 = true := by
  cega

/-- The node `a = 4285` passes its test. -/
theorem periodNodeOk_node4285 : periodNodeOk periodBounds133 4285 = true := by
  cega

/-- The node `a = 4286` passes its test. -/
theorem periodNodeOk_node4286 : periodNodeOk periodBounds133 4286 = true := by
  cega

/-- The node `a = 4287` passes its test. -/
theorem periodNodeOk_node4287 : periodNodeOk periodBounds133 4287 = true := by
  cega

/-- The nodes `4256 ≤ a ≤ 4287` pass their tests. -/
theorem periodNodeOk_block133 (a : ℕ) (h₁ : 4256 ≤ a) (h₂ : a < 4288) :
    periodNodeOk periodBounds133 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4256, periodNodeOk_node4257, periodNodeOk_node4258, periodNodeOk_node4259,
    periodNodeOk_node4260, periodNodeOk_node4261, periodNodeOk_node4262, periodNodeOk_node4263,
    periodNodeOk_node4264, periodNodeOk_node4265, periodNodeOk_node4266, periodNodeOk_node4267,
    periodNodeOk_node4268, periodNodeOk_node4269, periodNodeOk_node4270, periodNodeOk_node4271,
    periodNodeOk_node4272, periodNodeOk_node4273, periodNodeOk_node4274, periodNodeOk_node4275,
    periodNodeOk_node4276, periodNodeOk_node4277, periodNodeOk_node4278, periodNodeOk_node4279,
    periodNodeOk_node4280, periodNodeOk_node4281, periodNodeOk_node4282, periodNodeOk_node4283,
    periodNodeOk_node4284, periodNodeOk_node4285, periodNodeOk_node4286, periodNodeOk_node4287]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
