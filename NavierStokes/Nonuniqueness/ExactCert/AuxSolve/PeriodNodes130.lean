/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes118
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4160 to 4191 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4160 ≤ a ≤ 4191`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `118` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds130`: the stored words of the 32 nodes.
* `periodNodeOk_node4160` to `periodNodeOk_node4191`: one node each.
* `periodNodeOk_block130`: the 32 nodes together.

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

/-- The stored words of the nodes `4160` to `4191`: four words of 64 bits a node, a node a line. -/
def periodBounds130 : List ℕ := [
  0x002d2e2068f7d8a2, 0x002d2e2069046c3a, 0x000000017d591422, 0x000000001eb7b316,
  0x002d0bd14edc6923, 0x002d0bd14ee8fcbb, 0x00000001874fc0d4, 0x000000001f3d0f8d,
  0x002ce8adcd73b7c8, 0x002ce8adcd804b60, 0x000000019173992d, 0x000000001fc3b00b,
  0x002cc4a4ce2bcd09, 0x002cc4a4ce3860a1, 0x000000019bc3ef00, 0x00000000204b53ee,
  0x002c9fa6ef973250, 0x002c9fa6efa3c5e8, 0x00000001a63ff881, 0x0000000020d3b6c9,
  0x002c79ab729759d5, 0x002c79ab72a3ed6d, 0x00000001b0e707d0, 0x00000000215c9e80,
  0x002c52b3ccde772d, 0x002c52b3cceb0ac5, 0x00000001bbb8bb9c, 0x0000000021e5e706,
  0x002c2acd1dff8f0b, 0x002c2acd1e0c22a3, 0x00000001c6b51e4a, 0x00000000226f891a,
  0x002c020f44f93c96, 0x002c020f4505d02e, 0x00000001d1dcace4, 0x0000000022f99a9e,
  0x002bd899dfe7d88c, 0x002bd899dff46c24, 0x00000001dd304480, 0x0000000023844875,
  0x002bae8ff44b8ce7, 0x002bae8ff458207f, 0x00000001e8b0fa47, 0x00000000240fcb76,
  0x002b841341235916, 0x002b8413412fecae, 0x00000001f45fe71a, 0x00000000249c5aef,
  0x002b5940408414d3, 0x002b59404090a86b, 0x00000002003df22d, 0x00000000252a1fc2,
  0x002b2e2ba836a5f8, 0x002b2e2ba8433990, 0x000000020c4ba62a, 0x0000000025b92ad3,
  0x002b02e1d9566b06, 0x002b02e1d962fe9e, 0x00000002188919f5, 0x00000000264970bb,
  0x002ad7683dcec154, 0x002ad7683ddb54ec, 0x0000000224f5f201, 0x0000000026dacb94,
  0x002aabc02899454c, 0x002aabc028a5d8e4, 0x00000002319179c0, 0x00000000276d026d,
  0x002a7fea7fbdbe58, 0x002a7fea7fca51f0, 0x000000023e5acf97, 0x0000000027ffd4c3,
  0x002a53eb53f99d16, 0x002a53eb540630ae, 0x000000024b5119c9, 0x000000002893078b,
  0x002a27cc97ed9bb4, 0x002a27cc97fa2f4c, 0x000000025873b8bb, 0x00000000292670eb,
  0x0029fb9f64034b36, 0x0029fb9f640fdece, 0x0000000265c26ba9, 0x0000000029ba0019,
  0x0029cf7b8ece818e, 0x0029cf7b8edb1526, 0x00000002733d5fdb, 0x000000002a4dbf96,
  0x0029a37dc56a1df9, 0x0029a37dc576b191, 0x0000000280e5272b, 0x000000002ae1d15b,
  0x002977c4a3b4d787, 0x002977c4a3c16b1f, 0x000000028eba981f, 0x000000002b7665f6,
  0x00294c6d7d96884c, 0x00294c6d7da31be4, 0x000000029cbe9ebd, 0x000000002c0bb091,
  0x002921918f41d084, 0x002921918f4e641c, 0x00000002aaf2086b, 0x000000002ca1daa1,
  0x0028f74425b47dce, 0x0028f74425c11166, 0x00000002b9555620, 0x000000002d38f9e5,
  0x0028cd920f5aa0b3, 0x0028cd920f67344b, 0x00000002c7e89ebf, 0x000000002dd10abb,
  0x0028a482583107f4, 0x0028a482583d9b8c, 0x00000002d6ab87d2, 0x000000002e69efff,
  0x00287c180e35a6f5, 0x00287c180e423a8d, 0x00000002e59d5615, 0x000000002f03785a,
  0x0028545497e05979, 0x0028545497eced11, 0x00000002f4bd122b, 0x000000002f9d67db,
  0x00282d3a0f586db8, 0x00282d3a0f650150, 0x000000030409b96b, 0x00000000303783cc]

/-- The node `a = 4160` passes its test. -/
theorem periodNodeOk_node4160 : periodNodeOk periodBounds130 4160 = true := by
  cega

/-- The node `a = 4161` passes its test. -/
theorem periodNodeOk_node4161 : periodNodeOk periodBounds130 4161 = true := by
  cega

/-- The node `a = 4162` passes its test. -/
theorem periodNodeOk_node4162 : periodNodeOk periodBounds130 4162 = true := by
  cega

/-- The node `a = 4163` passes its test. -/
theorem periodNodeOk_node4163 : periodNodeOk periodBounds130 4163 = true := by
  cega

/-- The node `a = 4164` passes its test. -/
theorem periodNodeOk_node4164 : periodNodeOk periodBounds130 4164 = true := by
  cega

/-- The node `a = 4165` passes its test. -/
theorem periodNodeOk_node4165 : periodNodeOk periodBounds130 4165 = true := by
  cega

/-- The node `a = 4166` passes its test. -/
theorem periodNodeOk_node4166 : periodNodeOk periodBounds130 4166 = true := by
  cega

/-- The node `a = 4167` passes its test. -/
theorem periodNodeOk_node4167 : periodNodeOk periodBounds130 4167 = true := by
  cega

/-- The node `a = 4168` passes its test. -/
theorem periodNodeOk_node4168 : periodNodeOk periodBounds130 4168 = true := by
  cega

/-- The node `a = 4169` passes its test. -/
theorem periodNodeOk_node4169 : periodNodeOk periodBounds130 4169 = true := by
  cega

/-- The node `a = 4170` passes its test. -/
theorem periodNodeOk_node4170 : periodNodeOk periodBounds130 4170 = true := by
  cega

/-- The node `a = 4171` passes its test. -/
theorem periodNodeOk_node4171 : periodNodeOk periodBounds130 4171 = true := by
  cega

/-- The node `a = 4172` passes its test. -/
theorem periodNodeOk_node4172 : periodNodeOk periodBounds130 4172 = true := by
  cega

/-- The node `a = 4173` passes its test. -/
theorem periodNodeOk_node4173 : periodNodeOk periodBounds130 4173 = true := by
  cega

/-- The node `a = 4174` passes its test. -/
theorem periodNodeOk_node4174 : periodNodeOk periodBounds130 4174 = true := by
  cega

/-- The node `a = 4175` passes its test. -/
theorem periodNodeOk_node4175 : periodNodeOk periodBounds130 4175 = true := by
  cega

/-- The node `a = 4176` passes its test. -/
theorem periodNodeOk_node4176 : periodNodeOk periodBounds130 4176 = true := by
  cega

/-- The node `a = 4177` passes its test. -/
theorem periodNodeOk_node4177 : periodNodeOk periodBounds130 4177 = true := by
  cega

/-- The node `a = 4178` passes its test. -/
theorem periodNodeOk_node4178 : periodNodeOk periodBounds130 4178 = true := by
  cega

/-- The node `a = 4179` passes its test. -/
theorem periodNodeOk_node4179 : periodNodeOk periodBounds130 4179 = true := by
  cega

/-- The node `a = 4180` passes its test. -/
theorem periodNodeOk_node4180 : periodNodeOk periodBounds130 4180 = true := by
  cega

/-- The node `a = 4181` passes its test. -/
theorem periodNodeOk_node4181 : periodNodeOk periodBounds130 4181 = true := by
  cega

/-- The node `a = 4182` passes its test. -/
theorem periodNodeOk_node4182 : periodNodeOk periodBounds130 4182 = true := by
  cega

/-- The node `a = 4183` passes its test. -/
theorem periodNodeOk_node4183 : periodNodeOk periodBounds130 4183 = true := by
  cega

/-- The node `a = 4184` passes its test. -/
theorem periodNodeOk_node4184 : periodNodeOk periodBounds130 4184 = true := by
  cega

/-- The node `a = 4185` passes its test. -/
theorem periodNodeOk_node4185 : periodNodeOk periodBounds130 4185 = true := by
  cega

/-- The node `a = 4186` passes its test. -/
theorem periodNodeOk_node4186 : periodNodeOk periodBounds130 4186 = true := by
  cega

/-- The node `a = 4187` passes its test. -/
theorem periodNodeOk_node4187 : periodNodeOk periodBounds130 4187 = true := by
  cega

/-- The node `a = 4188` passes its test. -/
theorem periodNodeOk_node4188 : periodNodeOk periodBounds130 4188 = true := by
  cega

/-- The node `a = 4189` passes its test. -/
theorem periodNodeOk_node4189 : periodNodeOk periodBounds130 4189 = true := by
  cega

/-- The node `a = 4190` passes its test. -/
theorem periodNodeOk_node4190 : periodNodeOk periodBounds130 4190 = true := by
  cega

/-- The node `a = 4191` passes its test. -/
theorem periodNodeOk_node4191 : periodNodeOk periodBounds130 4191 = true := by
  cega

/-- The nodes `4160 ≤ a ≤ 4191` pass their tests. -/
theorem periodNodeOk_block130 (a : ℕ) (h₁ : 4160 ≤ a) (h₂ : a < 4192) :
    periodNodeOk periodBounds130 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4160, periodNodeOk_node4161, periodNodeOk_node4162, periodNodeOk_node4163,
    periodNodeOk_node4164, periodNodeOk_node4165, periodNodeOk_node4166, periodNodeOk_node4167,
    periodNodeOk_node4168, periodNodeOk_node4169, periodNodeOk_node4170, periodNodeOk_node4171,
    periodNodeOk_node4172, periodNodeOk_node4173, periodNodeOk_node4174, periodNodeOk_node4175,
    periodNodeOk_node4176, periodNodeOk_node4177, periodNodeOk_node4178, periodNodeOk_node4179,
    periodNodeOk_node4180, periodNodeOk_node4181, periodNodeOk_node4182, periodNodeOk_node4183,
    periodNodeOk_node4184, periodNodeOk_node4185, periodNodeOk_node4186, periodNodeOk_node4187,
    periodNodeOk_node4188, periodNodeOk_node4189, periodNodeOk_node4190, periodNodeOk_node4191]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
