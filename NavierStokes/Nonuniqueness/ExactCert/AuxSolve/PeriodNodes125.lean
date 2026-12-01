/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes113
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4000 to 4031 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4000 ≤ a ≤ 4031`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `113` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds125`: the stored words of the 32 nodes.
* `periodNodeOk_node4000` to `periodNodeOk_node4031`: one node each.
* `periodNodeOk_block125`: the 32 nodes together.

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

/-- The stored words of the nodes `4000` to `4031`: four words of 64 bits a node, a node a line. -/
def periodBounds125 : List ℕ := [
  0x00086976bf3d81dc, 0x00086976bf4a1574, 0x00000000008387d2, 0x00000000006e7531,
  0x0007742c0aec2cf3, 0x0007742c0af8c08b, 0x000000000079886c, 0x000000000068e619,
  0x00068b1c0f3f8298, 0x00068b1c0f4c1630, 0x000000000070676e, 0x0000000000638b82,
  0x0005aef847d7772f, 0x0005aef847e40ac8, 0x000000000068408e, 0x00000000005e85cb,
  0x0004e06470948dd6, 0x0004e06470a1216e, 0x0000000000612a69, 0x000000000059f241,
  0x00041ff4fd557126, 0x00041ff4fd6204be, 0x00000000005b2330, 0x000000000055dbc8,
  0x00036e2fbf5d7b73, 0x00036e2fbf6a0f0b, 0x00000000005608c3, 0x00000000005233ff,
  0x0002cb8f11a03c8e, 0x0002cb8f11acd026, 0x000000000051a287, 0x00000000004edb25,
  0x000238868ca43cd8, 0x000238868cb0d070, 0x00000000004db987, 0x00000000004bb46f,
  0x0001b587166a2ae5, 0x0001b5871676be7d, 0x00000000004a31ef, 0x000000000048bb5c,
  0x0001430000802171, 0x00014300008cb509, 0x0000000000471676, 0x0000000000460c30,
  0x0000e15c1fa88a0d, 0x0000e15c1fb51da5, 0x0000000000448d5c, 0x000000000043d811,
  0x000090fbd0958623, 0x000090fbd0a219bb, 0x000000000042bbfc, 0x00000000004249ac,
  0x0000522e8aac851a, 0x0000522e8ab918b2, 0x000000000041a943, 0x00000000004169ea,
  0x0000252ee4d52442, 0x0000252ee4e1b7da, 0x0000000000413165, 0x00000000004115ae,
  0x00000a228a2d2a69, 0x00000a228a39be01, 0x000000000041136d, 0x0000000000410c98,
  0x0000011d58376ee6, 0x0000011d5844027e, 0x00000000004111d3, 0x00000000004111d3,
  0x00000a251dfe0589, 0x00000a251e0a9921, 0x0000000000411347, 0x0000000000410c98,
  0x000025334b85a5c6, 0x000025334b92395e, 0x000000000041301a, 0x00000000004115ae,
  0x000052336be7f2f7, 0x000052336bf4868f, 0x000000000041a428, 0x00000000004169ea,
  0x000090ff87fd98fe, 0x000090ff880a2c96, 0x000000000042ad85, 0x00000000004249ac,
  0x0000e15d1bbe757d, 0x0000e15d1bcb0915, 0x0000000000446b6b, 0x000000000043d811,
  0x000142fd22c1e4d2, 0x000142fd22ce786a, 0x000000000046d06c, 0x0000000000460c30,
  0x0001b580014f38be, 0x0001b580015bcc56, 0x000000000049aeb1, 0x000000000048bb5c,
  0x0002387bcea2d331, 0x0002387bceaf66c9, 0x00000000004cd5aa, 0x00000000004bb46f,
  0x0002cb82222f06c4, 0x0002cb82223b9a5c, 0x0000000000502ed0, 0x00000000004edb25,
  0x00036e22cb4667e9, 0x00036e22cb52fb81, 0x000000000053c912, 0x00000000005233ff,
  0x00041fea896f7ab5, 0x00041fea897c0e4d, 0x000000000057cdd9, 0x000000000055dbc8,
  0x0004e05ee3778190, 0x0004e05ee3841528, 0x00000000005c67db, 0x000000000059f241,
  0x0005aef97277b8ae, 0x0005aef972844c46, 0x000000000061ab14, 0x00000000005e85cb,
  0x00068b24cfca8018, 0x00068b24cfd713b0, 0x0000000000678ad6, 0x0000000000638b82,
  0x0007743c235fa7c0, 0x0007743c236c3b58, 0x00000000006de144, 0x000000000068e619]

/-- The node `a = 4000` passes its test. -/
theorem periodNodeOk_node4000 : periodNodeOk periodBounds125 4000 = true := by
  cega

/-- The node `a = 4001` passes its test. -/
theorem periodNodeOk_node4001 : periodNodeOk periodBounds125 4001 = true := by
  cega

/-- The node `a = 4002` passes its test. -/
theorem periodNodeOk_node4002 : periodNodeOk periodBounds125 4002 = true := by
  cega

/-- The node `a = 4003` passes its test. -/
theorem periodNodeOk_node4003 : periodNodeOk periodBounds125 4003 = true := by
  cega

/-- The node `a = 4004` passes its test. -/
theorem periodNodeOk_node4004 : periodNodeOk periodBounds125 4004 = true := by
  cega

/-- The node `a = 4005` passes its test. -/
theorem periodNodeOk_node4005 : periodNodeOk periodBounds125 4005 = true := by
  cega

/-- The node `a = 4006` passes its test. -/
theorem periodNodeOk_node4006 : periodNodeOk periodBounds125 4006 = true := by
  cega

/-- The node `a = 4007` passes its test. -/
theorem periodNodeOk_node4007 : periodNodeOk periodBounds125 4007 = true := by
  cega

/-- The node `a = 4008` passes its test. -/
theorem periodNodeOk_node4008 : periodNodeOk periodBounds125 4008 = true := by
  cega

/-- The node `a = 4009` passes its test. -/
theorem periodNodeOk_node4009 : periodNodeOk periodBounds125 4009 = true := by
  cega

/-- The node `a = 4010` passes its test. -/
theorem periodNodeOk_node4010 : periodNodeOk periodBounds125 4010 = true := by
  cega

/-- The node `a = 4011` passes its test. -/
theorem periodNodeOk_node4011 : periodNodeOk periodBounds125 4011 = true := by
  cega

/-- The node `a = 4012` passes its test. -/
theorem periodNodeOk_node4012 : periodNodeOk periodBounds125 4012 = true := by
  cega

/-- The node `a = 4013` passes its test. -/
theorem periodNodeOk_node4013 : periodNodeOk periodBounds125 4013 = true := by
  cega

/-- The node `a = 4014` passes its test. -/
theorem periodNodeOk_node4014 : periodNodeOk periodBounds125 4014 = true := by
  cega

/-- The node `a = 4015` passes its test. -/
theorem periodNodeOk_node4015 : periodNodeOk periodBounds125 4015 = true := by
  cega

/-- The node `a = 4016` passes its test. -/
theorem periodNodeOk_node4016 : periodNodeOk periodBounds125 4016 = true := by
  cega

/-- The node `a = 4017` passes its test. -/
theorem periodNodeOk_node4017 : periodNodeOk periodBounds125 4017 = true := by
  cega

/-- The node `a = 4018` passes its test. -/
theorem periodNodeOk_node4018 : periodNodeOk periodBounds125 4018 = true := by
  cega

/-- The node `a = 4019` passes its test. -/
theorem periodNodeOk_node4019 : periodNodeOk periodBounds125 4019 = true := by
  cega

/-- The node `a = 4020` passes its test. -/
theorem periodNodeOk_node4020 : periodNodeOk periodBounds125 4020 = true := by
  cega

/-- The node `a = 4021` passes its test. -/
theorem periodNodeOk_node4021 : periodNodeOk periodBounds125 4021 = true := by
  cega

/-- The node `a = 4022` passes its test. -/
theorem periodNodeOk_node4022 : periodNodeOk periodBounds125 4022 = true := by
  cega

/-- The node `a = 4023` passes its test. -/
theorem periodNodeOk_node4023 : periodNodeOk periodBounds125 4023 = true := by
  cega

/-- The node `a = 4024` passes its test. -/
theorem periodNodeOk_node4024 : periodNodeOk periodBounds125 4024 = true := by
  cega

/-- The node `a = 4025` passes its test. -/
theorem periodNodeOk_node4025 : periodNodeOk periodBounds125 4025 = true := by
  cega

/-- The node `a = 4026` passes its test. -/
theorem periodNodeOk_node4026 : periodNodeOk periodBounds125 4026 = true := by
  cega

/-- The node `a = 4027` passes its test. -/
theorem periodNodeOk_node4027 : periodNodeOk periodBounds125 4027 = true := by
  cega

/-- The node `a = 4028` passes its test. -/
theorem periodNodeOk_node4028 : periodNodeOk periodBounds125 4028 = true := by
  cega

/-- The node `a = 4029` passes its test. -/
theorem periodNodeOk_node4029 : periodNodeOk periodBounds125 4029 = true := by
  cega

/-- The node `a = 4030` passes its test. -/
theorem periodNodeOk_node4030 : periodNodeOk periodBounds125 4030 = true := by
  cega

/-- The node `a = 4031` passes its test. -/
theorem periodNodeOk_node4031 : periodNodeOk periodBounds125 4031 = true := by
  cega

/-- The nodes `4000 ≤ a ≤ 4031` pass their tests. -/
theorem periodNodeOk_block125 (a : ℕ) (h₁ : 4000 ≤ a) (h₂ : a < 4032) :
    periodNodeOk periodBounds125 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4000, periodNodeOk_node4001, periodNodeOk_node4002, periodNodeOk_node4003,
    periodNodeOk_node4004, periodNodeOk_node4005, periodNodeOk_node4006, periodNodeOk_node4007,
    periodNodeOk_node4008, periodNodeOk_node4009, periodNodeOk_node4010, periodNodeOk_node4011,
    periodNodeOk_node4012, periodNodeOk_node4013, periodNodeOk_node4014, periodNodeOk_node4015,
    periodNodeOk_node4016, periodNodeOk_node4017, periodNodeOk_node4018, periodNodeOk_node4019,
    periodNodeOk_node4020, periodNodeOk_node4021, periodNodeOk_node4022, periodNodeOk_node4023,
    periodNodeOk_node4024, periodNodeOk_node4025, periodNodeOk_node4026, periodNodeOk_node4027,
    periodNodeOk_node4028, periodNodeOk_node4029, periodNodeOk_node4030, periodNodeOk_node4031]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
