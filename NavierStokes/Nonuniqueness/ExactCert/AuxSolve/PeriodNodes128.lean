/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes116
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4096 to 4127 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4096 ≤ a ≤ 4127`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `116` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds128`: the stored words of the 32 nodes.
* `periodNodeOk_node4096` to `periodNodeOk_node4127`: one node each.
* `periodNodeOk_block128`: the 32 nodes together.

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

/-- The stored words of the nodes `4096` to `4127`: four words of 64 bits a node, a node a line. -/
def periodBounds128 : List ℕ := [
  0x0036b2469154965f, 0x0036b246916129f7, 0x0000000027754e42, 0x0000000006de19c9,
  0x003683dfb909969a, 0x003683dfb9162a32, 0x000000002970938d, 0x000000000718e8bc,
  0x003652718066238d, 0x003652718072b725, 0x000000002b7ce9bc, 0x0000000007547256,
  0x00361e410c52e29e, 0x00361e410c5f7636, 0x000000002d99f5f5, 0x00000000079073dd,
  0x0035e79d10630907, 0x0035e79d106f9c9f, 0x000000002fc7d02f, 0x0000000007ccd3ac,
  0x0035aee13951f96d, 0x0035aee1395e8d05, 0x0000000032071677, 0x000000000809a6ef,
  0x00357475f3a3c1ee, 0x00357475f3b05586, 0x000000003458e29f, 0x0000000008472cbe,
  0x003538cc852a5d38, 0x003538cc8536f0d0, 0x0000000036bea4c6, 0x000000000885bfd9,
  0x0034fc584cdfbac4, 0x0034fc584cec4e5c, 0x000000003939eb3e, 0x0000000008c5c2a1,
  0x0034bf86a28840b0, 0x0034bf86a294d448, 0x000000003bcc2437, 0x00000000090789cd,
  0x003482b71ce7c1bb, 0x003482b71cf45553, 0x000000003e7666d7, 0x00000000094b4a9a,
  0x00344635eedcadfd, 0x00344635eee94195, 0x0000000041394f75, 0x0000000009910ff5,
  0x00340a3999c11f68, 0x00340a3999cdb300, 0x000000004414f6a2, 0x0000000009d8b8d4,
  0x0033cee47cdd0ba1, 0x0033cee47ce99f39, 0x00000000470904ee, 0x000000000a21ffe7,
  0x00339449f11b4f2e, 0x00339449f127e2c6, 0x000000004a14df45, 0x000000000a6c8b12,
  0x00335a75d1b75aeb, 0x00335a75d1c3ee83, 0x000000004d37e24e, 0x000000000ab7ff61,
  0x00332174be0cec54, 0x00332174be197fec, 0x0000000050719fd2, 0x000000000b041533,
  0x0032e95b2e11640f, 0x0032e95b2e1df7a7, 0x0000000053c21098, 0x000000000b50a7fc,
  0x0032b249b4719514, 0x0032b249b47e28ac, 0x000000005729af88, 0x000000000b9dbe1f,
  0x00327c6d71f9689b, 0x00327c6d7205fc33, 0x000000005aa9781b, 0x000000000beb8702,
  0x003247fca3946ada, 0x003247fca3a0fe72, 0x000000005e42c896, 0x000000000c3a5015,
  0x003215301c51f07b, 0x003215301c5e8413, 0x0000000061f72ec9, 0x000000000c8a7366,
  0x0031e43b2f0010af, 0x0031e43b2f0ca447, 0x0000000065c82acc, 0x000000000cdc43e3,
  0x0031b543e074bb0f, 0x0031b543e0814ea7, 0x0000000069b6f506, 0x000000000d2ffb99,
  0x0031885d26880e0d, 0x0031885d2694a1a5, 0x000000006dc45403, 0x000000000d85afa0,
  0x00315d8481712b94, 0x00315d84817dbf2c, 0x0000000071f08b13, 0x000000000ddd4c1d,
  0x003134a3809553a6, 0x003134a380a1e73e, 0x00000000763b654a, 0x000000000e3698fe,
  0x00310d94e7893309, 0x00310d94e795c6a1, 0x000000007aa45a92, 0x000000000e91466b,
  0x0030e82c59440acb, 0x0030e82c59509e63, 0x000000007f2ac6c7, 0x000000000eecfe46,
  0x0030c43edbdaf4b0, 0x0030c43edbe78848, 0x0000000083ce26d2, 0x000000000f4976f3,
  0x0030a1aa52f45401, 0x0030a1aa5300e799, 0x00000000888e4e66, 0x000000000fa68347,
  0x0030805a4ad2b87f, 0x0030805a4adf4c17, 0x000000008d6b8a6d, 0x0000000010041bfd]

/-- The node `a = 4096` passes its test. -/
theorem periodNodeOk_node4096 : periodNodeOk periodBounds128 4096 = true := by
  cega

/-- The node `a = 4097` passes its test. -/
theorem periodNodeOk_node4097 : periodNodeOk periodBounds128 4097 = true := by
  cega

/-- The node `a = 4098` passes its test. -/
theorem periodNodeOk_node4098 : periodNodeOk periodBounds128 4098 = true := by
  cega

/-- The node `a = 4099` passes its test. -/
theorem periodNodeOk_node4099 : periodNodeOk periodBounds128 4099 = true := by
  cega

/-- The node `a = 4100` passes its test. -/
theorem periodNodeOk_node4100 : periodNodeOk periodBounds128 4100 = true := by
  cega

/-- The node `a = 4101` passes its test. -/
theorem periodNodeOk_node4101 : periodNodeOk periodBounds128 4101 = true := by
  cega

/-- The node `a = 4102` passes its test. -/
theorem periodNodeOk_node4102 : periodNodeOk periodBounds128 4102 = true := by
  cega

/-- The node `a = 4103` passes its test. -/
theorem periodNodeOk_node4103 : periodNodeOk periodBounds128 4103 = true := by
  cega

/-- The node `a = 4104` passes its test. -/
theorem periodNodeOk_node4104 : periodNodeOk periodBounds128 4104 = true := by
  cega

/-- The node `a = 4105` passes its test. -/
theorem periodNodeOk_node4105 : periodNodeOk periodBounds128 4105 = true := by
  cega

/-- The node `a = 4106` passes its test. -/
theorem periodNodeOk_node4106 : periodNodeOk periodBounds128 4106 = true := by
  cega

/-- The node `a = 4107` passes its test. -/
theorem periodNodeOk_node4107 : periodNodeOk periodBounds128 4107 = true := by
  cega

/-- The node `a = 4108` passes its test. -/
theorem periodNodeOk_node4108 : periodNodeOk periodBounds128 4108 = true := by
  cega

/-- The node `a = 4109` passes its test. -/
theorem periodNodeOk_node4109 : periodNodeOk periodBounds128 4109 = true := by
  cega

/-- The node `a = 4110` passes its test. -/
theorem periodNodeOk_node4110 : periodNodeOk periodBounds128 4110 = true := by
  cega

/-- The node `a = 4111` passes its test. -/
theorem periodNodeOk_node4111 : periodNodeOk periodBounds128 4111 = true := by
  cega

/-- The node `a = 4112` passes its test. -/
theorem periodNodeOk_node4112 : periodNodeOk periodBounds128 4112 = true := by
  cega

/-- The node `a = 4113` passes its test. -/
theorem periodNodeOk_node4113 : periodNodeOk periodBounds128 4113 = true := by
  cega

/-- The node `a = 4114` passes its test. -/
theorem periodNodeOk_node4114 : periodNodeOk periodBounds128 4114 = true := by
  cega

/-- The node `a = 4115` passes its test. -/
theorem periodNodeOk_node4115 : periodNodeOk periodBounds128 4115 = true := by
  cega

/-- The node `a = 4116` passes its test. -/
theorem periodNodeOk_node4116 : periodNodeOk periodBounds128 4116 = true := by
  cega

/-- The node `a = 4117` passes its test. -/
theorem periodNodeOk_node4117 : periodNodeOk periodBounds128 4117 = true := by
  cega

/-- The node `a = 4118` passes its test. -/
theorem periodNodeOk_node4118 : periodNodeOk periodBounds128 4118 = true := by
  cega

/-- The node `a = 4119` passes its test. -/
theorem periodNodeOk_node4119 : periodNodeOk periodBounds128 4119 = true := by
  cega

/-- The node `a = 4120` passes its test. -/
theorem periodNodeOk_node4120 : periodNodeOk periodBounds128 4120 = true := by
  cega

/-- The node `a = 4121` passes its test. -/
theorem periodNodeOk_node4121 : periodNodeOk periodBounds128 4121 = true := by
  cega

/-- The node `a = 4122` passes its test. -/
theorem periodNodeOk_node4122 : periodNodeOk periodBounds128 4122 = true := by
  cega

/-- The node `a = 4123` passes its test. -/
theorem periodNodeOk_node4123 : periodNodeOk periodBounds128 4123 = true := by
  cega

/-- The node `a = 4124` passes its test. -/
theorem periodNodeOk_node4124 : periodNodeOk periodBounds128 4124 = true := by
  cega

/-- The node `a = 4125` passes its test. -/
theorem periodNodeOk_node4125 : periodNodeOk periodBounds128 4125 = true := by
  cega

/-- The node `a = 4126` passes its test. -/
theorem periodNodeOk_node4126 : periodNodeOk periodBounds128 4126 = true := by
  cega

/-- The node `a = 4127` passes its test. -/
theorem periodNodeOk_node4127 : periodNodeOk periodBounds128 4127 = true := by
  cega

/-- The nodes `4096 ≤ a ≤ 4127` pass their tests. -/
theorem periodNodeOk_block128 (a : ℕ) (h₁ : 4096 ≤ a) (h₂ : a < 4128) :
    periodNodeOk periodBounds128 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4096, periodNodeOk_node4097, periodNodeOk_node4098, periodNodeOk_node4099,
    periodNodeOk_node4100, periodNodeOk_node4101, periodNodeOk_node4102, periodNodeOk_node4103,
    periodNodeOk_node4104, periodNodeOk_node4105, periodNodeOk_node4106, periodNodeOk_node4107,
    periodNodeOk_node4108, periodNodeOk_node4109, periodNodeOk_node4110, periodNodeOk_node4111,
    periodNodeOk_node4112, periodNodeOk_node4113, periodNodeOk_node4114, periodNodeOk_node4115,
    periodNodeOk_node4116, periodNodeOk_node4117, periodNodeOk_node4118, periodNodeOk_node4119,
    periodNodeOk_node4120, periodNodeOk_node4121, periodNodeOk_node4122, periodNodeOk_node4123,
    periodNodeOk_node4124, periodNodeOk_node4125, periodNodeOk_node4126, periodNodeOk_node4127]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
