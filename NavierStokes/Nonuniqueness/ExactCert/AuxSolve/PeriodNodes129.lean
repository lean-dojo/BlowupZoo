/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes117
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4128 to 4159 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4128 ≤ a ≤ 4159`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `117` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds129`: the stored words of the 32 nodes.
* `periodNodeOk_node4128` to `periodNodeOk_node4159`: one node each.
* `periodNodeOk_block129`: the 32 nodes together.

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

/-- The stored words of the nodes `4128` to `4159`: four words of 64 bits a node, a node a line. -/
def periodBounds129 : List ℕ := [
  0x003060490dd68301, 0x003060490de31699, 0x000000009266a8a3, 0x00000000106260ae,
  0x0030417cdbf90f43, 0x0030417cdc05a2db, 0x000000009780e2c7, 0x0000000010c19013,
  0x00302401ffbbb756, 0x00302401ffc84aee, 0x000000009cbbb231, 0x000000001121f99d,
  0x003007e32eef413a, 0x003007e32efbd4d2, 0x00000000a21895a8, 0x000000001183ebb0,
  0x002fed21ffb40d0c, 0x002fed21ffc0a0a4, 0x00000000a798d64f, 0x0000000011e7a284,
  0x002fd3b12b6ccee0, 0x002fd3b12b796278, 0x00000000ad3d584d, 0x00000000124d3b45,
  0x002fbb71eabb6bbe, 0x002fbb71eac7ff56, 0x00000000b3068160, 0x0000000012b4ae0a,
  0x002fa4350262003b, 0x002fa435026e93d3, 0x00000000b8f43aac, 0x00000000131dcfcd,
  0x002f8dbf47ccfbb2, 0x002f8dbf47d98f4a, 0x00000000bf060d4e, 0x0000000013885bd2,
  0x002f77d0a08e4ede, 0x002f77d0a09ae276, 0x00000000c53b538a, 0x0000000013f4027e,
  0x002f622bf3ca3288, 0x002f622bf3d6c620, 0x00000000cb9373c9, 0x0000000014607a7a,
  0x002f4c9e4faefbc5, 0x002f4c9e4fbb8f5d, 0x00000000d20e1899, 0x0000000014cd904e,
  0x002f3703b5e03e8e, 0x002f3703b5ecd226, 0x00000000d8ab5945, 0x00000000153b3111,
  0x002f21488e9defe3, 0x002f21488eaa837b, 0x00000000df6bca38, 0x0000000015a96dba,
  0x002f0b6789e55384, 0x002f0b6789f1e71c, 0x00000000e6507197, 0x0000000016187676,
  0x002ef56486b733da, 0x002ef56486c3c772, 0x00000000ed5aa2da, 0x0000000016888f35,
  0x002edf45c06900af, 0x002edf45c0759447, 0x00000000f48bc974, 0x0000000016fa0017,
  0x002ec90cda8a41d9, 0x002ec90cda96d571, 0x00000000fbe52e5b, 0x00000000176d054e,
  0x002eb2b15d6b9338, 0x002eb2b15d7826d0, 0x000000010367c50d, 0x0000000017e1c1db,
  0x002e9c1dd6cd2e9f, 0x002e9c1dd6d9c237, 0x000000010b140b0b, 0x00000000185837fa,
  0x002e853034d9191c, 0x002e853034e5acb4, 0x0000000112ea0098, 0x0000000018d04896,
  0x002e6dbd38f782bf, 0x002e6dbd39041657, 0x000000011ae93c4d, 0x000000001949b9e0,
  0x002e5596331ed848, 0x002e5596332b6be0, 0x0000000123111517, 0x0000000019c44392,
  0x002e3c8fb8e03ef0, 0x002e3c8fb8ecd288, 0x000000012b60d991, 0x000000001a3f9e33,
  0x002e2287d898dd97, 0x002e2287d8a5712f, 0x0000000133d8088f, 0x000000001abb9219,
  0x002e076a6ce9a059, 0x002e076a6cf633f1, 0x000000013c767e87, 0x000000001b3802c9,
  0x002deb32a76b5dd1, 0x002deb32a777f169, 0x00000001453c8de1, 0x000000001bb4f441,
  0x002dcde9905c60d2, 0x002dcde99068f46a, 0x000000014e2afcf4, 0x000000001c3288fa,
  0x002dafa1eaf84ea1, 0x002dafa1eb04e239, 0x000000015742ea4e, 0x000000001cb0f93d,
  0x002d9072801ea9f2, 0x002d9072802b3d8a, 0x0000000160859d8c, 0x000000001d3085d6,
  0x002d707021969f48, 0x002d707021a332e0, 0x0000000169f44f25, 0x000000001db16930,
  0x002d4fa8b8ba00e0, 0x002d4fa8b8c69478, 0x00000001738ff36b, 0x000000001e33ca1f]

/-- The node `a = 4128` passes its test. -/
theorem periodNodeOk_node4128 : periodNodeOk periodBounds129 4128 = true := by
  cega

/-- The node `a = 4129` passes its test. -/
theorem periodNodeOk_node4129 : periodNodeOk periodBounds129 4129 = true := by
  cega

/-- The node `a = 4130` passes its test. -/
theorem periodNodeOk_node4130 : periodNodeOk periodBounds129 4130 = true := by
  cega

/-- The node `a = 4131` passes its test. -/
theorem periodNodeOk_node4131 : periodNodeOk periodBounds129 4131 = true := by
  cega

/-- The node `a = 4132` passes its test. -/
theorem periodNodeOk_node4132 : periodNodeOk periodBounds129 4132 = true := by
  cega

/-- The node `a = 4133` passes its test. -/
theorem periodNodeOk_node4133 : periodNodeOk periodBounds129 4133 = true := by
  cega

/-- The node `a = 4134` passes its test. -/
theorem periodNodeOk_node4134 : periodNodeOk periodBounds129 4134 = true := by
  cega

/-- The node `a = 4135` passes its test. -/
theorem periodNodeOk_node4135 : periodNodeOk periodBounds129 4135 = true := by
  cega

/-- The node `a = 4136` passes its test. -/
theorem periodNodeOk_node4136 : periodNodeOk periodBounds129 4136 = true := by
  cega

/-- The node `a = 4137` passes its test. -/
theorem periodNodeOk_node4137 : periodNodeOk periodBounds129 4137 = true := by
  cega

/-- The node `a = 4138` passes its test. -/
theorem periodNodeOk_node4138 : periodNodeOk periodBounds129 4138 = true := by
  cega

/-- The node `a = 4139` passes its test. -/
theorem periodNodeOk_node4139 : periodNodeOk periodBounds129 4139 = true := by
  cega

/-- The node `a = 4140` passes its test. -/
theorem periodNodeOk_node4140 : periodNodeOk periodBounds129 4140 = true := by
  cega

/-- The node `a = 4141` passes its test. -/
theorem periodNodeOk_node4141 : periodNodeOk periodBounds129 4141 = true := by
  cega

/-- The node `a = 4142` passes its test. -/
theorem periodNodeOk_node4142 : periodNodeOk periodBounds129 4142 = true := by
  cega

/-- The node `a = 4143` passes its test. -/
theorem periodNodeOk_node4143 : periodNodeOk periodBounds129 4143 = true := by
  cega

/-- The node `a = 4144` passes its test. -/
theorem periodNodeOk_node4144 : periodNodeOk periodBounds129 4144 = true := by
  cega

/-- The node `a = 4145` passes its test. -/
theorem periodNodeOk_node4145 : periodNodeOk periodBounds129 4145 = true := by
  cega

/-- The node `a = 4146` passes its test. -/
theorem periodNodeOk_node4146 : periodNodeOk periodBounds129 4146 = true := by
  cega

/-- The node `a = 4147` passes its test. -/
theorem periodNodeOk_node4147 : periodNodeOk periodBounds129 4147 = true := by
  cega

/-- The node `a = 4148` passes its test. -/
theorem periodNodeOk_node4148 : periodNodeOk periodBounds129 4148 = true := by
  cega

/-- The node `a = 4149` passes its test. -/
theorem periodNodeOk_node4149 : periodNodeOk periodBounds129 4149 = true := by
  cega

/-- The node `a = 4150` passes its test. -/
theorem periodNodeOk_node4150 : periodNodeOk periodBounds129 4150 = true := by
  cega

/-- The node `a = 4151` passes its test. -/
theorem periodNodeOk_node4151 : periodNodeOk periodBounds129 4151 = true := by
  cega

/-- The node `a = 4152` passes its test. -/
theorem periodNodeOk_node4152 : periodNodeOk periodBounds129 4152 = true := by
  cega

/-- The node `a = 4153` passes its test. -/
theorem periodNodeOk_node4153 : periodNodeOk periodBounds129 4153 = true := by
  cega

/-- The node `a = 4154` passes its test. -/
theorem periodNodeOk_node4154 : periodNodeOk periodBounds129 4154 = true := by
  cega

/-- The node `a = 4155` passes its test. -/
theorem periodNodeOk_node4155 : periodNodeOk periodBounds129 4155 = true := by
  cega

/-- The node `a = 4156` passes its test. -/
theorem periodNodeOk_node4156 : periodNodeOk periodBounds129 4156 = true := by
  cega

/-- The node `a = 4157` passes its test. -/
theorem periodNodeOk_node4157 : periodNodeOk periodBounds129 4157 = true := by
  cega

/-- The node `a = 4158` passes its test. -/
theorem periodNodeOk_node4158 : periodNodeOk periodBounds129 4158 = true := by
  cega

/-- The node `a = 4159` passes its test. -/
theorem periodNodeOk_node4159 : periodNodeOk periodBounds129 4159 = true := by
  cega

/-- The nodes `4128 ≤ a ≤ 4159` pass their tests. -/
theorem periodNodeOk_block129 (a : ℕ) (h₁ : 4128 ≤ a) (h₂ : a < 4160) :
    periodNodeOk periodBounds129 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4128, periodNodeOk_node4129, periodNodeOk_node4130, periodNodeOk_node4131,
    periodNodeOk_node4132, periodNodeOk_node4133, periodNodeOk_node4134, periodNodeOk_node4135,
    periodNodeOk_node4136, periodNodeOk_node4137, periodNodeOk_node4138, periodNodeOk_node4139,
    periodNodeOk_node4140, periodNodeOk_node4141, periodNodeOk_node4142, periodNodeOk_node4143,
    periodNodeOk_node4144, periodNodeOk_node4145, periodNodeOk_node4146, periodNodeOk_node4147,
    periodNodeOk_node4148, periodNodeOk_node4149, periodNodeOk_node4150, periodNodeOk_node4151,
    periodNodeOk_node4152, periodNodeOk_node4153, periodNodeOk_node4154, periodNodeOk_node4155,
    periodNodeOk_node4156, periodNodeOk_node4157, periodNodeOk_node4158, periodNodeOk_node4159]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
