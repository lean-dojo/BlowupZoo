/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes150
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5184 to 5215 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5184 ≤ a ≤ 5215`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `150` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds162`: the stored words of the 32 nodes.
* `periodNodeOk_node5184` to `periodNodeOk_node5215`: one node each.
* `periodNodeOk_block162`: the 32 nodes together.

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

/-- The stored words of the nodes `5184` to `5215`: four words of 64 bits a node, a node a line. -/
def periodBounds162 : List ℕ := [
  0x000007f4ffdc4493, 0x000007f4ffe8d82b, 0x000000693730f996, 0x000000000098275c,
  0x000007cfc6740fb0, 0x000007cfc680a348, 0x0000006634f5ca65, 0x000000000094a01b,
  0x000007ab932b769b, 0x000007ab93380a33, 0x000000634ae982d0, 0x0000000000913f28,
  0x0000078863c792eb, 0x0000078863d42683, 0x0000006078387f97, 0x00000000008e0235,
  0x00000766368139f3, 0x00000766368dcd8b, 0x0000005dbc16bbb2, 0x00000000008ae72b,
  0x00000745095b826d, 0x0000074509681605, 0x0000005b15bf7a41, 0x000000000087ec3e,
  0x00000724d98d3aa2, 0x00000724d999ce3a, 0x00000058847504c7, 0x0000000000850ff8,
  0x00000705a31ea1dc, 0x00000705a32b3574, 0x0000005607807a4f, 0x0000000000825135,
  0x000006e760d2939e, 0x000006e760df2736, 0x000000539e31a96a, 0x00000000007faf0c,
  0x000006ca0c62166a, 0x000006ca0c6eaa02, 0x0000005147deed65, 0x00000000007d28bb,
  0x000006ad9efdb071, 0x000006ad9f0a4409, 0x0000004f03e50730, 0x00000000007abd83,
  0x0000069211f5effd, 0x0000069212028395, 0x0000004cd1a6ec55, 0x0000000000786c92,
  0x000006775f61cc99, 0x000006775f6e6031, 0x0000004ab08d8930, 0x00000000007634ee,
  0x0000065d8299a4f2, 0x0000065d82a6388a, 0x00000048a007770f, 0x0000000000741572,
  0x000006447868a77f, 0x0000064478753b17, 0x000000469f88aa0f, 0x0000000000720cd4,
  0x0000062c3ee8b5cc, 0x0000062c3ef54964, 0x00000044ae8a1cd3, 0x00000000007019b2,
  0x00000614d510bc96, 0x00000614d51d502e, 0x00000042cc8980df, 0x00000000006e3ab0,
  0x000005fe3a0e1556, 0x000005fe3a1aa8ee, 0x00000040f908f9db, 0x00000000006c6e8a,
  0x000005e86c8bec93, 0x000005e86c98802b, 0x0000003f338ee7dd, 0x00000000006ab42c,
  0x000005d36a0ef4d3, 0x000005d36a1b886b, 0x0000003d7ba5c1ea, 0x0000000000690ab9,
  0x000005bf2e87f34b, 0x000005bf2e9486e3, 0x0000003bd0dbfed0, 0x0000000000677191,
  0x000005abb435495f, 0x000005abb441dcf7, 0x0000003a32c407c1, 0x000000000065e841,
  0x00000598f3db7c55, 0x00000598f3e80fed, 0x00000038a0f42e6f, 0x0000000000646e78,
  0x00000586e549694b, 0x00000586e555fce3, 0x000000371b06a03c, 0x00000000006303ed,
  0x00000575800ac064, 0x00000575801753fc, 0x00000035a0995127, 0x000000000061a84a,
  0x00000564bc1fd643, 0x00000564bc2c69db, 0x00000034314ddb73, 0x0000000000605b22,
  0x000005549290bd81, 0x00000554929d5119, 0x00000032ccc953c4, 0x00000000005f1be1,
  0x00000544fdbb7689, 0x00000544fdc80a21, 0x0000003172b41461, 0x00000000005de9d1,
  0x00000535f94ea60f, 0x00000535f95b39a7, 0x0000003022b9844c, 0x00000000005cc427,
  0x0000052781f636bd, 0x000005278202ca55, 0x0000002edc87e017, 0x00000000005baa0c,
  0x0000051994d04d44, 0x0000051994dce0dc, 0x0000002d9fd009fe, 0x00000000005a9ab5,
  0x0000050c2ecbbce0, 0x0000050c2ed85078, 0x0000002c6c45657a, 0x0000000000599572]

/-- The node `a = 5184` passes its test. -/
theorem periodNodeOk_node5184 : periodNodeOk periodBounds162 5184 = true := by
  cega

/-- The node `a = 5185` passes its test. -/
theorem periodNodeOk_node5185 : periodNodeOk periodBounds162 5185 = true := by
  cega

/-- The node `a = 5186` passes its test. -/
theorem periodNodeOk_node5186 : periodNodeOk periodBounds162 5186 = true := by
  cega

/-- The node `a = 5187` passes its test. -/
theorem periodNodeOk_node5187 : periodNodeOk periodBounds162 5187 = true := by
  cega

/-- The node `a = 5188` passes its test. -/
theorem periodNodeOk_node5188 : periodNodeOk periodBounds162 5188 = true := by
  cega

/-- The node `a = 5189` passes its test. -/
theorem periodNodeOk_node5189 : periodNodeOk periodBounds162 5189 = true := by
  cega

/-- The node `a = 5190` passes its test. -/
theorem periodNodeOk_node5190 : periodNodeOk periodBounds162 5190 = true := by
  cega

/-- The node `a = 5191` passes its test. -/
theorem periodNodeOk_node5191 : periodNodeOk periodBounds162 5191 = true := by
  cega

/-- The node `a = 5192` passes its test. -/
theorem periodNodeOk_node5192 : periodNodeOk periodBounds162 5192 = true := by
  cega

/-- The node `a = 5193` passes its test. -/
theorem periodNodeOk_node5193 : periodNodeOk periodBounds162 5193 = true := by
  cega

/-- The node `a = 5194` passes its test. -/
theorem periodNodeOk_node5194 : periodNodeOk periodBounds162 5194 = true := by
  cega

/-- The node `a = 5195` passes its test. -/
theorem periodNodeOk_node5195 : periodNodeOk periodBounds162 5195 = true := by
  cega

/-- The node `a = 5196` passes its test. -/
theorem periodNodeOk_node5196 : periodNodeOk periodBounds162 5196 = true := by
  cega

/-- The node `a = 5197` passes its test. -/
theorem periodNodeOk_node5197 : periodNodeOk periodBounds162 5197 = true := by
  cega

/-- The node `a = 5198` passes its test. -/
theorem periodNodeOk_node5198 : periodNodeOk periodBounds162 5198 = true := by
  cega

/-- The node `a = 5199` passes its test. -/
theorem periodNodeOk_node5199 : periodNodeOk periodBounds162 5199 = true := by
  cega

/-- The node `a = 5200` passes its test. -/
theorem periodNodeOk_node5200 : periodNodeOk periodBounds162 5200 = true := by
  cega

/-- The node `a = 5201` passes its test. -/
theorem periodNodeOk_node5201 : periodNodeOk periodBounds162 5201 = true := by
  cega

/-- The node `a = 5202` passes its test. -/
theorem periodNodeOk_node5202 : periodNodeOk periodBounds162 5202 = true := by
  cega

/-- The node `a = 5203` passes its test. -/
theorem periodNodeOk_node5203 : periodNodeOk periodBounds162 5203 = true := by
  cega

/-- The node `a = 5204` passes its test. -/
theorem periodNodeOk_node5204 : periodNodeOk periodBounds162 5204 = true := by
  cega

/-- The node `a = 5205` passes its test. -/
theorem periodNodeOk_node5205 : periodNodeOk periodBounds162 5205 = true := by
  cega

/-- The node `a = 5206` passes its test. -/
theorem periodNodeOk_node5206 : periodNodeOk periodBounds162 5206 = true := by
  cega

/-- The node `a = 5207` passes its test. -/
theorem periodNodeOk_node5207 : periodNodeOk periodBounds162 5207 = true := by
  cega

/-- The node `a = 5208` passes its test. -/
theorem periodNodeOk_node5208 : periodNodeOk periodBounds162 5208 = true := by
  cega

/-- The node `a = 5209` passes its test. -/
theorem periodNodeOk_node5209 : periodNodeOk periodBounds162 5209 = true := by
  cega

/-- The node `a = 5210` passes its test. -/
theorem periodNodeOk_node5210 : periodNodeOk periodBounds162 5210 = true := by
  cega

/-- The node `a = 5211` passes its test. -/
theorem periodNodeOk_node5211 : periodNodeOk periodBounds162 5211 = true := by
  cega

/-- The node `a = 5212` passes its test. -/
theorem periodNodeOk_node5212 : periodNodeOk periodBounds162 5212 = true := by
  cega

/-- The node `a = 5213` passes its test. -/
theorem periodNodeOk_node5213 : periodNodeOk periodBounds162 5213 = true := by
  cega

/-- The node `a = 5214` passes its test. -/
theorem periodNodeOk_node5214 : periodNodeOk periodBounds162 5214 = true := by
  cega

/-- The node `a = 5215` passes its test. -/
theorem periodNodeOk_node5215 : periodNodeOk periodBounds162 5215 = true := by
  cega

/-- The nodes `5184 ≤ a ≤ 5215` pass their tests. -/
theorem periodNodeOk_block162 (a : ℕ) (h₁ : 5184 ≤ a) (h₂ : a < 5216) :
    periodNodeOk periodBounds162 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5184, periodNodeOk_node5185, periodNodeOk_node5186, periodNodeOk_node5187,
    periodNodeOk_node5188, periodNodeOk_node5189, periodNodeOk_node5190, periodNodeOk_node5191,
    periodNodeOk_node5192, periodNodeOk_node5193, periodNodeOk_node5194, periodNodeOk_node5195,
    periodNodeOk_node5196, periodNodeOk_node5197, periodNodeOk_node5198, periodNodeOk_node5199,
    periodNodeOk_node5200, periodNodeOk_node5201, periodNodeOk_node5202, periodNodeOk_node5203,
    periodNodeOk_node5204, periodNodeOk_node5205, periodNodeOk_node5206, periodNodeOk_node5207,
    periodNodeOk_node5208, periodNodeOk_node5209, periodNodeOk_node5210, periodNodeOk_node5211,
    periodNodeOk_node5212, periodNodeOk_node5213, periodNodeOk_node5214, periodNodeOk_node5215]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
