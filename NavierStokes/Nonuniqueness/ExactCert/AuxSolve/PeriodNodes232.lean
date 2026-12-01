/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes220
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7424 to 7455 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7424 ≤ a ≤ 7455`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `220` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds232`: the stored words of the 32 nodes.
* `periodNodeOk_node7424` to `periodNodeOk_node7455`: one node each.
* `periodNodeOk_block232`: the 32 nodes together.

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

/-- The stored words of the nodes `7424` to `7455`: four words of 64 bits a node, a node a line. -/
def periodBounds232 : List ℕ := [
  0x0002f06f8a47edab, 0x0002f06f8a548143, 0x0000059c7ac608eb, 0x00000029d188b8a0,
  0x0002f0110bf66a65, 0x0002f0110c02fdfd, 0x00000578c31ee6ed, 0x00000028c5d83452,
  0x0002efc2fcab38cf, 0x0002efc2fcb7cc67, 0x00000555fc771d83, 0x00000027c0dbb61b,
  0x0002ef853fc393ce, 0x0002ef853fd02766, 0x000005341fdfa466, 0x00000026c2660146,
  0x0002ef57978586ba, 0x0002ef5797921a52, 0x0000051326a40c8b, 0x00000025ca4b0899,
  0x0002ef39b3f82386, 0x0002ef39b404b71f, 0x000004f30a483891, 0x00000024d85ff0b8,
  0x0002ef2b4728ef3e, 0x0002ef2b473582d6, 0x000004d3c4859d3b, 0x00000023ec7b13c8,
  0x0002ef2c1a90a600, 0x0002ef2c1a9d3998, 0x000004b54f48428f, 0x0000002306740378,
  0x0002ef3c20b619b2, 0x0002ef3c20c2ad4a, 0x00000497a4abcdd5, 0x0000002226238746,
  0x0002ef5b7ec1dffb, 0x0002ef5b7ece7393, 0x0000047abef8dbfb, 0x000000214b63958a,
  0x0002ef8a8b64d462, 0x0002ef8a8b7167fa, 0x0000045e98a2e404, 0x00000020760f474b,
  0x0002efc9c2da8e46, 0x0002efc9c2e721de, 0x000004432c46bd57, 0x0000001fa602c7dd,
  0x0002f019b253e8a3, 0x0002f019b2607c3b, 0x0000042874a9c4c0, 0x0000001edb1b425e,
  0x0002f07adf1637f0, 0x0002f07adf22cb88, 0x0000040e6cb97b93, 0x0000001e1536cf89,
  0x0002f0edaea87ca9, 0x0002f0edaeb51041, 0x000003f50f8b65b7, 0x0000001d5434664e,
  0x0002f1725550d3d6, 0x0002f172555d676e, 0x000003dc585ce185, 0x0000001c97f3d0e2,
  0x0002f208cef4519d, 0x0002f208cf00e535, 0x000003c44292b9ed, 0x0000001be055a723,
  0x0002f2b0e457a353, 0x0002f2b0e46436eb, 0x000003acc9b8460c, 0x0000001b2d3b4dec,
  0x0002f36a3c1edbd1, 0x0002f36a3c2b6f69, 0x00000395e97e057a, 0x0000001a7e86f9f4,
  0x0002f4347438f47d, 0x0002f43474458815, 0x0000037f9db7c76b, 0x00000019d41bb41a,
  0x0002f50f3e370b6b, 0x0002f50f3e439f03, 0x00000369e25a8606, 0x000000192ddd5cd7,
  0x0002f5fa78001154, 0x0002f5fa780ca4ec, 0x00000354b37a309c, 0x000000188bb0acb9,
  0x0002f6f63ac64d9d, 0x0002f6f63ad2e135, 0x000003400d47a415, 0x00000017ed7b309f,
  0x0002f802dc2235f0, 0x0002f802dc2ec988, 0x0000032bec0f075a, 0x0000001753234167,
  0x0002f920e04ff855, 0x0002f920e05c8bed, 0x000003184c36aced, 0x00000016bc8ff7cc,
  0x0002fa50dfff0bfc, 0x0002fa50e00b9f94, 0x000003052a3e7f38, 0x0000001629a91dfe,
  0x0002fb936712bb9a, 0x0002fb93671f4f32, 0x000002f282bfe0f1, 0x000000159a572121,
  0x0002fce8d37124f8, 0x0002fce8d37db890, 0x000002e0526dd429, 0x000000150e8304ab,
  0x0002fe513b305ac9, 0x0002fe513b3cee61, 0x000002ce96152df0, 0x0000001486165965,
  0x0002ffcc6013fddf, 0x0002ffcc60209177, 0x000002bd4a9c9ca0, 0x0000001400fb38d3,
  0x00030159b3a4f189, 0x00030159b3b18521, 0x000002ac6d045396, 0x000000137f1c44fb,
  0x000302f86bb303be, 0x000302f86bbf9756, 0x0000029bfa6544ef, 0x000000130064ab6f]

/-- The node `a = 7424` passes its test. -/
theorem periodNodeOk_node7424 : periodNodeOk periodBounds232 7424 = true := by
  cega

/-- The node `a = 7425` passes its test. -/
theorem periodNodeOk_node7425 : periodNodeOk periodBounds232 7425 = true := by
  cega

/-- The node `a = 7426` passes its test. -/
theorem periodNodeOk_node7426 : periodNodeOk periodBounds232 7426 = true := by
  cega

/-- The node `a = 7427` passes its test. -/
theorem periodNodeOk_node7427 : periodNodeOk periodBounds232 7427 = true := by
  cega

/-- The node `a = 7428` passes its test. -/
theorem periodNodeOk_node7428 : periodNodeOk periodBounds232 7428 = true := by
  cega

/-- The node `a = 7429` passes its test. -/
theorem periodNodeOk_node7429 : periodNodeOk periodBounds232 7429 = true := by
  cega

/-- The node `a = 7430` passes its test. -/
theorem periodNodeOk_node7430 : periodNodeOk periodBounds232 7430 = true := by
  cega

/-- The node `a = 7431` passes its test. -/
theorem periodNodeOk_node7431 : periodNodeOk periodBounds232 7431 = true := by
  cega

/-- The node `a = 7432` passes its test. -/
theorem periodNodeOk_node7432 : periodNodeOk periodBounds232 7432 = true := by
  cega

/-- The node `a = 7433` passes its test. -/
theorem periodNodeOk_node7433 : periodNodeOk periodBounds232 7433 = true := by
  cega

/-- The node `a = 7434` passes its test. -/
theorem periodNodeOk_node7434 : periodNodeOk periodBounds232 7434 = true := by
  cega

/-- The node `a = 7435` passes its test. -/
theorem periodNodeOk_node7435 : periodNodeOk periodBounds232 7435 = true := by
  cega

/-- The node `a = 7436` passes its test. -/
theorem periodNodeOk_node7436 : periodNodeOk periodBounds232 7436 = true := by
  cega

/-- The node `a = 7437` passes its test. -/
theorem periodNodeOk_node7437 : periodNodeOk periodBounds232 7437 = true := by
  cega

/-- The node `a = 7438` passes its test. -/
theorem periodNodeOk_node7438 : periodNodeOk periodBounds232 7438 = true := by
  cega

/-- The node `a = 7439` passes its test. -/
theorem periodNodeOk_node7439 : periodNodeOk periodBounds232 7439 = true := by
  cega

/-- The node `a = 7440` passes its test. -/
theorem periodNodeOk_node7440 : periodNodeOk periodBounds232 7440 = true := by
  cega

/-- The node `a = 7441` passes its test. -/
theorem periodNodeOk_node7441 : periodNodeOk periodBounds232 7441 = true := by
  cega

/-- The node `a = 7442` passes its test. -/
theorem periodNodeOk_node7442 : periodNodeOk periodBounds232 7442 = true := by
  cega

/-- The node `a = 7443` passes its test. -/
theorem periodNodeOk_node7443 : periodNodeOk periodBounds232 7443 = true := by
  cega

/-- The node `a = 7444` passes its test. -/
theorem periodNodeOk_node7444 : periodNodeOk periodBounds232 7444 = true := by
  cega

/-- The node `a = 7445` passes its test. -/
theorem periodNodeOk_node7445 : periodNodeOk periodBounds232 7445 = true := by
  cega

/-- The node `a = 7446` passes its test. -/
theorem periodNodeOk_node7446 : periodNodeOk periodBounds232 7446 = true := by
  cega

/-- The node `a = 7447` passes its test. -/
theorem periodNodeOk_node7447 : periodNodeOk periodBounds232 7447 = true := by
  cega

/-- The node `a = 7448` passes its test. -/
theorem periodNodeOk_node7448 : periodNodeOk periodBounds232 7448 = true := by
  cega

/-- The node `a = 7449` passes its test. -/
theorem periodNodeOk_node7449 : periodNodeOk periodBounds232 7449 = true := by
  cega

/-- The node `a = 7450` passes its test. -/
theorem periodNodeOk_node7450 : periodNodeOk periodBounds232 7450 = true := by
  cega

/-- The node `a = 7451` passes its test. -/
theorem periodNodeOk_node7451 : periodNodeOk periodBounds232 7451 = true := by
  cega

/-- The node `a = 7452` passes its test. -/
theorem periodNodeOk_node7452 : periodNodeOk periodBounds232 7452 = true := by
  cega

/-- The node `a = 7453` passes its test. -/
theorem periodNodeOk_node7453 : periodNodeOk periodBounds232 7453 = true := by
  cega

/-- The node `a = 7454` passes its test. -/
theorem periodNodeOk_node7454 : periodNodeOk periodBounds232 7454 = true := by
  cega

/-- The node `a = 7455` passes its test. -/
theorem periodNodeOk_node7455 : periodNodeOk periodBounds232 7455 = true := by
  cega

/-- The nodes `7424 ≤ a ≤ 7455` pass their tests. -/
theorem periodNodeOk_block232 (a : ℕ) (h₁ : 7424 ≤ a) (h₂ : a < 7456) :
    periodNodeOk periodBounds232 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7424, periodNodeOk_node7425, periodNodeOk_node7426, periodNodeOk_node7427,
    periodNodeOk_node7428, periodNodeOk_node7429, periodNodeOk_node7430, periodNodeOk_node7431,
    periodNodeOk_node7432, periodNodeOk_node7433, periodNodeOk_node7434, periodNodeOk_node7435,
    periodNodeOk_node7436, periodNodeOk_node7437, periodNodeOk_node7438, periodNodeOk_node7439,
    periodNodeOk_node7440, periodNodeOk_node7441, periodNodeOk_node7442, periodNodeOk_node7443,
    periodNodeOk_node7444, periodNodeOk_node7445, periodNodeOk_node7446, periodNodeOk_node7447,
    periodNodeOk_node7448, periodNodeOk_node7449, periodNodeOk_node7450, periodNodeOk_node7451,
    periodNodeOk_node7452, periodNodeOk_node7453, periodNodeOk_node7454, periodNodeOk_node7455]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
