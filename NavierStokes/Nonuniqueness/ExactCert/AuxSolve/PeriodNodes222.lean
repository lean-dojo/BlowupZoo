/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes210
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7104 to 7135 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7104 ≤ a ≤ 7135`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `210` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds222`: the stored words of the 32 nodes.
* `periodNodeOk_node7104` to `periodNodeOk_node7135`: one node each.
* `periodNodeOk_block222`: the 32 nodes together.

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

/-- The stored words of the nodes `7104` to `7135`: four words of 64 bits a node, a node a line. -/
def periodBounds222 : List ℕ := [
  0x00c67682503e2af7, 0x00c67682504abe8f, 0x003b01c6f729aab7, 0x00046ba22183621b,
  0x00c6fe6e5ffb9cdd, 0x00c6fe6e60083075, 0x003bcb11dea4b58c, 0x00046242afd70479,
  0x00c758bd55def11e, 0x00c758bd55eb84b6, 0x003c933aa9a34575, 0x000457b17eab8e6a,
  0x00c786cb825b57a7, 0x00c786cb8267eb3f, 0x003d5931e670bf9d, 0x00044bffc317d2e7,
  0x00c78a22ed085b23, 0x00c78a22ed14eebb, 0x003e1bf213e3872e, 0x00043f3f617f34df,
  0x00c764762ae490f8, 0x00c764762af12490, 0x003eda7f2d629fe4, 0x00043182c0e5efe3,
  0x00c7179aaf32689c, 0x00c7179aaf3efc34, 0x003f93e63352a4f9, 0x000422dca0f3f52b,
  0x00c6a582b880838e, 0x00c6a582b88d1726, 0x0040473cbb18c4dc, 0x0004135ff2b6b98e,
  0x00c61036f85f05a5, 0x00c61036f86b993d, 0x0040f3a08fe7103b, 0x0004031fb42c7225,
  0x00c559d00ff410b8, 0x00c559d01000a450, 0x004198376b856fa9, 0x0003f22ece9e7de2,
  0x00c4846ff883eabe, 0x00c4846ff8907e56, 0x0042342ecc542286, 0x0003e09ff7ccc3c6,
  0x00c3923b6ee76885, 0x00c3923b6ef3fc1d, 0x0042c6bbebe420f6, 0x0003ce8595e85389,
  0x00c285537c6f51bd, 0x00c285537c7be555, 0x00434f1bd7c14d76, 0x0003bbf1a65858fa,
  0x00c15fcf3dfafb70, 0x00c15fcf3e078f08, 0x0043cc93ac71fc46, 0x0003a8f5a7413f06,
  0x00c023b610f878f3, 0x00c023b611050c8b, 0x00443e70f144b24b, 0x000395a283c2982f,
  0x00bed2fa52d446d5, 0x00bed2fa52e0da6d, 0x0044a40a124bd1fc, 0x0003820882dcfa2c,
  0x00bd6f74df613c32, 0x00bd6f74df6dcfca, 0x0044fcbef4e1331d, 0x00036e3738ed7a61,
  0x00bbfae17434c6f7, 0x00bbfae174415a8f, 0x004547f9a239d28a, 0x00035a3d7ba8f790,
  0x00ba76dc1196f4a2, 0x00ba76dc11a3883a, 0x0045852f02f317d8, 0x00034629587dfb46,
  0x00b8e4df5ef84545, 0x00b8e4df5f04d8dd, 0x0045b3dfa615f9bb, 0x000332080d40df2b,
  0x00b7464403e7bdaf, 0x00b7464403f45147, 0x0045d3988dce38ab, 0x00031de603032491,
  0x00b59c40d32d52ea, 0x00b59c40d339e682, 0x0045e3f3fc0234f0, 0x000309cecaf4a4ea,
  0x00b3e7eb97d9f4e8, 0x00b3e7eb97e68880, 0x0045e49a390f5a8b, 0x0002f5cd1d2b76c2,
  0x00b22a3a4eac4332, 0x00b22a3a4eb8d6ca, 0x0045d5424f2bf23e, 0x0002e1ead92e0fbd,
  0x00b064049a29c5c2, 0x00b064049a36595a, 0x0045b5b2b54d0014, 0x0002ce31081a4353,
  0x00ae96054c3214e9, 0x00ae96054c3ea881, 0x004585c1e4e8e0d9, 0x0002baa7e0432c9b,
  0x00acc0dbf1a07e08, 0x00acc0dbf1ad11a0, 0x00454556d6801bab, 0x0002a756ca1fc78f,
  0x00aae50e5f946d46, 0x00aae50e5fa100de, 0x0044f4696177ebe8, 0x000294446663ef98,
  0x00a9030a51c2bded, 0x00a9030a51cf5185, 0x004493027c7f800e, 0x00028176951da33f,
  0x00a71b273226a6fb, 0x00a71b2732333a93, 0x0044213c5c6c65c8, 0x00026ef27db0d35a,
  0x00a52da822956173, 0x00a52da822a1f50b, 0x00439f42702ec4b9, 0x00025cbc978cb096,
  0x00a33abe5840d96b, 0x00a33abe584d6d03, 0x00430d51392e6226, 0x00024ad8b3766772]

/-- The node `a = 7104` passes its test. -/
theorem periodNodeOk_node7104 : periodNodeOk periodBounds222 7104 = true := by
  cega

/-- The node `a = 7105` passes its test. -/
theorem periodNodeOk_node7105 : periodNodeOk periodBounds222 7105 = true := by
  cega

/-- The node `a = 7106` passes its test. -/
theorem periodNodeOk_node7106 : periodNodeOk periodBounds222 7106 = true := by
  cega

/-- The node `a = 7107` passes its test. -/
theorem periodNodeOk_node7107 : periodNodeOk periodBounds222 7107 = true := by
  cega

/-- The node `a = 7108` passes its test. -/
theorem periodNodeOk_node7108 : periodNodeOk periodBounds222 7108 = true := by
  cega

/-- The node `a = 7109` passes its test. -/
theorem periodNodeOk_node7109 : periodNodeOk periodBounds222 7109 = true := by
  cega

/-- The node `a = 7110` passes its test. -/
theorem periodNodeOk_node7110 : periodNodeOk periodBounds222 7110 = true := by
  cega

/-- The node `a = 7111` passes its test. -/
theorem periodNodeOk_node7111 : periodNodeOk periodBounds222 7111 = true := by
  cega

/-- The node `a = 7112` passes its test. -/
theorem periodNodeOk_node7112 : periodNodeOk periodBounds222 7112 = true := by
  cega

/-- The node `a = 7113` passes its test. -/
theorem periodNodeOk_node7113 : periodNodeOk periodBounds222 7113 = true := by
  cega

/-- The node `a = 7114` passes its test. -/
theorem periodNodeOk_node7114 : periodNodeOk periodBounds222 7114 = true := by
  cega

/-- The node `a = 7115` passes its test. -/
theorem periodNodeOk_node7115 : periodNodeOk periodBounds222 7115 = true := by
  cega

/-- The node `a = 7116` passes its test. -/
theorem periodNodeOk_node7116 : periodNodeOk periodBounds222 7116 = true := by
  cega

/-- The node `a = 7117` passes its test. -/
theorem periodNodeOk_node7117 : periodNodeOk periodBounds222 7117 = true := by
  cega

/-- The node `a = 7118` passes its test. -/
theorem periodNodeOk_node7118 : periodNodeOk periodBounds222 7118 = true := by
  cega

/-- The node `a = 7119` passes its test. -/
theorem periodNodeOk_node7119 : periodNodeOk periodBounds222 7119 = true := by
  cega

/-- The node `a = 7120` passes its test. -/
theorem periodNodeOk_node7120 : periodNodeOk periodBounds222 7120 = true := by
  cega

/-- The node `a = 7121` passes its test. -/
theorem periodNodeOk_node7121 : periodNodeOk periodBounds222 7121 = true := by
  cega

/-- The node `a = 7122` passes its test. -/
theorem periodNodeOk_node7122 : periodNodeOk periodBounds222 7122 = true := by
  cega

/-- The node `a = 7123` passes its test. -/
theorem periodNodeOk_node7123 : periodNodeOk periodBounds222 7123 = true := by
  cega

/-- The node `a = 7124` passes its test. -/
theorem periodNodeOk_node7124 : periodNodeOk periodBounds222 7124 = true := by
  cega

/-- The node `a = 7125` passes its test. -/
theorem periodNodeOk_node7125 : periodNodeOk periodBounds222 7125 = true := by
  cega

/-- The node `a = 7126` passes its test. -/
theorem periodNodeOk_node7126 : periodNodeOk periodBounds222 7126 = true := by
  cega

/-- The node `a = 7127` passes its test. -/
theorem periodNodeOk_node7127 : periodNodeOk periodBounds222 7127 = true := by
  cega

/-- The node `a = 7128` passes its test. -/
theorem periodNodeOk_node7128 : periodNodeOk periodBounds222 7128 = true := by
  cega

/-- The node `a = 7129` passes its test. -/
theorem periodNodeOk_node7129 : periodNodeOk periodBounds222 7129 = true := by
  cega

/-- The node `a = 7130` passes its test. -/
theorem periodNodeOk_node7130 : periodNodeOk periodBounds222 7130 = true := by
  cega

/-- The node `a = 7131` passes its test. -/
theorem periodNodeOk_node7131 : periodNodeOk periodBounds222 7131 = true := by
  cega

/-- The node `a = 7132` passes its test. -/
theorem periodNodeOk_node7132 : periodNodeOk periodBounds222 7132 = true := by
  cega

/-- The node `a = 7133` passes its test. -/
theorem periodNodeOk_node7133 : periodNodeOk periodBounds222 7133 = true := by
  cega

/-- The node `a = 7134` passes its test. -/
theorem periodNodeOk_node7134 : periodNodeOk periodBounds222 7134 = true := by
  cega

/-- The node `a = 7135` passes its test. -/
theorem periodNodeOk_node7135 : periodNodeOk periodBounds222 7135 = true := by
  cega

/-- The nodes `7104 ≤ a ≤ 7135` pass their tests. -/
theorem periodNodeOk_block222 (a : ℕ) (h₁ : 7104 ≤ a) (h₂ : a < 7136) :
    periodNodeOk periodBounds222 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7104, periodNodeOk_node7105, periodNodeOk_node7106, periodNodeOk_node7107,
    periodNodeOk_node7108, periodNodeOk_node7109, periodNodeOk_node7110, periodNodeOk_node7111,
    periodNodeOk_node7112, periodNodeOk_node7113, periodNodeOk_node7114, periodNodeOk_node7115,
    periodNodeOk_node7116, periodNodeOk_node7117, periodNodeOk_node7118, periodNodeOk_node7119,
    periodNodeOk_node7120, periodNodeOk_node7121, periodNodeOk_node7122, periodNodeOk_node7123,
    periodNodeOk_node7124, periodNodeOk_node7125, periodNodeOk_node7126, periodNodeOk_node7127,
    periodNodeOk_node7128, periodNodeOk_node7129, periodNodeOk_node7130, periodNodeOk_node7131,
    periodNodeOk_node7132, periodNodeOk_node7133, periodNodeOk_node7134, periodNodeOk_node7135]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
