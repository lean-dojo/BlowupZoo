/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes141
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4896 to 4927 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4896 ≤ a ≤ 4927`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `141` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds153`: the stored words of the 32 nodes.
* `periodNodeOk_node4896` to `periodNodeOk_node4927`: one node each.
* `periodNodeOk_block153`: the 32 nodes together.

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

/-- The stored words of the nodes `4896` to `4927`: four words of 64 bits a node, a node a line. -/
def periodBounds153 : List ℕ := [
  0x004b50449ac6db4d, 0x004b50449ad36ee5, 0x0031c8a9e4d1df8a, 0x000150f2d1defe84,
  0x004bb2205473a9ec, 0x004bb22054803d84, 0x003311e93eca6633, 0x00015cd790c60d08,
  0x004bfb3a3687af95, 0x004bfb3a3694432d, 0x0034569a7a60eb0d, 0x00016910be05d84c,
  0x004c2a7a2e28eb1f, 0x004c2a7a2e357eb7, 0x003595e0b1e82627, 0x0001759fe790f2a1,
  0x004c3eda842a872e, 0x004c3eda84371ac6, 0x0036cedee17e6684, 0x000182868923d37e,
  0x004c376976fecac7, 0x004c3769770b5e60, 0x003800b9259f6ffe, 0x00018fc606d6c855,
  0x004c134ae98c9528, 0x004c134ae99928c1, 0x00392a96026433a2, 0x00019d5fa72323a0,
  0x004bd1ba5d6d9ee2, 0x004bd1ba5d7a327a, 0x003a4b9fb0965649, 0x0001ab548c5b7e79,
  0x004b720d5f867af1, 0x004b720d5f930e89, 0x003b63056d82d9a5, 0x0001b9a5ad98bc8d,
  0x004af3b6745ff7bc, 0x004af3b6746c8b54, 0x003c6ffcca4525c2, 0x0001c853cf1f801b,
  0x004a564873b5e8f1, 0x004a564873c27c89, 0x003d71c2f71c4f5a, 0x0001d75f7a43ce48,
  0x0049997a26d7c4ea, 0x0049997a26e45882, 0x003e679e0741c2ed, 0x0001e6c8f4d2c08b,
  0x0048bd29e9c7663f, 0x0048bd29e9d3f9d7, 0x003f50de29ac255f, 0x0001f690380c4158,
  0x0047c16107aeb240, 0x0047c16107bb45d8, 0x00402cded32c8a74, 0x000206b4e738f920,
  0x0046a65691b93853, 0x0046a65691c5cbeb, 0x0040fb07d667d43c, 0x0002173645eac2a9,
  0x00456c7181e89f90, 0x00456c7181f53328, 0x0041bace66527b13, 0x000228132df84189,
  0x0044144a15ad7dc6, 0x0044144a15ba115e, 0x00426bb6000a2e9d, 0x0002394a05468fa2,
  0x00429eaa67cc9462, 0x00429eaa67d927fa, 0x00430d51392e6226, 0x00024ad8b3766772,
  0x00410c8e6806d537, 0x00410c8e681368cf, 0x00439f42702ec4b9, 0x00025cbc978cb096,
  0x003f5f235c0100c5, 0x003f5f235c0d945d, 0x0044213c5c6c65c8, 0x00026ef27db0d35a,
  0x003d97c715639f5a, 0x003d97c7157032f2, 0x004493027c7f800e, 0x00028176951da33f,
  0x003bb806fd850041, 0x003bb806fd9193d9, 0x0044f4696177ebe8, 0x000294446663ef98,
  0x0039c19f026e67b0, 0x0039c19f027afb48, 0x00454556d6801bab, 0x0002a756ca1fc78f,
  0x0037b6785908817a, 0x0037b67859151512, 0x004585c1e4e8e0d9, 0x0002baa7e0432c9b,
  0x003598a7f2c6f34c, 0x003598a7f2d386e4, 0x0045b5b2b54d0014, 0x0002ce31081a4353,
  0x00336a6c77adac3c, 0x00336a6c77ba3fd4, 0x0045d5424f2bf23e, 0x0002e1ead92e0fbd,
  0x00312e2b937b923b, 0x00312e2b938825d3, 0x0045e49a390f5a8b, 0x0002f5cd1d2b76c2,
  0x002ee66e6ee3f47f, 0x002ee66e6ef08817, 0x0045e3f3fc0234f0, 0x000309cecaf4a4ea,
  0x002c95dd41e9cccf, 0x002c95dd41f66067, 0x0045d3988dce38ab, 0x00031de603032491,
  0x002a3f3a062b70d2, 0x002a3f3a0638046a, 0x0045b3dfa615f9bb, 0x000332080d40df2b,
  0x0027e55a697ef08d, 0x0027e55a698b8425, 0x0045852f02f317d8, 0x00034629587dfb46,
  0x00258b2135101f3f, 0x00258b21351cb2d7, 0x004547f9a239d28a, 0x00035a3d7ba8f790]

/-- The node `a = 4896` passes its test. -/
theorem periodNodeOk_node4896 : periodNodeOk periodBounds153 4896 = true := by
  cega

/-- The node `a = 4897` passes its test. -/
theorem periodNodeOk_node4897 : periodNodeOk periodBounds153 4897 = true := by
  cega

/-- The node `a = 4898` passes its test. -/
theorem periodNodeOk_node4898 : periodNodeOk periodBounds153 4898 = true := by
  cega

/-- The node `a = 4899` passes its test. -/
theorem periodNodeOk_node4899 : periodNodeOk periodBounds153 4899 = true := by
  cega

/-- The node `a = 4900` passes its test. -/
theorem periodNodeOk_node4900 : periodNodeOk periodBounds153 4900 = true := by
  cega

/-- The node `a = 4901` passes its test. -/
theorem periodNodeOk_node4901 : periodNodeOk periodBounds153 4901 = true := by
  cega

/-- The node `a = 4902` passes its test. -/
theorem periodNodeOk_node4902 : periodNodeOk periodBounds153 4902 = true := by
  cega

/-- The node `a = 4903` passes its test. -/
theorem periodNodeOk_node4903 : periodNodeOk periodBounds153 4903 = true := by
  cega

/-- The node `a = 4904` passes its test. -/
theorem periodNodeOk_node4904 : periodNodeOk periodBounds153 4904 = true := by
  cega

/-- The node `a = 4905` passes its test. -/
theorem periodNodeOk_node4905 : periodNodeOk periodBounds153 4905 = true := by
  cega

/-- The node `a = 4906` passes its test. -/
theorem periodNodeOk_node4906 : periodNodeOk periodBounds153 4906 = true := by
  cega

/-- The node `a = 4907` passes its test. -/
theorem periodNodeOk_node4907 : periodNodeOk periodBounds153 4907 = true := by
  cega

/-- The node `a = 4908` passes its test. -/
theorem periodNodeOk_node4908 : periodNodeOk periodBounds153 4908 = true := by
  cega

/-- The node `a = 4909` passes its test. -/
theorem periodNodeOk_node4909 : periodNodeOk periodBounds153 4909 = true := by
  cega

/-- The node `a = 4910` passes its test. -/
theorem periodNodeOk_node4910 : periodNodeOk periodBounds153 4910 = true := by
  cega

/-- The node `a = 4911` passes its test. -/
theorem periodNodeOk_node4911 : periodNodeOk periodBounds153 4911 = true := by
  cega

/-- The node `a = 4912` passes its test. -/
theorem periodNodeOk_node4912 : periodNodeOk periodBounds153 4912 = true := by
  cega

/-- The node `a = 4913` passes its test. -/
theorem periodNodeOk_node4913 : periodNodeOk periodBounds153 4913 = true := by
  cega

/-- The node `a = 4914` passes its test. -/
theorem periodNodeOk_node4914 : periodNodeOk periodBounds153 4914 = true := by
  cega

/-- The node `a = 4915` passes its test. -/
theorem periodNodeOk_node4915 : periodNodeOk periodBounds153 4915 = true := by
  cega

/-- The node `a = 4916` passes its test. -/
theorem periodNodeOk_node4916 : periodNodeOk periodBounds153 4916 = true := by
  cega

/-- The node `a = 4917` passes its test. -/
theorem periodNodeOk_node4917 : periodNodeOk periodBounds153 4917 = true := by
  cega

/-- The node `a = 4918` passes its test. -/
theorem periodNodeOk_node4918 : periodNodeOk periodBounds153 4918 = true := by
  cega

/-- The node `a = 4919` passes its test. -/
theorem periodNodeOk_node4919 : periodNodeOk periodBounds153 4919 = true := by
  cega

/-- The node `a = 4920` passes its test. -/
theorem periodNodeOk_node4920 : periodNodeOk periodBounds153 4920 = true := by
  cega

/-- The node `a = 4921` passes its test. -/
theorem periodNodeOk_node4921 : periodNodeOk periodBounds153 4921 = true := by
  cega

/-- The node `a = 4922` passes its test. -/
theorem periodNodeOk_node4922 : periodNodeOk periodBounds153 4922 = true := by
  cega

/-- The node `a = 4923` passes its test. -/
theorem periodNodeOk_node4923 : periodNodeOk periodBounds153 4923 = true := by
  cega

/-- The node `a = 4924` passes its test. -/
theorem periodNodeOk_node4924 : periodNodeOk periodBounds153 4924 = true := by
  cega

/-- The node `a = 4925` passes its test. -/
theorem periodNodeOk_node4925 : periodNodeOk periodBounds153 4925 = true := by
  cega

/-- The node `a = 4926` passes its test. -/
theorem periodNodeOk_node4926 : periodNodeOk periodBounds153 4926 = true := by
  cega

/-- The node `a = 4927` passes its test. -/
theorem periodNodeOk_node4927 : periodNodeOk periodBounds153 4927 = true := by
  cega

/-- The nodes `4896 ≤ a ≤ 4927` pass their tests. -/
theorem periodNodeOk_block153 (a : ℕ) (h₁ : 4896 ≤ a) (h₂ : a < 4928) :
    periodNodeOk periodBounds153 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4896, periodNodeOk_node4897, periodNodeOk_node4898, periodNodeOk_node4899,
    periodNodeOk_node4900, periodNodeOk_node4901, periodNodeOk_node4902, periodNodeOk_node4903,
    periodNodeOk_node4904, periodNodeOk_node4905, periodNodeOk_node4906, periodNodeOk_node4907,
    periodNodeOk_node4908, periodNodeOk_node4909, periodNodeOk_node4910, periodNodeOk_node4911,
    periodNodeOk_node4912, periodNodeOk_node4913, periodNodeOk_node4914, periodNodeOk_node4915,
    periodNodeOk_node4916, periodNodeOk_node4917, periodNodeOk_node4918, periodNodeOk_node4919,
    periodNodeOk_node4920, periodNodeOk_node4921, periodNodeOk_node4922, periodNodeOk_node4923,
    periodNodeOk_node4924, periodNodeOk_node4925, periodNodeOk_node4926, periodNodeOk_node4927]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
