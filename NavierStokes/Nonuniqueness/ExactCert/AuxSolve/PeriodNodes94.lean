/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes82
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3008 to 3039 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3008 ≤ a ≤ 3039`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `82` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds94`: the stored words of the 32 nodes.
* `periodNodeOk_node3008` to `periodNodeOk_node3039`: one node each.
* `periodNodeOk_block94`: the 32 nodes together.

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

/-- The stored words of the nodes `3008` to `3039`: four words of 64 bits a node, a node a line. -/
def periodBounds94 : List ℕ := [
  0x0008b6edc5776f97, 0x0008b6edc584032f, 0x0002d93843c1c761, 0x00000b26aac3555e,
  0x0008e54483865ee8, 0x0008e5448392f280, 0x00032b8b360c11fb, 0x00000de0ce860c42,
  0x000915e602ae9119, 0x000915e602bb24b1, 0x0003879b5c83239f, 0x000011290dbe6a5f,
  0x0009490a983fde11, 0x0009490a984c71a9, 0x0003ee54ae3f0681, 0x00001515227a2999,
  0x00097ef1b32dd3d1, 0x00097ef1b33a6769, 0x000460a6801ec6f2, 0x000019bc67bdba4e,
  0x0009b7e2ab8e4206, 0x0009b7e2ab9ad59e, 0x0004df7e88284b6d, 0x00001f37933ea724,
  0x0009f42d98eb7abe, 0x0009f42d98f80e56, 0x00056bc2ca7b2c29, 0x000025a0537ea40f,
  0x000a342c36e55439, 0x000a342c36f1e7d1, 0x0006064a6c3ed18d, 0x00002d10d078fc93,
  0x000a7842e12eafe5, 0x000a7842e13b437d, 0x0006afd575f41d08, 0x000035a30e3efca9,
  0x000ac0e1af2c09d1, 0x000ac0e1af389d69, 0x000769039e6387fe, 0x00003f70325c08ea,
  0x000b0e85b43a8a2e, 0x000b0e85b4471dc6, 0x0008324a49b445ef, 0x00004a8fae9fe2c2,
  0x000b61ba645b8e4c, 0x000b61ba646821e4, 0x00090be9fc7cdb12, 0x0000571655edbf15,
  0x000bbb1b1671d20e, 0x000bbb1b167e65a6, 0x0009f5e397f37d76, 0x0000651561d1b6a7,
  0x000c1b549672742d, 0x000c1b54967f07c5, 0x000aefedc9a15541, 0x0000749971c3be75,
  0x000c8326b3f4a4f2, 0x000c8326b401388a, 0x000bf96b2cacbb06, 0x000085a98f0079d3,
  0x000cf365b54b6172, 0x000cf365b557f50a, 0x000d1161ab4791b6, 0x00009846419019ad,
  0x000d6cfb955b4987, 0x000d6cfb9567dd1f, 0x000e3673ba40316f, 0x0000ac68c442c282,
  0x000df0e8f2c94c7b, 0x000df0e8f2d5e013, 0x000f66dc0d497440, 0x0000c20265ea6ccc,
  0x000e80459999772b, 0x000e804599a60ac3, 0x0010a06c5e98f350, 0x0000d8fc25c34abb,
  0x000f1c40943289b8, 0x000f1c40943f1d50, 0x0011e08fd698cfae, 0x0000f13697af44dc,
  0x000fc61fb524557e, 0x000fc61fb530e916, 0x0013245187ba98bd, 0x00010a8a1a98032b,
  0x00107f3e8f3d583a, 0x00107f3e8f49ebd2, 0x001468674ec42bc7, 0x000124c767f951af,
  0x0011490cd4eca8c9, 0x0011490cd4f93c61, 0x0015a94139cedda9, 0x00013fb87f5d96cf,
  0x0012250c1a81a669, 0x0012250c1a8e3a01, 0x0016e31d61258f0d, 0x00015b21eba8acb6,
  0x001314ccf8de1fff, 0x001314ccf8eab397, 0x0018121fdfa557eb, 0x000176c45ab1cfb6,
  0x001419eb9040a5a5, 0x001419eb904d393d, 0x0019326e5788d776, 0x0001925e7a3ce1ab,
  0x0015360b6db34590, 0x0015360b6dbfd929, 0x001a404e3096ab6b, 0x0001adaf0843c136,
  0x00166ad2da21cbb1, 0x00166ad2da2e5f49, 0x001b384481fb1223, 0x0001c877001bf1d3,
  0x0017b9e5a0978bba, 0x0017b9e5a0a41f52, 0x001c173669362315, 0x0001e27bcac03011,
  0x001924df61a95102, 0x001924df61b5e49a, 0x001cda886ccc4c8b, 0x0001fb8956b67ec2,
  0x001aad4d940d01fe, 0x001aad4d94199596, 0x001d803b7875e4ad, 0x00021373fbeedc92,
  0x001c54a95cb5b4c3, 0x001c54a95cc2485b, 0x001e070604027f12, 0x00022a1a11a9fc90]

/-- The node `a = 3008` passes its test. -/
theorem periodNodeOk_node3008 : periodNodeOk periodBounds94 3008 = true := by
  cega

/-- The node `a = 3009` passes its test. -/
theorem periodNodeOk_node3009 : periodNodeOk periodBounds94 3009 = true := by
  cega

/-- The node `a = 3010` passes its test. -/
theorem periodNodeOk_node3010 : periodNodeOk periodBounds94 3010 = true := by
  cega

/-- The node `a = 3011` passes its test. -/
theorem periodNodeOk_node3011 : periodNodeOk periodBounds94 3011 = true := by
  cega

/-- The node `a = 3012` passes its test. -/
theorem periodNodeOk_node3012 : periodNodeOk periodBounds94 3012 = true := by
  cega

/-- The node `a = 3013` passes its test. -/
theorem periodNodeOk_node3013 : periodNodeOk periodBounds94 3013 = true := by
  cega

/-- The node `a = 3014` passes its test. -/
theorem periodNodeOk_node3014 : periodNodeOk periodBounds94 3014 = true := by
  cega

/-- The node `a = 3015` passes its test. -/
theorem periodNodeOk_node3015 : periodNodeOk periodBounds94 3015 = true := by
  cega

/-- The node `a = 3016` passes its test. -/
theorem periodNodeOk_node3016 : periodNodeOk periodBounds94 3016 = true := by
  cega

/-- The node `a = 3017` passes its test. -/
theorem periodNodeOk_node3017 : periodNodeOk periodBounds94 3017 = true := by
  cega

/-- The node `a = 3018` passes its test. -/
theorem periodNodeOk_node3018 : periodNodeOk periodBounds94 3018 = true := by
  cega

/-- The node `a = 3019` passes its test. -/
theorem periodNodeOk_node3019 : periodNodeOk periodBounds94 3019 = true := by
  cega

/-- The node `a = 3020` passes its test. -/
theorem periodNodeOk_node3020 : periodNodeOk periodBounds94 3020 = true := by
  cega

/-- The node `a = 3021` passes its test. -/
theorem periodNodeOk_node3021 : periodNodeOk periodBounds94 3021 = true := by
  cega

/-- The node `a = 3022` passes its test. -/
theorem periodNodeOk_node3022 : periodNodeOk periodBounds94 3022 = true := by
  cega

/-- The node `a = 3023` passes its test. -/
theorem periodNodeOk_node3023 : periodNodeOk periodBounds94 3023 = true := by
  cega

/-- The node `a = 3024` passes its test. -/
theorem periodNodeOk_node3024 : periodNodeOk periodBounds94 3024 = true := by
  cega

/-- The node `a = 3025` passes its test. -/
theorem periodNodeOk_node3025 : periodNodeOk periodBounds94 3025 = true := by
  cega

/-- The node `a = 3026` passes its test. -/
theorem periodNodeOk_node3026 : periodNodeOk periodBounds94 3026 = true := by
  cega

/-- The node `a = 3027` passes its test. -/
theorem periodNodeOk_node3027 : periodNodeOk periodBounds94 3027 = true := by
  cega

/-- The node `a = 3028` passes its test. -/
theorem periodNodeOk_node3028 : periodNodeOk periodBounds94 3028 = true := by
  cega

/-- The node `a = 3029` passes its test. -/
theorem periodNodeOk_node3029 : periodNodeOk periodBounds94 3029 = true := by
  cega

/-- The node `a = 3030` passes its test. -/
theorem periodNodeOk_node3030 : periodNodeOk periodBounds94 3030 = true := by
  cega

/-- The node `a = 3031` passes its test. -/
theorem periodNodeOk_node3031 : periodNodeOk periodBounds94 3031 = true := by
  cega

/-- The node `a = 3032` passes its test. -/
theorem periodNodeOk_node3032 : periodNodeOk periodBounds94 3032 = true := by
  cega

/-- The node `a = 3033` passes its test. -/
theorem periodNodeOk_node3033 : periodNodeOk periodBounds94 3033 = true := by
  cega

/-- The node `a = 3034` passes its test. -/
theorem periodNodeOk_node3034 : periodNodeOk periodBounds94 3034 = true := by
  cega

/-- The node `a = 3035` passes its test. -/
theorem periodNodeOk_node3035 : periodNodeOk periodBounds94 3035 = true := by
  cega

/-- The node `a = 3036` passes its test. -/
theorem periodNodeOk_node3036 : periodNodeOk periodBounds94 3036 = true := by
  cega

/-- The node `a = 3037` passes its test. -/
theorem periodNodeOk_node3037 : periodNodeOk periodBounds94 3037 = true := by
  cega

/-- The node `a = 3038` passes its test. -/
theorem periodNodeOk_node3038 : periodNodeOk periodBounds94 3038 = true := by
  cega

/-- The node `a = 3039` passes its test. -/
theorem periodNodeOk_node3039 : periodNodeOk periodBounds94 3039 = true := by
  cega

/-- The nodes `3008 ≤ a ≤ 3039` pass their tests. -/
theorem periodNodeOk_block94 (a : ℕ) (h₁ : 3008 ≤ a) (h₂ : a < 3040) :
    periodNodeOk periodBounds94 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3008, periodNodeOk_node3009, periodNodeOk_node3010, periodNodeOk_node3011,
    periodNodeOk_node3012, periodNodeOk_node3013, periodNodeOk_node3014, periodNodeOk_node3015,
    periodNodeOk_node3016, periodNodeOk_node3017, periodNodeOk_node3018, periodNodeOk_node3019,
    periodNodeOk_node3020, periodNodeOk_node3021, periodNodeOk_node3022, periodNodeOk_node3023,
    periodNodeOk_node3024, periodNodeOk_node3025, periodNodeOk_node3026, periodNodeOk_node3027,
    periodNodeOk_node3028, periodNodeOk_node3029, periodNodeOk_node3030, periodNodeOk_node3031,
    periodNodeOk_node3032, periodNodeOk_node3033, periodNodeOk_node3034, periodNodeOk_node3035,
    periodNodeOk_node3036, periodNodeOk_node3037, periodNodeOk_node3038, periodNodeOk_node3039]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
