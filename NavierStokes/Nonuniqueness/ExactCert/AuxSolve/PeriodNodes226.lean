/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes214
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7232 to 7263 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7232 ≤ a ≤ 7263`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `214` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds226`: the stored words of the 32 nodes.
* `periodNodeOk_node7232` to `periodNodeOk_node7263`: one node each.
* `periodNodeOk_block226`: the 32 nodes together.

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

/-- The stored words of the nodes `7232` to `7263`: four words of 64 bits a node, a node a line. -/
def periodBounds226 : List ℕ := [
  0x000eaf4d247ee0da, 0x000eaf4d248b7472, 0x00030037b5ff51c7, 0x00000dc194a59177,
  0x000e5d81538882ad, 0x000e5d8153951645, 0x0002f32f55ee80fd, 0x00000d6c4609c446,
  0x000e0ea4a911fb09, 0x000e0ea4a91e8ea1, 0x0002e67e41b2351a, 0x00000d1b992c6bb1,
  0x000dc293ea0d754a, 0x000dc293ea1a08e2, 0x0002da1b944d13ca, 0x00000ccf39b2a925,
  0x000d792d0c59d4d6, 0x000d792d0c66686e, 0x0002cdff3d5d6367, 0x00000c86d7beae06,
  0x000d324f569b37de, 0x000d324f56a7cb76, 0x0002c221f468dfeb, 0x00000c4227d102a2,
  0x000ceddb8430d524, 0x000ceddb843d68bc, 0x0002b67d2c7fdeb3, 0x00000c00e2a8af8d,
  0x000cabb3e42a97f2, 0x000cabb3e4372b8a, 0x0002ab0b083bf41d, 0x00000bc2c5225a7a,
  0x000c6bbc6aa4cb62, 0x000c6bbc6ab15efa, 0x00029fc64e1d1c31, 0x00000b87901672dc,
  0x000c2ddaae93913f, 0x000c2ddaaea024d8, 0x000294aa5d47eb14, 0x00000b4f083697ca,
  0x000bf1f5d23d8432, 0x000bf1f5d24a17ca, 0x000289b322a76209, 0x00000b18f5ea6b47,
  0x000bb7f65972adc9, 0x000bb7f6597f4161, 0x00027edd0e7573b9, 0x00000ae5252c0d64,
  0x000b7fc5f4cc4b84, 0x000b7fc5f4d8df1c, 0x000274250a2db8c2, 0x00000ab36564795a,
  0x000b494f4bec24a4, 0x000b494f4bf8b83c, 0x000269886eee0af8, 0x00000a838947f85f,
  0x000b147dd1213688, 0x000b147dd12dca20, 0x00025f04fc487ebf, 0x00000a5566b2d2e1,
  0x000ae13da6e95949, 0x000ae13da6f5ece1, 0x00025498cf8965fd, 0x00000a28d6865ba7,
  0x000aaf7b9be1e7d0, 0x000aaf7b9bee7b69, 0x00024a425b72b85e, 0x000009fdb48663fa,
  0x000a7f253cb1d965, 0x000a7f253cbe6cfd, 0x00024000606c9013, 0x000009d3df371ec7,
  0x000a5028f6680c60, 0x000a5028f6749ff8, 0x000235d1e528a1d4, 0x000009ab37bb7443,
  0x000a22763fd6df51, 0x000a22763fe372e9, 0x00022bb62fb4fde1, 0x00000983a1b3c859,
  0x0009f5fdbe95b586, 0x0009f5fdbea2491e, 0x000221acbef9446b, 0x0000095d031d3ac8,
  0x0009cab15d056f1a, 0x0009cab15d1202b2, 0x000217b54498f5e5, 0x0000093744316ed0,
  0x0009a08449e9e272, 0x0009a08449f6760a, 0x00020dcf9f35b0ac, 0x000009124f46ef0d,
  0x0009776adf2e49e1, 0x0009776adf3add79, 0x000203fbd50ce5f3, 0x000008ee10b246cb,
  0x00094f5a7314c111, 0x00094f5a732154a9, 0x0001fa3a0eeda139, 0x000008ca76a7eb1e,
  0x000928491c0bf8bc, 0x000928491c188c54, 0x0001f08a9384224d, 0x000008a7711f0b27,
  0x0009022d72874908, 0x0009022d7293dca0, 0x0001e6edc2f9fa42, 0x00000884f1b5589c,
  0x0008dcfe5cc4ca24, 0x0008dcfe5cd15dbc, 0x0001dd6412e9dda0, 0x00000862eb93d1b4,
  0x0008b8b2ee4dd021, 0x0008b8b2ee5a63b9, 0x0001d3ee0aa64e65, 0x0000084153548d4f,
  0x0008954260ac433a, 0x0008954260b8d6d2, 0x0001ca8c3fd19f8b, 0x000008201ee98401,
  0x000872a4253f7402, 0x000872a4254c079a, 0x0001c13f5344c32a, 0x000007ff45844d23,
  0x000850d00a854d25, 0x000850d00a91e0bd, 0x0001b807ee411298, 0x000007debf7ec73c]

/-- The node `a = 7232` passes its test. -/
theorem periodNodeOk_node7232 : periodNodeOk periodBounds226 7232 = true := by
  cega

/-- The node `a = 7233` passes its test. -/
theorem periodNodeOk_node7233 : periodNodeOk periodBounds226 7233 = true := by
  cega

/-- The node `a = 7234` passes its test. -/
theorem periodNodeOk_node7234 : periodNodeOk periodBounds226 7234 = true := by
  cega

/-- The node `a = 7235` passes its test. -/
theorem periodNodeOk_node7235 : periodNodeOk periodBounds226 7235 = true := by
  cega

/-- The node `a = 7236` passes its test. -/
theorem periodNodeOk_node7236 : periodNodeOk periodBounds226 7236 = true := by
  cega

/-- The node `a = 7237` passes its test. -/
theorem periodNodeOk_node7237 : periodNodeOk periodBounds226 7237 = true := by
  cega

/-- The node `a = 7238` passes its test. -/
theorem periodNodeOk_node7238 : periodNodeOk periodBounds226 7238 = true := by
  cega

/-- The node `a = 7239` passes its test. -/
theorem periodNodeOk_node7239 : periodNodeOk periodBounds226 7239 = true := by
  cega

/-- The node `a = 7240` passes its test. -/
theorem periodNodeOk_node7240 : periodNodeOk periodBounds226 7240 = true := by
  cega

/-- The node `a = 7241` passes its test. -/
theorem periodNodeOk_node7241 : periodNodeOk periodBounds226 7241 = true := by
  cega

/-- The node `a = 7242` passes its test. -/
theorem periodNodeOk_node7242 : periodNodeOk periodBounds226 7242 = true := by
  cega

/-- The node `a = 7243` passes its test. -/
theorem periodNodeOk_node7243 : periodNodeOk periodBounds226 7243 = true := by
  cega

/-- The node `a = 7244` passes its test. -/
theorem periodNodeOk_node7244 : periodNodeOk periodBounds226 7244 = true := by
  cega

/-- The node `a = 7245` passes its test. -/
theorem periodNodeOk_node7245 : periodNodeOk periodBounds226 7245 = true := by
  cega

/-- The node `a = 7246` passes its test. -/
theorem periodNodeOk_node7246 : periodNodeOk periodBounds226 7246 = true := by
  cega

/-- The node `a = 7247` passes its test. -/
theorem periodNodeOk_node7247 : periodNodeOk periodBounds226 7247 = true := by
  cega

/-- The node `a = 7248` passes its test. -/
theorem periodNodeOk_node7248 : periodNodeOk periodBounds226 7248 = true := by
  cega

/-- The node `a = 7249` passes its test. -/
theorem periodNodeOk_node7249 : periodNodeOk periodBounds226 7249 = true := by
  cega

/-- The node `a = 7250` passes its test. -/
theorem periodNodeOk_node7250 : periodNodeOk periodBounds226 7250 = true := by
  cega

/-- The node `a = 7251` passes its test. -/
theorem periodNodeOk_node7251 : periodNodeOk periodBounds226 7251 = true := by
  cega

/-- The node `a = 7252` passes its test. -/
theorem periodNodeOk_node7252 : periodNodeOk periodBounds226 7252 = true := by
  cega

/-- The node `a = 7253` passes its test. -/
theorem periodNodeOk_node7253 : periodNodeOk periodBounds226 7253 = true := by
  cega

/-- The node `a = 7254` passes its test. -/
theorem periodNodeOk_node7254 : periodNodeOk periodBounds226 7254 = true := by
  cega

/-- The node `a = 7255` passes its test. -/
theorem periodNodeOk_node7255 : periodNodeOk periodBounds226 7255 = true := by
  cega

/-- The node `a = 7256` passes its test. -/
theorem periodNodeOk_node7256 : periodNodeOk periodBounds226 7256 = true := by
  cega

/-- The node `a = 7257` passes its test. -/
theorem periodNodeOk_node7257 : periodNodeOk periodBounds226 7257 = true := by
  cega

/-- The node `a = 7258` passes its test. -/
theorem periodNodeOk_node7258 : periodNodeOk periodBounds226 7258 = true := by
  cega

/-- The node `a = 7259` passes its test. -/
theorem periodNodeOk_node7259 : periodNodeOk periodBounds226 7259 = true := by
  cega

/-- The node `a = 7260` passes its test. -/
theorem periodNodeOk_node7260 : periodNodeOk periodBounds226 7260 = true := by
  cega

/-- The node `a = 7261` passes its test. -/
theorem periodNodeOk_node7261 : periodNodeOk periodBounds226 7261 = true := by
  cega

/-- The node `a = 7262` passes its test. -/
theorem periodNodeOk_node7262 : periodNodeOk periodBounds226 7262 = true := by
  cega

/-- The node `a = 7263` passes its test. -/
theorem periodNodeOk_node7263 : periodNodeOk periodBounds226 7263 = true := by
  cega

/-- The nodes `7232 ≤ a ≤ 7263` pass their tests. -/
theorem periodNodeOk_block226 (a : ℕ) (h₁ : 7232 ≤ a) (h₂ : a < 7264) :
    periodNodeOk periodBounds226 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7232, periodNodeOk_node7233, periodNodeOk_node7234, periodNodeOk_node7235,
    periodNodeOk_node7236, periodNodeOk_node7237, periodNodeOk_node7238, periodNodeOk_node7239,
    periodNodeOk_node7240, periodNodeOk_node7241, periodNodeOk_node7242, periodNodeOk_node7243,
    periodNodeOk_node7244, periodNodeOk_node7245, periodNodeOk_node7246, periodNodeOk_node7247,
    periodNodeOk_node7248, periodNodeOk_node7249, periodNodeOk_node7250, periodNodeOk_node7251,
    periodNodeOk_node7252, periodNodeOk_node7253, periodNodeOk_node7254, periodNodeOk_node7255,
    periodNodeOk_node7256, periodNodeOk_node7257, periodNodeOk_node7258, periodNodeOk_node7259,
    periodNodeOk_node7260, periodNodeOk_node7261, periodNodeOk_node7262, periodNodeOk_node7263]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
