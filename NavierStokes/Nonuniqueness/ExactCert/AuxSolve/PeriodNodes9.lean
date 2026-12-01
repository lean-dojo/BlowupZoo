/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 288 to 319 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `288 ≤ a ≤ 319`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds9`: the stored words of the 32 nodes.
* `periodNodeOk_node288` to `periodNodeOk_node319`: one node each.
* `periodNodeOk_block9`: the 32 nodes together.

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

/-- The stored words of the nodes `288` to `319`: four words of 64 bits a node, a node a line. -/
def periodBounds9 : List ℕ := [
  0x000b872ae07a0b5e, 0x000b872ae0869ef6, 0x0000000b8bb66a02, 0x000000006101cbde,
  0x000b6f129c2e8837, 0x000b6f129c3b1bcf, 0x0000000bad9d3016, 0x0000000060fee5b2,
  0x000b5836bec00a4d, 0x000b5836becc9de5, 0x0000000bcfdcdd8c, 0x0000000060f92588,
  0x000b4291a02266fc, 0x000b4291a02efa94, 0x0000000bf2760755, 0x0000000060f085b0,
  0x000b2e1e590c1ef0, 0x000b2e1e5918b288, 0x0000000c15681cd8, 0x0000000060e4f2eb,
  0x000b1ad86b42b728, 0x000b1ad86b4f4ac0, 0x0000000c38b1be71, 0x0000000060d64fbe,
  0x000b08bb46667f3c, 0x000b08bb467312d4, 0x0000000c5c514336, 0x0000000060c479f7,
  0x000af7c1c35df2f2, 0x000af7c1c36a868a, 0x0000000c804550c8, 0x0000000060af5142,
  0x000ae7e5b320dbaa, 0x000ae7e5b32d6f42, 0x0000000ca48d63d9, 0x000000006096bd5d,
  0x000ad91f9a30c524, 0x000ad91f9a3d58bc, 0x0000000cc92a2b35, 0x00000000607ab285,
  0x000acb66a965759b, 0x000acb66a9720933, 0x0000000cee1da0f5, 0x00000000605b3329,
  0x000abeb0f86351d1, 0x000abeb0f86fe569, 0x0000000d136adc00, 0x0000000060384e92,
  0x000ab2f3f8210c0f, 0x000ab2f3f82d9fa7, 0x0000000d3915a3a0, 0x0000000060121cbf,
  0x000aa82506e59525, 0x000aa82506f228bd, 0x0000000d5f21dce8, 0x000000005fe8b87e,
  0x000a9e3a061794b2, 0x000a9e3a0624284b, 0x0000000d8592f1ec, 0x000000005fbc3900,
  0x000a9529cfcbb13f, 0x000a9529cfd844d7, 0x0000000dac6b5497, 0x000000005f8cac57,
  0x000a8cec6fa3e17c, 0x000a8cec6fb07514, 0x0000000dd3ac38c7, 0x000000005f5a1409,
  0x000a857b0f8e39bf, 0x000a857b0f9acd57, 0x0000000dfb55957d, 0x000000005f24646e,
  0x000a7ecf9a4c4974, 0x000a7ecf9a58dd0c, 0x0000000e23666d4e, 0x000000005eeb86fb,
  0x000a78e427094f47, 0x000a78e42715e2df, 0x0000000e4bdd4e78, 0x000000005eaf5eee,
  0x000a73b24e53589d, 0x000a73b24e5fec35, 0x0000000e74b8eed9, 0x000000005e6fcf64,
  0x000a6f328e8aca6f, 0x000a6f328e975e07, 0x0000000e9df8c16e, 0x000000005e2cc17d,
  0x000a6b5be33c591b, 0x000a6b5be348ecb3, 0x0000000ec79d6474, 0x000000005de62938,
  0x000a6823a89a1452, 0x000a6823a8a6a7ea, 0x0000000ef1a8cfa8, 0x000000005d9c07f4,
  0x000a657dd47c3eae, 0x000a657dd488d246, 0x0000000f1c1e3817, 0x000000005d4e6c14,
  0x000a635d7bf2d375, 0x000a635d7bff670d, 0x0000000f4701af62, 0x000000005cfd6dd9,
  0x000a61b58b1228e5, 0x000a61b58b1ebc7d, 0x0000000f7257936c, 0x000000005ca92a29,
  0x000a6079881ae10f, 0x000a6079882774a7, 0x0000000f9e23ee22, 0x000000005c51bc7d,
  0x000a5f9e36bc9516, 0x000a5f9e36c928ae, 0x0000000fca69e88a, 0x000000005bf7393b,
  0x000a5f19f5c72d4f, 0x000a5f19f5d3c0e7, 0x0000000ff72b705c, 0x000000005b99a9ba,
  0x000a5ee4c082b8f0, 0x000a5ee4c08f4c88, 0x0000001024692465, 0x000000005b390ac8,
  0x000a5ef7d1d16b78, 0x000a5ef7d1ddff10, 0x0000001052228c57, 0x000000005ad54dfa]

/-- The node `a = 288` passes its test. -/
theorem periodNodeOk_node288 : periodNodeOk periodBounds9 288 = true := by
  cega

/-- The node `a = 289` passes its test. -/
theorem periodNodeOk_node289 : periodNodeOk periodBounds9 289 = true := by
  cega

/-- The node `a = 290` passes its test. -/
theorem periodNodeOk_node290 : periodNodeOk periodBounds9 290 = true := by
  cega

/-- The node `a = 291` passes its test. -/
theorem periodNodeOk_node291 : periodNodeOk periodBounds9 291 = true := by
  cega

/-- The node `a = 292` passes its test. -/
theorem periodNodeOk_node292 : periodNodeOk periodBounds9 292 = true := by
  cega

/-- The node `a = 293` passes its test. -/
theorem periodNodeOk_node293 : periodNodeOk periodBounds9 293 = true := by
  cega

/-- The node `a = 294` passes its test. -/
theorem periodNodeOk_node294 : periodNodeOk periodBounds9 294 = true := by
  cega

/-- The node `a = 295` passes its test. -/
theorem periodNodeOk_node295 : periodNodeOk periodBounds9 295 = true := by
  cega

/-- The node `a = 296` passes its test. -/
theorem periodNodeOk_node296 : periodNodeOk periodBounds9 296 = true := by
  cega

/-- The node `a = 297` passes its test. -/
theorem periodNodeOk_node297 : periodNodeOk periodBounds9 297 = true := by
  cega

/-- The node `a = 298` passes its test. -/
theorem periodNodeOk_node298 : periodNodeOk periodBounds9 298 = true := by
  cega

/-- The node `a = 299` passes its test. -/
theorem periodNodeOk_node299 : periodNodeOk periodBounds9 299 = true := by
  cega

/-- The node `a = 300` passes its test. -/
theorem periodNodeOk_node300 : periodNodeOk periodBounds9 300 = true := by
  cega

/-- The node `a = 301` passes its test. -/
theorem periodNodeOk_node301 : periodNodeOk periodBounds9 301 = true := by
  cega

/-- The node `a = 302` passes its test. -/
theorem periodNodeOk_node302 : periodNodeOk periodBounds9 302 = true := by
  cega

/-- The node `a = 303` passes its test. -/
theorem periodNodeOk_node303 : periodNodeOk periodBounds9 303 = true := by
  cega

/-- The node `a = 304` passes its test. -/
theorem periodNodeOk_node304 : periodNodeOk periodBounds9 304 = true := by
  cega

/-- The node `a = 305` passes its test. -/
theorem periodNodeOk_node305 : periodNodeOk periodBounds9 305 = true := by
  cega

/-- The node `a = 306` passes its test. -/
theorem periodNodeOk_node306 : periodNodeOk periodBounds9 306 = true := by
  cega

/-- The node `a = 307` passes its test. -/
theorem periodNodeOk_node307 : periodNodeOk periodBounds9 307 = true := by
  cega

/-- The node `a = 308` passes its test. -/
theorem periodNodeOk_node308 : periodNodeOk periodBounds9 308 = true := by
  cega

/-- The node `a = 309` passes its test. -/
theorem periodNodeOk_node309 : periodNodeOk periodBounds9 309 = true := by
  cega

/-- The node `a = 310` passes its test. -/
theorem periodNodeOk_node310 : periodNodeOk periodBounds9 310 = true := by
  cega

/-- The node `a = 311` passes its test. -/
theorem periodNodeOk_node311 : periodNodeOk periodBounds9 311 = true := by
  cega

/-- The node `a = 312` passes its test. -/
theorem periodNodeOk_node312 : periodNodeOk periodBounds9 312 = true := by
  cega

/-- The node `a = 313` passes its test. -/
theorem periodNodeOk_node313 : periodNodeOk periodBounds9 313 = true := by
  cega

/-- The node `a = 314` passes its test. -/
theorem periodNodeOk_node314 : periodNodeOk periodBounds9 314 = true := by
  cega

/-- The node `a = 315` passes its test. -/
theorem periodNodeOk_node315 : periodNodeOk periodBounds9 315 = true := by
  cega

/-- The node `a = 316` passes its test. -/
theorem periodNodeOk_node316 : periodNodeOk periodBounds9 316 = true := by
  cega

/-- The node `a = 317` passes its test. -/
theorem periodNodeOk_node317 : periodNodeOk periodBounds9 317 = true := by
  cega

/-- The node `a = 318` passes its test. -/
theorem periodNodeOk_node318 : periodNodeOk periodBounds9 318 = true := by
  cega

/-- The node `a = 319` passes its test. -/
theorem periodNodeOk_node319 : periodNodeOk periodBounds9 319 = true := by
  cega

/-- The nodes `288 ≤ a ≤ 319` pass their tests. -/
theorem periodNodeOk_block9 (a : ℕ) (h₁ : 288 ≤ a) (h₂ : a < 320) :
    periodNodeOk periodBounds9 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node288, periodNodeOk_node289, periodNodeOk_node290, periodNodeOk_node291,
    periodNodeOk_node292, periodNodeOk_node293, periodNodeOk_node294, periodNodeOk_node295,
    periodNodeOk_node296, periodNodeOk_node297, periodNodeOk_node298, periodNodeOk_node299,
    periodNodeOk_node300, periodNodeOk_node301, periodNodeOk_node302, periodNodeOk_node303,
    periodNodeOk_node304, periodNodeOk_node305, periodNodeOk_node306, periodNodeOk_node307,
    periodNodeOk_node308, periodNodeOk_node309, periodNodeOk_node310, periodNodeOk_node311,
    periodNodeOk_node312, periodNodeOk_node313, periodNodeOk_node314, periodNodeOk_node315,
    periodNodeOk_node316, periodNodeOk_node317, periodNodeOk_node318, periodNodeOk_node319]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
