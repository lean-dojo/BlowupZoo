/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 352 to 383 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `352 ≤ a ≤ 383`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds11`: the stored words of the 32 nodes.
* `periodNodeOk_node352` to `periodNodeOk_node383`: one node each.
* `periodNodeOk_block11`: the 32 nodes together.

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

/-- The stored words of the nodes `352` to `383`: four words of 64 bits a node, a node a line. -/
def periodBounds11 : List ℕ := [
  0x000a2a5af6e55087, 0x000a2a5af6f1e41f, 0x000000177147e185, 0x000000004773b80b,
  0x000a2249f776c2bb, 0x000a2249f7835653, 0x00000017b3e445a0, 0x0000000046b37f7d,
  0x000a19aedf82b6bf, 0x000a19aedf8f4a57, 0x00000017f74fff36, 0x0000000045f1a1d6,
  0x000a10875a11cdf9, 0x000a10875a1e6191, 0x000000183b90fea9, 0x00000000452e4c99,
  0x000a06d35387a7ef, 0x000a06d353943b87, 0x0000001880ac2cdb, 0x000000004469a756,
  0x0009fc953c7229e9, 0x0009fc953c7ebd81, 0x00000018c6a514a1, 0x0000000043a3d045,
  0x0009f1d1d28cb142, 0x0009f1d1d29944db, 0x000000190d7ddcbb, 0x0000000042dcdb25,
  0x0009e68f7bcef8a1, 0x0009e68f7bdb8c39, 0x00000019553793fb, 0x000000004214d288,
  0x0009dad558162df6, 0x0009dad55822c18e, 0x000000199dd2bf59, 0x00000000414bbb4c,
  0x0009ceaa3e16e0cc, 0x0009ceaa3e237464, 0x00000019e7500b00, 0x0000000040819989,
  0x0009c213dc46d307, 0x0009c213dc53669f, 0x0000001a31b0f77a, 0x000000003fb675ca,
  0x0009b5162dc9a521, 0x0009b5162dd638ba, 0x0000001a7cf85ce2, 0x000000003eea618a,
  0x0009a7b360769926, 0x0009a7b360832cbe, 0x0000001ac92aa70d, 0x000000003e1d79e0,
  0x000999ec3021a032, 0x000999ec302e33ca, 0x0000001b164dbd25, 0x000000003d4fe7d6,
  0x00098bc0a1c11a5f, 0x00098bc0a1cdadf7, 0x0000001b646899ca, 0x000000003c81de55,
  0x00097d30f423bc06, 0x00097d30f4304f9e, 0x0000001bb382aa68, 0x000000003bb39625,
  0x00096e3e901b5011, 0x00096e3e9027e3a9, 0x0000001c03a318fb, 0x000000003ae548e3,
  0x00095eecc1ff258a, 0x00095eecc20bb923, 0x0000001c54d02873, 0x000000003a172c08,
  0x00094f41127b5363, 0x00094f411287e6fb, 0x0000001ca70ec7f8, 0x0000000039496d24,
  0x00093f432a4ad150, 0x00093f432a5764e8, 0x0000001cfa62754c, 0x00000000387c3007,
  0x00092efc46d1ada9, 0x00092efc46de4141, 0x0000001d4ecd754e, 0x0000000037af8f4d,
  0x00091e765e658831, 0x00091e765e721bc9, 0x0000001da451569f, 0x0000000036e39f24,
  0x00090dbb249f7e80, 0x00090dbb24ac1218, 0x0000001dfaefa1f8, 0x00000000361871b7,
  0x0008fcd325725148, 0x0008fcd3257ee4e0, 0x0000001e52aa91b8, 0x00000000354e1c49,
  0x0008ebc527e0e7ae, 0x0008ebc527ed7b46, 0x0000001eab85a833, 0x000000003484bbda,
  0x0008da95f8d5b3d2, 0x0008da95f8e2476a, 0x0000001f0586039f, 0x0000000033bc7867,
  0x0008c948a7a19e85, 0x0008c948a7ae321d, 0x0000001f60b25cf2, 0x0000000032f585f0,
  0x0008b7df250a1f33, 0x0008b7df2516b2cb, 0x0000001fbd12b19d, 0x0000000032302331,
  0x0008a65b20a1dd9b, 0x0008a65b20ae7133, 0x000000201aafaafe, 0x00000000316c9640,
  0x000894bef2cccafa, 0x000894bef2d95e92, 0x000000207991e4fe, 0x0000000030ab27de,
  0x0008830e5f2e25f7, 0x0008830e5f3ab98f, 0x00000020d9c13cab, 0x000000002fec1e8d,
  0x0008714f0417f20a, 0x0008714f042485a2, 0x000000213b444e1c, 0x000000002f2fba6c]

/-- The node `a = 352` passes its test. -/
theorem periodNodeOk_node352 : periodNodeOk periodBounds11 352 = true := by
  cega

/-- The node `a = 353` passes its test. -/
theorem periodNodeOk_node353 : periodNodeOk periodBounds11 353 = true := by
  cega

/-- The node `a = 354` passes its test. -/
theorem periodNodeOk_node354 : periodNodeOk periodBounds11 354 = true := by
  cega

/-- The node `a = 355` passes its test. -/
theorem periodNodeOk_node355 : periodNodeOk periodBounds11 355 = true := by
  cega

/-- The node `a = 356` passes its test. -/
theorem periodNodeOk_node356 : periodNodeOk periodBounds11 356 = true := by
  cega

/-- The node `a = 357` passes its test. -/
theorem periodNodeOk_node357 : periodNodeOk periodBounds11 357 = true := by
  cega

/-- The node `a = 358` passes its test. -/
theorem periodNodeOk_node358 : periodNodeOk periodBounds11 358 = true := by
  cega

/-- The node `a = 359` passes its test. -/
theorem periodNodeOk_node359 : periodNodeOk periodBounds11 359 = true := by
  cega

/-- The node `a = 360` passes its test. -/
theorem periodNodeOk_node360 : periodNodeOk periodBounds11 360 = true := by
  cega

/-- The node `a = 361` passes its test. -/
theorem periodNodeOk_node361 : periodNodeOk periodBounds11 361 = true := by
  cega

/-- The node `a = 362` passes its test. -/
theorem periodNodeOk_node362 : periodNodeOk periodBounds11 362 = true := by
  cega

/-- The node `a = 363` passes its test. -/
theorem periodNodeOk_node363 : periodNodeOk periodBounds11 363 = true := by
  cega

/-- The node `a = 364` passes its test. -/
theorem periodNodeOk_node364 : periodNodeOk periodBounds11 364 = true := by
  cega

/-- The node `a = 365` passes its test. -/
theorem periodNodeOk_node365 : periodNodeOk periodBounds11 365 = true := by
  cega

/-- The node `a = 366` passes its test. -/
theorem periodNodeOk_node366 : periodNodeOk periodBounds11 366 = true := by
  cega

/-- The node `a = 367` passes its test. -/
theorem periodNodeOk_node367 : periodNodeOk periodBounds11 367 = true := by
  cega

/-- The node `a = 368` passes its test. -/
theorem periodNodeOk_node368 : periodNodeOk periodBounds11 368 = true := by
  cega

/-- The node `a = 369` passes its test. -/
theorem periodNodeOk_node369 : periodNodeOk periodBounds11 369 = true := by
  cega

/-- The node `a = 370` passes its test. -/
theorem periodNodeOk_node370 : periodNodeOk periodBounds11 370 = true := by
  cega

/-- The node `a = 371` passes its test. -/
theorem periodNodeOk_node371 : periodNodeOk periodBounds11 371 = true := by
  cega

/-- The node `a = 372` passes its test. -/
theorem periodNodeOk_node372 : periodNodeOk periodBounds11 372 = true := by
  cega

/-- The node `a = 373` passes its test. -/
theorem periodNodeOk_node373 : periodNodeOk periodBounds11 373 = true := by
  cega

/-- The node `a = 374` passes its test. -/
theorem periodNodeOk_node374 : periodNodeOk periodBounds11 374 = true := by
  cega

/-- The node `a = 375` passes its test. -/
theorem periodNodeOk_node375 : periodNodeOk periodBounds11 375 = true := by
  cega

/-- The node `a = 376` passes its test. -/
theorem periodNodeOk_node376 : periodNodeOk periodBounds11 376 = true := by
  cega

/-- The node `a = 377` passes its test. -/
theorem periodNodeOk_node377 : periodNodeOk periodBounds11 377 = true := by
  cega

/-- The node `a = 378` passes its test. -/
theorem periodNodeOk_node378 : periodNodeOk periodBounds11 378 = true := by
  cega

/-- The node `a = 379` passes its test. -/
theorem periodNodeOk_node379 : periodNodeOk periodBounds11 379 = true := by
  cega

/-- The node `a = 380` passes its test. -/
theorem periodNodeOk_node380 : periodNodeOk periodBounds11 380 = true := by
  cega

/-- The node `a = 381` passes its test. -/
theorem periodNodeOk_node381 : periodNodeOk periodBounds11 381 = true := by
  cega

/-- The node `a = 382` passes its test. -/
theorem periodNodeOk_node382 : periodNodeOk periodBounds11 382 = true := by
  cega

/-- The node `a = 383` passes its test. -/
theorem periodNodeOk_node383 : periodNodeOk periodBounds11 383 = true := by
  cega

/-- The nodes `352 ≤ a ≤ 383` pass their tests. -/
theorem periodNodeOk_block11 (a : ℕ) (h₁ : 352 ≤ a) (h₂ : a < 384) :
    periodNodeOk periodBounds11 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node352, periodNodeOk_node353, periodNodeOk_node354, periodNodeOk_node355,
    periodNodeOk_node356, periodNodeOk_node357, periodNodeOk_node358, periodNodeOk_node359,
    periodNodeOk_node360, periodNodeOk_node361, periodNodeOk_node362, periodNodeOk_node363,
    periodNodeOk_node364, periodNodeOk_node365, periodNodeOk_node366, periodNodeOk_node367,
    periodNodeOk_node368, periodNodeOk_node369, periodNodeOk_node370, periodNodeOk_node371,
    periodNodeOk_node372, periodNodeOk_node373, periodNodeOk_node374, periodNodeOk_node375,
    periodNodeOk_node376, periodNodeOk_node377, periodNodeOk_node378, periodNodeOk_node379,
    periodNodeOk_node380, periodNodeOk_node381, periodNodeOk_node382, periodNodeOk_node383]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
