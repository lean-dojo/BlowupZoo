/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes4
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 512 to 543 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `512 ≤ a ≤ 543`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `4` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds16`: the stored words of the 32 nodes.
* `periodNodeOk_node512` to `periodNodeOk_node543`: one node each.
* `periodNodeOk_block16`: the 32 nodes together.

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

/-- The stored words of the nodes `512` to `543`: four words of 64 bits a node, a node a line. -/
def periodBounds16 : List ℕ := [
  0x000433e8f4236fb0, 0x000433e8f4300348, 0x000000c150a92a89, 0x00000003243415b1,
  0x000426ad95b811aa, 0x000426ad95c4a542, 0x000000c474d03f76, 0x000000033d4a0a92,
  0x0004197af3be874c, 0x0004197af3cb1ae4, 0x000000c7a80fecb1, 0x00000003570b3f67,
  0x00040c534022df56, 0x00040c53402f72ee, 0x000000caeab9b048, 0x00000003717bc5c3,
  0x0003ff39de58790a, 0x0003ff39de650ca2, 0x000000ce3d1eff82, 0x000000038c9fbe03,
  0x0003f23353d0c792, 0x0003f23353dd5b2b, 0x000000d19f912c01, 0x00000003a87b55b5,
  0x0003e544f3a99523, 0x0003e544f3b628bb, 0x000000d51261b45e, 0x00000003c512c878,
  0x0003d87459117aa7, 0x0003d874591e0e3f, 0x000000d895e2f0cf, 0x00000003e26a6365,
  0x0003cbc6ce5baddb, 0x0003cbc6ce684173, 0x000000dc2a68f873, 0x0000000400868a56,
  0x0003bf40c24d42e8, 0x0003bf40c259d680, 0x000000dfd04a8f32, 0x000000041f6bbe20,
  0x0003b2e56948093f, 0x0003b2e569549cd7, 0x000000e387e1ea60, 0x000000043f1ea27d,
  0x0003a6b69dc0ee01, 0x0003a6b69dcd8199, 0x000000e7518d2338, 0x000000045fa4027f,
  0x00039ab5055aad00, 0x00039ab505674098, 0x000000eb2dae4080, 0x000000048100d2ba,
  0x00038ee07123a84b, 0x00038ee071303be3, 0x000000ef1caad78e, 0x00000004a33a30c7,
  0x0003833862f30c51, 0x0003833862ff9fe9, 0x000000f31eeb5c14, 0x00000004c655606a,
  0x000377bc9a446744, 0x000377bc9a50fadc, 0x000000f734da480f, 0x00000004ea57c718,
  0x00036c6d89c80b5e, 0x00036c6d89d49ef6, 0x000000fb5ee34df7, 0x000000050f46e71b,
  0x0003614c9c66c2f6, 0x0003614c9c73568e, 0x000000ff9d72c556, 0x0000000535285b88,
  0x0003565c3b7c7db0, 0x0003565c3b891148, 0x00000103f0f5751a, 0x000000055c01d626,
  0x00034b9f9618c0fb, 0x00034b9f96255493, 0x0000010859d8ca6f, 0x0000000583d91ffb,
  0x0003411a36f25a38, 0x0003411a36feedd0, 0x0000010cd88b734f, 0x00000005acb41c98,
  0x000336cf814861e5, 0x000336cf8154f57d, 0x000001116d7e3ddf, 0x00000005d698cfaa,
  0x00032cc231d89944, 0x00032cc231e52cdc, 0x0000011619250ecb, 0x00000006018d63d9,
  0x000322f3ff7ac8f6, 0x000322f3ff875c8e, 0x0000011adbf7bb9d, 0x000000062d9831a3,
  0x000319656f6edccc, 0x000319656f7b7064, 0x0000011fb6729c63, 0x000000065abfc4f7,
  0x00031015e5da725c, 0x00031015e5e705f4, 0x00000124a916b7b5, 0x00000006890ae07f,
  0x00030703ede6161b, 0x00030703edf2a9b3, 0x00000129b46982d3, 0x00000006b8807e15,
  0x0002fe2da91ea78c, 0x0002fe2da92b3b24, 0x0000012ed8f44721, 0x00000006e927cc8a,
  0x0002f5914d99d47e, 0x0002f5914da66817, 0x000001341743526d, 0x000000071b082b72,
  0x0002ed2d9784db5a, 0x0002ed2d97916ef2, 0x000001396fe52330, 0x000000074e292626,
  0x0002e50215d42686, 0x0002e50215e0ba1e, 0x0000013ee369c2ff, 0x0000000782926f67,
  0x0002dd0f421dc9ff, 0x0002dd0f422a5d97, 0x000001447262774e, 0x00000007b84bded9]

/-- The node `a = 512` passes its test. -/
theorem periodNodeOk_node512 : periodNodeOk periodBounds16 512 = true := by
  cega

/-- The node `a = 513` passes its test. -/
theorem periodNodeOk_node513 : periodNodeOk periodBounds16 513 = true := by
  cega

/-- The node `a = 514` passes its test. -/
theorem periodNodeOk_node514 : periodNodeOk periodBounds16 514 = true := by
  cega

/-- The node `a = 515` passes its test. -/
theorem periodNodeOk_node515 : periodNodeOk periodBounds16 515 = true := by
  cega

/-- The node `a = 516` passes its test. -/
theorem periodNodeOk_node516 : periodNodeOk periodBounds16 516 = true := by
  cega

/-- The node `a = 517` passes its test. -/
theorem periodNodeOk_node517 : periodNodeOk periodBounds16 517 = true := by
  cega

/-- The node `a = 518` passes its test. -/
theorem periodNodeOk_node518 : periodNodeOk periodBounds16 518 = true := by
  cega

/-- The node `a = 519` passes its test. -/
theorem periodNodeOk_node519 : periodNodeOk periodBounds16 519 = true := by
  cega

/-- The node `a = 520` passes its test. -/
theorem periodNodeOk_node520 : periodNodeOk periodBounds16 520 = true := by
  cega

/-- The node `a = 521` passes its test. -/
theorem periodNodeOk_node521 : periodNodeOk periodBounds16 521 = true := by
  cega

/-- The node `a = 522` passes its test. -/
theorem periodNodeOk_node522 : periodNodeOk periodBounds16 522 = true := by
  cega

/-- The node `a = 523` passes its test. -/
theorem periodNodeOk_node523 : periodNodeOk periodBounds16 523 = true := by
  cega

/-- The node `a = 524` passes its test. -/
theorem periodNodeOk_node524 : periodNodeOk periodBounds16 524 = true := by
  cega

/-- The node `a = 525` passes its test. -/
theorem periodNodeOk_node525 : periodNodeOk periodBounds16 525 = true := by
  cega

/-- The node `a = 526` passes its test. -/
theorem periodNodeOk_node526 : periodNodeOk periodBounds16 526 = true := by
  cega

/-- The node `a = 527` passes its test. -/
theorem periodNodeOk_node527 : periodNodeOk periodBounds16 527 = true := by
  cega

/-- The node `a = 528` passes its test. -/
theorem periodNodeOk_node528 : periodNodeOk periodBounds16 528 = true := by
  cega

/-- The node `a = 529` passes its test. -/
theorem periodNodeOk_node529 : periodNodeOk periodBounds16 529 = true := by
  cega

/-- The node `a = 530` passes its test. -/
theorem periodNodeOk_node530 : periodNodeOk periodBounds16 530 = true := by
  cega

/-- The node `a = 531` passes its test. -/
theorem periodNodeOk_node531 : periodNodeOk periodBounds16 531 = true := by
  cega

/-- The node `a = 532` passes its test. -/
theorem periodNodeOk_node532 : periodNodeOk periodBounds16 532 = true := by
  cega

/-- The node `a = 533` passes its test. -/
theorem periodNodeOk_node533 : periodNodeOk periodBounds16 533 = true := by
  cega

/-- The node `a = 534` passes its test. -/
theorem periodNodeOk_node534 : periodNodeOk periodBounds16 534 = true := by
  cega

/-- The node `a = 535` passes its test. -/
theorem periodNodeOk_node535 : periodNodeOk periodBounds16 535 = true := by
  cega

/-- The node `a = 536` passes its test. -/
theorem periodNodeOk_node536 : periodNodeOk periodBounds16 536 = true := by
  cega

/-- The node `a = 537` passes its test. -/
theorem periodNodeOk_node537 : periodNodeOk periodBounds16 537 = true := by
  cega

/-- The node `a = 538` passes its test. -/
theorem periodNodeOk_node538 : periodNodeOk periodBounds16 538 = true := by
  cega

/-- The node `a = 539` passes its test. -/
theorem periodNodeOk_node539 : periodNodeOk periodBounds16 539 = true := by
  cega

/-- The node `a = 540` passes its test. -/
theorem periodNodeOk_node540 : periodNodeOk periodBounds16 540 = true := by
  cega

/-- The node `a = 541` passes its test. -/
theorem periodNodeOk_node541 : periodNodeOk periodBounds16 541 = true := by
  cega

/-- The node `a = 542` passes its test. -/
theorem periodNodeOk_node542 : periodNodeOk periodBounds16 542 = true := by
  cega

/-- The node `a = 543` passes its test. -/
theorem periodNodeOk_node543 : periodNodeOk periodBounds16 543 = true := by
  cega

/-- The nodes `512 ≤ a ≤ 543` pass their tests. -/
theorem periodNodeOk_block16 (a : ℕ) (h₁ : 512 ≤ a) (h₂ : a < 544) :
    periodNodeOk periodBounds16 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node512, periodNodeOk_node513, periodNodeOk_node514, periodNodeOk_node515,
    periodNodeOk_node516, periodNodeOk_node517, periodNodeOk_node518, periodNodeOk_node519,
    periodNodeOk_node520, periodNodeOk_node521, periodNodeOk_node522, periodNodeOk_node523,
    periodNodeOk_node524, periodNodeOk_node525, periodNodeOk_node526, periodNodeOk_node527,
    periodNodeOk_node528, periodNodeOk_node529, periodNodeOk_node530, periodNodeOk_node531,
    periodNodeOk_node532, periodNodeOk_node533, periodNodeOk_node534, periodNodeOk_node535,
    periodNodeOk_node536, periodNodeOk_node537, periodNodeOk_node538, periodNodeOk_node539,
    periodNodeOk_node540, periodNodeOk_node541, periodNodeOk_node542, periodNodeOk_node543]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
