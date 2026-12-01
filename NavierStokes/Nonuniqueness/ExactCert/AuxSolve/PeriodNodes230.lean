/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes218
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7360 to 7391 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7360 ≤ a ≤ 7391`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `218` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds230`: the stored words of the 32 nodes.
* `periodNodeOk_node7360` to `periodNodeOk_node7391`: one node each.
* `periodNodeOk_block230`: the 32 nodes together.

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

/-- The stored words of the nodes `7360` to `7391`: four words of 64 bits a node, a node a line. -/
def periodBounds230 : List ℕ := [
  0x000376d8a6491686, 0x000376d8a655aa1f, 0x00001f43a7802b8c, 0x000000d8bd920d85,
  0x000373b65746e920, 0x000373b657537cb8, 0x00001e624fde4dcb, 0x000000d3250af294,
  0x00037098c127da43, 0x00037098c1346ddb, 0x00001d87aba15e47, 0x000000cdb1dc6cd3,
  0x00036d7f7c0fb839, 0x00036d7f7c1c4bd1, 0x00001cb38747a9e2, 0x000000c863166659,
  0x00036a6a2bf3f465, 0x00036a6a2c0087fd, 0x00001be5b0c0cbe0, 0x000000c337cdb6a4,
  0x000367588717e5d6, 0x000367588724796e, 0x00001b1df762b6ce, 0x000000be2f1c3a0f,
  0x0003644a5c6a1bb7, 0x0003644a5c76af4f, 0x00001a5c2bdf25b2, 0x000000b94820dd57,
  0x0003613f97d0d28b, 0x0003613f97dd6623, 0x000019a0203a150b, 0x000000b481ff99f5,
  0x00035e3842fec196, 0x00035e38430b552e, 0x000018e9a7c1a54b, 0x000000afdbe1630b,
  0x00035b34825801b9, 0x00035b3482649551, 0x000018389707781c, 0x000000ab54f405d6,
  0x000358348e741bcf, 0x000358348e80af67, 0x0000178cc3db48a7, 0x000000a6ec6a02cf,
  0x00035538ab9f1ece, 0x00035538ababb266, 0x000016e605463ecd, 0x000000a2a17a65e9,
  0x000352412134055f, 0x00035241214098f7, 0x0000164433865af6, 0x0000009e7360a41b,
  0x00034f4e32b80220, 0x00034f4e32c495b8, 0x000015a728095a92, 0x0000009a615c82ce,
  0x00034c601c444acf, 0x00034c601c50de67, 0x0000150ebd669aba, 0x000000966ab20b51,
  0x0003497713183b21, 0x000349771324ceba, 0x0000147acf57bd64, 0x000000928ea98992,
  0x000346934a39c507, 0x000346934a46589f, 0x000013eb3ab01fff, 0x0000008ecc8f92ae,
  0x000343b4fa040de2, 0x000343b4fa10a17a, 0x0000135fdd537782, 0x0000008b23b50e47,
  0x000340dc68ae40ef, 0x000340dc68bad487, 0x000012d8962c179c, 0x00000087936f3cc7,
  0x00033e09f1747672, 0x00033e09f1810a0a, 0x0000125545217e78, 0x000000841b17b5a5,
  0x00033b3e084c6f8f, 0x00033b3e08590327, 0x000011d5cb0fb105, 0x00000080ba0c5a5a,
  0x0003387938e682b1, 0x0003387938f31649, 0x0000115a09bfc89b, 0x0000007d6faf3d6d,
  0x000335bc20ea2490, 0x000335bc20f6b828, 0x000010e1e3e1d450, 0x0000007a3b667f4b,
  0x00033307668adc04, 0x0003330766976f9c, 0x0000106d3d07ec66, 0x000000771c9c2507,
  0x0003305bad6d32ae, 0x0003305bad79c646, 0x00000ffbf9a21b9d, 0x0000007412bdee13,
  0x00032db98c2ec2ae, 0x00032db98c3b5646, 0x00000f8dfefa9d85, 0x000000711d3d2e33,
  0x00032b2184bcafd9, 0x00032b2184c94371, 0x00000f233331e8ca, 0x0000006e3b8eafc8,
  0x00032894010e4e75, 0x00032894011ae20d, 0x00000ebb7d3a127b, 0x0000006b6d2aa08e,
  0x0003261154f50ffe, 0x000326115501a396, 0x00000e56c4d144e5, 0x00000068b18c88a9,
  0x00032399c4a17ff1, 0x00032399c4ae1389, 0x00000df4f27b4067, 0x0000006608334983,
  0x0003212d8e6bdd3a, 0x0003212d8e7870d2, 0x00000d95ef7a1890, 0x0000006370a12063,
  0x00031eccf5994b92, 0x00031eccf5a5df2a, 0x00000d39a5c68f67, 0x00000060ea5ba7fe]

/-- The node `a = 7360` passes its test. -/
theorem periodNodeOk_node7360 : periodNodeOk periodBounds230 7360 = true := by
  cega

/-- The node `a = 7361` passes its test. -/
theorem periodNodeOk_node7361 : periodNodeOk periodBounds230 7361 = true := by
  cega

/-- The node `a = 7362` passes its test. -/
theorem periodNodeOk_node7362 : periodNodeOk periodBounds230 7362 = true := by
  cega

/-- The node `a = 7363` passes its test. -/
theorem periodNodeOk_node7363 : periodNodeOk periodBounds230 7363 = true := by
  cega

/-- The node `a = 7364` passes its test. -/
theorem periodNodeOk_node7364 : periodNodeOk periodBounds230 7364 = true := by
  cega

/-- The node `a = 7365` passes its test. -/
theorem periodNodeOk_node7365 : periodNodeOk periodBounds230 7365 = true := by
  cega

/-- The node `a = 7366` passes its test. -/
theorem periodNodeOk_node7366 : periodNodeOk periodBounds230 7366 = true := by
  cega

/-- The node `a = 7367` passes its test. -/
theorem periodNodeOk_node7367 : periodNodeOk periodBounds230 7367 = true := by
  cega

/-- The node `a = 7368` passes its test. -/
theorem periodNodeOk_node7368 : periodNodeOk periodBounds230 7368 = true := by
  cega

/-- The node `a = 7369` passes its test. -/
theorem periodNodeOk_node7369 : periodNodeOk periodBounds230 7369 = true := by
  cega

/-- The node `a = 7370` passes its test. -/
theorem periodNodeOk_node7370 : periodNodeOk periodBounds230 7370 = true := by
  cega

/-- The node `a = 7371` passes its test. -/
theorem periodNodeOk_node7371 : periodNodeOk periodBounds230 7371 = true := by
  cega

/-- The node `a = 7372` passes its test. -/
theorem periodNodeOk_node7372 : periodNodeOk periodBounds230 7372 = true := by
  cega

/-- The node `a = 7373` passes its test. -/
theorem periodNodeOk_node7373 : periodNodeOk periodBounds230 7373 = true := by
  cega

/-- The node `a = 7374` passes its test. -/
theorem periodNodeOk_node7374 : periodNodeOk periodBounds230 7374 = true := by
  cega

/-- The node `a = 7375` passes its test. -/
theorem periodNodeOk_node7375 : periodNodeOk periodBounds230 7375 = true := by
  cega

/-- The node `a = 7376` passes its test. -/
theorem periodNodeOk_node7376 : periodNodeOk periodBounds230 7376 = true := by
  cega

/-- The node `a = 7377` passes its test. -/
theorem periodNodeOk_node7377 : periodNodeOk periodBounds230 7377 = true := by
  cega

/-- The node `a = 7378` passes its test. -/
theorem periodNodeOk_node7378 : periodNodeOk periodBounds230 7378 = true := by
  cega

/-- The node `a = 7379` passes its test. -/
theorem periodNodeOk_node7379 : periodNodeOk periodBounds230 7379 = true := by
  cega

/-- The node `a = 7380` passes its test. -/
theorem periodNodeOk_node7380 : periodNodeOk periodBounds230 7380 = true := by
  cega

/-- The node `a = 7381` passes its test. -/
theorem periodNodeOk_node7381 : periodNodeOk periodBounds230 7381 = true := by
  cega

/-- The node `a = 7382` passes its test. -/
theorem periodNodeOk_node7382 : periodNodeOk periodBounds230 7382 = true := by
  cega

/-- The node `a = 7383` passes its test. -/
theorem periodNodeOk_node7383 : periodNodeOk periodBounds230 7383 = true := by
  cega

/-- The node `a = 7384` passes its test. -/
theorem periodNodeOk_node7384 : periodNodeOk periodBounds230 7384 = true := by
  cega

/-- The node `a = 7385` passes its test. -/
theorem periodNodeOk_node7385 : periodNodeOk periodBounds230 7385 = true := by
  cega

/-- The node `a = 7386` passes its test. -/
theorem periodNodeOk_node7386 : periodNodeOk periodBounds230 7386 = true := by
  cega

/-- The node `a = 7387` passes its test. -/
theorem periodNodeOk_node7387 : periodNodeOk periodBounds230 7387 = true := by
  cega

/-- The node `a = 7388` passes its test. -/
theorem periodNodeOk_node7388 : periodNodeOk periodBounds230 7388 = true := by
  cega

/-- The node `a = 7389` passes its test. -/
theorem periodNodeOk_node7389 : periodNodeOk periodBounds230 7389 = true := by
  cega

/-- The node `a = 7390` passes its test. -/
theorem periodNodeOk_node7390 : periodNodeOk periodBounds230 7390 = true := by
  cega

/-- The node `a = 7391` passes its test. -/
theorem periodNodeOk_node7391 : periodNodeOk periodBounds230 7391 = true := by
  cega

/-- The nodes `7360 ≤ a ≤ 7391` pass their tests. -/
theorem periodNodeOk_block230 (a : ℕ) (h₁ : 7360 ≤ a) (h₂ : a < 7392) :
    periodNodeOk periodBounds230 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7360, periodNodeOk_node7361, periodNodeOk_node7362, periodNodeOk_node7363,
    periodNodeOk_node7364, periodNodeOk_node7365, periodNodeOk_node7366, periodNodeOk_node7367,
    periodNodeOk_node7368, periodNodeOk_node7369, periodNodeOk_node7370, periodNodeOk_node7371,
    periodNodeOk_node7372, periodNodeOk_node7373, periodNodeOk_node7374, periodNodeOk_node7375,
    periodNodeOk_node7376, periodNodeOk_node7377, periodNodeOk_node7378, periodNodeOk_node7379,
    periodNodeOk_node7380, periodNodeOk_node7381, periodNodeOk_node7382, periodNodeOk_node7383,
    periodNodeOk_node7384, periodNodeOk_node7385, periodNodeOk_node7386, periodNodeOk_node7387,
    periodNodeOk_node7388, periodNodeOk_node7389, periodNodeOk_node7390, periodNodeOk_node7391]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
