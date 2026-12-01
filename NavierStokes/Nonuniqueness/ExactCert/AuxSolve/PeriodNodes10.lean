/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 320 to 351 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `320 ≤ a ≤ 351`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds10`: the stored words of the 32 nodes.
* `periodNodeOk_node320` to `periodNodeOk_node351`: one node each.
* `periodNodeOk_block10`: the 32 nodes together.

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

/-- The stored words of the nodes `320` to `351`: four words of 64 bits a node, a node a line. -/
def periodBounds10 : List ℕ := [
  0x000a5f4cfd19a2ae, 0x000a5f4cfd263646, 0x000000108056904c, 0x000000005a6e5d80,
  0x000a5fdde25b8c2e, 0x000a5fdde2681fc6, 0x00000010af0415e9, 0x000000005a0421a4,
  0x000a60a32bae8aa7, 0x000a60a32bbb1e3f, 0x00000010de2aa0c8, 0x00000000599686c1,
  0x000a619400d975b6, 0x000a619400e6094e, 0x000000110dcad2cb, 0x0000000059258269,
  0x000a62a5d260a265, 0x000a62a5d26d35fd, 0x000000113de6afeb, 0x0000000058b11691,
  0x000a63cc8abeb46a, 0x000a63cc8acb4802, 0x000000116e81963d, 0x000000005839521f,
  0x000a64fb1e52cb6b, 0x000a64fb1e5f5f03, 0x000000119f9feba2, 0x0000000057be4eaf,
  0x000a66245d594b1d, 0x000a66245d65deb5, 0x00000011d14692e5, 0x0000000057402c26,
  0x000a673bdb943953, 0x000a673bdba0cceb, 0x00000012037a46b5, 0x0000000056bf0b06,
  0x000a6836baf389d3, 0x000a6836bb001d6b, 0x00000012363efec8, 0x00000000563b06c7,
  0x000a690c2baae888, 0x000a690c2bb77c20, 0x000000126997815a, 0x0000000055b4316f,
  0x000a69b58421f261, 0x000a69b5842e85f9, 0x000000129d8539aa, 0x00000000552a915c,
  0x000a6a2dea9b0b51, 0x000a6a2deaa79ee9, 0x00000012d2085d09, 0x00000000549e21ac,
  0x000a6a71a3b6b154, 0x000a6a71a3c344ec, 0x00000013072056b7, 0x00000000540ed537,
  0x000a6a7d2df55bf5, 0x000a6a7d2e01ef8e, 0x000000133ccc6335, 0x00000000537c9b68,
  0x000a6a4c5e11d9c5, 0x000a6a4c5e1e6d5d, 0x00000013730c3918, 0x0000000052e765ee,
  0x000a69d9affe9589, 0x000a69d9b00b2921, 0x00000013a9e09a38, 0x00000000524f2e0b,
  0x000a691df4c8ff2f, 0x000a691df4d592c7, 0x00000013e14bad2b, 0x0000000051b3f84a,
  0x000a681071605eca, 0x000a6810716cf262, 0x0000001419510b02, 0x000000005115d5da,
  0x000a66a7698d8b2f, 0x000a66a7699a1ec7, 0x0000001451f57dfc, 0x000000005074e340,
  0x000a64d8fa69e268, 0x000a64d8fa767600, 0x000000148b3e7f3f, 0x000000004fd144af,
  0x000a629c156a4a32, 0x000a629c1576ddca, 0x00000014c5319002, 0x000000004f2b20dc,
  0x000a5fe964cfce46, 0x000a5fe964dc61de, 0x00000014ffd392eb, 0x000000004e829b73,
  0x000a5cbbe6554f94, 0x000a5cbbe661e32c, 0x000000153b284a56, 0x000000004dd7d065,
  0x000a591118db7eed, 0x000a591118e81285, 0x0000001577321864, 0x000000004d2ad10e,
  0x000a54e8b2405132, 0x000a54e8b24ce4ca, 0x00000015b3f20f45, 0x000000004c7ba3cb,
  0x000a5043edc63016, 0x000a5043edd2c3ae, 0x00000015f1684e94, 0x000000004bca461d,
  0x000a4b249ae6d09e, 0x000a4b249af36436, 0x000000162f9499ae, 0x000000004b16b0d2,
  0x000a458c229c8590, 0x000a458c22a91928, 0x000000166e77061f, 0x000000004a60dd5e,
  0x000a3f7abafd8e6d, 0x000a3f7abb0a2205, 0x00000016ae109bf0, 0x0000000049a8cb2c,
  0x000a38eef669b7a8, 0x000a38eef6764b40, 0x00000016ee63c463, 0x0000000048ee83c7,
  0x000a31e5c72d9406, 0x000a31e5c73a279e, 0x000000172f746e92, 0x0000000048321cea]

/-- The node `a = 320` passes its test. -/
theorem periodNodeOk_node320 : periodNodeOk periodBounds10 320 = true := by
  cega

/-- The node `a = 321` passes its test. -/
theorem periodNodeOk_node321 : periodNodeOk periodBounds10 321 = true := by
  cega

/-- The node `a = 322` passes its test. -/
theorem periodNodeOk_node322 : periodNodeOk periodBounds10 322 = true := by
  cega

/-- The node `a = 323` passes its test. -/
theorem periodNodeOk_node323 : periodNodeOk periodBounds10 323 = true := by
  cega

/-- The node `a = 324` passes its test. -/
theorem periodNodeOk_node324 : periodNodeOk periodBounds10 324 = true := by
  cega

/-- The node `a = 325` passes its test. -/
theorem periodNodeOk_node325 : periodNodeOk periodBounds10 325 = true := by
  cega

/-- The node `a = 326` passes its test. -/
theorem periodNodeOk_node326 : periodNodeOk periodBounds10 326 = true := by
  cega

/-- The node `a = 327` passes its test. -/
theorem periodNodeOk_node327 : periodNodeOk periodBounds10 327 = true := by
  cega

/-- The node `a = 328` passes its test. -/
theorem periodNodeOk_node328 : periodNodeOk periodBounds10 328 = true := by
  cega

/-- The node `a = 329` passes its test. -/
theorem periodNodeOk_node329 : periodNodeOk periodBounds10 329 = true := by
  cega

/-- The node `a = 330` passes its test. -/
theorem periodNodeOk_node330 : periodNodeOk periodBounds10 330 = true := by
  cega

/-- The node `a = 331` passes its test. -/
theorem periodNodeOk_node331 : periodNodeOk periodBounds10 331 = true := by
  cega

/-- The node `a = 332` passes its test. -/
theorem periodNodeOk_node332 : periodNodeOk periodBounds10 332 = true := by
  cega

/-- The node `a = 333` passes its test. -/
theorem periodNodeOk_node333 : periodNodeOk periodBounds10 333 = true := by
  cega

/-- The node `a = 334` passes its test. -/
theorem periodNodeOk_node334 : periodNodeOk periodBounds10 334 = true := by
  cega

/-- The node `a = 335` passes its test. -/
theorem periodNodeOk_node335 : periodNodeOk periodBounds10 335 = true := by
  cega

/-- The node `a = 336` passes its test. -/
theorem periodNodeOk_node336 : periodNodeOk periodBounds10 336 = true := by
  cega

/-- The node `a = 337` passes its test. -/
theorem periodNodeOk_node337 : periodNodeOk periodBounds10 337 = true := by
  cega

/-- The node `a = 338` passes its test. -/
theorem periodNodeOk_node338 : periodNodeOk periodBounds10 338 = true := by
  cega

/-- The node `a = 339` passes its test. -/
theorem periodNodeOk_node339 : periodNodeOk periodBounds10 339 = true := by
  cega

/-- The node `a = 340` passes its test. -/
theorem periodNodeOk_node340 : periodNodeOk periodBounds10 340 = true := by
  cega

/-- The node `a = 341` passes its test. -/
theorem periodNodeOk_node341 : periodNodeOk periodBounds10 341 = true := by
  cega

/-- The node `a = 342` passes its test. -/
theorem periodNodeOk_node342 : periodNodeOk periodBounds10 342 = true := by
  cega

/-- The node `a = 343` passes its test. -/
theorem periodNodeOk_node343 : periodNodeOk periodBounds10 343 = true := by
  cega

/-- The node `a = 344` passes its test. -/
theorem periodNodeOk_node344 : periodNodeOk periodBounds10 344 = true := by
  cega

/-- The node `a = 345` passes its test. -/
theorem periodNodeOk_node345 : periodNodeOk periodBounds10 345 = true := by
  cega

/-- The node `a = 346` passes its test. -/
theorem periodNodeOk_node346 : periodNodeOk periodBounds10 346 = true := by
  cega

/-- The node `a = 347` passes its test. -/
theorem periodNodeOk_node347 : periodNodeOk periodBounds10 347 = true := by
  cega

/-- The node `a = 348` passes its test. -/
theorem periodNodeOk_node348 : periodNodeOk periodBounds10 348 = true := by
  cega

/-- The node `a = 349` passes its test. -/
theorem periodNodeOk_node349 : periodNodeOk periodBounds10 349 = true := by
  cega

/-- The node `a = 350` passes its test. -/
theorem periodNodeOk_node350 : periodNodeOk periodBounds10 350 = true := by
  cega

/-- The node `a = 351` passes its test. -/
theorem periodNodeOk_node351 : periodNodeOk periodBounds10 351 = true := by
  cega

/-- The nodes `320 ≤ a ≤ 351` pass their tests. -/
theorem periodNodeOk_block10 (a : ℕ) (h₁ : 320 ≤ a) (h₂ : a < 352) :
    periodNodeOk periodBounds10 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node320, periodNodeOk_node321, periodNodeOk_node322, periodNodeOk_node323,
    periodNodeOk_node324, periodNodeOk_node325, periodNodeOk_node326, periodNodeOk_node327,
    periodNodeOk_node328, periodNodeOk_node329, periodNodeOk_node330, periodNodeOk_node331,
    periodNodeOk_node332, periodNodeOk_node333, periodNodeOk_node334, periodNodeOk_node335,
    periodNodeOk_node336, periodNodeOk_node337, periodNodeOk_node338, periodNodeOk_node339,
    periodNodeOk_node340, periodNodeOk_node341, periodNodeOk_node342, periodNodeOk_node343,
    periodNodeOk_node344, periodNodeOk_node345, periodNodeOk_node346, periodNodeOk_node347,
    periodNodeOk_node348, periodNodeOk_node349, periodNodeOk_node350, periodNodeOk_node351]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
