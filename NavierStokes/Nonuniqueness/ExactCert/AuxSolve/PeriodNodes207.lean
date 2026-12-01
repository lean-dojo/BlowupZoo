/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes195
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6624 to 6655 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6624 ≤ a ≤ 6655`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `195` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds207`: the stored words of the 32 nodes.
* `periodNodeOk_node6624` to `periodNodeOk_node6655`: one node each.
* `periodNodeOk_block207`: the 32 nodes together.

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

/-- The stored words of the nodes `6624` to `6655`: four words of 64 bits a node, a node a line. -/
def periodBounds207 : List ℕ := [
  0x00000991e7743760, 0x00000991e780caf8, 0x000000008d9e56bc, 0x00000000003ee8ba,
  0x000009b2de094b93, 0x000009b2de15df2b, 0x00000000900459b2, 0x00000000003ee8f1,
  0x000009d437125c07, 0x000009d4371eef9f, 0x000000009275c34d, 0x00000000003ee92c,
  0x000009f5eb3d45bd, 0x000009f5eb49d955, 0x0000000094f2be62, 0x00000000003ee96b,
  0x00000a17f741f1bd, 0x00000a17f74e8555, 0x00000000977b7892, 0x00000000003ee9ac,
  0x00000a3a5d02a57f, 0x00000a3a5d0f3917, 0x000000009a1025ce, 0x00000000003ee9ee,
  0x00000a5d238daed3, 0x00000a5d239a426b, 0x000000009cb102e3, 0x00000000003eea32,
  0x00000a8055fa947e, 0x00000a8056072816, 0x000000009f5e565a, 0x00000000003eea76,
  0x00000aa4015e0ae6, 0x00000aa4016a9e7e, 0x00000000a2186f94, 0x00000000003eeaba,
  0x00000ac83244bab6, 0x00000ac832514e4e, 0x00000000a4dfa43e, 0x00000000003eeafe,
  0x00000aecf2417cd4, 0x00000aecf24e106c, 0x00000000a7b44ca9, 0x00000000003eeb43,
  0x00000b1246199702, 0x00000b1246262a9a, 0x00000000aa96bfdd, 0x00000000003eeb8a,
  0x00000b382cf90a28, 0x00000b382d059dc0, 0x00000000ad87503c, 0x00000000003eebd3,
  0x00000b5ea0e0e658, 0x00000b5ea0ed79f0, 0x00000000b0864983, 0x00000000003eec20,
  0x00000b85983d903c, 0x00000b85984a23d4, 0x00000000b393f09b, 0x00000000003eec72,
  0x00000bad0851533d, 0x00000bad085de6d5, 0x00000000b6b0854b, 0x00000000003eecca,
  0x00000bd4e7eecffb, 0x00000bd4e7fb6393, 0x00000000b9dc4581, 0x00000000003eed26,
  0x00000bfd31ea145d, 0x00000bfd31f6a7f5, 0x00000000bd177174, 0x00000000003eed86,
  0x00000c25e6b4043c, 0x00000c25e6c097d4, 0x00000000c0624fc0, 0x00000000003eedea,
  0x00000c4f0cc05bd4, 0x00000c4f0cccef6c, 0x00000000c3bd3098, 0x00000000003eee50,
  0x00000c78af99b95e, 0x00000c78afa64cf6, 0x00000000c7286f51, 0x00000000003eeeb7,
  0x00000ca2ddd1efb0, 0x00000ca2ddde8348, 0x00000000caa471f6, 0x00000000003eef1f,
  0x00000ccda63e8942, 0x00000ccda64b1cda, 0x00000000ce31a6e7, 0x00000000003eef87,
  0x00000cf9151afdc9, 0x00000cf915279161, 0x00000000d1d08113, 0x00000000003eeff0,
  0x00000d2531b24913, 0x00000d2531bedcab, 0x00000000d581739f, 0x00000000003ef05b,
  0x00000d51fd165854, 0x00000d51fd22ebec, 0x00000000d944ede8, 0x00000000003ef0c9,
  0x00000d7f7232c55b, 0x00000d7f723f58f3, 0x00000000dd1b58d1, 0x00000000003ef13d,
  0x00000dad873d7ad6, 0x00000dad874a0e6e, 0x00000000e10515fe, 0x00000000003ef1b7,
  0x00000ddc303ae700, 0x00000ddc30477a98, 0x00000000e502812c, 0x00000000003ef238,
  0x00000e0b620cef5f, 0x00000e0b621982f7, 0x00000000e913f36a, 0x00000000003ef2c1,
  0x00000e3b15620725, 0x00000e3b156e9abd, 0x00000000ed39c78a, 0x00000000003ef350,
  0x00000e6b48dd0b9c, 0x00000e6b48e99f34, 0x00000000f1745ed3, 0x00000000003ef3e5]

/-- The node `a = 6624` passes its test. -/
theorem periodNodeOk_node6624 : periodNodeOk periodBounds207 6624 = true := by
  cega

/-- The node `a = 6625` passes its test. -/
theorem periodNodeOk_node6625 : periodNodeOk periodBounds207 6625 = true := by
  cega

/-- The node `a = 6626` passes its test. -/
theorem periodNodeOk_node6626 : periodNodeOk periodBounds207 6626 = true := by
  cega

/-- The node `a = 6627` passes its test. -/
theorem periodNodeOk_node6627 : periodNodeOk periodBounds207 6627 = true := by
  cega

/-- The node `a = 6628` passes its test. -/
theorem periodNodeOk_node6628 : periodNodeOk periodBounds207 6628 = true := by
  cega

/-- The node `a = 6629` passes its test. -/
theorem periodNodeOk_node6629 : periodNodeOk periodBounds207 6629 = true := by
  cega

/-- The node `a = 6630` passes its test. -/
theorem periodNodeOk_node6630 : periodNodeOk periodBounds207 6630 = true := by
  cega

/-- The node `a = 6631` passes its test. -/
theorem periodNodeOk_node6631 : periodNodeOk periodBounds207 6631 = true := by
  cega

/-- The node `a = 6632` passes its test. -/
theorem periodNodeOk_node6632 : periodNodeOk periodBounds207 6632 = true := by
  cega

/-- The node `a = 6633` passes its test. -/
theorem periodNodeOk_node6633 : periodNodeOk periodBounds207 6633 = true := by
  cega

/-- The node `a = 6634` passes its test. -/
theorem periodNodeOk_node6634 : periodNodeOk periodBounds207 6634 = true := by
  cega

/-- The node `a = 6635` passes its test. -/
theorem periodNodeOk_node6635 : periodNodeOk periodBounds207 6635 = true := by
  cega

/-- The node `a = 6636` passes its test. -/
theorem periodNodeOk_node6636 : periodNodeOk periodBounds207 6636 = true := by
  cega

/-- The node `a = 6637` passes its test. -/
theorem periodNodeOk_node6637 : periodNodeOk periodBounds207 6637 = true := by
  cega

/-- The node `a = 6638` passes its test. -/
theorem periodNodeOk_node6638 : periodNodeOk periodBounds207 6638 = true := by
  cega

/-- The node `a = 6639` passes its test. -/
theorem periodNodeOk_node6639 : periodNodeOk periodBounds207 6639 = true := by
  cega

/-- The node `a = 6640` passes its test. -/
theorem periodNodeOk_node6640 : periodNodeOk periodBounds207 6640 = true := by
  cega

/-- The node `a = 6641` passes its test. -/
theorem periodNodeOk_node6641 : periodNodeOk periodBounds207 6641 = true := by
  cega

/-- The node `a = 6642` passes its test. -/
theorem periodNodeOk_node6642 : periodNodeOk periodBounds207 6642 = true := by
  cega

/-- The node `a = 6643` passes its test. -/
theorem periodNodeOk_node6643 : periodNodeOk periodBounds207 6643 = true := by
  cega

/-- The node `a = 6644` passes its test. -/
theorem periodNodeOk_node6644 : periodNodeOk periodBounds207 6644 = true := by
  cega

/-- The node `a = 6645` passes its test. -/
theorem periodNodeOk_node6645 : periodNodeOk periodBounds207 6645 = true := by
  cega

/-- The node `a = 6646` passes its test. -/
theorem periodNodeOk_node6646 : periodNodeOk periodBounds207 6646 = true := by
  cega

/-- The node `a = 6647` passes its test. -/
theorem periodNodeOk_node6647 : periodNodeOk periodBounds207 6647 = true := by
  cega

/-- The node `a = 6648` passes its test. -/
theorem periodNodeOk_node6648 : periodNodeOk periodBounds207 6648 = true := by
  cega

/-- The node `a = 6649` passes its test. -/
theorem periodNodeOk_node6649 : periodNodeOk periodBounds207 6649 = true := by
  cega

/-- The node `a = 6650` passes its test. -/
theorem periodNodeOk_node6650 : periodNodeOk periodBounds207 6650 = true := by
  cega

/-- The node `a = 6651` passes its test. -/
theorem periodNodeOk_node6651 : periodNodeOk periodBounds207 6651 = true := by
  cega

/-- The node `a = 6652` passes its test. -/
theorem periodNodeOk_node6652 : periodNodeOk periodBounds207 6652 = true := by
  cega

/-- The node `a = 6653` passes its test. -/
theorem periodNodeOk_node6653 : periodNodeOk periodBounds207 6653 = true := by
  cega

/-- The node `a = 6654` passes its test. -/
theorem periodNodeOk_node6654 : periodNodeOk periodBounds207 6654 = true := by
  cega

/-- The node `a = 6655` passes its test. -/
theorem periodNodeOk_node6655 : periodNodeOk periodBounds207 6655 = true := by
  cega

/-- The nodes `6624 ≤ a ≤ 6655` pass their tests. -/
theorem periodNodeOk_block207 (a : ℕ) (h₁ : 6624 ≤ a) (h₂ : a < 6656) :
    periodNodeOk periodBounds207 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6624, periodNodeOk_node6625, periodNodeOk_node6626, periodNodeOk_node6627,
    periodNodeOk_node6628, periodNodeOk_node6629, periodNodeOk_node6630, periodNodeOk_node6631,
    periodNodeOk_node6632, periodNodeOk_node6633, periodNodeOk_node6634, periodNodeOk_node6635,
    periodNodeOk_node6636, periodNodeOk_node6637, periodNodeOk_node6638, periodNodeOk_node6639,
    periodNodeOk_node6640, periodNodeOk_node6641, periodNodeOk_node6642, periodNodeOk_node6643,
    periodNodeOk_node6644, periodNodeOk_node6645, periodNodeOk_node6646, periodNodeOk_node6647,
    periodNodeOk_node6648, periodNodeOk_node6649, periodNodeOk_node6650, periodNodeOk_node6651,
    periodNodeOk_node6652, periodNodeOk_node6653, periodNodeOk_node6654, periodNodeOk_node6655]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
