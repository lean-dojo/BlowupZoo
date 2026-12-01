/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes172
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5888 to 5919 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5888 ≤ a ≤ 5919`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `172` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds184`: the stored words of the 32 nodes.
* `periodNodeOk_node5888` to `periodNodeOk_node5919`: one node each.
* `periodNodeOk_block184`: the 32 nodes together.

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

/-- The stored words of the nodes `5888` to `5919`: four words of 64 bits a node, a node a line. -/
def periodBounds184 : List ℕ := [
  0x0000000e723c6118, 0x0000000e7248f4b0, 0x000000000040af9c, 0x00000000003ee1f4,
  0x0000000e3b18c057, 0x0000000e3b2553ef, 0x0000000000409ab1, 0x00000000003ee1f4,
  0x0000000e042a283a, 0x0000000e0436bbd2, 0x00000000004086b2, 0x00000000003ee1f4,
  0x0000000dcd7b3c19, 0x0000000dcd87cfb1, 0x00000000004073ac, 0x00000000003ee1f4,
  0x0000000d97209f24, 0x0000000d972d32bc, 0x000000000040619e, 0x00000000003ee1f4,
  0x0000000d61343fbd, 0x0000000d6140d355, 0x0000000000405078, 0x00000000003ee1f4,
  0x0000000d2bcfa34e, 0x0000000d2bdc36e6, 0x0000000000404020, 0x00000000003ee1f4,
  0x0000000cf70670b2, 0x0000000cf713044a, 0x0000000000403076, 0x00000000003ee1f4,
  0x0000000cc2e2603c, 0x0000000cc2eef3d4, 0x0000000000402157, 0x00000000003ee1f4,
  0x0000000c8f6164a4, 0x0000000c8f6df83c, 0x00000000004012a8, 0x00000000003ee1f4,
  0x0000000c5c76622f, 0x0000000c5c82f5c7, 0x0000000000400457, 0x00000000003ee1f4,
  0x0000000c2a0c3c7a, 0x0000000c2a18d012, 0x00000000003ff660, 0x00000000003ee1f4,
  0x0000000bf80a84a9, 0x0000000bf8171841, 0x00000000003fe8ca, 0x00000000003ee1f4,
  0x0000000bc65abc9f, 0x0000000bc6675037, 0x00000000003fdba8, 0x00000000003ee1f4,
  0x0000000b94ed0a23, 0x0000000b94f99dbb, 0x00000000003fcf0c, 0x00000000003ee1f4,
  0x0000000b63bb5c07, 0x0000000b63c7ef9f, 0x00000000003fc30a, 0x00000000003ee1f4,
  0x0000000b32ca6109, 0x0000000b32d6f4a1, 0x00000000003fb7ae, 0x00000000003ee1f4,
  0x0000000b02282d95, 0x0000000b0234c12d, 0x00000000003facf8, 0x00000000003ee1f4,
  0x0000000ad1e8edde, 0x0000000ad1f58176, 0x00000000003fa2e2, 0x00000000003ee1f4,
  0x0000000aa222686a, 0x0000000aa22efc02, 0x00000000003f995a, 0x00000000003ee1f4,
  0x0000000a72e74e1d, 0x0000000a72f3e1b5, 0x00000000003f904a, 0x00000000003ee1f4,
  0x0000000a4443569e, 0x0000000a444fea36, 0x00000000003f8799, 0x00000000003ee1f4,
  0x0000000a1638f4aa, 0x0000000a16458842, 0x00000000003f7f31, 0x00000000003ee1f4,
  0x00000009e8c11256, 0x00000009e8cda5ee, 0x00000000003f7704, 0x00000000003ee1f4,
  0x00000009bbccd459, 0x00000009bbd967f1, 0x00000000003f6f0a, 0x00000000003ee1f4,
  0x000000098f48f561, 0x000000098f5588fa, 0x00000000003f6749, 0x00000000003ee1f4,
  0x000000096321f5f7, 0x00000009632e898f, 0x00000000003f5fc9, 0x00000000003ee1f4,
  0x0000000937483582, 0x000000093754c91a, 0x00000000003f589b, 0x00000000003ee1f4,
  0x000000090bb31561, 0x000000090bbfa8f9, 0x00000000003f51cb, 0x00000000003ee1f4,
  0x00000008e06283f0, 0x00000008e06f1788, 0x00000000003f4b63, 0x00000000003ee1f4,
  0x00000008b55eab6b, 0x00000008b56b3f03, 0x00000000003f4568, 0x00000000003ee1f4,
  0x000000088ab5e88c, 0x000000088ac27c24, 0x00000000003f3fd4, 0x00000000003ee1f4]

/-- The node `a = 5888` passes its test. -/
theorem periodNodeOk_node5888 : periodNodeOk periodBounds184 5888 = true := by
  cega

/-- The node `a = 5889` passes its test. -/
theorem periodNodeOk_node5889 : periodNodeOk periodBounds184 5889 = true := by
  cega

/-- The node `a = 5890` passes its test. -/
theorem periodNodeOk_node5890 : periodNodeOk periodBounds184 5890 = true := by
  cega

/-- The node `a = 5891` passes its test. -/
theorem periodNodeOk_node5891 : periodNodeOk periodBounds184 5891 = true := by
  cega

/-- The node `a = 5892` passes its test. -/
theorem periodNodeOk_node5892 : periodNodeOk periodBounds184 5892 = true := by
  cega

/-- The node `a = 5893` passes its test. -/
theorem periodNodeOk_node5893 : periodNodeOk periodBounds184 5893 = true := by
  cega

/-- The node `a = 5894` passes its test. -/
theorem periodNodeOk_node5894 : periodNodeOk periodBounds184 5894 = true := by
  cega

/-- The node `a = 5895` passes its test. -/
theorem periodNodeOk_node5895 : periodNodeOk periodBounds184 5895 = true := by
  cega

/-- The node `a = 5896` passes its test. -/
theorem periodNodeOk_node5896 : periodNodeOk periodBounds184 5896 = true := by
  cega

/-- The node `a = 5897` passes its test. -/
theorem periodNodeOk_node5897 : periodNodeOk periodBounds184 5897 = true := by
  cega

/-- The node `a = 5898` passes its test. -/
theorem periodNodeOk_node5898 : periodNodeOk periodBounds184 5898 = true := by
  cega

/-- The node `a = 5899` passes its test. -/
theorem periodNodeOk_node5899 : periodNodeOk periodBounds184 5899 = true := by
  cega

/-- The node `a = 5900` passes its test. -/
theorem periodNodeOk_node5900 : periodNodeOk periodBounds184 5900 = true := by
  cega

/-- The node `a = 5901` passes its test. -/
theorem periodNodeOk_node5901 : periodNodeOk periodBounds184 5901 = true := by
  cega

/-- The node `a = 5902` passes its test. -/
theorem periodNodeOk_node5902 : periodNodeOk periodBounds184 5902 = true := by
  cega

/-- The node `a = 5903` passes its test. -/
theorem periodNodeOk_node5903 : periodNodeOk periodBounds184 5903 = true := by
  cega

/-- The node `a = 5904` passes its test. -/
theorem periodNodeOk_node5904 : periodNodeOk periodBounds184 5904 = true := by
  cega

/-- The node `a = 5905` passes its test. -/
theorem periodNodeOk_node5905 : periodNodeOk periodBounds184 5905 = true := by
  cega

/-- The node `a = 5906` passes its test. -/
theorem periodNodeOk_node5906 : periodNodeOk periodBounds184 5906 = true := by
  cega

/-- The node `a = 5907` passes its test. -/
theorem periodNodeOk_node5907 : periodNodeOk periodBounds184 5907 = true := by
  cega

/-- The node `a = 5908` passes its test. -/
theorem periodNodeOk_node5908 : periodNodeOk periodBounds184 5908 = true := by
  cega

/-- The node `a = 5909` passes its test. -/
theorem periodNodeOk_node5909 : periodNodeOk periodBounds184 5909 = true := by
  cega

/-- The node `a = 5910` passes its test. -/
theorem periodNodeOk_node5910 : periodNodeOk periodBounds184 5910 = true := by
  cega

/-- The node `a = 5911` passes its test. -/
theorem periodNodeOk_node5911 : periodNodeOk periodBounds184 5911 = true := by
  cega

/-- The node `a = 5912` passes its test. -/
theorem periodNodeOk_node5912 : periodNodeOk periodBounds184 5912 = true := by
  cega

/-- The node `a = 5913` passes its test. -/
theorem periodNodeOk_node5913 : periodNodeOk periodBounds184 5913 = true := by
  cega

/-- The node `a = 5914` passes its test. -/
theorem periodNodeOk_node5914 : periodNodeOk periodBounds184 5914 = true := by
  cega

/-- The node `a = 5915` passes its test. -/
theorem periodNodeOk_node5915 : periodNodeOk periodBounds184 5915 = true := by
  cega

/-- The node `a = 5916` passes its test. -/
theorem periodNodeOk_node5916 : periodNodeOk periodBounds184 5916 = true := by
  cega

/-- The node `a = 5917` passes its test. -/
theorem periodNodeOk_node5917 : periodNodeOk periodBounds184 5917 = true := by
  cega

/-- The node `a = 5918` passes its test. -/
theorem periodNodeOk_node5918 : periodNodeOk periodBounds184 5918 = true := by
  cega

/-- The node `a = 5919` passes its test. -/
theorem periodNodeOk_node5919 : periodNodeOk periodBounds184 5919 = true := by
  cega

/-- The nodes `5888 ≤ a ≤ 5919` pass their tests. -/
theorem periodNodeOk_block184 (a : ℕ) (h₁ : 5888 ≤ a) (h₂ : a < 5920) :
    periodNodeOk periodBounds184 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5888, periodNodeOk_node5889, periodNodeOk_node5890, periodNodeOk_node5891,
    periodNodeOk_node5892, periodNodeOk_node5893, periodNodeOk_node5894, periodNodeOk_node5895,
    periodNodeOk_node5896, periodNodeOk_node5897, periodNodeOk_node5898, periodNodeOk_node5899,
    periodNodeOk_node5900, periodNodeOk_node5901, periodNodeOk_node5902, periodNodeOk_node5903,
    periodNodeOk_node5904, periodNodeOk_node5905, periodNodeOk_node5906, periodNodeOk_node5907,
    periodNodeOk_node5908, periodNodeOk_node5909, periodNodeOk_node5910, periodNodeOk_node5911,
    periodNodeOk_node5912, periodNodeOk_node5913, periodNodeOk_node5914, periodNodeOk_node5915,
    periodNodeOk_node5916, periodNodeOk_node5917, periodNodeOk_node5918, periodNodeOk_node5919]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
