/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes204
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6912 to 6943 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6912 ≤ a ≤ 6943`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `204` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds216`: the stored words of the 32 nodes.
* `periodNodeOk_node6912` to `periodNodeOk_node6943`: one node each.
* `periodNodeOk_block216`: the 32 nodes together.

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

/-- The stored words of the nodes `6912` to `6943`: four words of 64 bits a node, a node a line. -/
def periodBounds216 : List ℕ := [
  0x0001b64d88732df5, 0x0001b64d887fc18d, 0x000001da9a8538a0, 0x0000000003166968,
  0x0001bc2296a73b67, 0x0001bc2296b3ceff, 0x000001eb15921a1d, 0x000000000339efd4,
  0x0001c20e67ffb3e2, 0x0001c20e680c477a, 0x000001fc345a2547, 0x00000000035f565e,
  0x0001c8113c49d4a5, 0x0001c8113c56683d, 0x0000020dfdf755c7, 0x000000000386b975,
  0x0001ce2b236272a7, 0x0001ce2b236f063f, 0x0000022079db4cd6, 0x0000000003b0383a,
  0x0001d45c0d7d326b, 0x0001d45c0d89c603, 0x00000233afd42897, 0x0000000003dbf464,
  0x0001daa3e304621b, 0x0001daa3e310f5b3, 0x00000247a811cace, 0x00000000040a1208,
  0x0001e1029ee66115, 0x0001e1029ef2f4ad, 0x0000025c6b2b8c22, 0x00000000043ab746,
  0x0001e7786587df07, 0x0001e778659472a0, 0x00000272022652f1, 0x00000000046e0c01,
  0x0001ee05933aa192, 0x0001ee059347352a, 0x00000288767b01f1, 0x0000000004a439ae,
  0x0001f4aabee7b32a, 0x0001f4aabef446c2, 0x0000029fd21d33aa, 0x0000000004dd6b5f,
  0x0001fb68b02f402c, 0x0001fb68b03bd3c4, 0x000002b81f823cf9, 0x000000000519ce0b,
  0x000202404b06d114, 0x000202404b1364ac, 0x000002d169a878a3, 0x000000000559910f,
  0x0002093275394db6, 0x000209327545e14e, 0x000002ebbc1ee78f, 0x00000000059ce6e5,
  0x0002103ffb93ba2d, 0x0002103ffba04dc5, 0x00000307230d3a62, 0x0000000005e405f1,
  0x000217697cac8023, 0x000217697cb913bb, 0x00000323ab3c6021, 0x00000000062f2941,
  0x00021eaf5e07b976, 0x00021eaf5e144d0e, 0x00000341621fb8bd, 0x00000000067e9133,
  0x00022611ce20bc50, 0x00022611ce2d4fe8, 0x0000036055df0928, 0x0000000006d283dc,
  0x00022d90d3124668, 0x00022d90d31eda00, 0x0000038095614940, 0x00000000072b4d2e,
  0x0002352c62ce3953, 0x0002352c62dacceb, 0x000003a230585b80, 0x0000000007893eea,
  0x00023ce47fafd1ff, 0x00023ce47fbc6597, 0x000003c5374db587, 0x0000000007ecb061,
  0x000244b9532b5c4a, 0x000244b95337efe2, 0x000003e9bbaff8ae, 0x000000000855fe41,
  0x00024cab40b458c0, 0x00024cab40c0ec58, 0x0000040fcfe175f9, 0x0000000008c58a75,
  0x000254baec9a3ffe, 0x000254baeca6d396, 0x0000043787479901, 0x00000000093bbc54,
  0x00025ce9353b96e3, 0x00025ce935482a7b, 0x00000460f65b3b4f, 0x0000000009b90121,
  0x000265371ff3c8f4, 0x0002653720005c8c, 0x0000048c32b9eba1, 0x000000000a3dccf4,
  0x00026da5bde60175, 0x00026da5bdf2950d, 0x000004b953384195, 0x000000000aca9bf1,
  0x000276360ea06780, 0x000276360eacfb18, 0x000004e86ff563be, 0x000000000b5ff3bf,
  0x00027ee8e71cfaa0, 0x00027ee8e7298e38, 0x00000519a26ff17d, 0x000000000bfe6505,
  0x000287bee2bf9837, 0x000287bee2cc2bcf, 0x0000054d059c8938, 0x000000000ca68cdf,
  0x000290b861cbdb1a, 0x000290b861d86eb2, 0x00000582b5fe2540, 0x000000000d591603,
  0x000299d595df4e58, 0x000299d595ebe1f0, 0x000005bad1c08623, 0x000000000e16b9aa]

/-- The node `a = 6912` passes its test. -/
theorem periodNodeOk_node6912 : periodNodeOk periodBounds216 6912 = true := by
  cega

/-- The node `a = 6913` passes its test. -/
theorem periodNodeOk_node6913 : periodNodeOk periodBounds216 6913 = true := by
  cega

/-- The node `a = 6914` passes its test. -/
theorem periodNodeOk_node6914 : periodNodeOk periodBounds216 6914 = true := by
  cega

/-- The node `a = 6915` passes its test. -/
theorem periodNodeOk_node6915 : periodNodeOk periodBounds216 6915 = true := by
  cega

/-- The node `a = 6916` passes its test. -/
theorem periodNodeOk_node6916 : periodNodeOk periodBounds216 6916 = true := by
  cega

/-- The node `a = 6917` passes its test. -/
theorem periodNodeOk_node6917 : periodNodeOk periodBounds216 6917 = true := by
  cega

/-- The node `a = 6918` passes its test. -/
theorem periodNodeOk_node6918 : periodNodeOk periodBounds216 6918 = true := by
  cega

/-- The node `a = 6919` passes its test. -/
theorem periodNodeOk_node6919 : periodNodeOk periodBounds216 6919 = true := by
  cega

/-- The node `a = 6920` passes its test. -/
theorem periodNodeOk_node6920 : periodNodeOk periodBounds216 6920 = true := by
  cega

/-- The node `a = 6921` passes its test. -/
theorem periodNodeOk_node6921 : periodNodeOk periodBounds216 6921 = true := by
  cega

/-- The node `a = 6922` passes its test. -/
theorem periodNodeOk_node6922 : periodNodeOk periodBounds216 6922 = true := by
  cega

/-- The node `a = 6923` passes its test. -/
theorem periodNodeOk_node6923 : periodNodeOk periodBounds216 6923 = true := by
  cega

/-- The node `a = 6924` passes its test. -/
theorem periodNodeOk_node6924 : periodNodeOk periodBounds216 6924 = true := by
  cega

/-- The node `a = 6925` passes its test. -/
theorem periodNodeOk_node6925 : periodNodeOk periodBounds216 6925 = true := by
  cega

/-- The node `a = 6926` passes its test. -/
theorem periodNodeOk_node6926 : periodNodeOk periodBounds216 6926 = true := by
  cega

/-- The node `a = 6927` passes its test. -/
theorem periodNodeOk_node6927 : periodNodeOk periodBounds216 6927 = true := by
  cega

/-- The node `a = 6928` passes its test. -/
theorem periodNodeOk_node6928 : periodNodeOk periodBounds216 6928 = true := by
  cega

/-- The node `a = 6929` passes its test. -/
theorem periodNodeOk_node6929 : periodNodeOk periodBounds216 6929 = true := by
  cega

/-- The node `a = 6930` passes its test. -/
theorem periodNodeOk_node6930 : periodNodeOk periodBounds216 6930 = true := by
  cega

/-- The node `a = 6931` passes its test. -/
theorem periodNodeOk_node6931 : periodNodeOk periodBounds216 6931 = true := by
  cega

/-- The node `a = 6932` passes its test. -/
theorem periodNodeOk_node6932 : periodNodeOk periodBounds216 6932 = true := by
  cega

/-- The node `a = 6933` passes its test. -/
theorem periodNodeOk_node6933 : periodNodeOk periodBounds216 6933 = true := by
  cega

/-- The node `a = 6934` passes its test. -/
theorem periodNodeOk_node6934 : periodNodeOk periodBounds216 6934 = true := by
  cega

/-- The node `a = 6935` passes its test. -/
theorem periodNodeOk_node6935 : periodNodeOk periodBounds216 6935 = true := by
  cega

/-- The node `a = 6936` passes its test. -/
theorem periodNodeOk_node6936 : periodNodeOk periodBounds216 6936 = true := by
  cega

/-- The node `a = 6937` passes its test. -/
theorem periodNodeOk_node6937 : periodNodeOk periodBounds216 6937 = true := by
  cega

/-- The node `a = 6938` passes its test. -/
theorem periodNodeOk_node6938 : periodNodeOk periodBounds216 6938 = true := by
  cega

/-- The node `a = 6939` passes its test. -/
theorem periodNodeOk_node6939 : periodNodeOk periodBounds216 6939 = true := by
  cega

/-- The node `a = 6940` passes its test. -/
theorem periodNodeOk_node6940 : periodNodeOk periodBounds216 6940 = true := by
  cega

/-- The node `a = 6941` passes its test. -/
theorem periodNodeOk_node6941 : periodNodeOk periodBounds216 6941 = true := by
  cega

/-- The node `a = 6942` passes its test. -/
theorem periodNodeOk_node6942 : periodNodeOk periodBounds216 6942 = true := by
  cega

/-- The node `a = 6943` passes its test. -/
theorem periodNodeOk_node6943 : periodNodeOk periodBounds216 6943 = true := by
  cega

/-- The nodes `6912 ≤ a ≤ 6943` pass their tests. -/
theorem periodNodeOk_block216 (a : ℕ) (h₁ : 6912 ≤ a) (h₂ : a < 6944) :
    periodNodeOk periodBounds216 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6912, periodNodeOk_node6913, periodNodeOk_node6914, periodNodeOk_node6915,
    periodNodeOk_node6916, periodNodeOk_node6917, periodNodeOk_node6918, periodNodeOk_node6919,
    periodNodeOk_node6920, periodNodeOk_node6921, periodNodeOk_node6922, periodNodeOk_node6923,
    periodNodeOk_node6924, periodNodeOk_node6925, periodNodeOk_node6926, periodNodeOk_node6927,
    periodNodeOk_node6928, periodNodeOk_node6929, periodNodeOk_node6930, periodNodeOk_node6931,
    periodNodeOk_node6932, periodNodeOk_node6933, periodNodeOk_node6934, periodNodeOk_node6935,
    periodNodeOk_node6936, periodNodeOk_node6937, periodNodeOk_node6938, periodNodeOk_node6939,
    periodNodeOk_node6940, periodNodeOk_node6941, periodNodeOk_node6942, periodNodeOk_node6943]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
