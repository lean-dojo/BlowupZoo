/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes110
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3904 to 3935 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3904 ≤ a ≤ 3935`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `110` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds122`: the stored words of the 32 nodes.
* `periodNodeOk_node3904` to `periodNodeOk_node3935`: one node each.
* `periodNodeOk_block122`: the 32 nodes together.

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

/-- The stored words of the nodes `3904` to `3935`: four words of 64 bits a node, a node a line. -/
def periodBounds122 : List ℕ := [
  0x002c2dc48a7a5b1b, 0x002c2dc48a86eeb3, 0x0000000099c9bebc, 0x00000000106260ae,
  0x002c5b321da2d91f, 0x002c5b321daf6cb8, 0x000000009589fd4c, 0x0000000010041bfd,
  0x002c8afb9a73e060, 0x002c8afb9a8073f8, 0x00000000915be1a4, 0x000000000fa68347,
  0x002cbd23e3b549cb, 0x002cbd23e3c1dd63, 0x000000008d3eb748, 0x000000000f4976f3,
  0x002cf1b39b06a6a1, 0x002cf1b39b133a39, 0x000000008932743a, 0x000000000eecfe46,
  0x002d28b8412c2d34, 0x002d28b84138c0cc, 0x000000008537aeb4, 0x000000000e91466b,
  0x002d624175644b94, 0x002d62417570df2c, 0x00000000814f6fe2, 0x000000000e3698fe,
  0x002d9e5ce483e6a9, 0x002d9e5ce4907a41, 0x000000007d7aedde, 0x000000000ddd4c1d,
  0x002ddd11cb432f97, 0x002ddd11cb4fc32f, 0x0000000079bb3c71, 0x000000000d85afa0,
  0x002e1e5d09b95c2f, 0x002e1e5d09c5efc7, 0x0000000076110610, 0x000000000d2ffb99,
  0x002e622ea40cf8bf, 0x002e622ea4198c57, 0x00000000727c5c6a, 0x000000000cdc43e3,
  0x002ea869399eb636, 0x002ea86939ab49ce, 0x000000006efcaa88, 0x000000000c8a7366,
  0x002ef0e38dd227c7, 0x002ef0e38ddebb5f, 0x000000006b90cb31, 0x000000000c3a5015,
  0x002f3b6bcb94f2fb, 0x002f3b6bcba18693, 0x0000000068373e8b, 0x000000000beb8702,
  0x002f87cbcc274132, 0x002f87cbcc33d4ca, 0x0000000064ee7335, 0x000000000b9dbe1f,
  0x002fd5cd6c94bc6b, 0x002fd5cd6ca15003, 0x0000000061b51302, 0x000000000b50a7fc,
  0x0030253df2489395, 0x0030253df255272d, 0x000000005e8a4295, 0x000000000b041533,
  0x003075efade923d5, 0x003075efadf5b76d, 0x000000005b6dc5ec, 0x000000000ab7ff61,
  0x0030c7b96f9e9a5c, 0x0030c7b96fab2df4, 0x00000000586001d8, 0x000000000a6c8b12,
  0x00311a73e4825fc0, 0x00311a73e48ef358, 0x000000005561da32, 0x000000000a21ffe7,
  0x00316df578772fb6, 0x00316df57883c34e, 0x0000000052747486, 0x0000000009d8b8d4,
  0x0031c20db5871653, 0x0031c20db593a9eb, 0x000000004f98ecf7, 0x0000000009910ff5,
  0x0032168138494573, 0x003216813855d90b, 0x000000004cd00e0d, 0x00000000094b4a9a,
  0x00326b072a0a2f0f, 0x00326b072a16c2a7, 0x000000004a1a1b10, 0x00000000090789cd,
  0x0032bf48d421a9ab, 0x0032bf48d42e3d43, 0x000000004776b85b, 0x0000000008c5c2a1,
  0x003312e366ced531, 0x003312e366db68c9, 0x0000000044e4f671, 0x000000000885bfd9,
  0x0033656b9527370d, 0x0033656b9533caa5, 0x0000000042637d10, 0x0000000008472cbe,
  0x0033b6724593be6f, 0x0033b67245a05207, 0x000000003ff0cce6, 0x000000000809a6ef,
  0x003405895adf6dba, 0x003405895aec0152, 0x000000003d8b8999, 0x0000000007ccd3ac,
  0x003452479050640e, 0x00345247905cf7a6, 0x000000003b32bc00, 0x00000000079073dd,
  0x00349c4a9203abe6, 0x00349c4a92103f7e, 0x0000000038e5fdf8, 0x0000000007547256,
  0x0034e336de96abcd, 0x0034e336dea33f65, 0x0000000036a58628, 0x000000000718e8bc]

/-- The node `a = 3904` passes its test. -/
theorem periodNodeOk_node3904 : periodNodeOk periodBounds122 3904 = true := by
  cega

/-- The node `a = 3905` passes its test. -/
theorem periodNodeOk_node3905 : periodNodeOk periodBounds122 3905 = true := by
  cega

/-- The node `a = 3906` passes its test. -/
theorem periodNodeOk_node3906 : periodNodeOk periodBounds122 3906 = true := by
  cega

/-- The node `a = 3907` passes its test. -/
theorem periodNodeOk_node3907 : periodNodeOk periodBounds122 3907 = true := by
  cega

/-- The node `a = 3908` passes its test. -/
theorem periodNodeOk_node3908 : periodNodeOk periodBounds122 3908 = true := by
  cega

/-- The node `a = 3909` passes its test. -/
theorem periodNodeOk_node3909 : periodNodeOk periodBounds122 3909 = true := by
  cega

/-- The node `a = 3910` passes its test. -/
theorem periodNodeOk_node3910 : periodNodeOk periodBounds122 3910 = true := by
  cega

/-- The node `a = 3911` passes its test. -/
theorem periodNodeOk_node3911 : periodNodeOk periodBounds122 3911 = true := by
  cega

/-- The node `a = 3912` passes its test. -/
theorem periodNodeOk_node3912 : periodNodeOk periodBounds122 3912 = true := by
  cega

/-- The node `a = 3913` passes its test. -/
theorem periodNodeOk_node3913 : periodNodeOk periodBounds122 3913 = true := by
  cega

/-- The node `a = 3914` passes its test. -/
theorem periodNodeOk_node3914 : periodNodeOk periodBounds122 3914 = true := by
  cega

/-- The node `a = 3915` passes its test. -/
theorem periodNodeOk_node3915 : periodNodeOk periodBounds122 3915 = true := by
  cega

/-- The node `a = 3916` passes its test. -/
theorem periodNodeOk_node3916 : periodNodeOk periodBounds122 3916 = true := by
  cega

/-- The node `a = 3917` passes its test. -/
theorem periodNodeOk_node3917 : periodNodeOk periodBounds122 3917 = true := by
  cega

/-- The node `a = 3918` passes its test. -/
theorem periodNodeOk_node3918 : periodNodeOk periodBounds122 3918 = true := by
  cega

/-- The node `a = 3919` passes its test. -/
theorem periodNodeOk_node3919 : periodNodeOk periodBounds122 3919 = true := by
  cega

/-- The node `a = 3920` passes its test. -/
theorem periodNodeOk_node3920 : periodNodeOk periodBounds122 3920 = true := by
  cega

/-- The node `a = 3921` passes its test. -/
theorem periodNodeOk_node3921 : periodNodeOk periodBounds122 3921 = true := by
  cega

/-- The node `a = 3922` passes its test. -/
theorem periodNodeOk_node3922 : periodNodeOk periodBounds122 3922 = true := by
  cega

/-- The node `a = 3923` passes its test. -/
theorem periodNodeOk_node3923 : periodNodeOk periodBounds122 3923 = true := by
  cega

/-- The node `a = 3924` passes its test. -/
theorem periodNodeOk_node3924 : periodNodeOk periodBounds122 3924 = true := by
  cega

/-- The node `a = 3925` passes its test. -/
theorem periodNodeOk_node3925 : periodNodeOk periodBounds122 3925 = true := by
  cega

/-- The node `a = 3926` passes its test. -/
theorem periodNodeOk_node3926 : periodNodeOk periodBounds122 3926 = true := by
  cega

/-- The node `a = 3927` passes its test. -/
theorem periodNodeOk_node3927 : periodNodeOk periodBounds122 3927 = true := by
  cega

/-- The node `a = 3928` passes its test. -/
theorem periodNodeOk_node3928 : periodNodeOk periodBounds122 3928 = true := by
  cega

/-- The node `a = 3929` passes its test. -/
theorem periodNodeOk_node3929 : periodNodeOk periodBounds122 3929 = true := by
  cega

/-- The node `a = 3930` passes its test. -/
theorem periodNodeOk_node3930 : periodNodeOk periodBounds122 3930 = true := by
  cega

/-- The node `a = 3931` passes its test. -/
theorem periodNodeOk_node3931 : periodNodeOk periodBounds122 3931 = true := by
  cega

/-- The node `a = 3932` passes its test. -/
theorem periodNodeOk_node3932 : periodNodeOk periodBounds122 3932 = true := by
  cega

/-- The node `a = 3933` passes its test. -/
theorem periodNodeOk_node3933 : periodNodeOk periodBounds122 3933 = true := by
  cega

/-- The node `a = 3934` passes its test. -/
theorem periodNodeOk_node3934 : periodNodeOk periodBounds122 3934 = true := by
  cega

/-- The node `a = 3935` passes its test. -/
theorem periodNodeOk_node3935 : periodNodeOk periodBounds122 3935 = true := by
  cega

/-- The nodes `3904 ≤ a ≤ 3935` pass their tests. -/
theorem periodNodeOk_block122 (a : ℕ) (h₁ : 3904 ≤ a) (h₂ : a < 3936) :
    periodNodeOk periodBounds122 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3904, periodNodeOk_node3905, periodNodeOk_node3906, periodNodeOk_node3907,
    periodNodeOk_node3908, periodNodeOk_node3909, periodNodeOk_node3910, periodNodeOk_node3911,
    periodNodeOk_node3912, periodNodeOk_node3913, periodNodeOk_node3914, periodNodeOk_node3915,
    periodNodeOk_node3916, periodNodeOk_node3917, periodNodeOk_node3918, periodNodeOk_node3919,
    periodNodeOk_node3920, periodNodeOk_node3921, periodNodeOk_node3922, periodNodeOk_node3923,
    periodNodeOk_node3924, periodNodeOk_node3925, periodNodeOk_node3926, periodNodeOk_node3927,
    periodNodeOk_node3928, periodNodeOk_node3929, periodNodeOk_node3930, periodNodeOk_node3931,
    periodNodeOk_node3932, periodNodeOk_node3933, periodNodeOk_node3934, periodNodeOk_node3935]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
