/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes142
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4928 to 4959 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4928 ≤ a ≤ 4959`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `142` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds154`: the stored words of the 32 nodes.
* `periodNodeOk_node4928` to `periodNodeOk_node4959`: one node each.
* `periodNodeOk_block154`: the 32 nodes together.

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

/-- The stored words of the nodes `4928` to `4959`: four words of 64 bits a node, a node a line. -/
def periodBounds154 : List ℕ := [
  0x00233377672baf46, 0x00233377673842de, 0x0044fcbef4e1331d, 0x00036e3738ed7a61,
  0x0020e1453c6bc608, 0x0020e1453c7859a0, 0x0044a40a124bd1fc, 0x0003820882dcfa2c,
  0x001e976b59428dda, 0x001e976b594f2172, 0x00443e70f144b24b, 0x000395a283c2982f,
  0x001c58bc327b4ff5, 0x001c58bc3287e38d, 0x0043cc93ac71fc46, 0x0003a8f5a7413f06,
  0x001a27f5bf325508, 0x001a27f5bf3ee8a1, 0x00434f1bd7c14d76, 0x0003bbf1a65858fa,
  0x001807bb6e034547, 0x001807bb6e0fd8df, 0x0042c6bbebe420f6, 0x0003ce8595e85389,
  0x0015fa904da38d32, 0x0015fa904db020ca, 0x0042342ecc542286, 0x0003e09ff7ccc3c6,
  0x001402d158986deb, 0x001402d158a50183, 0x004198376b856fa9, 0x0003f22ece9e7de2,
  0x001222afdba28055, 0x001222afdbaf13ed, 0x0040f3a08fe7103b, 0x0004031fb42c7225,
  0x00105c2bfc251200, 0x00105c2bfc31a598, 0x0040473cbb18c4dc, 0x0004135ff2b6b98e,
  0x000eb10f73420c7b, 0x000eb10f734ea013, 0x003f93e63352a4f9, 0x000422dca0f3f52b,
  0x000d22e89f60cc27, 0x000d22e89f6d5fbf, 0x003eda7f2d629fe4, 0x00043182c0e5efe3,
  0x000bb30614fdd278, 0x000bb306150a6610, 0x003e1bf213e3872e, 0x00043f3f617f34df,
  0x000a6272d73e136f, 0x000a6272d74aa707, 0x003d5931e670bf9d, 0x00044bffc317d2e7,
  0x000931f3592af521, 0x000931f3593788b9, 0x003c933aa9a34575, 0x000457b17eab8e6a,
  0x000822035bec86a2, 0x000822035bf91a3a, 0x003bcb11dea4b58c, 0x00046242afd70479,
  0x000732d4b03babda, 0x000732d4b0483f72, 0x003b01c6f729aab7, 0x00046ba22183621b,
  0x0006644ed546bc65, 0x0006644ed5534ffd, 0x003a3873b8bd8b84, 0x000473bf7d28f132,
  0x0005b60f683f76b0, 0x0005b60f684c0a48, 0x0039703c80879bb5, 0x00047a8b7c87644e,
  0x0005276b570ee6de, 0x0005276b571b7a76, 0x0038aa5057256511, 0x00047ff81da6f221,
  0x0004b770cda19f70, 0x0004b770cdae3308, 0x0037e7e8c2f3be4a, 0x000483f8d8e64ef6,
  0x000464e9dd95eee6, 0x000464e9dda2827e, 0x00372a494638d2c1, 0x00048682d8c69d9f,
  0x00042e5fe875b3ca, 0x00042e5fe8824762, 0x003672be7629f54a, 0x0004878d330ea0af,
  0x0004121fd99fb031, 0x0004121fd9ac43c9, 0x0035c29c97d33406, 0x0004871122c0c7f4,
  0x00040e3f3c12b6b6, 0x00040e3f3c1f4a4e, 0x00351b3db0887514, 0x0004850a423b327e,
  0x000420a23093b8c4, 0x000420a230a04c5c, 0x00347dfef8d3d861, 0x00048176c4ac8189,
  0x000447023b43db19, 0x000447023b506eb1, 0x0033ec3da2dec1fd, 0x00047c57add3d643,
  0x00047ef5cf862828, 0x00047ef5cf92bbc1, 0x00336752e82c48df, 0x000475b106c576d6,
  0x0004c5f871e3ad9a, 0x0004c5f871f04132, 0x0032f08f563534bf, 0x00046d8a0e290797,
  0x000519733d36b110, 0x000519733d4344a8, 0x00328935561c3c31, 0x000463ed621b9c71,
  0x000576c5956c89d6, 0x000576c595791d6f, 0x00323272f14dbcfd, 0x000458e92191eb74,
  0x0005db4dd756a978, 0x0005db4dd7633d10, 0x0031ed5adb73c9c5, 0x00044c8f02c9ba43]

/-- The node `a = 4928` passes its test. -/
theorem periodNodeOk_node4928 : periodNodeOk periodBounds154 4928 = true := by
  cega

/-- The node `a = 4929` passes its test. -/
theorem periodNodeOk_node4929 : periodNodeOk periodBounds154 4929 = true := by
  cega

/-- The node `a = 4930` passes its test. -/
theorem periodNodeOk_node4930 : periodNodeOk periodBounds154 4930 = true := by
  cega

/-- The node `a = 4931` passes its test. -/
theorem periodNodeOk_node4931 : periodNodeOk periodBounds154 4931 = true := by
  cega

/-- The node `a = 4932` passes its test. -/
theorem periodNodeOk_node4932 : periodNodeOk periodBounds154 4932 = true := by
  cega

/-- The node `a = 4933` passes its test. -/
theorem periodNodeOk_node4933 : periodNodeOk periodBounds154 4933 = true := by
  cega

/-- The node `a = 4934` passes its test. -/
theorem periodNodeOk_node4934 : periodNodeOk periodBounds154 4934 = true := by
  cega

/-- The node `a = 4935` passes its test. -/
theorem periodNodeOk_node4935 : periodNodeOk periodBounds154 4935 = true := by
  cega

/-- The node `a = 4936` passes its test. -/
theorem periodNodeOk_node4936 : periodNodeOk periodBounds154 4936 = true := by
  cega

/-- The node `a = 4937` passes its test. -/
theorem periodNodeOk_node4937 : periodNodeOk periodBounds154 4937 = true := by
  cega

/-- The node `a = 4938` passes its test. -/
theorem periodNodeOk_node4938 : periodNodeOk periodBounds154 4938 = true := by
  cega

/-- The node `a = 4939` passes its test. -/
theorem periodNodeOk_node4939 : periodNodeOk periodBounds154 4939 = true := by
  cega

/-- The node `a = 4940` passes its test. -/
theorem periodNodeOk_node4940 : periodNodeOk periodBounds154 4940 = true := by
  cega

/-- The node `a = 4941` passes its test. -/
theorem periodNodeOk_node4941 : periodNodeOk periodBounds154 4941 = true := by
  cega

/-- The node `a = 4942` passes its test. -/
theorem periodNodeOk_node4942 : periodNodeOk periodBounds154 4942 = true := by
  cega

/-- The node `a = 4943` passes its test. -/
theorem periodNodeOk_node4943 : periodNodeOk periodBounds154 4943 = true := by
  cega

/-- The node `a = 4944` passes its test. -/
theorem periodNodeOk_node4944 : periodNodeOk periodBounds154 4944 = true := by
  cega

/-- The node `a = 4945` passes its test. -/
theorem periodNodeOk_node4945 : periodNodeOk periodBounds154 4945 = true := by
  cega

/-- The node `a = 4946` passes its test. -/
theorem periodNodeOk_node4946 : periodNodeOk periodBounds154 4946 = true := by
  cega

/-- The node `a = 4947` passes its test. -/
theorem periodNodeOk_node4947 : periodNodeOk periodBounds154 4947 = true := by
  cega

/-- The node `a = 4948` passes its test. -/
theorem periodNodeOk_node4948 : periodNodeOk periodBounds154 4948 = true := by
  cega

/-- The node `a = 4949` passes its test. -/
theorem periodNodeOk_node4949 : periodNodeOk periodBounds154 4949 = true := by
  cega

/-- The node `a = 4950` passes its test. -/
theorem periodNodeOk_node4950 : periodNodeOk periodBounds154 4950 = true := by
  cega

/-- The node `a = 4951` passes its test. -/
theorem periodNodeOk_node4951 : periodNodeOk periodBounds154 4951 = true := by
  cega

/-- The node `a = 4952` passes its test. -/
theorem periodNodeOk_node4952 : periodNodeOk periodBounds154 4952 = true := by
  cega

/-- The node `a = 4953` passes its test. -/
theorem periodNodeOk_node4953 : periodNodeOk periodBounds154 4953 = true := by
  cega

/-- The node `a = 4954` passes its test. -/
theorem periodNodeOk_node4954 : periodNodeOk periodBounds154 4954 = true := by
  cega

/-- The node `a = 4955` passes its test. -/
theorem periodNodeOk_node4955 : periodNodeOk periodBounds154 4955 = true := by
  cega

/-- The node `a = 4956` passes its test. -/
theorem periodNodeOk_node4956 : periodNodeOk periodBounds154 4956 = true := by
  cega

/-- The node `a = 4957` passes its test. -/
theorem periodNodeOk_node4957 : periodNodeOk periodBounds154 4957 = true := by
  cega

/-- The node `a = 4958` passes its test. -/
theorem periodNodeOk_node4958 : periodNodeOk periodBounds154 4958 = true := by
  cega

/-- The node `a = 4959` passes its test. -/
theorem periodNodeOk_node4959 : periodNodeOk periodBounds154 4959 = true := by
  cega

/-- The nodes `4928 ≤ a ≤ 4959` pass their tests. -/
theorem periodNodeOk_block154 (a : ℕ) (h₁ : 4928 ≤ a) (h₂ : a < 4960) :
    periodNodeOk periodBounds154 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4928, periodNodeOk_node4929, periodNodeOk_node4930, periodNodeOk_node4931,
    periodNodeOk_node4932, periodNodeOk_node4933, periodNodeOk_node4934, periodNodeOk_node4935,
    periodNodeOk_node4936, periodNodeOk_node4937, periodNodeOk_node4938, periodNodeOk_node4939,
    periodNodeOk_node4940, periodNodeOk_node4941, periodNodeOk_node4942, periodNodeOk_node4943,
    periodNodeOk_node4944, periodNodeOk_node4945, periodNodeOk_node4946, periodNodeOk_node4947,
    periodNodeOk_node4948, periodNodeOk_node4949, periodNodeOk_node4950, periodNodeOk_node4951,
    periodNodeOk_node4952, periodNodeOk_node4953, periodNodeOk_node4954, periodNodeOk_node4955,
    periodNodeOk_node4956, periodNodeOk_node4957, periodNodeOk_node4958, periodNodeOk_node4959]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
