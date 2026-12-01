/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes205
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6944 to 6975 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6944 ≤ a ≤ 6975`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `205` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds217`: the stored words of the 32 nodes.
* `periodNodeOk_node6944` to `periodNodeOk_node6975`: one node each.
* `periodNodeOk_block217`: the 32 nodes together.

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

/-- The stored words of the nodes `6944` to `6975`: four words of 64 bits a node, a node a line. -/
def periodBounds217 : List ℕ := [
  0x0002a31699e6aa75, 0x0002a31699f33e0d, 0x000005f578d4d9d4, 0x000000000ee0401a,
  0x0002ac7b9073c876, 0x0002ac7b90805c0e, 0x00000632cd10c5bf, 0x000000000fb68105,
  0x0002b604c1e0189b, 0x0002b604c1ecac33, 0x00000672f24ff1e4, 0x00000000109a63ce,
  0x0002bfb2b39d3b8e, 0x0002bfb2b3a9cf26, 0x000006b60e982eb7, 0x00000000118cdffb,
  0x0002c9863383d57e, 0x0002c98633906916, 0x000006fc4a405119, 0x00000000128efe04,
  0x0002d380548c53e4, 0x0002d3805498e77c, 0x00000745d019e893, 0x0000000013a1d89a,
  0x0002dda25d94cdd8, 0x0002dda25da16170, 0x00000792cd9e035d, 0x0000000014c69e8b,
  0x0002e7edadf34f82, 0x0002e7edadffe31a, 0x000007e3731d4842, 0x0000000015fe953b,
  0x0002f2639de2181a, 0x0002f2639deeabb2, 0x00000837f3f3c4a1, 0x00000000174b1b7c,
  0x0002fd0561ce98af, 0x0002fd0561db2c47, 0x0000089086c0e1e7, 0x0000000018adacac,
  0x000307d3f702edaa, 0x000307d3f70f8142, 0x000008ed65a406c8, 0x000000001a27e3c2,
  0x000312d01e221afc, 0x000312d01e2eae94, 0x0000094ece7e7355, 0x000000001bbb7e0e,
  0x00031dfa64ef5197, 0x00031dfa64fbe52f, 0x000009b5033aebec, 0x000000001d6a5d80,
  0x000329533d7da65f, 0x000329533d8a39f7, 0x00000a204a1bc62f, 0x000000001f368a56,
  0x000334db1deabd95, 0x000334db1df7512d, 0x00000a90ee0fe80b, 0x0000000021223431,
  0x00034092a1d4f1cf, 0x00034092a1e18567, 0x00000b073f0f464c, 0x00000000232fb2aa,
  0x00034c7aa646e15f, 0x00034c7aa65374f7, 0x00000b83927f731b, 0x000000002561858f,
  0x0003589459f83726, 0x000358945a04cabe, 0x00000c0643a0d7d3, 0x0000000027ba54e5,
  0x000364e13e4b686d, 0x000364e13e57fc05, 0x00000c8fb4054bc7, 0x000000002a3cf0c4,
  0x0003716318ce0fd1, 0x0003716318daa369, 0x00000d204c10da0c, 0x000000002cec50e8,
  0x00037e1bd876890d, 0x00037e1bd8831ca5, 0x00000db87b85b249, 0x000000002fcb93a9,
  0x00038b0d749f1b58, 0x00038b0d74abaef0, 0x00000e58ba1c705a, 0x0000000032ddfbc5,
  0x00039839cd35898d, 0x00039839cd421d25, 0x00000f01882a18c8, 0x000000003626ec24,
  0x0003a5a293685c36, 0x0003a5a29374efce, 0x00000fb36f555933, 0x0000000039a9e086,
  0x0003b3494051d1a3, 0x0003b349405e653b, 0x0000106f035cc8f3, 0x000000003d6a61d8,
  0x0003c12f1c1d532e, 0x0003c12f1c29e6c6, 0x00001134e2f00e4c, 0x00000000416bf4d1,
  0x0003cf55548e1458, 0x0003cf55549aa7f0, 0x00001205b89df16e, 0x0000000045b20144,
  0x0003ddbd1e6b9191, 0x0003ddbd1e782529, 0x000012e23bd98b8d, 0x000000004a3fb0af,
  0x0003ec67dae9d05d, 0x0003ec67daf663f5, 0x000013cb3218ec67, 0x000000004f17c238,
  0x0003fb573934e14a, 0x0003fb57394174e2, 0x000014c1700fc9e5, 0x00000000543c525e,
  0x00040a8d4d14e219, 0x00040a8d4d2175b1, 0x000015c5db091b53, 0x0000000059ae944d,
  0x00041a0c960366f7, 0x00041a0c960ffa8f, 0x000016d96a62e8ee, 0x000000005f6e7aa3]

/-- The node `a = 6944` passes its test. -/
theorem periodNodeOk_node6944 : periodNodeOk periodBounds217 6944 = true := by
  cega

/-- The node `a = 6945` passes its test. -/
theorem periodNodeOk_node6945 : periodNodeOk periodBounds217 6945 = true := by
  cega

/-- The node `a = 6946` passes its test. -/
theorem periodNodeOk_node6946 : periodNodeOk periodBounds217 6946 = true := by
  cega

/-- The node `a = 6947` passes its test. -/
theorem periodNodeOk_node6947 : periodNodeOk periodBounds217 6947 = true := by
  cega

/-- The node `a = 6948` passes its test. -/
theorem periodNodeOk_node6948 : periodNodeOk periodBounds217 6948 = true := by
  cega

/-- The node `a = 6949` passes its test. -/
theorem periodNodeOk_node6949 : periodNodeOk periodBounds217 6949 = true := by
  cega

/-- The node `a = 6950` passes its test. -/
theorem periodNodeOk_node6950 : periodNodeOk periodBounds217 6950 = true := by
  cega

/-- The node `a = 6951` passes its test. -/
theorem periodNodeOk_node6951 : periodNodeOk periodBounds217 6951 = true := by
  cega

/-- The node `a = 6952` passes its test. -/
theorem periodNodeOk_node6952 : periodNodeOk periodBounds217 6952 = true := by
  cega

/-- The node `a = 6953` passes its test. -/
theorem periodNodeOk_node6953 : periodNodeOk periodBounds217 6953 = true := by
  cega

/-- The node `a = 6954` passes its test. -/
theorem periodNodeOk_node6954 : periodNodeOk periodBounds217 6954 = true := by
  cega

/-- The node `a = 6955` passes its test. -/
theorem periodNodeOk_node6955 : periodNodeOk periodBounds217 6955 = true := by
  cega

/-- The node `a = 6956` passes its test. -/
theorem periodNodeOk_node6956 : periodNodeOk periodBounds217 6956 = true := by
  cega

/-- The node `a = 6957` passes its test. -/
theorem periodNodeOk_node6957 : periodNodeOk periodBounds217 6957 = true := by
  cega

/-- The node `a = 6958` passes its test. -/
theorem periodNodeOk_node6958 : periodNodeOk periodBounds217 6958 = true := by
  cega

/-- The node `a = 6959` passes its test. -/
theorem periodNodeOk_node6959 : periodNodeOk periodBounds217 6959 = true := by
  cega

/-- The node `a = 6960` passes its test. -/
theorem periodNodeOk_node6960 : periodNodeOk periodBounds217 6960 = true := by
  cega

/-- The node `a = 6961` passes its test. -/
theorem periodNodeOk_node6961 : periodNodeOk periodBounds217 6961 = true := by
  cega

/-- The node `a = 6962` passes its test. -/
theorem periodNodeOk_node6962 : periodNodeOk periodBounds217 6962 = true := by
  cega

/-- The node `a = 6963` passes its test. -/
theorem periodNodeOk_node6963 : periodNodeOk periodBounds217 6963 = true := by
  cega

/-- The node `a = 6964` passes its test. -/
theorem periodNodeOk_node6964 : periodNodeOk periodBounds217 6964 = true := by
  cega

/-- The node `a = 6965` passes its test. -/
theorem periodNodeOk_node6965 : periodNodeOk periodBounds217 6965 = true := by
  cega

/-- The node `a = 6966` passes its test. -/
theorem periodNodeOk_node6966 : periodNodeOk periodBounds217 6966 = true := by
  cega

/-- The node `a = 6967` passes its test. -/
theorem periodNodeOk_node6967 : periodNodeOk periodBounds217 6967 = true := by
  cega

/-- The node `a = 6968` passes its test. -/
theorem periodNodeOk_node6968 : periodNodeOk periodBounds217 6968 = true := by
  cega

/-- The node `a = 6969` passes its test. -/
theorem periodNodeOk_node6969 : periodNodeOk periodBounds217 6969 = true := by
  cega

/-- The node `a = 6970` passes its test. -/
theorem periodNodeOk_node6970 : periodNodeOk periodBounds217 6970 = true := by
  cega

/-- The node `a = 6971` passes its test. -/
theorem periodNodeOk_node6971 : periodNodeOk periodBounds217 6971 = true := by
  cega

/-- The node `a = 6972` passes its test. -/
theorem periodNodeOk_node6972 : periodNodeOk periodBounds217 6972 = true := by
  cega

/-- The node `a = 6973` passes its test. -/
theorem periodNodeOk_node6973 : periodNodeOk periodBounds217 6973 = true := by
  cega

/-- The node `a = 6974` passes its test. -/
theorem periodNodeOk_node6974 : periodNodeOk periodBounds217 6974 = true := by
  cega

/-- The node `a = 6975` passes its test. -/
theorem periodNodeOk_node6975 : periodNodeOk periodBounds217 6975 = true := by
  cega

/-- The nodes `6944 ≤ a ≤ 6975` pass their tests. -/
theorem periodNodeOk_block217 (a : ℕ) (h₁ : 6944 ≤ a) (h₂ : a < 6976) :
    periodNodeOk periodBounds217 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6944, periodNodeOk_node6945, periodNodeOk_node6946, periodNodeOk_node6947,
    periodNodeOk_node6948, periodNodeOk_node6949, periodNodeOk_node6950, periodNodeOk_node6951,
    periodNodeOk_node6952, periodNodeOk_node6953, periodNodeOk_node6954, periodNodeOk_node6955,
    periodNodeOk_node6956, periodNodeOk_node6957, periodNodeOk_node6958, periodNodeOk_node6959,
    periodNodeOk_node6960, periodNodeOk_node6961, periodNodeOk_node6962, periodNodeOk_node6963,
    periodNodeOk_node6964, periodNodeOk_node6965, periodNodeOk_node6966, periodNodeOk_node6967,
    periodNodeOk_node6968, periodNodeOk_node6969, periodNodeOk_node6970, periodNodeOk_node6971,
    periodNodeOk_node6972, periodNodeOk_node6973, periodNodeOk_node6974, periodNodeOk_node6975]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
