/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes236
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7936 to 7967 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7936 ≤ a ≤ 7967`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `236` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds248`: the stored words of the 32 nodes.
* `periodNodeOk_node7936` to `periodNodeOk_node7967`: one node each.
* `periodNodeOk_block248`: the 32 nodes together.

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

/-- The stored words of the nodes `7936` to `7967`: four words of 64 bits a node, a node a line. -/
def periodBounds248 : List ℕ := [
  0x007928f581bcd205, 0x007928f581c9659d, 0x0000000050719fd2, 0x000000000b041533,
  0x007a677e8d3a6f2a, 0x007a677e8d4702c2, 0x000000004d37e24e, 0x000000000ab7ff61,
  0x007ba0cba7f6278e, 0x007ba0cba802bb26, 0x000000004a14df45, 0x000000000a6c8b12,
  0x007cd43fcbe4d860, 0x007cd43fcbf16bf8, 0x00000000470904ee, 0x000000000a21ffe7,
  0x007e013db578e5f8, 0x007e013db5857990, 0x000000004414f6a2, 0x0000000009d8b8d4,
  0x007f272390ded17d, 0x007f272390eb6515, 0x0000000041394f75, 0x0000000009910ff5,
  0x00804546b0cabb1e, 0x00804546b0d74eb6, 0x000000003e7666d7, 0x00000000094b4a9a,
  0x00815af0573cfb06, 0x00815af057498e9e, 0x000000003bcc2437, 0x00000000090789cd,
  0x0082675c55efa22a, 0x0082675c55fc35c2, 0x000000003939eb3e, 0x0000000008c5c2a1,
  0x008369b9e3354503, 0x008369b9e341d89b, 0x0000000036bea4c6, 0x000000000885bfd9,
  0x0084612e892a36e4, 0x0084612e8936ca7d, 0x000000003458e29f, 0x0000000008472cbe,
  0x00854cdaa5d92dd2, 0x00854cdaa5e5c16a, 0x0000000032071677, 0x000000000809a6ef,
  0x00862bde9dc73103, 0x00862bde9dd3c49b, 0x000000002fc7d02f, 0x0000000007ccd3ac,
  0x0086fd5fb7ef178d, 0x0086fd5fb7fbab25, 0x000000002d99f5f5, 0x00000000079073dd,
  0x0087c08ba800d2d8, 0x0087c08ba80d6670, 0x000000002b7ce9bc, 0x0000000007547256,
  0x0088749a15cd53ac, 0x0088749a15d9e744, 0x000000002970938d, 0x000000000718e8bc,
  0x008918cbeabb4d11, 0x008918cbeac7e0a9, 0x0000000027754e42, 0x0000000006de19c9,
  0x0089ac68b9cb5667, 0x0089ac68b9d7ea00, 0x00000000258bbb0a, 0x0000000006a4622b,
  0x008a2ebb0c9b6ee6, 0x008a2ebb0ca8027e, 0x0000000023b485cf, 0x00000000066c2397,
  0x008a9f0c9e73f385, 0x008a9f0c9e80871e, 0x0000000021f027ed, 0x000000000635aed6,
  0x008afca38796ac05, 0x008afca387a33f9d, 0x00000000203eb6c1, 0x00000000060131c5,
  0x008b46c117ea27a6, 0x008b46c117f6bb3e, 0x000000001e9fc8bc, 0x0000000005ceacee,
  0x008b7ca2b965bdd3, 0x008b7ca2b972516b, 0x000000001d12767b, 0x00000000059df2e2,
  0x008b9d84c39954b2, 0x008b9d84c3a5e84a, 0x000000001b95776b, 0x00000000056eb165,
  0x008ba8a6c6b4e8ba, 0x008ba8a6c6c17c52, 0x000000001a2753c9, 0x00000000054082a0,
  0x008b9d508a3a3c1a, 0x008b9d508a46cfb2, 0x0000000018c6a124, 0x00000000051302f5,
  0x008b7ad6d3fe8737, 0x008b7ad6d40b1acf, 0x0000000017723c48, 0x0000000004e5e6c8,
  0x008b409f11e71580, 0x008b409f11f3a919, 0x00000000162973ac, 0x0000000004b90b43,
  0x008aee213b249ff2, 0x008aee213b31338a, 0x0000000014ec18c5, 0x00000000048c7e03,
  0x008a82e7a764e3c4, 0x008a82e7a771775c, 0x0000000013ba7446, 0x0000000004607990,
  0x0089fe8d1b845fd6, 0x0089fe8d1b90f36e, 0x000000001295200e, 0x0000000004355777,
  0x008960b9bd8d3153, 0x008960b9bd99c4eb, 0x00000000117ccfcd, 0x00000000040b7b6d]

/-- The node `a = 7936` passes its test. -/
theorem periodNodeOk_node7936 : periodNodeOk periodBounds248 7936 = true := by
  cega

/-- The node `a = 7937` passes its test. -/
theorem periodNodeOk_node7937 : periodNodeOk periodBounds248 7937 = true := by
  cega

/-- The node `a = 7938` passes its test. -/
theorem periodNodeOk_node7938 : periodNodeOk periodBounds248 7938 = true := by
  cega

/-- The node `a = 7939` passes its test. -/
theorem periodNodeOk_node7939 : periodNodeOk periodBounds248 7939 = true := by
  cega

/-- The node `a = 7940` passes its test. -/
theorem periodNodeOk_node7940 : periodNodeOk periodBounds248 7940 = true := by
  cega

/-- The node `a = 7941` passes its test. -/
theorem periodNodeOk_node7941 : periodNodeOk periodBounds248 7941 = true := by
  cega

/-- The node `a = 7942` passes its test. -/
theorem periodNodeOk_node7942 : periodNodeOk periodBounds248 7942 = true := by
  cega

/-- The node `a = 7943` passes its test. -/
theorem periodNodeOk_node7943 : periodNodeOk periodBounds248 7943 = true := by
  cega

/-- The node `a = 7944` passes its test. -/
theorem periodNodeOk_node7944 : periodNodeOk periodBounds248 7944 = true := by
  cega

/-- The node `a = 7945` passes its test. -/
theorem periodNodeOk_node7945 : periodNodeOk periodBounds248 7945 = true := by
  cega

/-- The node `a = 7946` passes its test. -/
theorem periodNodeOk_node7946 : periodNodeOk periodBounds248 7946 = true := by
  cega

/-- The node `a = 7947` passes its test. -/
theorem periodNodeOk_node7947 : periodNodeOk periodBounds248 7947 = true := by
  cega

/-- The node `a = 7948` passes its test. -/
theorem periodNodeOk_node7948 : periodNodeOk periodBounds248 7948 = true := by
  cega

/-- The node `a = 7949` passes its test. -/
theorem periodNodeOk_node7949 : periodNodeOk periodBounds248 7949 = true := by
  cega

/-- The node `a = 7950` passes its test. -/
theorem periodNodeOk_node7950 : periodNodeOk periodBounds248 7950 = true := by
  cega

/-- The node `a = 7951` passes its test. -/
theorem periodNodeOk_node7951 : periodNodeOk periodBounds248 7951 = true := by
  cega

/-- The node `a = 7952` passes its test. -/
theorem periodNodeOk_node7952 : periodNodeOk periodBounds248 7952 = true := by
  cega

/-- The node `a = 7953` passes its test. -/
theorem periodNodeOk_node7953 : periodNodeOk periodBounds248 7953 = true := by
  cega

/-- The node `a = 7954` passes its test. -/
theorem periodNodeOk_node7954 : periodNodeOk periodBounds248 7954 = true := by
  cega

/-- The node `a = 7955` passes its test. -/
theorem periodNodeOk_node7955 : periodNodeOk periodBounds248 7955 = true := by
  cega

/-- The node `a = 7956` passes its test. -/
theorem periodNodeOk_node7956 : periodNodeOk periodBounds248 7956 = true := by
  cega

/-- The node `a = 7957` passes its test. -/
theorem periodNodeOk_node7957 : periodNodeOk periodBounds248 7957 = true := by
  cega

/-- The node `a = 7958` passes its test. -/
theorem periodNodeOk_node7958 : periodNodeOk periodBounds248 7958 = true := by
  cega

/-- The node `a = 7959` passes its test. -/
theorem periodNodeOk_node7959 : periodNodeOk periodBounds248 7959 = true := by
  cega

/-- The node `a = 7960` passes its test. -/
theorem periodNodeOk_node7960 : periodNodeOk periodBounds248 7960 = true := by
  cega

/-- The node `a = 7961` passes its test. -/
theorem periodNodeOk_node7961 : periodNodeOk periodBounds248 7961 = true := by
  cega

/-- The node `a = 7962` passes its test. -/
theorem periodNodeOk_node7962 : periodNodeOk periodBounds248 7962 = true := by
  cega

/-- The node `a = 7963` passes its test. -/
theorem periodNodeOk_node7963 : periodNodeOk periodBounds248 7963 = true := by
  cega

/-- The node `a = 7964` passes its test. -/
theorem periodNodeOk_node7964 : periodNodeOk periodBounds248 7964 = true := by
  cega

/-- The node `a = 7965` passes its test. -/
theorem periodNodeOk_node7965 : periodNodeOk periodBounds248 7965 = true := by
  cega

/-- The node `a = 7966` passes its test. -/
theorem periodNodeOk_node7966 : periodNodeOk periodBounds248 7966 = true := by
  cega

/-- The node `a = 7967` passes its test. -/
theorem periodNodeOk_node7967 : periodNodeOk periodBounds248 7967 = true := by
  cega

/-- The nodes `7936 ≤ a ≤ 7967` pass their tests. -/
theorem periodNodeOk_block248 (a : ℕ) (h₁ : 7936 ≤ a) (h₂ : a < 7968) :
    periodNodeOk periodBounds248 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7936, periodNodeOk_node7937, periodNodeOk_node7938, periodNodeOk_node7939,
    periodNodeOk_node7940, periodNodeOk_node7941, periodNodeOk_node7942, periodNodeOk_node7943,
    periodNodeOk_node7944, periodNodeOk_node7945, periodNodeOk_node7946, periodNodeOk_node7947,
    periodNodeOk_node7948, periodNodeOk_node7949, periodNodeOk_node7950, periodNodeOk_node7951,
    periodNodeOk_node7952, periodNodeOk_node7953, periodNodeOk_node7954, periodNodeOk_node7955,
    periodNodeOk_node7956, periodNodeOk_node7957, periodNodeOk_node7958, periodNodeOk_node7959,
    periodNodeOk_node7960, periodNodeOk_node7961, periodNodeOk_node7962, periodNodeOk_node7963,
    periodNodeOk_node7964, periodNodeOk_node7965, periodNodeOk_node7966, periodNodeOk_node7967]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
