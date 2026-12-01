/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes173
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5920 to 5951 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5920 ≤ a ≤ 5951`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `173` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds185`: the stored words of the 32 nodes.
* `periodNodeOk_node5920` to `periodNodeOk_node5951`: one node each.
* `periodNodeOk_block185`: the 32 nodes together.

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

/-- The stored words of the nodes `5920` to `5951`: four words of 64 bits a node, a node a line. -/
def periodBounds185 : List ℕ := [
  0x0000000860798809, 0x0000000860861ba1, 0x00000000003f3a9e, 0x00000000003ee1f4,
  0x0000000836ba05b5, 0x0000000836c6994d, 0x00000000003f35b7, 0x00000000003ee1f4,
  0x000000080d839a78, 0x000000080d902e10, 0x00000000003f310f, 0x00000000003ee1f4,
  0x00000007e4dbce0a, 0x00000007e4e861a2, 0x00000000003f2c95, 0x00000000003ee1f4,
  0x00000007bcc08561, 0x00000007bccd18f9, 0x00000000003f283e, 0x00000000003ee1f4,
  0x000000079528b378, 0x0000000795354710, 0x00000000003f2403, 0x00000000003ee1f4,
  0x000000076e0678e6, 0x000000076e130c7e, 0x00000000003f1fe4, 0x00000000003ee1f4,
  0x00000007474a3257, 0x000000074756c5ef, 0x00000000003f1be8, 0x00000000003ee1f4,
  0x0000000720e5c723, 0x0000000720f25abb, 0x00000000003f181a, 0x00000000003ee1f4,
  0x00000006facf822e, 0x00000006fadc15c6, 0x00000000003f1481, 0x00000000003ee1f4,
  0x00000006d503e0af, 0x00000006d5107447, 0x00000000003f1126, 0x00000000003ee1f4,
  0x00000006af860287, 0x00000006af92961f, 0x00000000003f0e0d, 0x00000000003ee1f4,
  0x000000068a5eb619, 0x000000068a6b49b1, 0x00000000003f0b33, 0x00000000003ee1f4,
  0x00000006659a63dd, 0x0000000665a6f775, 0x00000000003f0894, 0x00000000003ee1f4,
  0x00000006414654c6, 0x000000064152e85f, 0x00000000003f0627, 0x00000000003ee1f4,
  0x000000061d6de976, 0x000000061d7a7d0e, 0x00000000003f03e1, 0x00000000003ee1f4,
  0x00000005fa18541b, 0x00000005fa24e7b3, 0x00000000003f01b7, 0x00000000003ee1f4,
  0x00000005d7474686, 0x00000005d753da1e, 0x00000000003effa0, 0x00000000003ee1f4,
  0x00000005b4f6d019, 0x00000005b50363b1, 0x00000000003efd96, 0x00000000003ee1f4,
  0x00000005931e665b, 0x00000005932af9f3, 0x00000000003efb9a, 0x00000000003ee1f4,
  0x0000000571b2d461, 0x0000000571bf67f9, 0x00000000003ef9ad, 0x00000000003ee1f4,
  0x0000000550a89ee0, 0x0000000550b53278, 0x00000000003ef7d6, 0x00000000003ee1f4,
  0x000000052ff65732, 0x000000053002eaca, 0x00000000003ef61c, 0x00000000003ee1f4,
  0x000000050f96631d, 0x000000050fa2f6b5, 0x00000000003ef484, 0x00000000003ee1f4,
  0x00000004ef87e4b0, 0x00000004ef947848, 0x00000000003ef310, 0x00000000003ee1f4,
  0x00000004cfcea207, 0x00000004cfdb359f, 0x00000000003ef1c1, 0x00000000003ee1f4,
  0x00000004b07202c4, 0x00000004b07e965c, 0x00000000003ef093, 0x00000000003ee1f4,
  0x00000004917b64e8, 0x000000049187f880, 0x00000000003eef82, 0x00000000003ee1f4,
  0x0000000472f4260f, 0x000000047300b9a7, 0x00000000003eee88, 0x00000000003ee1f4,
  0x0000000454e3c686, 0x0000000454f05a1e, 0x00000000003eed9e, 0x00000000003ee1f4,
  0x00000004374e81ce, 0x00000004375b1566, 0x00000000003eecbe, 0x00000000003ee1f4,
  0x000000041a349dff, 0x000000041a413197, 0x00000000003eebe3, 0x00000000003ee1f4]

/-- The node `a = 5920` passes its test. -/
theorem periodNodeOk_node5920 : periodNodeOk periodBounds185 5920 = true := by
  cega

/-- The node `a = 5921` passes its test. -/
theorem periodNodeOk_node5921 : periodNodeOk periodBounds185 5921 = true := by
  cega

/-- The node `a = 5922` passes its test. -/
theorem periodNodeOk_node5922 : periodNodeOk periodBounds185 5922 = true := by
  cega

/-- The node `a = 5923` passes its test. -/
theorem periodNodeOk_node5923 : periodNodeOk periodBounds185 5923 = true := by
  cega

/-- The node `a = 5924` passes its test. -/
theorem periodNodeOk_node5924 : periodNodeOk periodBounds185 5924 = true := by
  cega

/-- The node `a = 5925` passes its test. -/
theorem periodNodeOk_node5925 : periodNodeOk periodBounds185 5925 = true := by
  cega

/-- The node `a = 5926` passes its test. -/
theorem periodNodeOk_node5926 : periodNodeOk periodBounds185 5926 = true := by
  cega

/-- The node `a = 5927` passes its test. -/
theorem periodNodeOk_node5927 : periodNodeOk periodBounds185 5927 = true := by
  cega

/-- The node `a = 5928` passes its test. -/
theorem periodNodeOk_node5928 : periodNodeOk periodBounds185 5928 = true := by
  cega

/-- The node `a = 5929` passes its test. -/
theorem periodNodeOk_node5929 : periodNodeOk periodBounds185 5929 = true := by
  cega

/-- The node `a = 5930` passes its test. -/
theorem periodNodeOk_node5930 : periodNodeOk periodBounds185 5930 = true := by
  cega

/-- The node `a = 5931` passes its test. -/
theorem periodNodeOk_node5931 : periodNodeOk periodBounds185 5931 = true := by
  cega

/-- The node `a = 5932` passes its test. -/
theorem periodNodeOk_node5932 : periodNodeOk periodBounds185 5932 = true := by
  cega

/-- The node `a = 5933` passes its test. -/
theorem periodNodeOk_node5933 : periodNodeOk periodBounds185 5933 = true := by
  cega

/-- The node `a = 5934` passes its test. -/
theorem periodNodeOk_node5934 : periodNodeOk periodBounds185 5934 = true := by
  cega

/-- The node `a = 5935` passes its test. -/
theorem periodNodeOk_node5935 : periodNodeOk periodBounds185 5935 = true := by
  cega

/-- The node `a = 5936` passes its test. -/
theorem periodNodeOk_node5936 : periodNodeOk periodBounds185 5936 = true := by
  cega

/-- The node `a = 5937` passes its test. -/
theorem periodNodeOk_node5937 : periodNodeOk periodBounds185 5937 = true := by
  cega

/-- The node `a = 5938` passes its test. -/
theorem periodNodeOk_node5938 : periodNodeOk periodBounds185 5938 = true := by
  cega

/-- The node `a = 5939` passes its test. -/
theorem periodNodeOk_node5939 : periodNodeOk periodBounds185 5939 = true := by
  cega

/-- The node `a = 5940` passes its test. -/
theorem periodNodeOk_node5940 : periodNodeOk periodBounds185 5940 = true := by
  cega

/-- The node `a = 5941` passes its test. -/
theorem periodNodeOk_node5941 : periodNodeOk periodBounds185 5941 = true := by
  cega

/-- The node `a = 5942` passes its test. -/
theorem periodNodeOk_node5942 : periodNodeOk periodBounds185 5942 = true := by
  cega

/-- The node `a = 5943` passes its test. -/
theorem periodNodeOk_node5943 : periodNodeOk periodBounds185 5943 = true := by
  cega

/-- The node `a = 5944` passes its test. -/
theorem periodNodeOk_node5944 : periodNodeOk periodBounds185 5944 = true := by
  cega

/-- The node `a = 5945` passes its test. -/
theorem periodNodeOk_node5945 : periodNodeOk periodBounds185 5945 = true := by
  cega

/-- The node `a = 5946` passes its test. -/
theorem periodNodeOk_node5946 : periodNodeOk periodBounds185 5946 = true := by
  cega

/-- The node `a = 5947` passes its test. -/
theorem periodNodeOk_node5947 : periodNodeOk periodBounds185 5947 = true := by
  cega

/-- The node `a = 5948` passes its test. -/
theorem periodNodeOk_node5948 : periodNodeOk periodBounds185 5948 = true := by
  cega

/-- The node `a = 5949` passes its test. -/
theorem periodNodeOk_node5949 : periodNodeOk periodBounds185 5949 = true := by
  cega

/-- The node `a = 5950` passes its test. -/
theorem periodNodeOk_node5950 : periodNodeOk periodBounds185 5950 = true := by
  cega

/-- The node `a = 5951` passes its test. -/
theorem periodNodeOk_node5951 : periodNodeOk periodBounds185 5951 = true := by
  cega

/-- The nodes `5920 ≤ a ≤ 5951` pass their tests. -/
theorem periodNodeOk_block185 (a : ℕ) (h₁ : 5920 ≤ a) (h₂ : a < 5952) :
    periodNodeOk periodBounds185 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5920, periodNodeOk_node5921, periodNodeOk_node5922, periodNodeOk_node5923,
    periodNodeOk_node5924, periodNodeOk_node5925, periodNodeOk_node5926, periodNodeOk_node5927,
    periodNodeOk_node5928, periodNodeOk_node5929, periodNodeOk_node5930, periodNodeOk_node5931,
    periodNodeOk_node5932, periodNodeOk_node5933, periodNodeOk_node5934, periodNodeOk_node5935,
    periodNodeOk_node5936, periodNodeOk_node5937, periodNodeOk_node5938, periodNodeOk_node5939,
    periodNodeOk_node5940, periodNodeOk_node5941, periodNodeOk_node5942, periodNodeOk_node5943,
    periodNodeOk_node5944, periodNodeOk_node5945, periodNodeOk_node5946, periodNodeOk_node5947,
    periodNodeOk_node5948, periodNodeOk_node5949, periodNodeOk_node5950, periodNodeOk_node5951]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
