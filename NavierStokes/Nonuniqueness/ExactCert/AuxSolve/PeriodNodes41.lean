/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes29
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1312 to 1343 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1312 ≤ a ≤ 1343`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `29` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds41`: the stored words of the 32 nodes.
* `periodNodeOk_node1312` to `periodNodeOk_node1343`: one node each.
* `periodNodeOk_block41`: the 32 nodes together.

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

/-- The stored words of the nodes `1312` to `1343`: four words of 64 bits a node, a node a line. -/
def periodBounds41 : List ℕ := [
  0x0000000000000000, 0x00000000000c8929, 0x000000033978b77f, 0x00000000003f6e1e,
  0x0000000000000000, 0x00000000000add1e, 0x0000000328f3bd6d, 0x00000000003f699d,
  0x0000000000000000, 0x000000000008b246, 0x0000000318cc7b73, 0x00000000003f654f,
  0x0000000000000000, 0x000000000007eb78, 0x000000030900d14f, 0x00000000003f6133,
  0x0000000000000000, 0x000000000009402d, 0x00000002f98eaa03, 0x00000000003f5d43,
  0x0000000000000000, 0x00000000000ba28e, 0x00000002ea73f3c7, 0x00000000003f5979,
  0x0000000000008ad8, 0x00000000000d1e70, 0x00000002dbae9aaf, 0x00000000003f55cd,
  0x0000000000000000, 0x00000000000c7623, 0x00000002cd3c8707, 0x00000000003f5239,
  0x0000000000000000, 0x00000000000a26f8, 0x00000002bf1b9f9e, 0x00000000003f4eb9,
  0x0000000000000000, 0x000000000008005e, 0x00000002b149cf54, 0x00000000003f4b49,
  0x0000000000000000, 0x000000000007a76e, 0x00000002a3c50c93, 0x00000000003f47ea,
  0x0000000000000000, 0x000000000009427b, 0x00000002968b60f1, 0x00000000003f449f,
  0x0000000000000000, 0x00000000000b636d, 0x00000002899aef44, 0x00000000003f416c,
  0x0000000000000000, 0x00000000000c3dc5, 0x000000027cf1f6b9, 0x00000000003f3e55,
  0x0000000000000000, 0x00000000000b2432, 0x00000002708ed253, 0x00000000003f3b5e,
  0x0000000000000000, 0x0000000000091235, 0x00000002646ff4da, 0x00000000003f388a,
  0x0000000000000000, 0x000000000007d3b5, 0x000000025893e21f, 0x00000000003f35d7,
  0x0000000000000000, 0x0000000000088208, 0x000000024cf92717, 0x00000000003f3343,
  0x0000000000000000, 0x00000000000a9890, 0x00000002419e5261, 0x00000000003f30ca,
  0x0000000000000000, 0x00000000000c6264, 0x000000023681eeda, 0x00000000003f2e66,
  0x0000000000000000, 0x00000000000c637a, 0x000000022ba2814c, 0x00000000003f2c13,
  0x0000000000000000, 0x00000000000a9145, 0x0000000220fe8998, 0x00000000003f29cc,
  0x0000000000000000, 0x000000000008599e, 0x0000000216948707, 0x00000000003f278f,
  0x0000000000000000, 0x0000000000077550, 0x000000020c62fea9, 0x00000000003f255c,
  0x0000000000000000, 0x0000000000088155, 0x000000020268824a, 0x00000000003f2333,
  0x0000000000000000, 0x00000000000a85e6, 0x00000001f8a3b66d, 0x00000000003f2117,
  0x0000000000000000, 0x00000000000bcb16, 0x00000001ef1355f3, 0x00000000003f1f0d,
  0x0000000000000000, 0x00000000000b4704, 0x00000001e5b6329a, 0x00000000003f1d17,
  0x0000000000000000, 0x00000000000975cc, 0x00000001dc8b3249, 0x00000000003f1b37,
  0x0000000000000000, 0x000000000007eb5b, 0x00000001d39149b5, 0x00000000003f196e,
  0x0000000000000000, 0x000000000007fea0, 0x00000001cac7758f, 0x00000000003f17bb,
  0x0000000000000000, 0x000000000009aaac, 0x00000001c22cb3b2, 0x00000000003f161c]

/-- The node `a = 1312` passes its test. -/
theorem periodNodeOk_node1312 : periodNodeOk periodBounds41 1312 = true := by
  cega

/-- The node `a = 1313` passes its test. -/
theorem periodNodeOk_node1313 : periodNodeOk periodBounds41 1313 = true := by
  cega

/-- The node `a = 1314` passes its test. -/
theorem periodNodeOk_node1314 : periodNodeOk periodBounds41 1314 = true := by
  cega

/-- The node `a = 1315` passes its test. -/
theorem periodNodeOk_node1315 : periodNodeOk periodBounds41 1315 = true := by
  cega

/-- The node `a = 1316` passes its test. -/
theorem periodNodeOk_node1316 : periodNodeOk periodBounds41 1316 = true := by
  cega

/-- The node `a = 1317` passes its test. -/
theorem periodNodeOk_node1317 : periodNodeOk periodBounds41 1317 = true := by
  cega

/-- The node `a = 1318` passes its test. -/
theorem periodNodeOk_node1318 : periodNodeOk periodBounds41 1318 = true := by
  cega

/-- The node `a = 1319` passes its test. -/
theorem periodNodeOk_node1319 : periodNodeOk periodBounds41 1319 = true := by
  cega

/-- The node `a = 1320` passes its test. -/
theorem periodNodeOk_node1320 : periodNodeOk periodBounds41 1320 = true := by
  cega

/-- The node `a = 1321` passes its test. -/
theorem periodNodeOk_node1321 : periodNodeOk periodBounds41 1321 = true := by
  cega

/-- The node `a = 1322` passes its test. -/
theorem periodNodeOk_node1322 : periodNodeOk periodBounds41 1322 = true := by
  cega

/-- The node `a = 1323` passes its test. -/
theorem periodNodeOk_node1323 : periodNodeOk periodBounds41 1323 = true := by
  cega

/-- The node `a = 1324` passes its test. -/
theorem periodNodeOk_node1324 : periodNodeOk periodBounds41 1324 = true := by
  cega

/-- The node `a = 1325` passes its test. -/
theorem periodNodeOk_node1325 : periodNodeOk periodBounds41 1325 = true := by
  cega

/-- The node `a = 1326` passes its test. -/
theorem periodNodeOk_node1326 : periodNodeOk periodBounds41 1326 = true := by
  cega

/-- The node `a = 1327` passes its test. -/
theorem periodNodeOk_node1327 : periodNodeOk periodBounds41 1327 = true := by
  cega

/-- The node `a = 1328` passes its test. -/
theorem periodNodeOk_node1328 : periodNodeOk periodBounds41 1328 = true := by
  cega

/-- The node `a = 1329` passes its test. -/
theorem periodNodeOk_node1329 : periodNodeOk periodBounds41 1329 = true := by
  cega

/-- The node `a = 1330` passes its test. -/
theorem periodNodeOk_node1330 : periodNodeOk periodBounds41 1330 = true := by
  cega

/-- The node `a = 1331` passes its test. -/
theorem periodNodeOk_node1331 : periodNodeOk periodBounds41 1331 = true := by
  cega

/-- The node `a = 1332` passes its test. -/
theorem periodNodeOk_node1332 : periodNodeOk periodBounds41 1332 = true := by
  cega

/-- The node `a = 1333` passes its test. -/
theorem periodNodeOk_node1333 : periodNodeOk periodBounds41 1333 = true := by
  cega

/-- The node `a = 1334` passes its test. -/
theorem periodNodeOk_node1334 : periodNodeOk periodBounds41 1334 = true := by
  cega

/-- The node `a = 1335` passes its test. -/
theorem periodNodeOk_node1335 : periodNodeOk periodBounds41 1335 = true := by
  cega

/-- The node `a = 1336` passes its test. -/
theorem periodNodeOk_node1336 : periodNodeOk periodBounds41 1336 = true := by
  cega

/-- The node `a = 1337` passes its test. -/
theorem periodNodeOk_node1337 : periodNodeOk periodBounds41 1337 = true := by
  cega

/-- The node `a = 1338` passes its test. -/
theorem periodNodeOk_node1338 : periodNodeOk periodBounds41 1338 = true := by
  cega

/-- The node `a = 1339` passes its test. -/
theorem periodNodeOk_node1339 : periodNodeOk periodBounds41 1339 = true := by
  cega

/-- The node `a = 1340` passes its test. -/
theorem periodNodeOk_node1340 : periodNodeOk periodBounds41 1340 = true := by
  cega

/-- The node `a = 1341` passes its test. -/
theorem periodNodeOk_node1341 : periodNodeOk periodBounds41 1341 = true := by
  cega

/-- The node `a = 1342` passes its test. -/
theorem periodNodeOk_node1342 : periodNodeOk periodBounds41 1342 = true := by
  cega

/-- The node `a = 1343` passes its test. -/
theorem periodNodeOk_node1343 : periodNodeOk periodBounds41 1343 = true := by
  cega

/-- The nodes `1312 ≤ a ≤ 1343` pass their tests. -/
theorem periodNodeOk_block41 (a : ℕ) (h₁ : 1312 ≤ a) (h₂ : a < 1344) :
    periodNodeOk periodBounds41 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1312, periodNodeOk_node1313, periodNodeOk_node1314, periodNodeOk_node1315,
    periodNodeOk_node1316, periodNodeOk_node1317, periodNodeOk_node1318, periodNodeOk_node1319,
    periodNodeOk_node1320, periodNodeOk_node1321, periodNodeOk_node1322, periodNodeOk_node1323,
    periodNodeOk_node1324, periodNodeOk_node1325, periodNodeOk_node1326, periodNodeOk_node1327,
    periodNodeOk_node1328, periodNodeOk_node1329, periodNodeOk_node1330, periodNodeOk_node1331,
    periodNodeOk_node1332, periodNodeOk_node1333, periodNodeOk_node1334, periodNodeOk_node1335,
    periodNodeOk_node1336, periodNodeOk_node1337, periodNodeOk_node1338, periodNodeOk_node1339,
    periodNodeOk_node1340, periodNodeOk_node1341, periodNodeOk_node1342, periodNodeOk_node1343]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
