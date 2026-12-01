/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes91
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3296 to 3327 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3296 ≤ a ≤ 3327`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `91` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds103`: the stored words of the 32 nodes.
* `periodNodeOk_node3296` to `periodNodeOk_node3327`: one node each.
* `periodNodeOk_block103`: the 32 nodes together.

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

/-- The stored words of the nodes `3296` to `3327`: four words of 64 bits a node, a node a line. -/
def periodBounds103 : List ℕ := [
  0x000d69180526c31b, 0x000d6918053356b3, 0x0000290997d2004b, 0x000002e724d79a64,
  0x000d6559293d7bf6, 0x000d6559294a0f8e, 0x000028205f14d1fd, 0x000002d548f7f2ce,
  0x000d61e3ce61a729, 0x000d61e3ce6e3ac1, 0x0000273da5d84699, 0x000002c3c8136bb9,
  0x000d5eb510d6eeb2, 0x000d5eb510e3824a, 0x000026612879efe8, 0x000002b2a18ba902,
  0x000d5bca154b9852, 0x000d5bca15582bea, 0x0000258aa70148b5, 0x000002a1d4b14c55,
  0x000d59200f1fcdca, 0x000d59200f2c6162, 0x000024b9e4e87a59, 0x0000029160c4cc87,
  0x000d56b441bb6711, 0x000d56b441c7faa9, 0x000023eea8e84e0a, 0x0000028144f748a3,
  0x000d5483fcee484f, 0x000d5483fcfadbe7, 0x00002328bcc71f00, 0x00000271806b60f0,
  0x000d528c959276b6, 0x000d528c959f0a4e, 0x00002267ed2aa62a, 0x0000026212361e21,
  0x000d50cb5c9ce652, 0x000d50cb5ca979eb, 0x000021ac096c7aa4, 0x00000252f95feb2d,
  0x000d4f3d9737960f, 0x000d4f3d974429a7, 0x000020f4e3712286, 0x0000024434e5a118,
  0x000d4de07a3d7de5, 0x000d4de07a4a117d, 0x000020424f818e98, 0x00000235c3b99f03,
  0x000d4cb12a887654, 0x000d4cb12a9509ec, 0x00001f942426d9f6, 0x00000227a4c4e4f7,
  0x000d4bacc231c2f7, 0x000d4bacc23e568f, 0x00001eea3a082579, 0x00000219d6e82623,
  0x000d4ad0599201ef, 0x000d4ad0599e9587, 0x00001e446bca6836, 0x0000020c58fcc7d8,
  0x000d4a1911d76f8e, 0x000d4a1911e40326, 0x00001da295f2123f, 0x000001ff29d5c58f,
  0x000d49841eb10a4c, 0x000d49841ebd9de4, 0x00001d0496c66590, 0x000001f2484076b2,
  0x000d490eccdd3673, 0x000d490ecce9ca0b, 0x00001c6a4e3670e7, 0x000001e5b305380d,
  0x000d48b684400a64, 0x000d48b6844c9dfc, 0x00001bd39dbf9f82, 0x000001d968e7ff50,
  0x000d4878c5440340, 0x000d4878c55096d8, 0x00001b406855d5c0, 0x000001cd68a8e1f7,
  0x000d4853226df192, 0x000d4853227a852a, 0x00001ab0924d1462, 0x000001c1b10499d2,
  0x000d484337fe135b, 0x000d4843380aa6f3, 0x00001a24014499db, 0x000001b640b50fe4,
  0x000d4846a400a0ce, 0x000d4846a40d3466, 0x0000199a9c137369, 0x000001ab1671f2f4,
  0x000d485b01291a88, 0x000d485b0135ae20, 0x000019144ab66786, 0x000001a030f15a94,
  0x000d487de630f7f5, 0x000d487de63d8b8d, 0x00001890f63f1aa5, 0x000001958ee872ee,
  0x000d48acea4ffe6f, 0x000d48acea5c9207, 0x0000181088c448c2, 0x0000018b2f0c29dd,
  0x000d48e5ae0a77bf, 0x000d48e5ae170b57, 0x00001792ed52ec17, 0x000001811011d413,
  0x000d4925e6628220, 0x000d4925e66f15b8, 0x000017180fe02c7a, 0x0000017730afc133,
  0x000d496b67d0ee2c, 0x000d496b67dd81c4, 0x0000169fdd3bfb59, 0x0000016d8f9db819,
  0x000d49b42e784ffd, 0x000d49b42e84e395, 0x0000162a43044c29, 0x000001642b955848,
  0x000d49fe61bf43fa, 0x000d49fe61cbd792, 0x000015b72f98e666, 0x0000015b035261e9,
  0x000d4a4852a8d0cd, 0x000d4a4852b56465, 0x00001546920fd9c9, 0x000001521592e9b6]

/-- The node `a = 3296` passes its test. -/
theorem periodNodeOk_node3296 : periodNodeOk periodBounds103 3296 = true := by
  cega

/-- The node `a = 3297` passes its test. -/
theorem periodNodeOk_node3297 : periodNodeOk periodBounds103 3297 = true := by
  cega

/-- The node `a = 3298` passes its test. -/
theorem periodNodeOk_node3298 : periodNodeOk periodBounds103 3298 = true := by
  cega

/-- The node `a = 3299` passes its test. -/
theorem periodNodeOk_node3299 : periodNodeOk periodBounds103 3299 = true := by
  cega

/-- The node `a = 3300` passes its test. -/
theorem periodNodeOk_node3300 : periodNodeOk periodBounds103 3300 = true := by
  cega

/-- The node `a = 3301` passes its test. -/
theorem periodNodeOk_node3301 : periodNodeOk periodBounds103 3301 = true := by
  cega

/-- The node `a = 3302` passes its test. -/
theorem periodNodeOk_node3302 : periodNodeOk periodBounds103 3302 = true := by
  cega

/-- The node `a = 3303` passes its test. -/
theorem periodNodeOk_node3303 : periodNodeOk periodBounds103 3303 = true := by
  cega

/-- The node `a = 3304` passes its test. -/
theorem periodNodeOk_node3304 : periodNodeOk periodBounds103 3304 = true := by
  cega

/-- The node `a = 3305` passes its test. -/
theorem periodNodeOk_node3305 : periodNodeOk periodBounds103 3305 = true := by
  cega

/-- The node `a = 3306` passes its test. -/
theorem periodNodeOk_node3306 : periodNodeOk periodBounds103 3306 = true := by
  cega

/-- The node `a = 3307` passes its test. -/
theorem periodNodeOk_node3307 : periodNodeOk periodBounds103 3307 = true := by
  cega

/-- The node `a = 3308` passes its test. -/
theorem periodNodeOk_node3308 : periodNodeOk periodBounds103 3308 = true := by
  cega

/-- The node `a = 3309` passes its test. -/
theorem periodNodeOk_node3309 : periodNodeOk periodBounds103 3309 = true := by
  cega

/-- The node `a = 3310` passes its test. -/
theorem periodNodeOk_node3310 : periodNodeOk periodBounds103 3310 = true := by
  cega

/-- The node `a = 3311` passes its test. -/
theorem periodNodeOk_node3311 : periodNodeOk periodBounds103 3311 = true := by
  cega

/-- The node `a = 3312` passes its test. -/
theorem periodNodeOk_node3312 : periodNodeOk periodBounds103 3312 = true := by
  cega

/-- The node `a = 3313` passes its test. -/
theorem periodNodeOk_node3313 : periodNodeOk periodBounds103 3313 = true := by
  cega

/-- The node `a = 3314` passes its test. -/
theorem periodNodeOk_node3314 : periodNodeOk periodBounds103 3314 = true := by
  cega

/-- The node `a = 3315` passes its test. -/
theorem periodNodeOk_node3315 : periodNodeOk periodBounds103 3315 = true := by
  cega

/-- The node `a = 3316` passes its test. -/
theorem periodNodeOk_node3316 : periodNodeOk periodBounds103 3316 = true := by
  cega

/-- The node `a = 3317` passes its test. -/
theorem periodNodeOk_node3317 : periodNodeOk periodBounds103 3317 = true := by
  cega

/-- The node `a = 3318` passes its test. -/
theorem periodNodeOk_node3318 : periodNodeOk periodBounds103 3318 = true := by
  cega

/-- The node `a = 3319` passes its test. -/
theorem periodNodeOk_node3319 : periodNodeOk periodBounds103 3319 = true := by
  cega

/-- The node `a = 3320` passes its test. -/
theorem periodNodeOk_node3320 : periodNodeOk periodBounds103 3320 = true := by
  cega

/-- The node `a = 3321` passes its test. -/
theorem periodNodeOk_node3321 : periodNodeOk periodBounds103 3321 = true := by
  cega

/-- The node `a = 3322` passes its test. -/
theorem periodNodeOk_node3322 : periodNodeOk periodBounds103 3322 = true := by
  cega

/-- The node `a = 3323` passes its test. -/
theorem periodNodeOk_node3323 : periodNodeOk periodBounds103 3323 = true := by
  cega

/-- The node `a = 3324` passes its test. -/
theorem periodNodeOk_node3324 : periodNodeOk periodBounds103 3324 = true := by
  cega

/-- The node `a = 3325` passes its test. -/
theorem periodNodeOk_node3325 : periodNodeOk periodBounds103 3325 = true := by
  cega

/-- The node `a = 3326` passes its test. -/
theorem periodNodeOk_node3326 : periodNodeOk periodBounds103 3326 = true := by
  cega

/-- The node `a = 3327` passes its test. -/
theorem periodNodeOk_node3327 : periodNodeOk periodBounds103 3327 = true := by
  cega

/-- The nodes `3296 ≤ a ≤ 3327` pass their tests. -/
theorem periodNodeOk_block103 (a : ℕ) (h₁ : 3296 ≤ a) (h₂ : a < 3328) :
    periodNodeOk periodBounds103 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3296, periodNodeOk_node3297, periodNodeOk_node3298, periodNodeOk_node3299,
    periodNodeOk_node3300, periodNodeOk_node3301, periodNodeOk_node3302, periodNodeOk_node3303,
    periodNodeOk_node3304, periodNodeOk_node3305, periodNodeOk_node3306, periodNodeOk_node3307,
    periodNodeOk_node3308, periodNodeOk_node3309, periodNodeOk_node3310, periodNodeOk_node3311,
    periodNodeOk_node3312, periodNodeOk_node3313, periodNodeOk_node3314, periodNodeOk_node3315,
    periodNodeOk_node3316, periodNodeOk_node3317, periodNodeOk_node3318, periodNodeOk_node3319,
    periodNodeOk_node3320, periodNodeOk_node3321, periodNodeOk_node3322, periodNodeOk_node3323,
    periodNodeOk_node3324, periodNodeOk_node3325, periodNodeOk_node3326, periodNodeOk_node3327]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
