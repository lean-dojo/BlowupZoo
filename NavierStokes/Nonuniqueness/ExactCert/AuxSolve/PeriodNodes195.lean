/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes183
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6240 to 6271 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6240 ≤ a ≤ 6271`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `183` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds195`: the stored words of the 32 nodes.
* `periodNodeOk_node6240` to `periodNodeOk_node6271`: one node each.
* `periodNodeOk_block195`: the 32 nodes together.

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

/-- The stored words of the nodes `6240` to `6271`: four words of 64 bits a node, a node a line. -/
def periodBounds195 : List ℕ := [
  0x000000029f560267, 0x000000029f6295ff, 0x00000000005d5589, 0x00000000003ee1f4,
  0x00000002b2bf780b, 0x00000002b2cc0ba3, 0x00000000005e37d8, 0x00000000003ee1f4,
  0x00000002c6841a00, 0x00000002c690ad98, 0x00000000005f1f22, 0x00000000003ee1f4,
  0x00000002daaaf3b3, 0x00000002dab7874b, 0x0000000000600b0d, 0x00000000003ee1f4,
  0x00000002ef40e9ec, 0x00000002ef4d7d84, 0x000000000060fb71, 0x00000000003ee1f4,
  0x000000030456ac83, 0x000000030463401b, 0x000000000061f061, 0x00000000003ee1f4,
  0x0000000319fdc193, 0x000000031a0a552c, 0x000000000062ea37, 0x00000000003ee1f4,
  0x000000033045478c, 0x000000033051db24, 0x000000000063e983, 0x00000000003ee1f4,
  0x0000000347371ea7, 0x000000034743b23f, 0x000000000064eef3, 0x00000000003ee1f4,
  0x000000035ed61a16, 0x000000035ee2adae, 0x000000000065fb37, 0x00000000003ee1f4,
  0x00000003771da83f, 0x00000003772a3bd7, 0x0000000000670edb, 0x00000000003ee1f4,
  0x000000039003179c, 0x00000003900fab34, 0x0000000000682a34, 0x00000000003ee1f4,
  0x00000003a97846f1, 0x00000003a984da89, 0x0000000000694d4e, 0x00000000003ee1f4,
  0x00000003c36f3bef, 0x00000003c37bcf88, 0x00000000006a77f0, 0x00000000003ee1f4,
  0x00000003dddddf0f, 0x00000003ddea72a7, 0x00000000006ba9ad, 0x00000000003ee1f4,
  0x00000003f8c10740, 0x00000003f8cd9ad8, 0x00000000006ce205, 0x00000000003ee1f4,
  0x00000004141e1dce, 0x00000004142ab166, 0x00000000006e2083, 0x00000000003ee1f4,
  0x000000043002edbe, 0x00000004300f8156, 0x00000000006f64e1, 0x00000000003ee1f4,
  0x000000044c8398ec, 0x000000044c902c84, 0x000000000070af22, 0x00000000003ee1f4,
  0x0000000469b71739, 0x0000000469c3aad1, 0x000000000071ff9a, 0x00000000003ee1f4,
  0x0000000487b2f879, 0x0000000487bf8c11, 0x00000000007356e4, 0x00000000003ee1f4,
  0x00000004a6874ecf, 0x00000004a693e267, 0x000000000074b5cc, 0x00000000003ee1f4,
  0x00000004c63ba4ff, 0x00000004c6483897, 0x0000000000761d26, 0x00000000003ee1f4,
  0x00000004e6cdb39c, 0x00000004e6da4734, 0x0000000000778dab, 0x00000000003ee1f4,
  0x000000050832311a, 0x00000005083ec4b2, 0x00000000007907d8, 0x00000000003ee1f4,
  0x000000052a57a97f, 0x000000052a643d17, 0x00000000007a8bd5, 0x00000000003ee1f4,
  0x000000054d2ad776, 0x000000054d376b0e, 0x00000000007c1977, 0x00000000003ee1f4,
  0x00000005709b9a32, 0x0000000570a82dca, 0x00000000007db04c, 0x00000000003ee1f4,
  0x0000000594a172d0, 0x0000000594ae0668, 0x00000000007f4fc0, 0x00000000003ee1f4,
  0x00000005b93e8138, 0x00000005b94b14d0, 0x000000000080f73f, 0x00000000003ee1f4,
  0x00000005de8044fb, 0x00000005de8cd893, 0x000000000082a664, 0x00000000003ee1f4,
  0x00000006047de26d, 0x00000006048a7605, 0x0000000000845d19, 0x00000000003ee1f4]

/-- The node `a = 6240` passes its test. -/
theorem periodNodeOk_node6240 : periodNodeOk periodBounds195 6240 = true := by
  cega

/-- The node `a = 6241` passes its test. -/
theorem periodNodeOk_node6241 : periodNodeOk periodBounds195 6241 = true := by
  cega

/-- The node `a = 6242` passes its test. -/
theorem periodNodeOk_node6242 : periodNodeOk periodBounds195 6242 = true := by
  cega

/-- The node `a = 6243` passes its test. -/
theorem periodNodeOk_node6243 : periodNodeOk periodBounds195 6243 = true := by
  cega

/-- The node `a = 6244` passes its test. -/
theorem periodNodeOk_node6244 : periodNodeOk periodBounds195 6244 = true := by
  cega

/-- The node `a = 6245` passes its test. -/
theorem periodNodeOk_node6245 : periodNodeOk periodBounds195 6245 = true := by
  cega

/-- The node `a = 6246` passes its test. -/
theorem periodNodeOk_node6246 : periodNodeOk periodBounds195 6246 = true := by
  cega

/-- The node `a = 6247` passes its test. -/
theorem periodNodeOk_node6247 : periodNodeOk periodBounds195 6247 = true := by
  cega

/-- The node `a = 6248` passes its test. -/
theorem periodNodeOk_node6248 : periodNodeOk periodBounds195 6248 = true := by
  cega

/-- The node `a = 6249` passes its test. -/
theorem periodNodeOk_node6249 : periodNodeOk periodBounds195 6249 = true := by
  cega

/-- The node `a = 6250` passes its test. -/
theorem periodNodeOk_node6250 : periodNodeOk periodBounds195 6250 = true := by
  cega

/-- The node `a = 6251` passes its test. -/
theorem periodNodeOk_node6251 : periodNodeOk periodBounds195 6251 = true := by
  cega

/-- The node `a = 6252` passes its test. -/
theorem periodNodeOk_node6252 : periodNodeOk periodBounds195 6252 = true := by
  cega

/-- The node `a = 6253` passes its test. -/
theorem periodNodeOk_node6253 : periodNodeOk periodBounds195 6253 = true := by
  cega

/-- The node `a = 6254` passes its test. -/
theorem periodNodeOk_node6254 : periodNodeOk periodBounds195 6254 = true := by
  cega

/-- The node `a = 6255` passes its test. -/
theorem periodNodeOk_node6255 : periodNodeOk periodBounds195 6255 = true := by
  cega

/-- The node `a = 6256` passes its test. -/
theorem periodNodeOk_node6256 : periodNodeOk periodBounds195 6256 = true := by
  cega

/-- The node `a = 6257` passes its test. -/
theorem periodNodeOk_node6257 : periodNodeOk periodBounds195 6257 = true := by
  cega

/-- The node `a = 6258` passes its test. -/
theorem periodNodeOk_node6258 : periodNodeOk periodBounds195 6258 = true := by
  cega

/-- The node `a = 6259` passes its test. -/
theorem periodNodeOk_node6259 : periodNodeOk periodBounds195 6259 = true := by
  cega

/-- The node `a = 6260` passes its test. -/
theorem periodNodeOk_node6260 : periodNodeOk periodBounds195 6260 = true := by
  cega

/-- The node `a = 6261` passes its test. -/
theorem periodNodeOk_node6261 : periodNodeOk periodBounds195 6261 = true := by
  cega

/-- The node `a = 6262` passes its test. -/
theorem periodNodeOk_node6262 : periodNodeOk periodBounds195 6262 = true := by
  cega

/-- The node `a = 6263` passes its test. -/
theorem periodNodeOk_node6263 : periodNodeOk periodBounds195 6263 = true := by
  cega

/-- The node `a = 6264` passes its test. -/
theorem periodNodeOk_node6264 : periodNodeOk periodBounds195 6264 = true := by
  cega

/-- The node `a = 6265` passes its test. -/
theorem periodNodeOk_node6265 : periodNodeOk periodBounds195 6265 = true := by
  cega

/-- The node `a = 6266` passes its test. -/
theorem periodNodeOk_node6266 : periodNodeOk periodBounds195 6266 = true := by
  cega

/-- The node `a = 6267` passes its test. -/
theorem periodNodeOk_node6267 : periodNodeOk periodBounds195 6267 = true := by
  cega

/-- The node `a = 6268` passes its test. -/
theorem periodNodeOk_node6268 : periodNodeOk periodBounds195 6268 = true := by
  cega

/-- The node `a = 6269` passes its test. -/
theorem periodNodeOk_node6269 : periodNodeOk periodBounds195 6269 = true := by
  cega

/-- The node `a = 6270` passes its test. -/
theorem periodNodeOk_node6270 : periodNodeOk periodBounds195 6270 = true := by
  cega

/-- The node `a = 6271` passes its test. -/
theorem periodNodeOk_node6271 : periodNodeOk periodBounds195 6271 = true := by
  cega

/-- The nodes `6240 ≤ a ≤ 6271` pass their tests. -/
theorem periodNodeOk_block195 (a : ℕ) (h₁ : 6240 ≤ a) (h₂ : a < 6272) :
    periodNodeOk periodBounds195 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6240, periodNodeOk_node6241, periodNodeOk_node6242, periodNodeOk_node6243,
    periodNodeOk_node6244, periodNodeOk_node6245, periodNodeOk_node6246, periodNodeOk_node6247,
    periodNodeOk_node6248, periodNodeOk_node6249, periodNodeOk_node6250, periodNodeOk_node6251,
    periodNodeOk_node6252, periodNodeOk_node6253, periodNodeOk_node6254, periodNodeOk_node6255,
    periodNodeOk_node6256, periodNodeOk_node6257, periodNodeOk_node6258, periodNodeOk_node6259,
    periodNodeOk_node6260, periodNodeOk_node6261, periodNodeOk_node6262, periodNodeOk_node6263,
    periodNodeOk_node6264, periodNodeOk_node6265, periodNodeOk_node6266, periodNodeOk_node6267,
    periodNodeOk_node6268, periodNodeOk_node6269, periodNodeOk_node6270, periodNodeOk_node6271]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
