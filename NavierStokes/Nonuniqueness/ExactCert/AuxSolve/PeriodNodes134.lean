/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes122
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4288 to 4319 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4288 ≤ a ≤ 4319`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `122` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds134`: the stored words of the 32 nodes.
* `periodNodeOk_node4288` to `periodNodeOk_node4319`: one node each.
* `periodNodeOk_block134`: the 32 nodes together.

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

/-- The stored words of the nodes `4288` to `4319`: four words of 64 bits a node, a node a line. -/
def periodBounds134 : List ℕ := [
  0x0021e4a3dbd8146c, 0x0021e4a3dbe4a804, 0x0000000b22f9ab15, 0x000000005f9955dd,
  0x0021c763222f89cd, 0x0021c763223c1d65, 0x0000000b3a60b39e, 0x000000005fc4b583,
  0x0021a97495ad3906, 0x0021a97495b9cc9e, 0x0000000b51b6e26d, 0x000000005fed623d,
  0x00218ada6fb095f0, 0x00218ada6fbd2988, 0x0000000b68fc094d, 0x00000000601373f1,
  0x00216b9899491d9f, 0x00216b989955b137, 0x0000000b802ffaa8, 0x000000006036fa32,
  0x00214bb4dec8ab12, 0x00214bb4ded53eaa, 0x0000000b975268b5, 0x000000006057f77d,
  0x00212b36d5e5643e, 0x00212b36d5f1f7d6, 0x0000000bae62cc0d, 0x0000000060765f4f,
  0x00210a27799ab7c5, 0x00210a2779a74b5d, 0x0000000bc560570d, 0x000000006092178c,
  0x0020e8908f52c2bc, 0x0020e8908f5f5654, 0x0000000bdc49f893, 0x0000000060aafcd3,
  0x0020c67bf4d860c8, 0x0020c67bf4e4f460, 0x0000000bf31e6d90, 0x0000000060c0e8e1,
  0x0020a3f2fb6d614f, 0x0020a3f2fb79f4e7, 0x0000000c09dc5da0, 0x0000000060d3b98a,
  0x002080fdf16fa9cf, 0x002080fdf17c3d67, 0x0000000c20827cad, 0x0000000060e356cf,
  0x00205da3f258dc01, 0x00205da3f2656f99, 0x0000000c370faa7f, 0x0000000060efb6bd,
  0x002039eb06bff944, 0x002039eb06cc8cdc, 0x0000000c4d8309a0, 0x0000000060f8de2f,
  0x002015d88de7a997, 0x002015d88df43d2f, 0x0000000c63dc08e0, 0x0000000060fede63,
  0x001ff171db00e33c, 0x001ff171db0d76d4, 0x0000000c7a1a5d87, 0x000000006101cfdf,
  0x001fccbce479f99b, 0x001fccbce4868d33, 0x0000000c903def9a, 0x000000006101cbde,
  0x001fa7c0de3b9a03, 0x001fa7c0de482d9b, 0x0000000ca646bc64, 0x0000000060fee5b2,
  0x001f82869a919c28, 0x001f82869a9e2fc0, 0x0000000cbc34b584, 0x0000000060f92588,
  0x001f5d1898e25ef9, 0x001f5d1898eef291, 0x0000000cd207a369, 0x0000000060f085b0,
  0x001f3782bb21401c, 0x001f3782bb2dd3b4, 0x0000000ce7bf117c, 0x0000000060e4f2eb,
  0x001f11d1aef02e7e, 0x001f11d1aefcc216, 0x0000000cfd5a481a, 0x0000000060d64fbe,
  0x001eec1228bd5602, 0x001eec1228c9e99a, 0x0000000d12d855af, 0x0000000060c479f7,
  0x001ec65019b455ef, 0x001ec65019c0e987, 0x0000000d2838250a, 0x0000000060af5142,
  0x001ea0960ae4aa02, 0x001ea0960af13d9a, 0x0000000d3d789c41, 0x000000006096bd5d,
  0x001e7aecc08a26df, 0x001e7aecc096ba77, 0x0000000d5298bda4, 0x00000000607ab285,
  0x001e555b39b34ba1, 0x001e555b39bfdf39, 0x0000000d6797c3e5, 0x00000000605b3329,
  0x001e2fe70d7019a4, 0x001e2fe70d7cad3c, 0x0000000d7c753395, 0x0000000060384e92,
  0x001e0a9512c34705, 0x001e0a9512cfda9d, 0x0000000d9130de5d, 0x0000000060121cbf,
  0x001de56a2f9c58a3, 0x001de56a2fa8ec3b, 0x0000000da5cad763, 0x000000005fe8b87e,
  0x001dc06c20faa3af, 0x001dc06c21073747, 0x0000000dba435b47, 0x000000005fbc3900,
  0x001d9ba20dec8efc, 0x001d9ba20df92294, 0x0000000dce9ab0dc, 0x000000005f8cac57]

/-- The node `a = 4288` passes its test. -/
theorem periodNodeOk_node4288 : periodNodeOk periodBounds134 4288 = true := by
  cega

/-- The node `a = 4289` passes its test. -/
theorem periodNodeOk_node4289 : periodNodeOk periodBounds134 4289 = true := by
  cega

/-- The node `a = 4290` passes its test. -/
theorem periodNodeOk_node4290 : periodNodeOk periodBounds134 4290 = true := by
  cega

/-- The node `a = 4291` passes its test. -/
theorem periodNodeOk_node4291 : periodNodeOk periodBounds134 4291 = true := by
  cega

/-- The node `a = 4292` passes its test. -/
theorem periodNodeOk_node4292 : periodNodeOk periodBounds134 4292 = true := by
  cega

/-- The node `a = 4293` passes its test. -/
theorem periodNodeOk_node4293 : periodNodeOk periodBounds134 4293 = true := by
  cega

/-- The node `a = 4294` passes its test. -/
theorem periodNodeOk_node4294 : periodNodeOk periodBounds134 4294 = true := by
  cega

/-- The node `a = 4295` passes its test. -/
theorem periodNodeOk_node4295 : periodNodeOk periodBounds134 4295 = true := by
  cega

/-- The node `a = 4296` passes its test. -/
theorem periodNodeOk_node4296 : periodNodeOk periodBounds134 4296 = true := by
  cega

/-- The node `a = 4297` passes its test. -/
theorem periodNodeOk_node4297 : periodNodeOk periodBounds134 4297 = true := by
  cega

/-- The node `a = 4298` passes its test. -/
theorem periodNodeOk_node4298 : periodNodeOk periodBounds134 4298 = true := by
  cega

/-- The node `a = 4299` passes its test. -/
theorem periodNodeOk_node4299 : periodNodeOk periodBounds134 4299 = true := by
  cega

/-- The node `a = 4300` passes its test. -/
theorem periodNodeOk_node4300 : periodNodeOk periodBounds134 4300 = true := by
  cega

/-- The node `a = 4301` passes its test. -/
theorem periodNodeOk_node4301 : periodNodeOk periodBounds134 4301 = true := by
  cega

/-- The node `a = 4302` passes its test. -/
theorem periodNodeOk_node4302 : periodNodeOk periodBounds134 4302 = true := by
  cega

/-- The node `a = 4303` passes its test. -/
theorem periodNodeOk_node4303 : periodNodeOk periodBounds134 4303 = true := by
  cega

/-- The node `a = 4304` passes its test. -/
theorem periodNodeOk_node4304 : periodNodeOk periodBounds134 4304 = true := by
  cega

/-- The node `a = 4305` passes its test. -/
theorem periodNodeOk_node4305 : periodNodeOk periodBounds134 4305 = true := by
  cega

/-- The node `a = 4306` passes its test. -/
theorem periodNodeOk_node4306 : periodNodeOk periodBounds134 4306 = true := by
  cega

/-- The node `a = 4307` passes its test. -/
theorem periodNodeOk_node4307 : periodNodeOk periodBounds134 4307 = true := by
  cega

/-- The node `a = 4308` passes its test. -/
theorem periodNodeOk_node4308 : periodNodeOk periodBounds134 4308 = true := by
  cega

/-- The node `a = 4309` passes its test. -/
theorem periodNodeOk_node4309 : periodNodeOk periodBounds134 4309 = true := by
  cega

/-- The node `a = 4310` passes its test. -/
theorem periodNodeOk_node4310 : periodNodeOk periodBounds134 4310 = true := by
  cega

/-- The node `a = 4311` passes its test. -/
theorem periodNodeOk_node4311 : periodNodeOk periodBounds134 4311 = true := by
  cega

/-- The node `a = 4312` passes its test. -/
theorem periodNodeOk_node4312 : periodNodeOk periodBounds134 4312 = true := by
  cega

/-- The node `a = 4313` passes its test. -/
theorem periodNodeOk_node4313 : periodNodeOk periodBounds134 4313 = true := by
  cega

/-- The node `a = 4314` passes its test. -/
theorem periodNodeOk_node4314 : periodNodeOk periodBounds134 4314 = true := by
  cega

/-- The node `a = 4315` passes its test. -/
theorem periodNodeOk_node4315 : periodNodeOk periodBounds134 4315 = true := by
  cega

/-- The node `a = 4316` passes its test. -/
theorem periodNodeOk_node4316 : periodNodeOk periodBounds134 4316 = true := by
  cega

/-- The node `a = 4317` passes its test. -/
theorem periodNodeOk_node4317 : periodNodeOk periodBounds134 4317 = true := by
  cega

/-- The node `a = 4318` passes its test. -/
theorem periodNodeOk_node4318 : periodNodeOk periodBounds134 4318 = true := by
  cega

/-- The node `a = 4319` passes its test. -/
theorem periodNodeOk_node4319 : periodNodeOk periodBounds134 4319 = true := by
  cega

/-- The nodes `4288 ≤ a ≤ 4319` pass their tests. -/
theorem periodNodeOk_block134 (a : ℕ) (h₁ : 4288 ≤ a) (h₂ : a < 4320) :
    periodNodeOk periodBounds134 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4288, periodNodeOk_node4289, periodNodeOk_node4290, periodNodeOk_node4291,
    periodNodeOk_node4292, periodNodeOk_node4293, periodNodeOk_node4294, periodNodeOk_node4295,
    periodNodeOk_node4296, periodNodeOk_node4297, periodNodeOk_node4298, periodNodeOk_node4299,
    periodNodeOk_node4300, periodNodeOk_node4301, periodNodeOk_node4302, periodNodeOk_node4303,
    periodNodeOk_node4304, periodNodeOk_node4305, periodNodeOk_node4306, periodNodeOk_node4307,
    periodNodeOk_node4308, periodNodeOk_node4309, periodNodeOk_node4310, periodNodeOk_node4311,
    periodNodeOk_node4312, periodNodeOk_node4313, periodNodeOk_node4314, periodNodeOk_node4315,
    periodNodeOk_node4316, periodNodeOk_node4317, periodNodeOk_node4318, periodNodeOk_node4319]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
