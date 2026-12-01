/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes144
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4992 to 5023 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4992 ≤ a ≤ 5023`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `144` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds156`: the stored words of the 32 nodes.
* `periodNodeOk_node4992` to `periodNodeOk_node5023`: one node each.
* `periodNodeOk_block156`: the 32 nodes together.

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

/-- The stored words of the nodes `4992` to `5023`: four words of 64 bits a node, a node a line. -/
def periodBounds156 : List ℕ := [
  0x0004b4008d51c163, 0x0004b4008d5e54fb, 0x002fe430770de32e, 0x00023f651ff1b374,
  0x00048c6fafb49724, 0x00048c6fafc12abc, 0x002e11adf5e5a391, 0x00022a1a11a9fc90,
  0x00046bcced19eb66, 0x00046bcced267efe, 0x002c210e6b3a8cd4, 0x00021373fbeedc92,
  0x000451c07cfd7737, 0x000451c07d0a0acf, 0x002a173c959c5db2, 0x0001fb8956b67ec2,
  0x00043dcf2df29431, 0x00043dcf2dff27c9, 0x0027f97928b3b724, 0x0001e27bcac03011,
  0x00042f60dc6d95f3, 0x00042f60dc7a298b, 0x0025cd387efda133, 0x0001c877001bf1d3,
  0x000425c722634288, 0x000425c7226fd620, 0x002397ffe555c115, 0x0001adaf0843c136,
  0x000420440960a350, 0x00042044096d36e8, 0x00215f43cf897ba8, 0x0001925e7a3ce1ab,
  0x00041e109335d72c, 0x00041e1093426ac4, 0x001f28482d770e7a, 0x000176c45ab1cfb6,
  0x00041e62f469e090, 0x00041e62f4767428, 0x001cf803f10c0554, 0x00015b21eba8acb6,
  0x000420745f58a1ef, 0x000420745f653587, 0x001ad308a1f4c6c7, 0x00013fb87f5d96cf,
  0x000423864052700d, 0x00042386405f03a5, 0x0018bd6e9fd38684, 0x000124c767f951b0,
  0x000426e6cc49282e, 0x000426e6cc55bbc6, 0x0016bac67390a775, 0x00010a8a1a98032b,
  0x000429f4c67bb3a2, 0x000429f4c688473a, 0x0014ce0f4ff90d77, 0x0000f13697af44dc,
  0x00042c2267748c2c, 0x00042c2267811fc4, 0x0012f9b2a542a852, 0x0000d8fc25c34abb,
  0x00042cf758dcf8c0, 0x00042cf758e98c58, 0x00113f847575ed27, 0x0000c20265ea6ccc,
  0x00042c11c55b15c1, 0x00042c11c567a959, 0x000fa0c7eb9b1080, 0x0000ac68c442c282,
  0x0004292688608689, 0x00042926886d1a21, 0x000e1e3796761e01, 0x00009846419019ad,
  0x000424009599226c, 0x0004240095a5b604, 0x000cb810923f3e54, 0x000085a98f0079d4,
  0x00041c7fb8d31605, 0x00041c7fb8dfa99d, 0x000b6e1fe2ed3474, 0x0000749971c3be75,
  0x00041296d49c365f, 0x00041296d4a8c9f7, 0x000a3fd1416e64c1, 0x0000651561d1b6a7,
  0x00040649c70c23ea, 0x00040649c718b782, 0x00092c3ea8183341, 0x0000571655edbf15,
  0x0003f7ab19b622d0, 0x0003f7ab19c2b668, 0x0008323ffbcd1786, 0x00004a8fae9fe2c2,
  0x0003e6d99c92994e, 0x0003e6d99c9f2ce6, 0x0007507a45d77e1f, 0x00003f70325c08ea,
  0x0003d3fe052d2e4e, 0x0003d3fe0539c1e6, 0x0006856e0c2edf5a, 0x000035a30e3efca9,
  0x0003bf48a4d29e6d, 0x0003bf48a4df3205, 0x0005cf8470e3235a, 0x00002d10d078fc93,
  0x0003a8ef42cc10b1, 0x0003a8ef42d8a449, 0x00052d1adc13d3b6, 0x000025a0537ea40f,
  0x0003912b23656192, 0x0003912b2371f52a, 0x00049c8d0cc80c84, 0x00001f37933ea724,
  0x0003783741883d32, 0x000378374194d0ca, 0x00041c3d832df923, 0x000019bc67bdba4e,
  0x00035e4ebec8ecb3, 0x00035e4ebed5804b, 0x0003aa9c49931910, 0x00001515227a2999,
  0x000343ab8c618e41, 0x000343ab8c6e21d9, 0x0003462c3073822f, 0x000011290dbe6a5f,
  0x000328854e56418d, 0x000328854e62d525, 0x0002ed869d40a958, 0x00000de0ce860c42]

/-- The node `a = 4992` passes its test. -/
theorem periodNodeOk_node4992 : periodNodeOk periodBounds156 4992 = true := by
  cega

/-- The node `a = 4993` passes its test. -/
theorem periodNodeOk_node4993 : periodNodeOk periodBounds156 4993 = true := by
  cega

/-- The node `a = 4994` passes its test. -/
theorem periodNodeOk_node4994 : periodNodeOk periodBounds156 4994 = true := by
  cega

/-- The node `a = 4995` passes its test. -/
theorem periodNodeOk_node4995 : periodNodeOk periodBounds156 4995 = true := by
  cega

/-- The node `a = 4996` passes its test. -/
theorem periodNodeOk_node4996 : periodNodeOk periodBounds156 4996 = true := by
  cega

/-- The node `a = 4997` passes its test. -/
theorem periodNodeOk_node4997 : periodNodeOk periodBounds156 4997 = true := by
  cega

/-- The node `a = 4998` passes its test. -/
theorem periodNodeOk_node4998 : periodNodeOk periodBounds156 4998 = true := by
  cega

/-- The node `a = 4999` passes its test. -/
theorem periodNodeOk_node4999 : periodNodeOk periodBounds156 4999 = true := by
  cega

/-- The node `a = 5000` passes its test. -/
theorem periodNodeOk_node5000 : periodNodeOk periodBounds156 5000 = true := by
  cega

/-- The node `a = 5001` passes its test. -/
theorem periodNodeOk_node5001 : periodNodeOk periodBounds156 5001 = true := by
  cega

/-- The node `a = 5002` passes its test. -/
theorem periodNodeOk_node5002 : periodNodeOk periodBounds156 5002 = true := by
  cega

/-- The node `a = 5003` passes its test. -/
theorem periodNodeOk_node5003 : periodNodeOk periodBounds156 5003 = true := by
  cega

/-- The node `a = 5004` passes its test. -/
theorem periodNodeOk_node5004 : periodNodeOk periodBounds156 5004 = true := by
  cega

/-- The node `a = 5005` passes its test. -/
theorem periodNodeOk_node5005 : periodNodeOk periodBounds156 5005 = true := by
  cega

/-- The node `a = 5006` passes its test. -/
theorem periodNodeOk_node5006 : periodNodeOk periodBounds156 5006 = true := by
  cega

/-- The node `a = 5007` passes its test. -/
theorem periodNodeOk_node5007 : periodNodeOk periodBounds156 5007 = true := by
  cega

/-- The node `a = 5008` passes its test. -/
theorem periodNodeOk_node5008 : periodNodeOk periodBounds156 5008 = true := by
  cega

/-- The node `a = 5009` passes its test. -/
theorem periodNodeOk_node5009 : periodNodeOk periodBounds156 5009 = true := by
  cega

/-- The node `a = 5010` passes its test. -/
theorem periodNodeOk_node5010 : periodNodeOk periodBounds156 5010 = true := by
  cega

/-- The node `a = 5011` passes its test. -/
theorem periodNodeOk_node5011 : periodNodeOk periodBounds156 5011 = true := by
  cega

/-- The node `a = 5012` passes its test. -/
theorem periodNodeOk_node5012 : periodNodeOk periodBounds156 5012 = true := by
  cega

/-- The node `a = 5013` passes its test. -/
theorem periodNodeOk_node5013 : periodNodeOk periodBounds156 5013 = true := by
  cega

/-- The node `a = 5014` passes its test. -/
theorem periodNodeOk_node5014 : periodNodeOk periodBounds156 5014 = true := by
  cega

/-- The node `a = 5015` passes its test. -/
theorem periodNodeOk_node5015 : periodNodeOk periodBounds156 5015 = true := by
  cega

/-- The node `a = 5016` passes its test. -/
theorem periodNodeOk_node5016 : periodNodeOk periodBounds156 5016 = true := by
  cega

/-- The node `a = 5017` passes its test. -/
theorem periodNodeOk_node5017 : periodNodeOk periodBounds156 5017 = true := by
  cega

/-- The node `a = 5018` passes its test. -/
theorem periodNodeOk_node5018 : periodNodeOk periodBounds156 5018 = true := by
  cega

/-- The node `a = 5019` passes its test. -/
theorem periodNodeOk_node5019 : periodNodeOk periodBounds156 5019 = true := by
  cega

/-- The node `a = 5020` passes its test. -/
theorem periodNodeOk_node5020 : periodNodeOk periodBounds156 5020 = true := by
  cega

/-- The node `a = 5021` passes its test. -/
theorem periodNodeOk_node5021 : periodNodeOk periodBounds156 5021 = true := by
  cega

/-- The node `a = 5022` passes its test. -/
theorem periodNodeOk_node5022 : periodNodeOk periodBounds156 5022 = true := by
  cega

/-- The node `a = 5023` passes its test. -/
theorem periodNodeOk_node5023 : periodNodeOk periodBounds156 5023 = true := by
  cega

/-- The nodes `4992 ≤ a ≤ 5023` pass their tests. -/
theorem periodNodeOk_block156 (a : ℕ) (h₁ : 4992 ≤ a) (h₂ : a < 5024) :
    periodNodeOk periodBounds156 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4992, periodNodeOk_node4993, periodNodeOk_node4994, periodNodeOk_node4995,
    periodNodeOk_node4996, periodNodeOk_node4997, periodNodeOk_node4998, periodNodeOk_node4999,
    periodNodeOk_node5000, periodNodeOk_node5001, periodNodeOk_node5002, periodNodeOk_node5003,
    periodNodeOk_node5004, periodNodeOk_node5005, periodNodeOk_node5006, periodNodeOk_node5007,
    periodNodeOk_node5008, periodNodeOk_node5009, periodNodeOk_node5010, periodNodeOk_node5011,
    periodNodeOk_node5012, periodNodeOk_node5013, periodNodeOk_node5014, periodNodeOk_node5015,
    periodNodeOk_node5016, periodNodeOk_node5017, periodNodeOk_node5018, periodNodeOk_node5019,
    periodNodeOk_node5020, periodNodeOk_node5021, periodNodeOk_node5022, periodNodeOk_node5023]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
