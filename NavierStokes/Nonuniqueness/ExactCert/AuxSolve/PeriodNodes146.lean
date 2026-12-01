/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes134
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4672 to 4703 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4672 ≤ a ≤ 4703`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `134` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds146`: the stored words of the 32 nodes.
* `periodNodeOk_node4672` to `periodNodeOk_node4703`: one node each.
* `periodNodeOk_block146`: the 32 nodes together.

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

/-- The stored words of the nodes `4672` to `4703`: four words of 64 bits a node, a node a line. -/
def periodBounds146 : List ℕ := [
  0x000ab943c9769e6a, 0x000ab943c9833202, 0x000013eb3ab01fff, 0x0000008ecc8f92ae,
  0x000aaef8eba41a72, 0x000aaef8ebb0ae0a, 0x0000147acf57bd64, 0x000000928ea98992,
  0x000aa4c2708b19bd, 0x000aa4c27097ad55, 0x0000150ebd669aba, 0x000000966ab20b51,
  0x000a9a9f490f81fd, 0x000a9a9f491c1595, 0x000015a728095a92, 0x0000009a615c82ce,
  0x000a908e9e48211d, 0x000a908e9e54b4b5, 0x0000164433865af6, 0x0000009e7360a41b,
  0x000a8690121c756a, 0x000a869012290902, 0x000016e605463ecd, 0x000000a2a17a65e9,
  0x000a7ca3e28453e4, 0x000a7ca3e290e77d, 0x0000178cc3db48a7, 0x000000a6ec6a02cf,
  0x000a72cae8480d40, 0x000a72cae854a0d8, 0x000018389707781c, 0x000000ab54f405d6,
  0x000a69067244b515, 0x000a6906725148ad, 0x000018e9a7c1a54b, 0x000000afdbe1630b,
  0x000a5f5805ffd7b7, 0x000a5f58060c6b4f, 0x000019a0203a150b, 0x000000b481ff99f5,
  0x000a55c113ffd691, 0x000a55c1140c6a29, 0x00001a5c2bdf25b2, 0x000000b94820dd57,
  0x000a4c42b0b37f79, 0x000a4c42b0c01312, 0x00001b1df762b6ce, 0x000000be2f1c3a0f,
  0x000a42dd614d95d8, 0x000a42dd615a2970, 0x00001be5b0c0cbe0, 0x000000c337cdb6a4,
  0x000a3991074b3cc7, 0x000a39910757d05f, 0x00001cb38747a9e2, 0x000000c863166659,
  0x000a305cee86fe05, 0x000a305cee93919d, 0x00001d87aba15e47, 0x000000cdb1dc6cd3,
  0x000a273ffa3f2270, 0x000a273ffa4bb608, 0x00001e624fde4dcb, 0x000000d3250af294,
  0x000a1e38e6e60b51, 0x000a1e38e6f29ee9, 0x00001f43a7802b8c, 0x000000d8bd920d85,
  0x000a154692457752, 0x000a154692520aea, 0x0000202be7849b7e, 0x000000de7c66a32b,
  0x000a0c683a539710, 0x000a0c683a602aa8, 0x0000211b466ecdf5, 0x000000e462824b5f,
  0x000a039da5513c7b, 0x000a039da55dd013, 0x00002211fc4f9356, 0x000000ea70e339ce,
  0x0009fae72ae95559, 0x0009fae72af5e8f1, 0x0000231042cbb5a4, 0x000000f0a88c32d4,
  0x0009f2459cf06476, 0x0009f2459cfcf80e, 0x000024165520c0b4, 0x000000f70a848d24,
  0x0009e9ba157f7b22, 0x0009e9ba158c0eba, 0x000025247028b53f, 0x000000fd97d83e52,
  0x0009e145b5ddafa2, 0x0009e145b5ea433a, 0x0000263ad25d5bfd, 0x000001045197ed20,
  0x0009d8e964bcaf82, 0x0009d8e964c9431a, 0x00002759bbdbfee6, 0x0000010b38d9025e,
  0x0009d0a59a1fc262, 0x0009d0a59a2c55fa, 0x000028816e6a3251, 0x000001124eb5b087,
  0x0009c87a4400aa30, 0x0009c87a440d3dc8, 0x000029b22d7c137a, 0x00000119944ceb76,
  0x0009c066c93b4456, 0x0009c066c947d7ee, 0x00002aec3e3c0339, 0x000001210ac24c07,
  0x0009b86a29b3d1af, 0x0009b86a29c06547, 0x00002c2fe7937ea1, 0x00000128b33ddf24,
  0x0009b083346e95b1, 0x0009b083347b2949, 0x00002d7d723461d3, 0x000001308eebe359,
  0x0009a8b0c7b0ea54, 0x0009a8b0c7bd7dec, 0x00002ed528a1aef3, 0x000001389efc7b28,
  0x0009a0f20d374468, 0x0009a0f20d43d800, 0x000030375736f049, 0x00000140e4a35bee]

/-- The node `a = 4672` passes its test. -/
theorem periodNodeOk_node4672 : periodNodeOk periodBounds146 4672 = true := by
  cega

/-- The node `a = 4673` passes its test. -/
theorem periodNodeOk_node4673 : periodNodeOk periodBounds146 4673 = true := by
  cega

/-- The node `a = 4674` passes its test. -/
theorem periodNodeOk_node4674 : periodNodeOk periodBounds146 4674 = true := by
  cega

/-- The node `a = 4675` passes its test. -/
theorem periodNodeOk_node4675 : periodNodeOk periodBounds146 4675 = true := by
  cega

/-- The node `a = 4676` passes its test. -/
theorem periodNodeOk_node4676 : periodNodeOk periodBounds146 4676 = true := by
  cega

/-- The node `a = 4677` passes its test. -/
theorem periodNodeOk_node4677 : periodNodeOk periodBounds146 4677 = true := by
  cega

/-- The node `a = 4678` passes its test. -/
theorem periodNodeOk_node4678 : periodNodeOk periodBounds146 4678 = true := by
  cega

/-- The node `a = 4679` passes its test. -/
theorem periodNodeOk_node4679 : periodNodeOk periodBounds146 4679 = true := by
  cega

/-- The node `a = 4680` passes its test. -/
theorem periodNodeOk_node4680 : periodNodeOk periodBounds146 4680 = true := by
  cega

/-- The node `a = 4681` passes its test. -/
theorem periodNodeOk_node4681 : periodNodeOk periodBounds146 4681 = true := by
  cega

/-- The node `a = 4682` passes its test. -/
theorem periodNodeOk_node4682 : periodNodeOk periodBounds146 4682 = true := by
  cega

/-- The node `a = 4683` passes its test. -/
theorem periodNodeOk_node4683 : periodNodeOk periodBounds146 4683 = true := by
  cega

/-- The node `a = 4684` passes its test. -/
theorem periodNodeOk_node4684 : periodNodeOk periodBounds146 4684 = true := by
  cega

/-- The node `a = 4685` passes its test. -/
theorem periodNodeOk_node4685 : periodNodeOk periodBounds146 4685 = true := by
  cega

/-- The node `a = 4686` passes its test. -/
theorem periodNodeOk_node4686 : periodNodeOk periodBounds146 4686 = true := by
  cega

/-- The node `a = 4687` passes its test. -/
theorem periodNodeOk_node4687 : periodNodeOk periodBounds146 4687 = true := by
  cega

/-- The node `a = 4688` passes its test. -/
theorem periodNodeOk_node4688 : periodNodeOk periodBounds146 4688 = true := by
  cega

/-- The node `a = 4689` passes its test. -/
theorem periodNodeOk_node4689 : periodNodeOk periodBounds146 4689 = true := by
  cega

/-- The node `a = 4690` passes its test. -/
theorem periodNodeOk_node4690 : periodNodeOk periodBounds146 4690 = true := by
  cega

/-- The node `a = 4691` passes its test. -/
theorem periodNodeOk_node4691 : periodNodeOk periodBounds146 4691 = true := by
  cega

/-- The node `a = 4692` passes its test. -/
theorem periodNodeOk_node4692 : periodNodeOk periodBounds146 4692 = true := by
  cega

/-- The node `a = 4693` passes its test. -/
theorem periodNodeOk_node4693 : periodNodeOk periodBounds146 4693 = true := by
  cega

/-- The node `a = 4694` passes its test. -/
theorem periodNodeOk_node4694 : periodNodeOk periodBounds146 4694 = true := by
  cega

/-- The node `a = 4695` passes its test. -/
theorem periodNodeOk_node4695 : periodNodeOk periodBounds146 4695 = true := by
  cega

/-- The node `a = 4696` passes its test. -/
theorem periodNodeOk_node4696 : periodNodeOk periodBounds146 4696 = true := by
  cega

/-- The node `a = 4697` passes its test. -/
theorem periodNodeOk_node4697 : periodNodeOk periodBounds146 4697 = true := by
  cega

/-- The node `a = 4698` passes its test. -/
theorem periodNodeOk_node4698 : periodNodeOk periodBounds146 4698 = true := by
  cega

/-- The node `a = 4699` passes its test. -/
theorem periodNodeOk_node4699 : periodNodeOk periodBounds146 4699 = true := by
  cega

/-- The node `a = 4700` passes its test. -/
theorem periodNodeOk_node4700 : periodNodeOk periodBounds146 4700 = true := by
  cega

/-- The node `a = 4701` passes its test. -/
theorem periodNodeOk_node4701 : periodNodeOk periodBounds146 4701 = true := by
  cega

/-- The node `a = 4702` passes its test. -/
theorem periodNodeOk_node4702 : periodNodeOk periodBounds146 4702 = true := by
  cega

/-- The node `a = 4703` passes its test. -/
theorem periodNodeOk_node4703 : periodNodeOk periodBounds146 4703 = true := by
  cega

/-- The nodes `4672 ≤ a ≤ 4703` pass their tests. -/
theorem periodNodeOk_block146 (a : ℕ) (h₁ : 4672 ≤ a) (h₂ : a < 4704) :
    periodNodeOk periodBounds146 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4672, periodNodeOk_node4673, periodNodeOk_node4674, periodNodeOk_node4675,
    periodNodeOk_node4676, periodNodeOk_node4677, periodNodeOk_node4678, periodNodeOk_node4679,
    periodNodeOk_node4680, periodNodeOk_node4681, periodNodeOk_node4682, periodNodeOk_node4683,
    periodNodeOk_node4684, periodNodeOk_node4685, periodNodeOk_node4686, periodNodeOk_node4687,
    periodNodeOk_node4688, periodNodeOk_node4689, periodNodeOk_node4690, periodNodeOk_node4691,
    periodNodeOk_node4692, periodNodeOk_node4693, periodNodeOk_node4694, periodNodeOk_node4695,
    periodNodeOk_node4696, periodNodeOk_node4697, periodNodeOk_node4698, periodNodeOk_node4699,
    periodNodeOk_node4700, periodNodeOk_node4701, periodNodeOk_node4702, periodNodeOk_node4703]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
