/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes200
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6784 to 6815 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6784 ≤ a ≤ 6815`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `200` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds212`: the stored words of the 32 nodes.
* `periodNodeOk_node6784` to `periodNodeOk_node6815`: one node each.
* `periodNodeOk_block212`: the 32 nodes together.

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

/-- The stored words of the nodes `6784` to `6815`: four words of 64 bits a node, a node a line. -/
def periodBounds212 : List ℕ := [
  0x0000506011a4011e, 0x0000506011b094b6, 0x0000000d06ae8de3, 0x00000000004379c3,
  0x0000518000c339e3, 0x0000518000cfcd7b, 0x0000000d56324959, 0x000000000043a2d1,
  0x000052a4186542b4, 0x000052a41871d64c, 0x0000000da7ced50d, 0x000000000043cd9a,
  0x000053cc49cd1cf7, 0x000053cc49d9b08f, 0x0000000dfb93660c, 0x000000000043fa33,
  0x000054f8956943bb, 0x000054f89575d753, 0x0000000e518fbd18, 0x00000000004428a1,
  0x000056290d6808d2, 0x000056290d749c6a, 0x0000000ea9d43640, 0x00000000004458e0,
  0x0000575dd421c18a, 0x0000575dd42e5522, 0x0000000f0471d2ae, 0x0000000000448ae4,
  0x0000589716bf0a3b, 0x0000589716cb9dd3, 0x0000000f617a3b5e, 0x000000000044bea0,
  0x000059d5056341cd, 0x000059d5056fd565, 0x0000000fc0ffbd07, 0x000000000044f40d,
  0x00005b17cabc1660, 0x00005b17cac8a9f8, 0x0000001023153ef2, 0x0000000000452b2f,
  0x00005c5f8502d63d, 0x00005c5f850f69d5, 0x0000001087ce37c4, 0x0000000000456419,
  0x00005dac422ff0c6, 0x00005dac423c845e, 0x00000010ef3ea3d4, 0x0000000000459eee,
  0x00005efe006c0f13, 0x00005efe0078a2ab, 0x00000011597b0054, 0x000000000045dbdd,
  0x00006054b2d2f291, 0x00006054b2df8629, 0x00000011c6984db5, 0x0000000000461b20,
  0x000061b049987f78, 0x000061b049a51310, 0x0000001236ac1a20, 0x0000000000465cf0,
  0x00006310bbc9d2ab, 0x00006310bbd66643, 0x00000012a9cc9322, 0x000000000046a180,
  0x00006476106cd629, 0x00006476107969c1, 0x0000001320109c18, 0x000000000046e8f7,
  0x000065e064c70c8f, 0x000065e064d3a027, 0x00000013998fe5dc, 0x000000000047336a,
  0x0000674fee1ba792, 0x0000674fee283b2a, 0x00000014166303dc, 0x00000000004780de,
  0x000068c4f61f6662, 0x000068c4f62bf9fa, 0x0000001496a37b66, 0x000000000047d14d,
  0x00006a3fd28396a5, 0x00006a3fd2902a3d, 0x000000151a6bcb20, 0x00000000004824ac,
  0x00006bc0d910f79b, 0x00006bc0d91d8b33, 0x00000015a1d76a7d, 0x0000000000487af5,
  0x00006d485298be40, 0x00006d4852a551d8, 0x000000162d02c2b7, 0x000000000048d42c,
  0x00006ed66f57053d, 0x00006ed66f6398d5, 0x00000016bc0b248d, 0x000000000049306a,
  0x0000706b3f2a1d2b, 0x0000706b3f36b0c3, 0x000000174f0ebeab, 0x0000000000498fdd,
  0x00007206af472f4c, 0x00007206af53c2e4, 0x00000017e62c98d2, 0x000000000049f2c7,
  0x000073a88dfbf23e, 0x000073a88e0885d6, 0x00000018818496cf, 0x00000000004a597a,
  0x0000755093d06cda, 0x0000755093dd0072, 0x00000019213784cc, 0x00000000004ac44c,
  0x000076fe703d6313, 0x000076fe7049f6ab, 0x00000019c5672c79, 0x00000000004b338f,
  0x000078b1d76a0b34, 0x000078b1d7769ecc, 0x0000001a6e3670c6, 0x00000000004ba78a,
  0x00007a6a8e2a4e9f, 0x00007a6a8e36e237, 0x0000001b1bc96c49, 0x00000000004c206c,
  0x00007c2871d5e932, 0x00007c2871e27cca, 0x0000001bce458e0b, 0x00000000004c9e50]

/-- The node `a = 6784` passes its test. -/
theorem periodNodeOk_node6784 : periodNodeOk periodBounds212 6784 = true := by
  cega

/-- The node `a = 6785` passes its test. -/
theorem periodNodeOk_node6785 : periodNodeOk periodBounds212 6785 = true := by
  cega

/-- The node `a = 6786` passes its test. -/
theorem periodNodeOk_node6786 : periodNodeOk periodBounds212 6786 = true := by
  cega

/-- The node `a = 6787` passes its test. -/
theorem periodNodeOk_node6787 : periodNodeOk periodBounds212 6787 = true := by
  cega

/-- The node `a = 6788` passes its test. -/
theorem periodNodeOk_node6788 : periodNodeOk periodBounds212 6788 = true := by
  cega

/-- The node `a = 6789` passes its test. -/
theorem periodNodeOk_node6789 : periodNodeOk periodBounds212 6789 = true := by
  cega

/-- The node `a = 6790` passes its test. -/
theorem periodNodeOk_node6790 : periodNodeOk periodBounds212 6790 = true := by
  cega

/-- The node `a = 6791` passes its test. -/
theorem periodNodeOk_node6791 : periodNodeOk periodBounds212 6791 = true := by
  cega

/-- The node `a = 6792` passes its test. -/
theorem periodNodeOk_node6792 : periodNodeOk periodBounds212 6792 = true := by
  cega

/-- The node `a = 6793` passes its test. -/
theorem periodNodeOk_node6793 : periodNodeOk periodBounds212 6793 = true := by
  cega

/-- The node `a = 6794` passes its test. -/
theorem periodNodeOk_node6794 : periodNodeOk periodBounds212 6794 = true := by
  cega

/-- The node `a = 6795` passes its test. -/
theorem periodNodeOk_node6795 : periodNodeOk periodBounds212 6795 = true := by
  cega

/-- The node `a = 6796` passes its test. -/
theorem periodNodeOk_node6796 : periodNodeOk periodBounds212 6796 = true := by
  cega

/-- The node `a = 6797` passes its test. -/
theorem periodNodeOk_node6797 : periodNodeOk periodBounds212 6797 = true := by
  cega

/-- The node `a = 6798` passes its test. -/
theorem periodNodeOk_node6798 : periodNodeOk periodBounds212 6798 = true := by
  cega

/-- The node `a = 6799` passes its test. -/
theorem periodNodeOk_node6799 : periodNodeOk periodBounds212 6799 = true := by
  cega

/-- The node `a = 6800` passes its test. -/
theorem periodNodeOk_node6800 : periodNodeOk periodBounds212 6800 = true := by
  cega

/-- The node `a = 6801` passes its test. -/
theorem periodNodeOk_node6801 : periodNodeOk periodBounds212 6801 = true := by
  cega

/-- The node `a = 6802` passes its test. -/
theorem periodNodeOk_node6802 : periodNodeOk periodBounds212 6802 = true := by
  cega

/-- The node `a = 6803` passes its test. -/
theorem periodNodeOk_node6803 : periodNodeOk periodBounds212 6803 = true := by
  cega

/-- The node `a = 6804` passes its test. -/
theorem periodNodeOk_node6804 : periodNodeOk periodBounds212 6804 = true := by
  cega

/-- The node `a = 6805` passes its test. -/
theorem periodNodeOk_node6805 : periodNodeOk periodBounds212 6805 = true := by
  cega

/-- The node `a = 6806` passes its test. -/
theorem periodNodeOk_node6806 : periodNodeOk periodBounds212 6806 = true := by
  cega

/-- The node `a = 6807` passes its test. -/
theorem periodNodeOk_node6807 : periodNodeOk periodBounds212 6807 = true := by
  cega

/-- The node `a = 6808` passes its test. -/
theorem periodNodeOk_node6808 : periodNodeOk periodBounds212 6808 = true := by
  cega

/-- The node `a = 6809` passes its test. -/
theorem periodNodeOk_node6809 : periodNodeOk periodBounds212 6809 = true := by
  cega

/-- The node `a = 6810` passes its test. -/
theorem periodNodeOk_node6810 : periodNodeOk periodBounds212 6810 = true := by
  cega

/-- The node `a = 6811` passes its test. -/
theorem periodNodeOk_node6811 : periodNodeOk periodBounds212 6811 = true := by
  cega

/-- The node `a = 6812` passes its test. -/
theorem periodNodeOk_node6812 : periodNodeOk periodBounds212 6812 = true := by
  cega

/-- The node `a = 6813` passes its test. -/
theorem periodNodeOk_node6813 : periodNodeOk periodBounds212 6813 = true := by
  cega

/-- The node `a = 6814` passes its test. -/
theorem periodNodeOk_node6814 : periodNodeOk periodBounds212 6814 = true := by
  cega

/-- The node `a = 6815` passes its test. -/
theorem periodNodeOk_node6815 : periodNodeOk periodBounds212 6815 = true := by
  cega

/-- The nodes `6784 ≤ a ≤ 6815` pass their tests. -/
theorem periodNodeOk_block212 (a : ℕ) (h₁ : 6784 ≤ a) (h₂ : a < 6816) :
    periodNodeOk periodBounds212 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6784, periodNodeOk_node6785, periodNodeOk_node6786, periodNodeOk_node6787,
    periodNodeOk_node6788, periodNodeOk_node6789, periodNodeOk_node6790, periodNodeOk_node6791,
    periodNodeOk_node6792, periodNodeOk_node6793, periodNodeOk_node6794, periodNodeOk_node6795,
    periodNodeOk_node6796, periodNodeOk_node6797, periodNodeOk_node6798, periodNodeOk_node6799,
    periodNodeOk_node6800, periodNodeOk_node6801, periodNodeOk_node6802, periodNodeOk_node6803,
    periodNodeOk_node6804, periodNodeOk_node6805, periodNodeOk_node6806, periodNodeOk_node6807,
    periodNodeOk_node6808, periodNodeOk_node6809, periodNodeOk_node6810, periodNodeOk_node6811,
    periodNodeOk_node6812, periodNodeOk_node6813, periodNodeOk_node6814, periodNodeOk_node6815]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
