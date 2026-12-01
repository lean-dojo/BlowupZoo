/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes235
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7904 to 7935 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7904 ≤ a ≤ 7935`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `235` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds247`: the stored words of the 32 nodes.
* `periodNodeOk_node7904` to `periodNodeOk_node7935`: one node each.
* `periodNodeOk_block247`: the 32 nodes together.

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

/-- The stored words of the nodes `7904` to `7935`: four words of 64 bits a node, a node a line. -/
def periodBounds247 : List ℕ := [
  0x0051eac6b341b334, 0x0051eac6b34e46cc, 0x00000000f48bc974, 0x0000000016fa0017,
  0x0052f0bef82b69a1, 0x0052f0bef837fd39, 0x00000000ed5aa2da, 0x0000000016888f35,
  0x0053fb7bba249e29, 0x0053fb7bba3131c1, 0x00000000e6507197, 0x0000000016187676,
  0x00550ae939753076, 0x00550ae93981c40e, 0x00000000df6bca38, 0x0000000015a96dba,
  0x00561ef03ab71c47, 0x00561ef03ac3afdf, 0x00000000d8ab5945, 0x00000000153b3111,
  0x005737794bd7fd44, 0x005737794be490dc, 0x00000000d20e1899, 0x0000000014cd904e,
  0x0058546f80cdac4c, 0x0058546f80da3fe4, 0x00000000cb9373c9, 0x0000000014607a7a,
  0x005975c1f0290f57, 0x005975c1f035a2ef, 0x00000000c53b538a, 0x0000000013f4027e,
  0x005a9b637c827dcf, 0x005a9b637c8f1167, 0x00000000bf060d4e, 0x0000000013885bd2,
  0x005bc548dcda40dc, 0x005bc548dce6d475, 0x00000000b8f43aac, 0x00000000131dcfcd,
  0x005cf3654148454b, 0x005cf3654154d8e4, 0x00000000b3068160, 0x0000000012b4ae0a,
  0x005e25a646ac5bd4, 0x005e25a646b8ef6c, 0x00000000ad3d584d, 0x00000000124d3b45,
  0x005f5bf016cb436b, 0x005f5bf016d7d703, 0x00000000a798d64f, 0x0000000011e7a284,
  0x0060961a8a4f241b, 0x0060961a8a5bb7b3, 0x00000000a21895a8, 0x000000001183ebb0,
  0x0061d3efebbb6a85, 0x0061d3efebc7fe1d, 0x000000009cbbb231, 0x000000001121f99d,
  0x0063152da23ee31a, 0x0063152da24b76b2, 0x000000009780e2c7, 0x0000000010c19013,
  0x00645986a29a8f46, 0x00645986a2a722de, 0x000000009266a8a3, 0x00000000106260ae,
  0x0065a0a71eb01432, 0x0065a0a71ebca7ca, 0x000000008d6b8a6d, 0x0000000010041bfd,
  0x0066ea389ebfa75f, 0x0066ea389ecc3af7, 0x00000000888e4e66, 0x000000000fa68347,
  0x006835e58db683f1, 0x006835e58dc31789, 0x0000000083ce26d2, 0x000000000f4976f3,
  0x0069835b59270158, 0x0069835b593394f0, 0x000000007f2ac6c7, 0x000000000eecfe46,
  0x006ad24a9529136e, 0x006ad24a9535a706, 0x000000007aa45a92, 0x000000000e91466b,
  0x006c22650b47786d, 0x006c22650b540c05, 0x00000000763b654a, 0x000000000e3698fe,
  0x006d735a1b509a4c, 0x006d735a1b5d2de4, 0x0000000071f08b13, 0x000000000ddd4c1d,
  0x006ec4d23b85053d, 0x006ec4d23b9198d5, 0x000000006dc45403, 0x000000000d85afa0,
  0x0070166a998af95d, 0x0070166a99978cf5, 0x0000000069b6f506, 0x000000000d2ffb99,
  0x007167b1d4e5dd5a, 0x007167b1d4f270f2, 0x0000000065c82acc, 0x000000000cdc43e3,
  0x0072b8268ca5195c, 0x0072b8268cb1acf4, 0x0000000061f72ec9, 0x000000000c8a7366,
  0x00740738157652bf, 0x007407381582e657, 0x000000005e42c896, 0x000000000c3a5015,
  0x00755449385f6ce4, 0x00755449386c007c, 0x000000005aa9781b, 0x000000000beb8702,
  0x00769eb46aac9dc2, 0x00769eb46ab9315a, 0x000000005729af88, 0x000000000b9dbe1f,
  0x0077e5d09a3852fd, 0x0077e5d09a44e695, 0x0000000053c21098, 0x000000000b50a7fc]

/-- The node `a = 7904` passes its test. -/
theorem periodNodeOk_node7904 : periodNodeOk periodBounds247 7904 = true := by
  cega

/-- The node `a = 7905` passes its test. -/
theorem periodNodeOk_node7905 : periodNodeOk periodBounds247 7905 = true := by
  cega

/-- The node `a = 7906` passes its test. -/
theorem periodNodeOk_node7906 : periodNodeOk periodBounds247 7906 = true := by
  cega

/-- The node `a = 7907` passes its test. -/
theorem periodNodeOk_node7907 : periodNodeOk periodBounds247 7907 = true := by
  cega

/-- The node `a = 7908` passes its test. -/
theorem periodNodeOk_node7908 : periodNodeOk periodBounds247 7908 = true := by
  cega

/-- The node `a = 7909` passes its test. -/
theorem periodNodeOk_node7909 : periodNodeOk periodBounds247 7909 = true := by
  cega

/-- The node `a = 7910` passes its test. -/
theorem periodNodeOk_node7910 : periodNodeOk periodBounds247 7910 = true := by
  cega

/-- The node `a = 7911` passes its test. -/
theorem periodNodeOk_node7911 : periodNodeOk periodBounds247 7911 = true := by
  cega

/-- The node `a = 7912` passes its test. -/
theorem periodNodeOk_node7912 : periodNodeOk periodBounds247 7912 = true := by
  cega

/-- The node `a = 7913` passes its test. -/
theorem periodNodeOk_node7913 : periodNodeOk periodBounds247 7913 = true := by
  cega

/-- The node `a = 7914` passes its test. -/
theorem periodNodeOk_node7914 : periodNodeOk periodBounds247 7914 = true := by
  cega

/-- The node `a = 7915` passes its test. -/
theorem periodNodeOk_node7915 : periodNodeOk periodBounds247 7915 = true := by
  cega

/-- The node `a = 7916` passes its test. -/
theorem periodNodeOk_node7916 : periodNodeOk periodBounds247 7916 = true := by
  cega

/-- The node `a = 7917` passes its test. -/
theorem periodNodeOk_node7917 : periodNodeOk periodBounds247 7917 = true := by
  cega

/-- The node `a = 7918` passes its test. -/
theorem periodNodeOk_node7918 : periodNodeOk periodBounds247 7918 = true := by
  cega

/-- The node `a = 7919` passes its test. -/
theorem periodNodeOk_node7919 : periodNodeOk periodBounds247 7919 = true := by
  cega

/-- The node `a = 7920` passes its test. -/
theorem periodNodeOk_node7920 : periodNodeOk periodBounds247 7920 = true := by
  cega

/-- The node `a = 7921` passes its test. -/
theorem periodNodeOk_node7921 : periodNodeOk periodBounds247 7921 = true := by
  cega

/-- The node `a = 7922` passes its test. -/
theorem periodNodeOk_node7922 : periodNodeOk periodBounds247 7922 = true := by
  cega

/-- The node `a = 7923` passes its test. -/
theorem periodNodeOk_node7923 : periodNodeOk periodBounds247 7923 = true := by
  cega

/-- The node `a = 7924` passes its test. -/
theorem periodNodeOk_node7924 : periodNodeOk periodBounds247 7924 = true := by
  cega

/-- The node `a = 7925` passes its test. -/
theorem periodNodeOk_node7925 : periodNodeOk periodBounds247 7925 = true := by
  cega

/-- The node `a = 7926` passes its test. -/
theorem periodNodeOk_node7926 : periodNodeOk periodBounds247 7926 = true := by
  cega

/-- The node `a = 7927` passes its test. -/
theorem periodNodeOk_node7927 : periodNodeOk periodBounds247 7927 = true := by
  cega

/-- The node `a = 7928` passes its test. -/
theorem periodNodeOk_node7928 : periodNodeOk periodBounds247 7928 = true := by
  cega

/-- The node `a = 7929` passes its test. -/
theorem periodNodeOk_node7929 : periodNodeOk periodBounds247 7929 = true := by
  cega

/-- The node `a = 7930` passes its test. -/
theorem periodNodeOk_node7930 : periodNodeOk periodBounds247 7930 = true := by
  cega

/-- The node `a = 7931` passes its test. -/
theorem periodNodeOk_node7931 : periodNodeOk periodBounds247 7931 = true := by
  cega

/-- The node `a = 7932` passes its test. -/
theorem periodNodeOk_node7932 : periodNodeOk periodBounds247 7932 = true := by
  cega

/-- The node `a = 7933` passes its test. -/
theorem periodNodeOk_node7933 : periodNodeOk periodBounds247 7933 = true := by
  cega

/-- The node `a = 7934` passes its test. -/
theorem periodNodeOk_node7934 : periodNodeOk periodBounds247 7934 = true := by
  cega

/-- The node `a = 7935` passes its test. -/
theorem periodNodeOk_node7935 : periodNodeOk periodBounds247 7935 = true := by
  cega

/-- The nodes `7904 ≤ a ≤ 7935` pass their tests. -/
theorem periodNodeOk_block247 (a : ℕ) (h₁ : 7904 ≤ a) (h₂ : a < 7936) :
    periodNodeOk periodBounds247 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7904, periodNodeOk_node7905, periodNodeOk_node7906, periodNodeOk_node7907,
    periodNodeOk_node7908, periodNodeOk_node7909, periodNodeOk_node7910, periodNodeOk_node7911,
    periodNodeOk_node7912, periodNodeOk_node7913, periodNodeOk_node7914, periodNodeOk_node7915,
    periodNodeOk_node7916, periodNodeOk_node7917, periodNodeOk_node7918, periodNodeOk_node7919,
    periodNodeOk_node7920, periodNodeOk_node7921, periodNodeOk_node7922, periodNodeOk_node7923,
    periodNodeOk_node7924, periodNodeOk_node7925, periodNodeOk_node7926, periodNodeOk_node7927,
    periodNodeOk_node7928, periodNodeOk_node7929, periodNodeOk_node7930, periodNodeOk_node7931,
    periodNodeOk_node7932, periodNodeOk_node7933, periodNodeOk_node7934, periodNodeOk_node7935]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
