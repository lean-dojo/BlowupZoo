/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes238
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 8000 to 8031 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `8000 ≤ a ≤ 8031`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `238` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds250`: the stored words of the 32 nodes.
* `periodNodeOk_node8000` to `periodNodeOk_node8031`: one node each.
* `periodNodeOk_block250`: the 32 nodes together.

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

/-- The stored words of the nodes `8000` to `8031`: four words of 64 bits a node, a node a line. -/
def periodBounds250 : List ℕ := [
  0x0041254d46db39d7, 0x0041254d46e7cd6f, 0x0000000001644071, 0x0000000000f11125,
  0x003dfda2c828ba37, 0x003dfda2c8354dcf, 0x0000000001491a61, 0x0000000000e6843b,
  0x003ad75e13547248, 0x003ad75e136105e0, 0x00000000012fb3a0, 0x0000000000dc0ee9,
  0x0037b44c762a35a7, 0x0037b44c7636c93f, 0x000000000117cc38, 0x0000000000d1a572,
  0x00349642ae6da551, 0x00349642ae7a38ea, 0x000000000101616b, 0x0000000000c7573b,
  0x00317f1acdd40a27, 0x00317f1acde09dbf, 0x0000000000ec9d81, 0x0000000000bd4857,
  0x002e70b1616ff903, 0x002e70b1617c8c9b, 0x0000000000d9bcfa, 0x0000000000b3a4c0,
  0x002b6ce25af3c105, 0x002b6ce25b00549d, 0x0000000000c8f12a, 0x0000000000aa919d,
  0x002875866dcfb864, 0x002875866ddc4bfc, 0x0000000000ba499a, 0x0000000000a2225c,
  0x00258c7160a78291, 0x00258c7160b41629, 0x0000000000adaad7, 0x00000000009a55ac,
  0x0022b3714ea974a4, 0x0022b3714eb6083c, 0x0000000000a2d388, 0x0000000000931a29,
  0x001fec4e4f1a80f7, 0x001fec4e4f27148f, 0x0000000000996b0f, 0x00000000008c56cf,
  0x001d38c9cff9966a, 0x001d38c9d0062a02, 0x000000000091126c, 0x000000000085f20f,
  0x001a9a9d41d844f8, 0x001a9a9d41e4d890, 0x00000000008971c8, 0x00000000007fd4da,
  0x00181378436776ca, 0x0018137843740a62, 0x000000000082413c, 0x000000000079eac9,
  0x0015a4fedc2ebbe4, 0x0015a4fedc3b4f7c, 0x00000000007b4e9a, 0x0000000000742326,
  0x001350c83948a2fb, 0x001350c839553693, 0x000000000074822d, 0x00000000006e7531,
  0x0011185dd8505f86, 0x0011185dd85cf31e, 0x00000000006de144, 0x000000000068e619,
  0x000efd3a8a17ccd3, 0x000efd3a8a24606b, 0x0000000000678ad6, 0x0000000000638b82,
  0x000d00c8afca790e, 0x000d00c8afd70ca6, 0x000000000061ab14, 0x00000000005e85cb,
  0x000b245fa842f1b5, 0x000b245fa84f854d, 0x00000000005c67db, 0x000000000059f241,
  0x000969412f62ec2f, 0x000969412f6f7fc7, 0x000000000057cdd9, 0x000000000055dbc8,
  0x0007d097d14f1005, 0x0007d097d15ba39d, 0x000000000053c912, 0x00000000005233ff,
  0x00065b771a431c02, 0x00065b771a4faf9a, 0x0000000000502ed0, 0x00000000004edb25,
  0x00050add05b9ea3a, 0x00050add05c67dd2, 0x00000000004cd5aa, 0x00000000004bb46f,
  0x0003dfb31bab57cc, 0x0003dfb31bb7eb64, 0x000000000049aeb1, 0x000000000048bb5c,
  0x0002dacd80711711, 0x0002dacd807daaa9, 0x000000000046d06c, 0x0000000000460c30,
  0x0001fce74dbd4c7f, 0x0001fce74dc9e017, 0x0000000000446b6b, 0x000000000043d811,
  0x0001469d53aebf6c, 0x0001469d53bb5304, 0x000000000042ad85, 0x00000000004249ac,
  0x0000b869c3aa9fc5, 0x0000b869c3b7335d, 0x000000000041a428, 0x00000000004169ea,
  0x000052a342fd838c, 0x000052a3430a1724, 0x000000000041301a, 0x00000000004115ae,
  0x00001580499c40e1, 0x0000158049a8d479, 0x0000000000411347, 0x0000000000410c98]

/-- The node `a = 8000` passes its test. -/
theorem periodNodeOk_node8000 : periodNodeOk periodBounds250 8000 = true := by
  cega

/-- The node `a = 8001` passes its test. -/
theorem periodNodeOk_node8001 : periodNodeOk periodBounds250 8001 = true := by
  cega

/-- The node `a = 8002` passes its test. -/
theorem periodNodeOk_node8002 : periodNodeOk periodBounds250 8002 = true := by
  cega

/-- The node `a = 8003` passes its test. -/
theorem periodNodeOk_node8003 : periodNodeOk periodBounds250 8003 = true := by
  cega

/-- The node `a = 8004` passes its test. -/
theorem periodNodeOk_node8004 : periodNodeOk periodBounds250 8004 = true := by
  cega

/-- The node `a = 8005` passes its test. -/
theorem periodNodeOk_node8005 : periodNodeOk periodBounds250 8005 = true := by
  cega

/-- The node `a = 8006` passes its test. -/
theorem periodNodeOk_node8006 : periodNodeOk periodBounds250 8006 = true := by
  cega

/-- The node `a = 8007` passes its test. -/
theorem periodNodeOk_node8007 : periodNodeOk periodBounds250 8007 = true := by
  cega

/-- The node `a = 8008` passes its test. -/
theorem periodNodeOk_node8008 : periodNodeOk periodBounds250 8008 = true := by
  cega

/-- The node `a = 8009` passes its test. -/
theorem periodNodeOk_node8009 : periodNodeOk periodBounds250 8009 = true := by
  cega

/-- The node `a = 8010` passes its test. -/
theorem periodNodeOk_node8010 : periodNodeOk periodBounds250 8010 = true := by
  cega

/-- The node `a = 8011` passes its test. -/
theorem periodNodeOk_node8011 : periodNodeOk periodBounds250 8011 = true := by
  cega

/-- The node `a = 8012` passes its test. -/
theorem periodNodeOk_node8012 : periodNodeOk periodBounds250 8012 = true := by
  cega

/-- The node `a = 8013` passes its test. -/
theorem periodNodeOk_node8013 : periodNodeOk periodBounds250 8013 = true := by
  cega

/-- The node `a = 8014` passes its test. -/
theorem periodNodeOk_node8014 : periodNodeOk periodBounds250 8014 = true := by
  cega

/-- The node `a = 8015` passes its test. -/
theorem periodNodeOk_node8015 : periodNodeOk periodBounds250 8015 = true := by
  cega

/-- The node `a = 8016` passes its test. -/
theorem periodNodeOk_node8016 : periodNodeOk periodBounds250 8016 = true := by
  cega

/-- The node `a = 8017` passes its test. -/
theorem periodNodeOk_node8017 : periodNodeOk periodBounds250 8017 = true := by
  cega

/-- The node `a = 8018` passes its test. -/
theorem periodNodeOk_node8018 : periodNodeOk periodBounds250 8018 = true := by
  cega

/-- The node `a = 8019` passes its test. -/
theorem periodNodeOk_node8019 : periodNodeOk periodBounds250 8019 = true := by
  cega

/-- The node `a = 8020` passes its test. -/
theorem periodNodeOk_node8020 : periodNodeOk periodBounds250 8020 = true := by
  cega

/-- The node `a = 8021` passes its test. -/
theorem periodNodeOk_node8021 : periodNodeOk periodBounds250 8021 = true := by
  cega

/-- The node `a = 8022` passes its test. -/
theorem periodNodeOk_node8022 : periodNodeOk periodBounds250 8022 = true := by
  cega

/-- The node `a = 8023` passes its test. -/
theorem periodNodeOk_node8023 : periodNodeOk periodBounds250 8023 = true := by
  cega

/-- The node `a = 8024` passes its test. -/
theorem periodNodeOk_node8024 : periodNodeOk periodBounds250 8024 = true := by
  cega

/-- The node `a = 8025` passes its test. -/
theorem periodNodeOk_node8025 : periodNodeOk periodBounds250 8025 = true := by
  cega

/-- The node `a = 8026` passes its test. -/
theorem periodNodeOk_node8026 : periodNodeOk periodBounds250 8026 = true := by
  cega

/-- The node `a = 8027` passes its test. -/
theorem periodNodeOk_node8027 : periodNodeOk periodBounds250 8027 = true := by
  cega

/-- The node `a = 8028` passes its test. -/
theorem periodNodeOk_node8028 : periodNodeOk periodBounds250 8028 = true := by
  cega

/-- The node `a = 8029` passes its test. -/
theorem periodNodeOk_node8029 : periodNodeOk periodBounds250 8029 = true := by
  cega

/-- The node `a = 8030` passes its test. -/
theorem periodNodeOk_node8030 : periodNodeOk periodBounds250 8030 = true := by
  cega

/-- The node `a = 8031` passes its test. -/
theorem periodNodeOk_node8031 : periodNodeOk periodBounds250 8031 = true := by
  cega

/-- The nodes `8000 ≤ a ≤ 8031` pass their tests. -/
theorem periodNodeOk_block250 (a : ℕ) (h₁ : 8000 ≤ a) (h₂ : a < 8032) :
    periodNodeOk periodBounds250 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node8000, periodNodeOk_node8001, periodNodeOk_node8002, periodNodeOk_node8003,
    periodNodeOk_node8004, periodNodeOk_node8005, periodNodeOk_node8006, periodNodeOk_node8007,
    periodNodeOk_node8008, periodNodeOk_node8009, periodNodeOk_node8010, periodNodeOk_node8011,
    periodNodeOk_node8012, periodNodeOk_node8013, periodNodeOk_node8014, periodNodeOk_node8015,
    periodNodeOk_node8016, periodNodeOk_node8017, periodNodeOk_node8018, periodNodeOk_node8019,
    periodNodeOk_node8020, periodNodeOk_node8021, periodNodeOk_node8022, periodNodeOk_node8023,
    periodNodeOk_node8024, periodNodeOk_node8025, periodNodeOk_node8026, periodNodeOk_node8027,
    periodNodeOk_node8028, periodNodeOk_node8029, periodNodeOk_node8030, periodNodeOk_node8031]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
