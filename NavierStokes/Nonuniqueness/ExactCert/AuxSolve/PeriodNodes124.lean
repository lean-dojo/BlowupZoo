/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes112
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3968 to 3999 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3968 ≤ a ≤ 3999`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `112` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds124`: the stored words of the 32 nodes.
* `periodNodeOk_node3968` to `periodNodeOk_node3999`: one node each.
* `periodNodeOk_block124`: the 32 nodes together.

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

/-- The stored words of the nodes `3968` to `3999`: four words of 64 bits a node, a node a line. -/
def periodBounds124 : List ℕ := [
  0x002dd3b99af37534, 0x002dd3b99b0008cc, 0x0000000008f2b781, 0x0000000001fa4f58,
  0x002cef08c9762b22, 0x002cef08c982beba, 0x00000000084fa894, 0x0000000001e51239,
  0x002c001429cc5c43, 0x002c001429d8efdb, 0x0000000007b5ef83, 0x0000000001d0d24e,
  0x002b072683015402, 0x002b0726830de79a, 0x000000000724737a, 0x0000000001bd372a,
  0x002a049aaa5596b2, 0x002a049aaa622a4a, 0x00000000069a40d8, 0x0000000001a9f5d2,
  0x0028f8dc18cc8e89, 0x0028f8dc18d92221, 0x000000000616b0e8, 0x000000000196e082,
  0x0027e465f43133aa, 0x0027e465f43dc742, 0x0000000005997ee3, 0x000000000183efc5,
  0x0026c7c0a3cb8bd9, 0x0026c7c0a3d81f71, 0x000000000522c560, 0x0000000001714237,
  0x0025a37e631984c2, 0x0025a37e6326185a, 0x0000000004b2e522, 0x00000000015f129d,
  0x002478379ad46188, 0x002478379ae0f520, 0x00000000044a5c06, 0x00000000014da717,
  0x00234687ef737717, 0x00234687ef800aaf, 0x0000000003e99727, 0x00000000013d3e74,
  0x00220f0cc94e0337, 0x00220f0cc95a96cf, 0x000000000390cbe9, 0x00000000012e010f,
  0x0020d265a0a78fb9, 0x0020d265a0b42351, 0x00000000033fe0cf, 0x00000000011ff8bc,
  0x001f9135bfee77a1, 0x001f9135bffb0b39, 0x0000000002f669cb, 0x0000000001131098,
  0x001e4c26bd1eb42e, 0x001e4c26bd2b47c6, 0x0000000002b3b675, 0x0000000001071b02,
  0x001d03eacf6d1b9e, 0x001d03eacf79af36, 0x000000000276ecfa, 0x0000000000fbdb4e,
  0x001bb93e5c10c914, 0x001bb93e5c1d5cac, 0x00000000023f2b34, 0x0000000000f11125,
  0x001a6ce86c243f88, 0x001a6ce86c30d320, 0x00000000020ba753, 0x0000000000e6843b,
  0x00191fba004f855e, 0x00191fba005c18f6, 0x0000000001dbca09, 0x0000000000dc0ee9,
  0x0017d28c51ba12a5, 0x0017d28c51c6a63d, 0x0000000001af3cfc, 0x0000000000d1a572,
  0x0016863e1b9d70b5, 0x0016863e1baa044e, 0x000000000185e9db, 0x0000000000c7573b,
  0x00153bb02e3ded98, 0x00153bb02e4a8130, 0x00000000015fe9d2, 0x0000000000bd4857,
  0x0013f3c1d68654e7, 0x0013f3c1d692e87f, 0x00000000013d69ad, 0x0000000000b3a4c0,
  0x0012af4ded79abf8, 0x0012af4ded863f90, 0x00000000011e8b16, 0x0000000000aa919d,
  0x00116f2964da335c, 0x00116f2964e6c6f4, 0x0000000001034ca3, 0x0000000000a2225c,
  0x00103423ba8da9ac, 0x00103423ba9a3d44, 0x0000000000eb7fa6, 0x00000000009a55ac,
  0x000eff0901122a34, 0x000eff09011ebdcc, 0x0000000000d6ccd7, 0x0000000000931a29,
  0x000dd0a480189108, 0x000dd0a4802524a0, 0x0000000000c4c32b, 0x00000000008c56cf,
  0x000ca9c2b9f4f5ba, 0x000ca9c2ba018952, 0x0000000000b4e96c, 0x000000000085f20f,
  0x000b8b320352123a, 0x000b8b32035ea5d2, 0x0000000000a6ccdd, 0x00000000007fd4da,
  0x000a75c1940632fe, 0x000a75c19412c696, 0x00000000009a0b1d, 0x000000000079eac9,
  0x00096a3f92ceb30a, 0x00096a3f92db46a2, 0x00000000008e58fa, 0x0000000000742326]

/-- The node `a = 3968` passes its test. -/
theorem periodNodeOk_node3968 : periodNodeOk periodBounds124 3968 = true := by
  cega

/-- The node `a = 3969` passes its test. -/
theorem periodNodeOk_node3969 : periodNodeOk periodBounds124 3969 = true := by
  cega

/-- The node `a = 3970` passes its test. -/
theorem periodNodeOk_node3970 : periodNodeOk periodBounds124 3970 = true := by
  cega

/-- The node `a = 3971` passes its test. -/
theorem periodNodeOk_node3971 : periodNodeOk periodBounds124 3971 = true := by
  cega

/-- The node `a = 3972` passes its test. -/
theorem periodNodeOk_node3972 : periodNodeOk periodBounds124 3972 = true := by
  cega

/-- The node `a = 3973` passes its test. -/
theorem periodNodeOk_node3973 : periodNodeOk periodBounds124 3973 = true := by
  cega

/-- The node `a = 3974` passes its test. -/
theorem periodNodeOk_node3974 : periodNodeOk periodBounds124 3974 = true := by
  cega

/-- The node `a = 3975` passes its test. -/
theorem periodNodeOk_node3975 : periodNodeOk periodBounds124 3975 = true := by
  cega

/-- The node `a = 3976` passes its test. -/
theorem periodNodeOk_node3976 : periodNodeOk periodBounds124 3976 = true := by
  cega

/-- The node `a = 3977` passes its test. -/
theorem periodNodeOk_node3977 : periodNodeOk periodBounds124 3977 = true := by
  cega

/-- The node `a = 3978` passes its test. -/
theorem periodNodeOk_node3978 : periodNodeOk periodBounds124 3978 = true := by
  cega

/-- The node `a = 3979` passes its test. -/
theorem periodNodeOk_node3979 : periodNodeOk periodBounds124 3979 = true := by
  cega

/-- The node `a = 3980` passes its test. -/
theorem periodNodeOk_node3980 : periodNodeOk periodBounds124 3980 = true := by
  cega

/-- The node `a = 3981` passes its test. -/
theorem periodNodeOk_node3981 : periodNodeOk periodBounds124 3981 = true := by
  cega

/-- The node `a = 3982` passes its test. -/
theorem periodNodeOk_node3982 : periodNodeOk periodBounds124 3982 = true := by
  cega

/-- The node `a = 3983` passes its test. -/
theorem periodNodeOk_node3983 : periodNodeOk periodBounds124 3983 = true := by
  cega

/-- The node `a = 3984` passes its test. -/
theorem periodNodeOk_node3984 : periodNodeOk periodBounds124 3984 = true := by
  cega

/-- The node `a = 3985` passes its test. -/
theorem periodNodeOk_node3985 : periodNodeOk periodBounds124 3985 = true := by
  cega

/-- The node `a = 3986` passes its test. -/
theorem periodNodeOk_node3986 : periodNodeOk periodBounds124 3986 = true := by
  cega

/-- The node `a = 3987` passes its test. -/
theorem periodNodeOk_node3987 : periodNodeOk periodBounds124 3987 = true := by
  cega

/-- The node `a = 3988` passes its test. -/
theorem periodNodeOk_node3988 : periodNodeOk periodBounds124 3988 = true := by
  cega

/-- The node `a = 3989` passes its test. -/
theorem periodNodeOk_node3989 : periodNodeOk periodBounds124 3989 = true := by
  cega

/-- The node `a = 3990` passes its test. -/
theorem periodNodeOk_node3990 : periodNodeOk periodBounds124 3990 = true := by
  cega

/-- The node `a = 3991` passes its test. -/
theorem periodNodeOk_node3991 : periodNodeOk periodBounds124 3991 = true := by
  cega

/-- The node `a = 3992` passes its test. -/
theorem periodNodeOk_node3992 : periodNodeOk periodBounds124 3992 = true := by
  cega

/-- The node `a = 3993` passes its test. -/
theorem periodNodeOk_node3993 : periodNodeOk periodBounds124 3993 = true := by
  cega

/-- The node `a = 3994` passes its test. -/
theorem periodNodeOk_node3994 : periodNodeOk periodBounds124 3994 = true := by
  cega

/-- The node `a = 3995` passes its test. -/
theorem periodNodeOk_node3995 : periodNodeOk periodBounds124 3995 = true := by
  cega

/-- The node `a = 3996` passes its test. -/
theorem periodNodeOk_node3996 : periodNodeOk periodBounds124 3996 = true := by
  cega

/-- The node `a = 3997` passes its test. -/
theorem periodNodeOk_node3997 : periodNodeOk periodBounds124 3997 = true := by
  cega

/-- The node `a = 3998` passes its test. -/
theorem periodNodeOk_node3998 : periodNodeOk periodBounds124 3998 = true := by
  cega

/-- The node `a = 3999` passes its test. -/
theorem periodNodeOk_node3999 : periodNodeOk periodBounds124 3999 = true := by
  cega

/-- The nodes `3968 ≤ a ≤ 3999` pass their tests. -/
theorem periodNodeOk_block124 (a : ℕ) (h₁ : 3968 ≤ a) (h₂ : a < 4000) :
    periodNodeOk periodBounds124 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3968, periodNodeOk_node3969, periodNodeOk_node3970, periodNodeOk_node3971,
    periodNodeOk_node3972, periodNodeOk_node3973, periodNodeOk_node3974, periodNodeOk_node3975,
    periodNodeOk_node3976, periodNodeOk_node3977, periodNodeOk_node3978, periodNodeOk_node3979,
    periodNodeOk_node3980, periodNodeOk_node3981, periodNodeOk_node3982, periodNodeOk_node3983,
    periodNodeOk_node3984, periodNodeOk_node3985, periodNodeOk_node3986, periodNodeOk_node3987,
    periodNodeOk_node3988, periodNodeOk_node3989, periodNodeOk_node3990, periodNodeOk_node3991,
    periodNodeOk_node3992, periodNodeOk_node3993, periodNodeOk_node3994, periodNodeOk_node3995,
    periodNodeOk_node3996, periodNodeOk_node3997, periodNodeOk_node3998, periodNodeOk_node3999]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
