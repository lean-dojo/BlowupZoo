/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes114
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4032 to 4063 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4032 ≤ a ≤ 4063`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `114` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds126`: the stored words of the 32 nodes.
* `periodNodeOk_node4032` to `periodNodeOk_node4063`: one node each.
* `periodNodeOk_block126`: the 32 nodes together.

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

/-- The stored words of the nodes `4032` to `4063`: four words of 64 bits a node, a node a line. -/
def periodBounds126 : List ℕ := [
  0x0008698cf192604a, 0x0008698cf19ef3e2, 0x000000000074822d, 0x00000000006e7531,
  0x00096a5a07e4a49a, 0x00096a5a07f13832, 0x00000000007b4e9a, 0x0000000000742326,
  0x000a75de82ceab0b, 0x000a75de82db3ea3, 0x000000000082413c, 0x000000000079eac9,
  0x000b8b507e2551cc, 0x000b8b507e31e564, 0x00000000008971c8, 0x00000000007fd4da,
  0x000ca9e37c2b6a58, 0x000ca9e37c37fdf0, 0x000000000091126c, 0x000000000085f20f,
  0x000dd0ca9156ea4d, 0x000dd0ca91637de5, 0x0000000000996b0f, 0x00000000008c56cf,
  0x000eff3a08612bda, 0x000eff3a086dbf72, 0x0000000000a2d388, 0x0000000000931a29,
  0x00103467e9982eb9, 0x00103467e9a4c251, 0x0000000000adaad7, 0x00000000009a55ac,
  0x00116f8af971d521, 0x00116f8af97e68b9, 0x0000000000ba499a, 0x0000000000a2225c,
  0x0012afd8609350c7, 0x0012afd8609fe45f, 0x0000000000c8f12a, 0x0000000000aa919d,
  0x0013f480e69af17a, 0x0013f480e6a78512, 0x0000000000d9bcfa, 0x0000000000b3a4c0,
  0x00153caf0192061a, 0x00153caf019e99b2, 0x0000000000ec9d81, 0x0000000000bd4857,
  0x00168786b8d4df74, 0x00168786b8e1730c, 0x000000000101616b, 0x0000000000c7573b,
  0x0017d427a04c2e2e, 0x0017d427a058c1c6, 0x000000000117cc38, 0x0000000000d1a572,
  0x001921b068471f64, 0x001921b06853b2fc, 0x00000000012fb3a0, 0x0000000000dc0ee9,
  0x001a6f4309e31836, 0x001a6f4309efabce, 0x0000000001491a61, 0x0000000000e6843b,
  0x001bbc0898ff13d0, 0x001bbc08990ba768, 0x0000000001644071, 0x0000000000f11125,
  0x001d0734141c92a3, 0x001d07341429263b, 0x000000000181a459, 0x0000000000fbdb4e,
  0x001e5003e41a21fb, 0x001e5003e426b593, 0x0000000001a1f625, 0x0000000001071b02,
  0x001f95c1f6f7934f, 0x001f95c1f70426e7, 0x0000000001c5ff30, 0x0000000001131098,
  0x0020d7c280f15776, 0x0020d7c280fdeb0e, 0x0000000001ee83d1, 0x00000000011ff8bc,
  0x0022156199d80e93, 0x0022156199e4a22b, 0x00000000021c245e, 0x00000000012e010f,
  0x00234e003649994f, 0x00234e0036562ce7, 0x00000000024f43a3, 0x00000000013d3e74,
  0x002481014f4fb916, 0x002481014f5c4cae, 0x000000000287f906, 0x00000000014da717,
  0x0025adc831029512, 0x0025adc8310f28aa, 0x0000000002c6135c, 0x00000000015f129d,
  0x0026d3b8b4d6e0e1, 0x0026d3b8b4e37479, 0x0000000003092e14, 0x0000000001714237,
  0x0027f2399f488887, 0x0027f2399f551c1f, 0x000000000350d57d, 0x000000000183efc5,
  0x002908b8a7d8d73e, 0x002908b8a7e56ad6, 0x00000000039cb1d1, 0x000000000196e082,
  0x002a16af28ef91e0, 0x002a16af28fc2578, 0x0000000003ecadef, 0x0000000001a9f5d2,
  0x002b1ba648379570, 0x002b1ba648442908, 0x0000000004410f6f, 0x0000000001bd372a,
  0x002c17399c47f18a, 0x002c17399c548522, 0x00000000049a797c, 0x0000000001d0d24e,
  0x002d0917c4e842f4, 0x002d0917c4f4d68c, 0x0000000004f9d9b5, 0x0000000001e51239]

/-- The node `a = 4032` passes its test. -/
theorem periodNodeOk_node4032 : periodNodeOk periodBounds126 4032 = true := by
  cega

/-- The node `a = 4033` passes its test. -/
theorem periodNodeOk_node4033 : periodNodeOk periodBounds126 4033 = true := by
  cega

/-- The node `a = 4034` passes its test. -/
theorem periodNodeOk_node4034 : periodNodeOk periodBounds126 4034 = true := by
  cega

/-- The node `a = 4035` passes its test. -/
theorem periodNodeOk_node4035 : periodNodeOk periodBounds126 4035 = true := by
  cega

/-- The node `a = 4036` passes its test. -/
theorem periodNodeOk_node4036 : periodNodeOk periodBounds126 4036 = true := by
  cega

/-- The node `a = 4037` passes its test. -/
theorem periodNodeOk_node4037 : periodNodeOk periodBounds126 4037 = true := by
  cega

/-- The node `a = 4038` passes its test. -/
theorem periodNodeOk_node4038 : periodNodeOk periodBounds126 4038 = true := by
  cega

/-- The node `a = 4039` passes its test. -/
theorem periodNodeOk_node4039 : periodNodeOk periodBounds126 4039 = true := by
  cega

/-- The node `a = 4040` passes its test. -/
theorem periodNodeOk_node4040 : periodNodeOk periodBounds126 4040 = true := by
  cega

/-- The node `a = 4041` passes its test. -/
theorem periodNodeOk_node4041 : periodNodeOk periodBounds126 4041 = true := by
  cega

/-- The node `a = 4042` passes its test. -/
theorem periodNodeOk_node4042 : periodNodeOk periodBounds126 4042 = true := by
  cega

/-- The node `a = 4043` passes its test. -/
theorem periodNodeOk_node4043 : periodNodeOk periodBounds126 4043 = true := by
  cega

/-- The node `a = 4044` passes its test. -/
theorem periodNodeOk_node4044 : periodNodeOk periodBounds126 4044 = true := by
  cega

/-- The node `a = 4045` passes its test. -/
theorem periodNodeOk_node4045 : periodNodeOk periodBounds126 4045 = true := by
  cega

/-- The node `a = 4046` passes its test. -/
theorem periodNodeOk_node4046 : periodNodeOk periodBounds126 4046 = true := by
  cega

/-- The node `a = 4047` passes its test. -/
theorem periodNodeOk_node4047 : periodNodeOk periodBounds126 4047 = true := by
  cega

/-- The node `a = 4048` passes its test. -/
theorem periodNodeOk_node4048 : periodNodeOk periodBounds126 4048 = true := by
  cega

/-- The node `a = 4049` passes its test. -/
theorem periodNodeOk_node4049 : periodNodeOk periodBounds126 4049 = true := by
  cega

/-- The node `a = 4050` passes its test. -/
theorem periodNodeOk_node4050 : periodNodeOk periodBounds126 4050 = true := by
  cega

/-- The node `a = 4051` passes its test. -/
theorem periodNodeOk_node4051 : periodNodeOk periodBounds126 4051 = true := by
  cega

/-- The node `a = 4052` passes its test. -/
theorem periodNodeOk_node4052 : periodNodeOk periodBounds126 4052 = true := by
  cega

/-- The node `a = 4053` passes its test. -/
theorem periodNodeOk_node4053 : periodNodeOk periodBounds126 4053 = true := by
  cega

/-- The node `a = 4054` passes its test. -/
theorem periodNodeOk_node4054 : periodNodeOk periodBounds126 4054 = true := by
  cega

/-- The node `a = 4055` passes its test. -/
theorem periodNodeOk_node4055 : periodNodeOk periodBounds126 4055 = true := by
  cega

/-- The node `a = 4056` passes its test. -/
theorem periodNodeOk_node4056 : periodNodeOk periodBounds126 4056 = true := by
  cega

/-- The node `a = 4057` passes its test. -/
theorem periodNodeOk_node4057 : periodNodeOk periodBounds126 4057 = true := by
  cega

/-- The node `a = 4058` passes its test. -/
theorem periodNodeOk_node4058 : periodNodeOk periodBounds126 4058 = true := by
  cega

/-- The node `a = 4059` passes its test. -/
theorem periodNodeOk_node4059 : periodNodeOk periodBounds126 4059 = true := by
  cega

/-- The node `a = 4060` passes its test. -/
theorem periodNodeOk_node4060 : periodNodeOk periodBounds126 4060 = true := by
  cega

/-- The node `a = 4061` passes its test. -/
theorem periodNodeOk_node4061 : periodNodeOk periodBounds126 4061 = true := by
  cega

/-- The node `a = 4062` passes its test. -/
theorem periodNodeOk_node4062 : periodNodeOk periodBounds126 4062 = true := by
  cega

/-- The node `a = 4063` passes its test. -/
theorem periodNodeOk_node4063 : periodNodeOk periodBounds126 4063 = true := by
  cega

/-- The nodes `4032 ≤ a ≤ 4063` pass their tests. -/
theorem periodNodeOk_block126 (a : ℕ) (h₁ : 4032 ≤ a) (h₂ : a < 4064) :
    periodNodeOk periodBounds126 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4032, periodNodeOk_node4033, periodNodeOk_node4034, periodNodeOk_node4035,
    periodNodeOk_node4036, periodNodeOk_node4037, periodNodeOk_node4038, periodNodeOk_node4039,
    periodNodeOk_node4040, periodNodeOk_node4041, periodNodeOk_node4042, periodNodeOk_node4043,
    periodNodeOk_node4044, periodNodeOk_node4045, periodNodeOk_node4046, periodNodeOk_node4047,
    periodNodeOk_node4048, periodNodeOk_node4049, periodNodeOk_node4050, periodNodeOk_node4051,
    periodNodeOk_node4052, periodNodeOk_node4053, periodNodeOk_node4054, periodNodeOk_node4055,
    periodNodeOk_node4056, periodNodeOk_node4057, periodNodeOk_node4058, periodNodeOk_node4059,
    periodNodeOk_node4060, periodNodeOk_node4061, periodNodeOk_node4062, periodNodeOk_node4063]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
