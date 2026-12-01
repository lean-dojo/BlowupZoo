/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes145
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5024 to 5055 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5024 ≤ a ≤ 5055`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `145` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds157`: the stored words of the 32 nodes.
* `periodNodeOk_node5024` to `periodNodeOk_node5055`: one node each.
* `periodNodeOk_block157`: the 32 nodes together.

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

/-- The stored words of the nodes `5024` to `5055`: four words of 64 bits a node, a node a line. -/
def periodBounds157 : List ℕ := [
  0x00030d107893b970, 0x00030d1078a04d08, 0x00029f5e1325a06e, 0x00000b26aac3555e,
  0x0002f17da4392f8a, 0x0002f17da445c322, 0x00025a7fa1709d1f, 0x000008e6b6acbe14,
  0x0002d5f919843280, 0x0002d5f91990c618, 0x00021dd364de1100, 0x0000070eec44fa1c,
  0x0002baaa8939c713, 0x0002baaa89465aab, 0x0001e85c484da850, 0x0000058f3096b851,
  0x00029fb4ef2cd604, 0x00029fb4ef39699c, 0x0001b9372ef57741, 0x000004594a29a50d,
  0x0002853696d7803b, 0x0002853696e413d3, 0x00018f99ae75d5b3, 0x00000360cc148e95,
  0x00026b493af76201, 0x00026b493b03f599, 0x00016ad07ab6b530, 0x0000029af8cceca6,
  0x0002520239ab7cb6, 0x0002520239b8104e, 0x00014a3da09aa766, 0x000001fe9f79d6a0,
  0x00023972d78573b4, 0x00023972d792074c, 0x00012d56a7a692f2, 0x00000183f629add2,
  0x000221a88d169d6d, 0x000221a88d233105, 0x000113a2adfe6335, 0x0000012472dec897,
  0x00020aad5b7f13aa, 0x00020aad5b8ba742, 0x0000fcb88db3f62c, 0x000000daa4fed140,
  0x0001f4882540fb02, 0x0001f488254d8e9a, 0x0000e83d167b2f47, 0x000000a2104f20d6,
  0x0001df3d090919a2, 0x0001df3d0915ad3a, 0x0000d5e16373ca6f, 0x000000770a51523e,
  0x0001cacdbc4e2990, 0x0001cacdbc5abd28, 0x0000c56151e3bf08, 0x000000569a8869e7,
  0x0001b739e3b8616c, 0x0001b739e3c4f504, 0x0000b6821b6fdc49, 0x0000003e5df0dea9,
  0x0001a47f6753ad07, 0x0001a47f6760409f, 0x0000a91114921475, 0x0000002c6dc457ea,
  0x0001929ac0bb6843, 0x0001929ac0c7fbdb, 0x00009ce28eb0455b, 0x0000001f497c364e,
  0x0001818741c4bb68, 0x0001818741d14f01, 0x000091d0dc3bd822, 0x00000015c3eab348,
  0x0001713f52ae7479, 0x0001713f52bb0811, 0x000087bb749a685f, 0x0000000ef33012bf,
  0x000161bca77f4065, 0x000161bca78bd3fd, 0x00007e8635324e96, 0x0000000a23467910,
  0x000152f86ce76702, 0x000152f86cf3fa9a, 0x00007618bcc52254, 0x00000006cad9f12d,
  0x000144eb6d94a1ef, 0x000144eb6da13587, 0x00006e5dde39578c, 0x000000048221a271,
  0x0001378e31504b24, 0x0001378e315cdebc, 0x0000674328081748, 0x00000002fb71e644,
  0x00012ad91765bc9d, 0x00012ad917725035, 0x000060b87dac4402, 0x00000001fd43cde9,
  0x00011ec46dac2d41, 0x00011ec46db8c0d9, 0x00005aafc0a3e44c, 0x000000015d74dcc0,
  0x00011348853297f5, 0x00011348853f2b8d, 0x0000551c86d02f3e, 0x00000000fd8896e4,
  0x0001085dc510cee8, 0x0001085dc51d6280, 0x00004ff3dc3dd3e0, 0x00000000c7bc864f,
  0x0000fdfcbb66c16c, 0x0000fdfcbb735504, 0x00004b2c0e9ba5d1, 0x00000000acc6252c,
  0x0000f41e2c355bc0, 0x0000f41e2c41ef58, 0x000046bc80df7459, 0x00000000a21875b3,
  0x0000eabb1d8bff50, 0x0000eabb1d9892e8, 0x0000429d85ce14d6, 0x00000000a094d229,
  0x0000e1cce0879e83, 0x0000e1cce094321b, 0x00003ec8404bd4ee, 0x00000000a38f9872,
  0x0000d94d16d0ae3f, 0x0000d94d16dd41d7, 0x00003b3688855263, 0x00000000a815c00b]

/-- The node `a = 5024` passes its test. -/
theorem periodNodeOk_node5024 : periodNodeOk periodBounds157 5024 = true := by
  cega

/-- The node `a = 5025` passes its test. -/
theorem periodNodeOk_node5025 : periodNodeOk periodBounds157 5025 = true := by
  cega

/-- The node `a = 5026` passes its test. -/
theorem periodNodeOk_node5026 : periodNodeOk periodBounds157 5026 = true := by
  cega

/-- The node `a = 5027` passes its test. -/
theorem periodNodeOk_node5027 : periodNodeOk periodBounds157 5027 = true := by
  cega

/-- The node `a = 5028` passes its test. -/
theorem periodNodeOk_node5028 : periodNodeOk periodBounds157 5028 = true := by
  cega

/-- The node `a = 5029` passes its test. -/
theorem periodNodeOk_node5029 : periodNodeOk periodBounds157 5029 = true := by
  cega

/-- The node `a = 5030` passes its test. -/
theorem periodNodeOk_node5030 : periodNodeOk periodBounds157 5030 = true := by
  cega

/-- The node `a = 5031` passes its test. -/
theorem periodNodeOk_node5031 : periodNodeOk periodBounds157 5031 = true := by
  cega

/-- The node `a = 5032` passes its test. -/
theorem periodNodeOk_node5032 : periodNodeOk periodBounds157 5032 = true := by
  cega

/-- The node `a = 5033` passes its test. -/
theorem periodNodeOk_node5033 : periodNodeOk periodBounds157 5033 = true := by
  cega

/-- The node `a = 5034` passes its test. -/
theorem periodNodeOk_node5034 : periodNodeOk periodBounds157 5034 = true := by
  cega

/-- The node `a = 5035` passes its test. -/
theorem periodNodeOk_node5035 : periodNodeOk periodBounds157 5035 = true := by
  cega

/-- The node `a = 5036` passes its test. -/
theorem periodNodeOk_node5036 : periodNodeOk periodBounds157 5036 = true := by
  cega

/-- The node `a = 5037` passes its test. -/
theorem periodNodeOk_node5037 : periodNodeOk periodBounds157 5037 = true := by
  cega

/-- The node `a = 5038` passes its test. -/
theorem periodNodeOk_node5038 : periodNodeOk periodBounds157 5038 = true := by
  cega

/-- The node `a = 5039` passes its test. -/
theorem periodNodeOk_node5039 : periodNodeOk periodBounds157 5039 = true := by
  cega

/-- The node `a = 5040` passes its test. -/
theorem periodNodeOk_node5040 : periodNodeOk periodBounds157 5040 = true := by
  cega

/-- The node `a = 5041` passes its test. -/
theorem periodNodeOk_node5041 : periodNodeOk periodBounds157 5041 = true := by
  cega

/-- The node `a = 5042` passes its test. -/
theorem periodNodeOk_node5042 : periodNodeOk periodBounds157 5042 = true := by
  cega

/-- The node `a = 5043` passes its test. -/
theorem periodNodeOk_node5043 : periodNodeOk periodBounds157 5043 = true := by
  cega

/-- The node `a = 5044` passes its test. -/
theorem periodNodeOk_node5044 : periodNodeOk periodBounds157 5044 = true := by
  cega

/-- The node `a = 5045` passes its test. -/
theorem periodNodeOk_node5045 : periodNodeOk periodBounds157 5045 = true := by
  cega

/-- The node `a = 5046` passes its test. -/
theorem periodNodeOk_node5046 : periodNodeOk periodBounds157 5046 = true := by
  cega

/-- The node `a = 5047` passes its test. -/
theorem periodNodeOk_node5047 : periodNodeOk periodBounds157 5047 = true := by
  cega

/-- The node `a = 5048` passes its test. -/
theorem periodNodeOk_node5048 : periodNodeOk periodBounds157 5048 = true := by
  cega

/-- The node `a = 5049` passes its test. -/
theorem periodNodeOk_node5049 : periodNodeOk periodBounds157 5049 = true := by
  cega

/-- The node `a = 5050` passes its test. -/
theorem periodNodeOk_node5050 : periodNodeOk periodBounds157 5050 = true := by
  cega

/-- The node `a = 5051` passes its test. -/
theorem periodNodeOk_node5051 : periodNodeOk periodBounds157 5051 = true := by
  cega

/-- The node `a = 5052` passes its test. -/
theorem periodNodeOk_node5052 : periodNodeOk periodBounds157 5052 = true := by
  cega

/-- The node `a = 5053` passes its test. -/
theorem periodNodeOk_node5053 : periodNodeOk periodBounds157 5053 = true := by
  cega

/-- The node `a = 5054` passes its test. -/
theorem periodNodeOk_node5054 : periodNodeOk periodBounds157 5054 = true := by
  cega

/-- The node `a = 5055` passes its test. -/
theorem periodNodeOk_node5055 : periodNodeOk periodBounds157 5055 = true := by
  cega

/-- The nodes `5024 ≤ a ≤ 5055` pass their tests. -/
theorem periodNodeOk_block157 (a : ℕ) (h₁ : 5024 ≤ a) (h₂ : a < 5056) :
    periodNodeOk periodBounds157 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5024, periodNodeOk_node5025, periodNodeOk_node5026, periodNodeOk_node5027,
    periodNodeOk_node5028, periodNodeOk_node5029, periodNodeOk_node5030, periodNodeOk_node5031,
    periodNodeOk_node5032, periodNodeOk_node5033, periodNodeOk_node5034, periodNodeOk_node5035,
    periodNodeOk_node5036, periodNodeOk_node5037, periodNodeOk_node5038, periodNodeOk_node5039,
    periodNodeOk_node5040, periodNodeOk_node5041, periodNodeOk_node5042, periodNodeOk_node5043,
    periodNodeOk_node5044, periodNodeOk_node5045, periodNodeOk_node5046, periodNodeOk_node5047,
    periodNodeOk_node5048, periodNodeOk_node5049, periodNodeOk_node5050, periodNodeOk_node5051,
    periodNodeOk_node5052, periodNodeOk_node5053, periodNodeOk_node5054, periodNodeOk_node5055]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
