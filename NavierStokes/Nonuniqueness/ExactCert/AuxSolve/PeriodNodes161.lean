/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes149
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 5152 to 5183 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `5152 ≤ a ≤ 5183`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `149` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds161`: the stored words of the 32 nodes.
* `periodNodeOk_node5152` to `periodNodeOk_node5183`: one node each.
* `periodNodeOk_block161`: the 32 nodes together.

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

/-- The stored words of the nodes `5152` to `5183`: four words of 64 bits a node, a node a line. -/
def periodBounds161 : List ℕ := [
  0x00000f5a1faf814c, 0x00000f5a1fbc14e4, 0x000001178ab4dc36, 0x00000000019ab5d0,
  0x00000f049fb441a4, 0x00000f049fc0d53c, 0x0000010eb669940b, 0x00000000018b7dc2,
  0x00000eb147d0272a, 0x00000eb147dcbac3, 0x0000010630d9c5d7, 0x00000000017cfe1d,
  0x00000e600778b2d4, 0x00000e600785466c, 0x000000fdf7016d70, 0x00000000016f2e66,
  0x00000e10ce6c32ca, 0x00000e10ce78c662, 0x000000f605fd738d, 0x0000000001620617,
  0x00000dc38d56e868, 0x00000dc38d637c00, 0x000000ee5b0a1616, 0x0000000001557c94,
  0x00000d783654d961, 0x00000d7836616cf9, 0x000000e6f3815000, 0x000000000149893e,
  0x00000d2ebd322689, 0x00000d2ebd3eba21, 0x000000dfccd949ce, 0x00000000013e239b,
  0x00000ce7175c7949, 0x00000ce717690ce1, 0x000000d8e4a2dd7c, 0x000000000133438d,
  0x00000ca13b89deff, 0x00000ca13b967297, 0x000000d238883806, 0x000000000128e18c,
  0x00000c5d2128e62c, 0x00000c5d213579c4, 0x000000cbc64b9f93, 0x00000000011ef6cb,
  0x00000c1abfb9317d, 0x00000c1abfc5c515, 0x000000c58bc6608c, 0x0000000001157d4c,
  0x00000bda0e319a97, 0x00000bda0e3e2e2f, 0x000000bf86e7deaa, 0x00000000010c6fd7,
  0x00000b9b0297c4d1, 0x00000b9b02a45869, 0x000000b9b5b4c240, 0x000000000103c9da,
  0x00000b5d91e35dcb, 0x00000b5d91eff163, 0x000000b4164636ff, 0x0000000000fb8739,
  0x00000b21b035f3bb, 0x00000b21b0428753, 0x000000aea6c930b4, 0x0000000000f3a412,
  0x00000ae7515b1094, 0x00000ae75167a42c, 0x000000a9657dac17, 0x0000000000ec1c87,
  0x00000aae6971644b, 0x00000aae697df7e3, 0x000000a450b5e552, 0x0000000000e4ec9d,
  0x00000a76ed93508c, 0x00000a76ed9fe424, 0x0000009f66d582a9, 0x0000000000de1025,
  0x00000a40d4564058, 0x00000a40d462d3f0, 0x0000009aa650b663, 0x0000000000d782c9,
  0x00000a0c1603bf04, 0x00000a0c1610529c, 0x000000960dab5f06, 0x0000000000d1401d,
  0x000009d8ac80d46f, 0x000009d8ac8d6808, 0x000000919b782f08, 0x0000000000cb43d1,
  0x000009a692ea8f0c, 0x000009a692f722a4, 0x0000008d4e57e531, 0x0000000000c589d5,
  0x00000975c4fdf4bd, 0x00000975c50a8855, 0x0000008924f89cbb, 0x0000000000c00e7e,
  0x000009463e6bdac5, 0x000009463e786e5d, 0x000000851e1538a3, 0x0000000000bacea1,
  0x00000917fa3d7dde, 0x00000917fa4a1176, 0x000000813874e91f, 0x0000000000b5c792,
  0x000008eaf26c4a50, 0x000008eaf278dde8, 0x0000007d72eac615, 0x0000000000b0f718,
  0x000008bf1fc56613, 0x000008bf1fd1f9ab, 0x00000079cc557677, 0x0000000000ac5b48,
  0x000008947a20e565, 0x000008947a2d78fd, 0x00000076439edb23, 0x0000000000a7f266,
  0x0000086af8e04fc2, 0x0000086af8ece35a, 0x00000072d7bbb4c1, 0x0000000000a3bab5,
  0x000008429395c56e, 0x0000084293a25907, 0x0000006f87ab3e8e, 0x00000000009fb25d,
  0x0000081b42aa85f8, 0x0000081b42b71990, 0x0000006c5276bbcc, 0x00000000009bd753]

/-- The node `a = 5152` passes its test. -/
theorem periodNodeOk_node5152 : periodNodeOk periodBounds161 5152 = true := by
  cega

/-- The node `a = 5153` passes its test. -/
theorem periodNodeOk_node5153 : periodNodeOk periodBounds161 5153 = true := by
  cega

/-- The node `a = 5154` passes its test. -/
theorem periodNodeOk_node5154 : periodNodeOk periodBounds161 5154 = true := by
  cega

/-- The node `a = 5155` passes its test. -/
theorem periodNodeOk_node5155 : periodNodeOk periodBounds161 5155 = true := by
  cega

/-- The node `a = 5156` passes its test. -/
theorem periodNodeOk_node5156 : periodNodeOk periodBounds161 5156 = true := by
  cega

/-- The node `a = 5157` passes its test. -/
theorem periodNodeOk_node5157 : periodNodeOk periodBounds161 5157 = true := by
  cega

/-- The node `a = 5158` passes its test. -/
theorem periodNodeOk_node5158 : periodNodeOk periodBounds161 5158 = true := by
  cega

/-- The node `a = 5159` passes its test. -/
theorem periodNodeOk_node5159 : periodNodeOk periodBounds161 5159 = true := by
  cega

/-- The node `a = 5160` passes its test. -/
theorem periodNodeOk_node5160 : periodNodeOk periodBounds161 5160 = true := by
  cega

/-- The node `a = 5161` passes its test. -/
theorem periodNodeOk_node5161 : periodNodeOk periodBounds161 5161 = true := by
  cega

/-- The node `a = 5162` passes its test. -/
theorem periodNodeOk_node5162 : periodNodeOk periodBounds161 5162 = true := by
  cega

/-- The node `a = 5163` passes its test. -/
theorem periodNodeOk_node5163 : periodNodeOk periodBounds161 5163 = true := by
  cega

/-- The node `a = 5164` passes its test. -/
theorem periodNodeOk_node5164 : periodNodeOk periodBounds161 5164 = true := by
  cega

/-- The node `a = 5165` passes its test. -/
theorem periodNodeOk_node5165 : periodNodeOk periodBounds161 5165 = true := by
  cega

/-- The node `a = 5166` passes its test. -/
theorem periodNodeOk_node5166 : periodNodeOk periodBounds161 5166 = true := by
  cega

/-- The node `a = 5167` passes its test. -/
theorem periodNodeOk_node5167 : periodNodeOk periodBounds161 5167 = true := by
  cega

/-- The node `a = 5168` passes its test. -/
theorem periodNodeOk_node5168 : periodNodeOk periodBounds161 5168 = true := by
  cega

/-- The node `a = 5169` passes its test. -/
theorem periodNodeOk_node5169 : periodNodeOk periodBounds161 5169 = true := by
  cega

/-- The node `a = 5170` passes its test. -/
theorem periodNodeOk_node5170 : periodNodeOk periodBounds161 5170 = true := by
  cega

/-- The node `a = 5171` passes its test. -/
theorem periodNodeOk_node5171 : periodNodeOk periodBounds161 5171 = true := by
  cega

/-- The node `a = 5172` passes its test. -/
theorem periodNodeOk_node5172 : periodNodeOk periodBounds161 5172 = true := by
  cega

/-- The node `a = 5173` passes its test. -/
theorem periodNodeOk_node5173 : periodNodeOk periodBounds161 5173 = true := by
  cega

/-- The node `a = 5174` passes its test. -/
theorem periodNodeOk_node5174 : periodNodeOk periodBounds161 5174 = true := by
  cega

/-- The node `a = 5175` passes its test. -/
theorem periodNodeOk_node5175 : periodNodeOk periodBounds161 5175 = true := by
  cega

/-- The node `a = 5176` passes its test. -/
theorem periodNodeOk_node5176 : periodNodeOk periodBounds161 5176 = true := by
  cega

/-- The node `a = 5177` passes its test. -/
theorem periodNodeOk_node5177 : periodNodeOk periodBounds161 5177 = true := by
  cega

/-- The node `a = 5178` passes its test. -/
theorem periodNodeOk_node5178 : periodNodeOk periodBounds161 5178 = true := by
  cega

/-- The node `a = 5179` passes its test. -/
theorem periodNodeOk_node5179 : periodNodeOk periodBounds161 5179 = true := by
  cega

/-- The node `a = 5180` passes its test. -/
theorem periodNodeOk_node5180 : periodNodeOk periodBounds161 5180 = true := by
  cega

/-- The node `a = 5181` passes its test. -/
theorem periodNodeOk_node5181 : periodNodeOk periodBounds161 5181 = true := by
  cega

/-- The node `a = 5182` passes its test. -/
theorem periodNodeOk_node5182 : periodNodeOk periodBounds161 5182 = true := by
  cega

/-- The node `a = 5183` passes its test. -/
theorem periodNodeOk_node5183 : periodNodeOk periodBounds161 5183 = true := by
  cega

/-- The nodes `5152 ≤ a ≤ 5183` pass their tests. -/
theorem periodNodeOk_block161 (a : ℕ) (h₁ : 5152 ≤ a) (h₂ : a < 5184) :
    periodNodeOk periodBounds161 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node5152, periodNodeOk_node5153, periodNodeOk_node5154, periodNodeOk_node5155,
    periodNodeOk_node5156, periodNodeOk_node5157, periodNodeOk_node5158, periodNodeOk_node5159,
    periodNodeOk_node5160, periodNodeOk_node5161, periodNodeOk_node5162, periodNodeOk_node5163,
    periodNodeOk_node5164, periodNodeOk_node5165, periodNodeOk_node5166, periodNodeOk_node5167,
    periodNodeOk_node5168, periodNodeOk_node5169, periodNodeOk_node5170, periodNodeOk_node5171,
    periodNodeOk_node5172, periodNodeOk_node5173, periodNodeOk_node5174, periodNodeOk_node5175,
    periodNodeOk_node5176, periodNodeOk_node5177, periodNodeOk_node5178, periodNodeOk_node5179,
    periodNodeOk_node5180, periodNodeOk_node5181, periodNodeOk_node5182, periodNodeOk_node5183]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
