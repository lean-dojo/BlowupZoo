/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 192 to 223 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `192 ≤ a ≤ 223`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.

## Main results

One example each, the November data.

* `periodBounds6`: the stored words of the 32 nodes.
* `periodNodeOk_node192` to `periodNodeOk_node223`: one node each.
* `periodNodeOk_block6`: the 32 nodes together.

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

/-- The stored words of the nodes `192` to `223`: four words of 64 bits a node, a node a line. -/
def periodBounds6 : List ℕ := [
  0x002b66f4b12bba0a, 0x002b66f4b1384da2, 0x00000003375f8e6b, 0x000000003a89e68e,
  0x002af56920a4887f, 0x002af56920b11c17, 0x0000000344bb6b1a, 0x000000003b251f4c,
  0x002a84431d3c0c49, 0x002a84431d489fe1, 0x00000003523d4b7f, 0x000000003bc04060,
  0x002a1378e7bd1689, 0x002a1378e7c9aa21, 0x000000035fe74576, 0x000000003c5b70f2,
  0x0029a2fface01c05, 0x0029a2ffacecaf9d, 0x000000036dbafc0a, 0x000000003cf6cc6f,
  0x002932cb6814813b, 0x002932cb682114d3, 0x000000037bb94fcc, 0x000000003d925b1f,
  0x0028c2cf3a4a57dd, 0x0028c2cf3a56eb75, 0x0000000389e23971, 0x000000003e2e0ef6,
  0x002852fe15066407, 0x002852fe1512f79f, 0x000000039834d741, 0x000000003ec9c531,
  0x0027e34b8c1bde52, 0x0027e34b8c2871ea, 0x00000003a6afaad1, 0x000000003f654c63,
  0x002773ac9dbe4770, 0x002773ac9dcadb08, 0x00000003b550f9d4, 0x0000000040006da5,
  0x0027041847ea6af4, 0x0027041847f6fe8c, 0x00000003c4173d09, 0x00000000409af6e1,
  0x00269487d114cefd, 0x00269487d1216295, 0x00000003d30184df, 0x000000004134c3fb,
  0x002624f6bd7e84ed, 0x002624f6bd8b1885, 0x00000003e20fbd92, 0x0000000041cdc4dc,
  0x0025b5627e66d656, 0x0025b5627e7369ee, 0x00000003f142c371, 0x000000004265ff01,
  0x002545c9f7b5f693, 0x002545c9f7c28a2c, 0x00000004009c4284, 0x0000000042fd8a4c,
  0x0024d62cff85336b, 0x0024d62cff91c703, 0x00000004101e6848, 0x00000000439489ca,
  0x0024668bf75ff245, 0x0024668bf76c85dd, 0x000000041fcb7886, 0x00000000442b2233,
  0x0023f6e7931641ca, 0x0023f6e79322d562, 0x000000042fa55c9b, 0x0000000044c17024,
  0x00238740d1423380, 0x00238740d14ec718, 0x000000043fad4608, 0x0000000045578045,
  0x002317991bbd9224, 0x002317991bca25bc, 0x000000044fe378e9, 0x0000000045ed4aed,
  0x0022a7f27e163cdc, 0x0022a7f27e22d074, 0x0000000460474a72, 0x000000004682b43c,
  0x0022384fde853948, 0x0022384fde91cce0, 0x0000000470d75427, 0x0000000047179081,
  0x0021c8b5297ef5de, 0x0021c8b5298b8976, 0x000000048191d103, 0x0000000047abac08,
  0x002159276630687b, 0x00215927663cfc13, 0x0000000492751052, 0x00000000483ed493,
  0x0020e9acb1303ae7, 0x0020e9acb13cce7f, 0x00000004a37fe522, 0x0000000048d0e272,
  0x00207a4c2138b3fd, 0x00207a4c21454795, 0x00000004b4b1f9b1, 0x000000004961bf40,
  0x00200b0d9f116c9b, 0x00200b0d9f1e0034, 0x00000004c60bf431, 0x0000000049f168b9,
  0x001f9bf9bcc30c64, 0x001f9bf9bccf9ffc, 0x00000004d78f6477, 0x000000004a7fef26,
  0x001f2d19978265dc, 0x001f2d19978ef974, 0x00000004e93e7e36, 0x000000004b0d6fb7,
  0x001ebe76cb0b02ca, 0x001ebe76cb179662, 0x00000004fb1baed9, 0x000000004b9a0c1d,
  0x001e501b75b390e4, 0x001e501b75c0247c, 0x000000050d29261f, 0x000000004c25e14c,
  0x001de2124546984c, 0x001de21245532be4, 0x000000051f686bae, 0x000000004cb0ff60]

/-- The node `a = 192` passes its test. -/
theorem periodNodeOk_node192 : periodNodeOk periodBounds6 192 = true := by
  cega

/-- The node `a = 193` passes its test. -/
theorem periodNodeOk_node193 : periodNodeOk periodBounds6 193 = true := by
  cega

/-- The node `a = 194` passes its test. -/
theorem periodNodeOk_node194 : periodNodeOk periodBounds6 194 = true := by
  cega

/-- The node `a = 195` passes its test. -/
theorem periodNodeOk_node195 : periodNodeOk periodBounds6 195 = true := by
  cega

/-- The node `a = 196` passes its test. -/
theorem periodNodeOk_node196 : periodNodeOk periodBounds6 196 = true := by
  cega

/-- The node `a = 197` passes its test. -/
theorem periodNodeOk_node197 : periodNodeOk periodBounds6 197 = true := by
  cega

/-- The node `a = 198` passes its test. -/
theorem periodNodeOk_node198 : periodNodeOk periodBounds6 198 = true := by
  cega

/-- The node `a = 199` passes its test. -/
theorem periodNodeOk_node199 : periodNodeOk periodBounds6 199 = true := by
  cega

/-- The node `a = 200` passes its test. -/
theorem periodNodeOk_node200 : periodNodeOk periodBounds6 200 = true := by
  cega

/-- The node `a = 201` passes its test. -/
theorem periodNodeOk_node201 : periodNodeOk periodBounds6 201 = true := by
  cega

/-- The node `a = 202` passes its test. -/
theorem periodNodeOk_node202 : periodNodeOk periodBounds6 202 = true := by
  cega

/-- The node `a = 203` passes its test. -/
theorem periodNodeOk_node203 : periodNodeOk periodBounds6 203 = true := by
  cega

/-- The node `a = 204` passes its test. -/
theorem periodNodeOk_node204 : periodNodeOk periodBounds6 204 = true := by
  cega

/-- The node `a = 205` passes its test. -/
theorem periodNodeOk_node205 : periodNodeOk periodBounds6 205 = true := by
  cega

/-- The node `a = 206` passes its test. -/
theorem periodNodeOk_node206 : periodNodeOk periodBounds6 206 = true := by
  cega

/-- The node `a = 207` passes its test. -/
theorem periodNodeOk_node207 : periodNodeOk periodBounds6 207 = true := by
  cega

/-- The node `a = 208` passes its test. -/
theorem periodNodeOk_node208 : periodNodeOk periodBounds6 208 = true := by
  cega

/-- The node `a = 209` passes its test. -/
theorem periodNodeOk_node209 : periodNodeOk periodBounds6 209 = true := by
  cega

/-- The node `a = 210` passes its test. -/
theorem periodNodeOk_node210 : periodNodeOk periodBounds6 210 = true := by
  cega

/-- The node `a = 211` passes its test. -/
theorem periodNodeOk_node211 : periodNodeOk periodBounds6 211 = true := by
  cega

/-- The node `a = 212` passes its test. -/
theorem periodNodeOk_node212 : periodNodeOk periodBounds6 212 = true := by
  cega

/-- The node `a = 213` passes its test. -/
theorem periodNodeOk_node213 : periodNodeOk periodBounds6 213 = true := by
  cega

/-- The node `a = 214` passes its test. -/
theorem periodNodeOk_node214 : periodNodeOk periodBounds6 214 = true := by
  cega

/-- The node `a = 215` passes its test. -/
theorem periodNodeOk_node215 : periodNodeOk periodBounds6 215 = true := by
  cega

/-- The node `a = 216` passes its test. -/
theorem periodNodeOk_node216 : periodNodeOk periodBounds6 216 = true := by
  cega

/-- The node `a = 217` passes its test. -/
theorem periodNodeOk_node217 : periodNodeOk periodBounds6 217 = true := by
  cega

/-- The node `a = 218` passes its test. -/
theorem periodNodeOk_node218 : periodNodeOk periodBounds6 218 = true := by
  cega

/-- The node `a = 219` passes its test. -/
theorem periodNodeOk_node219 : periodNodeOk periodBounds6 219 = true := by
  cega

/-- The node `a = 220` passes its test. -/
theorem periodNodeOk_node220 : periodNodeOk periodBounds6 220 = true := by
  cega

/-- The node `a = 221` passes its test. -/
theorem periodNodeOk_node221 : periodNodeOk periodBounds6 221 = true := by
  cega

/-- The node `a = 222` passes its test. -/
theorem periodNodeOk_node222 : periodNodeOk periodBounds6 222 = true := by
  cega

/-- The node `a = 223` passes its test. -/
theorem periodNodeOk_node223 : periodNodeOk periodBounds6 223 = true := by
  cega

/-- The nodes `192 ≤ a ≤ 223` pass their tests. -/
theorem periodNodeOk_block6 (a : ℕ) (h₁ : 192 ≤ a) (h₂ : a < 224) :
    periodNodeOk periodBounds6 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node192, periodNodeOk_node193, periodNodeOk_node194, periodNodeOk_node195,
    periodNodeOk_node196, periodNodeOk_node197, periodNodeOk_node198, periodNodeOk_node199,
    periodNodeOk_node200, periodNodeOk_node201, periodNodeOk_node202, periodNodeOk_node203,
    periodNodeOk_node204, periodNodeOk_node205, periodNodeOk_node206, periodNodeOk_node207,
    periodNodeOk_node208, periodNodeOk_node209, periodNodeOk_node210, periodNodeOk_node211,
    periodNodeOk_node212, periodNodeOk_node213, periodNodeOk_node214, periodNodeOk_node215,
    periodNodeOk_node216, periodNodeOk_node217, periodNodeOk_node218, periodNodeOk_node219,
    periodNodeOk_node220, periodNodeOk_node221, periodNodeOk_node222, periodNodeOk_node223]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
