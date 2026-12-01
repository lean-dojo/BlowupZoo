/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes213
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7200 to 7231 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7200 ≤ a ≤ 7231`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `213` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds225`: the stored words of the 32 nodes.
* `periodNodeOk_node7200` to `periodNodeOk_node7231`: one node each.
* `periodNodeOk_block225`: the 32 nodes together.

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

/-- The stored words of the nodes `7200` to `7231`: four words of 64 bits a node, a node a line. -/
def periodBounds225 : List ℕ := [
  0x0023231bb3da92c9, 0x0023231bb3e72661, 0x0007195d2e7135eb, 0x00002db09f8ca23d,
  0x00221049cdc373cb, 0x00221049cdd00763, 0x0006d1b3ab6ed411, 0x00002ba3488e7959,
  0x002106cb46380065, 0x002106cb464493fd, 0x00068e41ef97cd94, 0x000029af6d2f38e5,
  0x0020066dda635ecc, 0x0020066dda6ff264, 0x00064ed16cc5dab8, 0x000027d422eab557,
  0x001f0efd64410e07, 0x001f0efd644da19f, 0x0006132cb5875916, 0x0000261081eee22d,
  0x001e20442d6be8fc, 0x001e20442d787c94, 0x0005db1f9c85d094, 0x00002463a55bc96c,
  0x001d3a0b391d84bf, 0x001d3a0b392a1857, 0x0005a6774fd3da11, 0x000022ccab824430,
  0x001c5c1a841a9e82, 0x001c5c1a8427321a, 0x000575027057d974, 0x0000214ab6212e54,
  0x001b86393b92026b, 0x001b86393b9e9603, 0x00054691258a2700, 0x00001fdceaa0ba05,
  0x001ab82ded968a98, 0x001ab82deda31e30, 0x00051af52dbda004, 0x00001e82724b6fee,
  0x0019f1beb66c7589, 0x0019f1beb6790921, 0x0004f201eb295431, 0x00001d3a7a8455d5,
  0x001932b16d4a236d, 0x001932b16d56b705, 0x0004cb8c6de95a65, 0x00001c0434f9afb3,
  0x00187acbd1b74809, 0x00187acbd1c3dba1, 0x0004a76b7b2c0682, 0x00001aded7d3d9af,
  0x0017c9d3b8f36a9b, 0x0017c9d3b8fffe33, 0x0004857791bfed79, 0x000019c99ddfd3c0,
  0x00171f8f395f0913, 0x00171f8f396b9cab, 0x0004658aec367429, 0x000018c3c6b53e5d,
  0x00167bc4d1477e35, 0x00167bc4d15411cd, 0x0004478180ce0bb2, 0x000017cc96d7b32e,
  0x0015de3b86dfa11d, 0x0015de3b86ec34b5, 0x00042b38ff56a25a, 0x000016e357d38dd3,
  0x001546bb007b5e45, 0x001546bb0087f1dd, 0x00041090cd421069, 0x0000160758565862,
  0x0014b50b95ec04f1, 0x0014b50b95f89889, 0x0003f76a00113b18, 0x00001537ec432069,
  0x001428f65d931348, 0x001428f65d9fa6e0, 0x0003dfa7564d25b7, 0x000014746cc2fae7,
  0x0013a24538e1b2e3, 0x0013a24538ee467b, 0x0003c92d2f391508, 0x000013bc3851f1ad,
  0x001320c2e41fbf66, 0x001320c2e42c52fe, 0x0003b3e181683fd9, 0x0000130eb2c88008,
  0x0012a43b0c58233c, 0x0012a43b0c64b6d4, 0x00039fabd05e6488, 0x0000126b4561ad7b,
  0x00122c7a6c50d887, 0x00122c7a6c5d6c1f, 0x00038c75215f380d, 0x000011d15ebdc2c8,
  0x0011b94eeef684c0, 0x0011b94eef031858, 0x00037a27ef8d447d, 0x0000114072e18bab,
  0x00114a87d3481799, 0x00114a87d354ab31, 0x000368b01f75b788, 0x000010b7fb3219eb,
  0x0010dff5cc4a3118, 0x0010dff5cc56c4b0, 0x000357faf22404b7, 0x00001037766d0b6c,
  0x0010796b17645e0b, 0x0010796b1770f1a3, 0x000347f6f7d63728, 0x00000fbe689d6a53,
  0x001016bb84f04dd0, 0x001016bb84fce168, 0x00033894026959a2, 0x00000f4c5b0d56e6,
  0x000fb7bc71723bb4, 0x000fb7bc717ecf4c, 0x000329c317945f13, 0x00000ee0dc34c10a,
  0x000f5c44b1469cb2, 0x000f5c44b153304a, 0x00031b7663073907, 0x00000e7b7fa586c8,
  0x000f042c73b552e5, 0x000f042c73c1e67d, 0x00030da12883095b, 0x00000e1bddf552d9]

/-- The node `a = 7200` passes its test. -/
theorem periodNodeOk_node7200 : periodNodeOk periodBounds225 7200 = true := by
  cega

/-- The node `a = 7201` passes its test. -/
theorem periodNodeOk_node7201 : periodNodeOk periodBounds225 7201 = true := by
  cega

/-- The node `a = 7202` passes its test. -/
theorem periodNodeOk_node7202 : periodNodeOk periodBounds225 7202 = true := by
  cega

/-- The node `a = 7203` passes its test. -/
theorem periodNodeOk_node7203 : periodNodeOk periodBounds225 7203 = true := by
  cega

/-- The node `a = 7204` passes its test. -/
theorem periodNodeOk_node7204 : periodNodeOk periodBounds225 7204 = true := by
  cega

/-- The node `a = 7205` passes its test. -/
theorem periodNodeOk_node7205 : periodNodeOk periodBounds225 7205 = true := by
  cega

/-- The node `a = 7206` passes its test. -/
theorem periodNodeOk_node7206 : periodNodeOk periodBounds225 7206 = true := by
  cega

/-- The node `a = 7207` passes its test. -/
theorem periodNodeOk_node7207 : periodNodeOk periodBounds225 7207 = true := by
  cega

/-- The node `a = 7208` passes its test. -/
theorem periodNodeOk_node7208 : periodNodeOk periodBounds225 7208 = true := by
  cega

/-- The node `a = 7209` passes its test. -/
theorem periodNodeOk_node7209 : periodNodeOk periodBounds225 7209 = true := by
  cega

/-- The node `a = 7210` passes its test. -/
theorem periodNodeOk_node7210 : periodNodeOk periodBounds225 7210 = true := by
  cega

/-- The node `a = 7211` passes its test. -/
theorem periodNodeOk_node7211 : periodNodeOk periodBounds225 7211 = true := by
  cega

/-- The node `a = 7212` passes its test. -/
theorem periodNodeOk_node7212 : periodNodeOk periodBounds225 7212 = true := by
  cega

/-- The node `a = 7213` passes its test. -/
theorem periodNodeOk_node7213 : periodNodeOk periodBounds225 7213 = true := by
  cega

/-- The node `a = 7214` passes its test. -/
theorem periodNodeOk_node7214 : periodNodeOk periodBounds225 7214 = true := by
  cega

/-- The node `a = 7215` passes its test. -/
theorem periodNodeOk_node7215 : periodNodeOk periodBounds225 7215 = true := by
  cega

/-- The node `a = 7216` passes its test. -/
theorem periodNodeOk_node7216 : periodNodeOk periodBounds225 7216 = true := by
  cega

/-- The node `a = 7217` passes its test. -/
theorem periodNodeOk_node7217 : periodNodeOk periodBounds225 7217 = true := by
  cega

/-- The node `a = 7218` passes its test. -/
theorem periodNodeOk_node7218 : periodNodeOk periodBounds225 7218 = true := by
  cega

/-- The node `a = 7219` passes its test. -/
theorem periodNodeOk_node7219 : periodNodeOk periodBounds225 7219 = true := by
  cega

/-- The node `a = 7220` passes its test. -/
theorem periodNodeOk_node7220 : periodNodeOk periodBounds225 7220 = true := by
  cega

/-- The node `a = 7221` passes its test. -/
theorem periodNodeOk_node7221 : periodNodeOk periodBounds225 7221 = true := by
  cega

/-- The node `a = 7222` passes its test. -/
theorem periodNodeOk_node7222 : periodNodeOk periodBounds225 7222 = true := by
  cega

/-- The node `a = 7223` passes its test. -/
theorem periodNodeOk_node7223 : periodNodeOk periodBounds225 7223 = true := by
  cega

/-- The node `a = 7224` passes its test. -/
theorem periodNodeOk_node7224 : periodNodeOk periodBounds225 7224 = true := by
  cega

/-- The node `a = 7225` passes its test. -/
theorem periodNodeOk_node7225 : periodNodeOk periodBounds225 7225 = true := by
  cega

/-- The node `a = 7226` passes its test. -/
theorem periodNodeOk_node7226 : periodNodeOk periodBounds225 7226 = true := by
  cega

/-- The node `a = 7227` passes its test. -/
theorem periodNodeOk_node7227 : periodNodeOk periodBounds225 7227 = true := by
  cega

/-- The node `a = 7228` passes its test. -/
theorem periodNodeOk_node7228 : periodNodeOk periodBounds225 7228 = true := by
  cega

/-- The node `a = 7229` passes its test. -/
theorem periodNodeOk_node7229 : periodNodeOk periodBounds225 7229 = true := by
  cega

/-- The node `a = 7230` passes its test. -/
theorem periodNodeOk_node7230 : periodNodeOk periodBounds225 7230 = true := by
  cega

/-- The node `a = 7231` passes its test. -/
theorem periodNodeOk_node7231 : periodNodeOk periodBounds225 7231 = true := by
  cega

/-- The nodes `7200 ≤ a ≤ 7231` pass their tests. -/
theorem periodNodeOk_block225 (a : ℕ) (h₁ : 7200 ≤ a) (h₂ : a < 7232) :
    periodNodeOk periodBounds225 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7200, periodNodeOk_node7201, periodNodeOk_node7202, periodNodeOk_node7203,
    periodNodeOk_node7204, periodNodeOk_node7205, periodNodeOk_node7206, periodNodeOk_node7207,
    periodNodeOk_node7208, periodNodeOk_node7209, periodNodeOk_node7210, periodNodeOk_node7211,
    periodNodeOk_node7212, periodNodeOk_node7213, periodNodeOk_node7214, periodNodeOk_node7215,
    periodNodeOk_node7216, periodNodeOk_node7217, periodNodeOk_node7218, periodNodeOk_node7219,
    periodNodeOk_node7220, periodNodeOk_node7221, periodNodeOk_node7222, periodNodeOk_node7223,
    periodNodeOk_node7224, periodNodeOk_node7225, periodNodeOk_node7226, periodNodeOk_node7227,
    periodNodeOk_node7228, periodNodeOk_node7229, periodNodeOk_node7230, periodNodeOk_node7231]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
