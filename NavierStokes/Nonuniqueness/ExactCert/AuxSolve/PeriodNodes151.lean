/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes139
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 4832 to 4863 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `4832 ≤ a ≤ 4863`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `139` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds151`: the stored words of the 32 nodes.
* `periodNodeOk_node4832` to `periodNodeOk_node4863`: one node each.
* `periodNodeOk_block151`: the 32 nodes together.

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

/-- The stored words of the nodes `4832` to `4863`: four words of 64 bits a node, a node a line. -/
def periodBounds151 : List ℕ := [
  0x0010594d0e0f0317, 0x0010594d0e1b96af, 0x00042b38ff56a25a, 0x000016e357d38dd3,
  0x0010bfad888d3b23, 0x0010bfad8899cebb, 0x0004478180ce0bb2, 0x000017cc96d7b32e,
  0x00112a5da9967394, 0x00112a5da9a3072c, 0x0004658aec367429, 0x000018c3c6b53e5d,
  0x001199838da93d5b, 0x001199838db5d0f3, 0x0004857791bfed79, 0x000019c99ddfd3c0,
  0x00120d457f52a6db, 0x00120d457f5f3a73, 0x0004a76b7b2c0682, 0x00001aded7d3d9af,
  0x001285c9a096908c, 0x001285c9a0a32424, 0x0004cb8c6de95a65, 0x00001c0434f9afb3,
  0x00130335a9a6c088, 0x00130335a9b35420, 0x0004f201eb295431, 0x00001d3a7a8455d5,
  0x001385aec770d676, 0x001385aec77d6a0e, 0x00051af52dbda004, 0x00001e82724b6fee,
  0x00140d599cd532ff, 0x00140d599ce1c697, 0x00054691258a2700, 0x00001fdceaa0ba05,
  0x00149a5a605e4741, 0x00149a5a606adad9, 0x000575027057d974, 0x0000214ab6212e54,
  0x00152cd50824bd9a, 0x00152cd508315132, 0x0005a6774fd3da11, 0x000022ccab824430,
  0x0015c4ed703c34b5, 0x0015c4ed7048c84d, 0x0005db1f9c85d094, 0x00002463a55bc96c,
  0x001662c7670d1573, 0x001662c76719a90b, 0x0006132cb5875916, 0x0000261081eee22d,
  0x001706868ee9f4dc, 0x001706868ef68874, 0x00064ed16cc5dab8, 0x000027d422eab557,
  0x0017b04e0c54e397, 0x0017b04e0c61772f, 0x00068e41ef97cd94, 0x000029af6d2f38e5,
  0x0018604003104a49, 0x00186040031cdde1, 0x0006d1b3ab6ed411, 0x00002ba3488e7959,
  0x0019167ceed069ea, 0x0019167ceedcfd82, 0x0007195d2e7135eb, 0x00002db09f8ca23d,
  0x0019d322ec9e079e, 0x0019d322ecaa9b36, 0x0007657603c75f84, 0x00002fd85f1f041b,
  0x001a964d0da4ac3a, 0x001a964d0db13fd2, 0x0007b6368b6d14b0, 0x0000321b766a5c75,
  0x001b6012ca29f662, 0x001b6012ca3689fa, 0x00080bd7cd5a12f8, 0x0000347ad680c066,
  0x001c3087a3f92ae7, 0x001c3087a405be7f, 0x0008669347dae712, 0x000036f7721fb815,
  0x001d07bafc1f50b7, 0x001d07bafc2be44f, 0x0008c6a2b8f8af19, 0x000039923d6f5181,
  0x001de5b812e2632b, 0x001de5b812eef6c3, 0x00092c3fe2d54f0c, 0x00003c4c2dc32a6a,
  0x001eca861d60e8c7, 0x001eca861d6d7c5f, 0x000997a44ae93754, 0x00003f26395ea0d9,
  0x001fb628550b1b9e, 0x001fb6285517af36, 0x000a0908f4183b5b, 0x00004221573d7746,
  0x0020a89de420d38a, 0x0020a89de42d6722, 0x000a80a6139c2ede, 0x0000453e7ee23ee1,
  0x0021a1e19826296f, 0x0021a1e19832bd07, 0x000afeb2c0ce1adb, 0x0000487ea82bc83a,
  0x0022a1e94ed17892, 0x0022a1e94ede0c2a, 0x000b83649fe1e9f2, 0x00004be2cb32b506,
  0x0023a8a520dc8979, 0x0023a8a520e91d11, 0x000c0eef87b46ff7, 0x00004f6be03015c4,
  0x0024b5fe5d03f230, 0x0024b5fe5d1085c8, 0x000ca18522d8afd5, 0x0000531adf6dcebf,
  0x0025c9d670ddc649, 0x0025c9d670ea59e1, 0x000d3b548c1f4319, 0x000056f0c1415aff,
  0x0026e405e241bd7d, 0x0026e405e24e5115, 0x000ddc89e6e1cd74, 0x00005aee7e1170e5]

/-- The node `a = 4832` passes its test. -/
theorem periodNodeOk_node4832 : periodNodeOk periodBounds151 4832 = true := by
  cega

/-- The node `a = 4833` passes its test. -/
theorem periodNodeOk_node4833 : periodNodeOk periodBounds151 4833 = true := by
  cega

/-- The node `a = 4834` passes its test. -/
theorem periodNodeOk_node4834 : periodNodeOk periodBounds151 4834 = true := by
  cega

/-- The node `a = 4835` passes its test. -/
theorem periodNodeOk_node4835 : periodNodeOk periodBounds151 4835 = true := by
  cega

/-- The node `a = 4836` passes its test. -/
theorem periodNodeOk_node4836 : periodNodeOk periodBounds151 4836 = true := by
  cega

/-- The node `a = 4837` passes its test. -/
theorem periodNodeOk_node4837 : periodNodeOk periodBounds151 4837 = true := by
  cega

/-- The node `a = 4838` passes its test. -/
theorem periodNodeOk_node4838 : periodNodeOk periodBounds151 4838 = true := by
  cega

/-- The node `a = 4839` passes its test. -/
theorem periodNodeOk_node4839 : periodNodeOk periodBounds151 4839 = true := by
  cega

/-- The node `a = 4840` passes its test. -/
theorem periodNodeOk_node4840 : periodNodeOk periodBounds151 4840 = true := by
  cega

/-- The node `a = 4841` passes its test. -/
theorem periodNodeOk_node4841 : periodNodeOk periodBounds151 4841 = true := by
  cega

/-- The node `a = 4842` passes its test. -/
theorem periodNodeOk_node4842 : periodNodeOk periodBounds151 4842 = true := by
  cega

/-- The node `a = 4843` passes its test. -/
theorem periodNodeOk_node4843 : periodNodeOk periodBounds151 4843 = true := by
  cega

/-- The node `a = 4844` passes its test. -/
theorem periodNodeOk_node4844 : periodNodeOk periodBounds151 4844 = true := by
  cega

/-- The node `a = 4845` passes its test. -/
theorem periodNodeOk_node4845 : periodNodeOk periodBounds151 4845 = true := by
  cega

/-- The node `a = 4846` passes its test. -/
theorem periodNodeOk_node4846 : periodNodeOk periodBounds151 4846 = true := by
  cega

/-- The node `a = 4847` passes its test. -/
theorem periodNodeOk_node4847 : periodNodeOk periodBounds151 4847 = true := by
  cega

/-- The node `a = 4848` passes its test. -/
theorem periodNodeOk_node4848 : periodNodeOk periodBounds151 4848 = true := by
  cega

/-- The node `a = 4849` passes its test. -/
theorem periodNodeOk_node4849 : periodNodeOk periodBounds151 4849 = true := by
  cega

/-- The node `a = 4850` passes its test. -/
theorem periodNodeOk_node4850 : periodNodeOk periodBounds151 4850 = true := by
  cega

/-- The node `a = 4851` passes its test. -/
theorem periodNodeOk_node4851 : periodNodeOk periodBounds151 4851 = true := by
  cega

/-- The node `a = 4852` passes its test. -/
theorem periodNodeOk_node4852 : periodNodeOk periodBounds151 4852 = true := by
  cega

/-- The node `a = 4853` passes its test. -/
theorem periodNodeOk_node4853 : periodNodeOk periodBounds151 4853 = true := by
  cega

/-- The node `a = 4854` passes its test. -/
theorem periodNodeOk_node4854 : periodNodeOk periodBounds151 4854 = true := by
  cega

/-- The node `a = 4855` passes its test. -/
theorem periodNodeOk_node4855 : periodNodeOk periodBounds151 4855 = true := by
  cega

/-- The node `a = 4856` passes its test. -/
theorem periodNodeOk_node4856 : periodNodeOk periodBounds151 4856 = true := by
  cega

/-- The node `a = 4857` passes its test. -/
theorem periodNodeOk_node4857 : periodNodeOk periodBounds151 4857 = true := by
  cega

/-- The node `a = 4858` passes its test. -/
theorem periodNodeOk_node4858 : periodNodeOk periodBounds151 4858 = true := by
  cega

/-- The node `a = 4859` passes its test. -/
theorem periodNodeOk_node4859 : periodNodeOk periodBounds151 4859 = true := by
  cega

/-- The node `a = 4860` passes its test. -/
theorem periodNodeOk_node4860 : periodNodeOk periodBounds151 4860 = true := by
  cega

/-- The node `a = 4861` passes its test. -/
theorem periodNodeOk_node4861 : periodNodeOk periodBounds151 4861 = true := by
  cega

/-- The node `a = 4862` passes its test. -/
theorem periodNodeOk_node4862 : periodNodeOk periodBounds151 4862 = true := by
  cega

/-- The node `a = 4863` passes its test. -/
theorem periodNodeOk_node4863 : periodNodeOk periodBounds151 4863 = true := by
  cega

/-- The nodes `4832 ≤ a ≤ 4863` pass their tests. -/
theorem periodNodeOk_block151 (a : ℕ) (h₁ : 4832 ≤ a) (h₂ : a < 4864) :
    periodNodeOk periodBounds151 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node4832, periodNodeOk_node4833, periodNodeOk_node4834, periodNodeOk_node4835,
    periodNodeOk_node4836, periodNodeOk_node4837, periodNodeOk_node4838, periodNodeOk_node4839,
    periodNodeOk_node4840, periodNodeOk_node4841, periodNodeOk_node4842, periodNodeOk_node4843,
    periodNodeOk_node4844, periodNodeOk_node4845, periodNodeOk_node4846, periodNodeOk_node4847,
    periodNodeOk_node4848, periodNodeOk_node4849, periodNodeOk_node4850, periodNodeOk_node4851,
    periodNodeOk_node4852, periodNodeOk_node4853, periodNodeOk_node4854, periodNodeOk_node4855,
    periodNodeOk_node4856, periodNodeOk_node4857, periodNodeOk_node4858, periodNodeOk_node4859,
    periodNodeOk_node4860, periodNodeOk_node4861, periodNodeOk_node4862, periodNodeOk_node4863]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
