/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes233
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7840 to 7871 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7840 ≤ a ≤ 7871`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `233` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds245`: the stored words of the 32 nodes.
* `periodNodeOk_node7840` to `periodNodeOk_node7871`: one node each.
* `periodNodeOk_block245`: the 32 nodes together.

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

/-- The stored words of the nodes `7840` to `7871`: four words of 64 bits a node, a node a line. -/
def periodBounds245 : List ℕ := [
  0x002ba72d772fab0f, 0x002ba72d773c3ea7, 0x000000042289f2f9, 0x000000003a89e68e,
  0x002c0e430068e057, 0x002c0e43007573ef, 0x000000041057c85f, 0x0000000039ee6d56,
  0x002c757a91bbd8b4, 0x002c757a91c86c4c, 0x00000003fe4de74e, 0x00000000395293bf,
  0x002cdce1e3070651, 0x002cdce1e31399e9, 0x00000003ec6c63fa, 0x0000000038b64b9e,
  0x002d4484df97e47f, 0x002d4484dfa47817, 0x00000003dab3b633, 0x0000000038199d70,
  0x002dac6da40345c9, 0x002dac6da40fd961, 0x00000003c924b182, 0x00000000377ca85a,
  0x002e14a5107f0289, 0x002e14a5108b9621, 0x00000003b7c06881, 0x0000000036df9d15,
  0x002e7d33c55aa023, 0x002e7d33c56733bb, 0x00000003a6880183, 0x000000003642b4e8,
  0x002ee6234954e436, 0x002ee623496177ce, 0x00000003957c85e9, 0x0000000035a626b1,
  0x002f4f7f126f380a, 0x002f4f7f127bcba2, 0x00000003849eb6c6, 0x00000000350a1c5f,
  0x002fb955332ee4ba, 0x002fb955333b7852, 0x0000000373eef02f, 0x00000000346eab24,
  0x003023b6867773dd, 0x003023b686840775, 0x00000003636d2197, 0x0000000033d3d01b,
  0x00308eb655e4a62d, 0x00308eb655f139c5, 0x000000035318dcf1, 0x0000000033397214,
  0x0030fa6998e783fc, 0x0030fa6998f41794, 0x0000000342f1797d, 0x00000000329f683e,
  0x003166e603feb8d5, 0x003166e6040b4c6d, 0x0000000332f642e5, 0x0000000032058459,
  0x0031d44127d837fb, 0x0031d44127e4cb93, 0x000000032326aa83, 0x00000000316b9e3a,
  0x0032428fd63daba6, 0x0032428fd64a3f3f, 0x0000000313827029, 0x0000000030d19e2a,
  0x0032b1e5eacb8dc5, 0x0032b1e5ead8215d, 0x000000030409b96b, 0x00000000303783cc,
  0x00332256780dac7f, 0x00332256781a4017, 0x00000002f4bd122b, 0x000000002f9d67db,
  0x003393f43f878703, 0x003393f43f941a9b, 0x00000002e59d5615, 0x000000002f03785a,
  0x003406d24a9b7b03, 0x003406d24aa80e9b, 0x00000002d6ab87d2, 0x000000002e69efff,
  0x00347b0475b2c3fd, 0x00347b0475bf5795, 0x00000002c7e89ebf, 0x000000002dd10abb,
  0x0034f09fc60d98a2, 0x0034f09fc61a2c3a, 0x00000002b9555620, 0x000000002d38f9e5,
  0x003567ba73180a05, 0x003567ba73249d9d, 0x00000002aaf2086b, 0x000000002ca1daa1,
  0x0035e06ba2996327, 0x0035e06ba2a5f6bf, 0x000000029cbe9ebd, 0x000000002c0bb091,
  0x00365acaee931526, 0x00365acaee9fa8be, 0x000000028eba981f, 0x000000002b7665f6,
  0x0036d6efddaca37a, 0x0036d6efddb93712, 0x0000000280e5272b, 0x000000002ae1d15b,
  0x003754f17d26a8d1, 0x003754f17d333c69, 0x00000002733d5fdb, 0x000000002a4dbf96,
  0x0037d4e641e5ffea, 0x0037d4e641f29382, 0x0000000265c26ba9, 0x0000000029ba0019,
  0x003856e43efe821c, 0x003856e43f0b15b4, 0x000000025873b8bb, 0x00000000292670eb,
  0x0038db01a2a5a8e1, 0x0038db01a2b23c79, 0x000000024b5119c9, 0x000000002893078b,
  0x0039615551038d5c, 0x00396155511020f4, 0x000000023e5acf97, 0x0000000027ffd4c3]

/-- The node `a = 7840` passes its test. -/
theorem periodNodeOk_node7840 : periodNodeOk periodBounds245 7840 = true := by
  cega

/-- The node `a = 7841` passes its test. -/
theorem periodNodeOk_node7841 : periodNodeOk periodBounds245 7841 = true := by
  cega

/-- The node `a = 7842` passes its test. -/
theorem periodNodeOk_node7842 : periodNodeOk periodBounds245 7842 = true := by
  cega

/-- The node `a = 7843` passes its test. -/
theorem periodNodeOk_node7843 : periodNodeOk periodBounds245 7843 = true := by
  cega

/-- The node `a = 7844` passes its test. -/
theorem periodNodeOk_node7844 : periodNodeOk periodBounds245 7844 = true := by
  cega

/-- The node `a = 7845` passes its test. -/
theorem periodNodeOk_node7845 : periodNodeOk periodBounds245 7845 = true := by
  cega

/-- The node `a = 7846` passes its test. -/
theorem periodNodeOk_node7846 : periodNodeOk periodBounds245 7846 = true := by
  cega

/-- The node `a = 7847` passes its test. -/
theorem periodNodeOk_node7847 : periodNodeOk periodBounds245 7847 = true := by
  cega

/-- The node `a = 7848` passes its test. -/
theorem periodNodeOk_node7848 : periodNodeOk periodBounds245 7848 = true := by
  cega

/-- The node `a = 7849` passes its test. -/
theorem periodNodeOk_node7849 : periodNodeOk periodBounds245 7849 = true := by
  cega

/-- The node `a = 7850` passes its test. -/
theorem periodNodeOk_node7850 : periodNodeOk periodBounds245 7850 = true := by
  cega

/-- The node `a = 7851` passes its test. -/
theorem periodNodeOk_node7851 : periodNodeOk periodBounds245 7851 = true := by
  cega

/-- The node `a = 7852` passes its test. -/
theorem periodNodeOk_node7852 : periodNodeOk periodBounds245 7852 = true := by
  cega

/-- The node `a = 7853` passes its test. -/
theorem periodNodeOk_node7853 : periodNodeOk periodBounds245 7853 = true := by
  cega

/-- The node `a = 7854` passes its test. -/
theorem periodNodeOk_node7854 : periodNodeOk periodBounds245 7854 = true := by
  cega

/-- The node `a = 7855` passes its test. -/
theorem periodNodeOk_node7855 : periodNodeOk periodBounds245 7855 = true := by
  cega

/-- The node `a = 7856` passes its test. -/
theorem periodNodeOk_node7856 : periodNodeOk periodBounds245 7856 = true := by
  cega

/-- The node `a = 7857` passes its test. -/
theorem periodNodeOk_node7857 : periodNodeOk periodBounds245 7857 = true := by
  cega

/-- The node `a = 7858` passes its test. -/
theorem periodNodeOk_node7858 : periodNodeOk periodBounds245 7858 = true := by
  cega

/-- The node `a = 7859` passes its test. -/
theorem periodNodeOk_node7859 : periodNodeOk periodBounds245 7859 = true := by
  cega

/-- The node `a = 7860` passes its test. -/
theorem periodNodeOk_node7860 : periodNodeOk periodBounds245 7860 = true := by
  cega

/-- The node `a = 7861` passes its test. -/
theorem periodNodeOk_node7861 : periodNodeOk periodBounds245 7861 = true := by
  cega

/-- The node `a = 7862` passes its test. -/
theorem periodNodeOk_node7862 : periodNodeOk periodBounds245 7862 = true := by
  cega

/-- The node `a = 7863` passes its test. -/
theorem periodNodeOk_node7863 : periodNodeOk periodBounds245 7863 = true := by
  cega

/-- The node `a = 7864` passes its test. -/
theorem periodNodeOk_node7864 : periodNodeOk periodBounds245 7864 = true := by
  cega

/-- The node `a = 7865` passes its test. -/
theorem periodNodeOk_node7865 : periodNodeOk periodBounds245 7865 = true := by
  cega

/-- The node `a = 7866` passes its test. -/
theorem periodNodeOk_node7866 : periodNodeOk periodBounds245 7866 = true := by
  cega

/-- The node `a = 7867` passes its test. -/
theorem periodNodeOk_node7867 : periodNodeOk periodBounds245 7867 = true := by
  cega

/-- The node `a = 7868` passes its test. -/
theorem periodNodeOk_node7868 : periodNodeOk periodBounds245 7868 = true := by
  cega

/-- The node `a = 7869` passes its test. -/
theorem periodNodeOk_node7869 : periodNodeOk periodBounds245 7869 = true := by
  cega

/-- The node `a = 7870` passes its test. -/
theorem periodNodeOk_node7870 : periodNodeOk periodBounds245 7870 = true := by
  cega

/-- The node `a = 7871` passes its test. -/
theorem periodNodeOk_node7871 : periodNodeOk periodBounds245 7871 = true := by
  cega

/-- The nodes `7840 ≤ a ≤ 7871` pass their tests. -/
theorem periodNodeOk_block245 (a : ℕ) (h₁ : 7840 ≤ a) (h₂ : a < 7872) :
    periodNodeOk periodBounds245 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7840, periodNodeOk_node7841, periodNodeOk_node7842, periodNodeOk_node7843,
    periodNodeOk_node7844, periodNodeOk_node7845, periodNodeOk_node7846, periodNodeOk_node7847,
    periodNodeOk_node7848, periodNodeOk_node7849, periodNodeOk_node7850, periodNodeOk_node7851,
    periodNodeOk_node7852, periodNodeOk_node7853, periodNodeOk_node7854, periodNodeOk_node7855,
    periodNodeOk_node7856, periodNodeOk_node7857, periodNodeOk_node7858, periodNodeOk_node7859,
    periodNodeOk_node7860, periodNodeOk_node7861, periodNodeOk_node7862, periodNodeOk_node7863,
    periodNodeOk_node7864, periodNodeOk_node7865, periodNodeOk_node7866, periodNodeOk_node7867,
    periodNodeOk_node7868, periodNodeOk_node7869, periodNodeOk_node7870, periodNodeOk_node7871]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
