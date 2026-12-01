/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes226
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7616 to 7647 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7616 ≤ a ≤ 7647`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `226` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds238`: the stored words of the 32 nodes.
* `periodNodeOk_node7616` to `periodNodeOk_node7647`: one node each.
* `periodNodeOk_block238`: the 32 nodes together.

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

/-- The stored words of the nodes `7616` to `7647`: four words of 64 bits a node, a node a line. -/
def periodBounds238 : List ℕ := [
  0x00052b2ad521f9f4, 0x00052b2ad52e8d8c, 0x000000182977f677, 0x00000000230408e0,
  0x0005376171fc92ee, 0x0005376172092686, 0x00000017eeebba39, 0x0000000022d12d0a,
  0x000543ef55b2fa88, 0x000543ef55bf8e20, 0x00000017b6285a18, 0x0000000022ab3ea5,
  0x000550d4d85e0d47, 0x000550d4d86aa0df, 0x000000177f20a9c7, 0x000000002291d579,
  0x00055e1204c14b56, 0x00055e1204cddeee, 0x0000001749c7620b, 0x0000000022849264,
  0x00056ba684a415c6, 0x00056ba684b0a95e, 0x00000017160f0829, 0x0000000022831b14,
  0x000579919d1672f6, 0x000579919d23068e, 0x00000016e3e9f1fb, 0x00000000228d1541,
  0x000587d23cce5d4b, 0x000587d23cdaf0e3, 0x00000016b34a6511, 0x0000000022a2226d,
  0x0005966719fb7f3f, 0x000596671a0812d7, 0x000000168422c951, 0x0000000022c1dd23,
  0x0005a54ed8980941, 0x0005a54ed8a49cd9, 0x000000165665e3bd, 0x0000000022ebd83c,
  0x0005b4882fb6b472, 0x0005b4882fc3480a, 0x000000162a070c3a, 0x00000000231fa058,
  0x0005c4120451fc94, 0x0005c412045e902c, 0x00000015fefa52c2, 0x00000000235cbf37,
  0x0005d3eb7297b625, 0x0005d3eb72a449bd, 0x00000015d5348be4, 0x0000000023a2c039,
  0x0005e413c2da54f5, 0x0005e413c2e6e88d, 0x00000015acab4228, 0x0000000023f13505,
  0x0005f48a4c31ba97, 0x0005f48a4c3e4e2f, 0x0000001585548f7e, 0x000000002447b953,
  0x0006054e4b647658, 0x0006054e4b7109f0, 0x000000155f26e71d, 0x0000000024a5f4f8,
  0x0006165eb8067fd5, 0x0006165eb813136e, 0x000000153a18db4e, 0x00000000250b9bc1,
  0x000627ba2305a345, 0x000627ba231236dd, 0x000000151620eb51, 0x0000000025786b26,
  0x0006395ea884ccf3, 0x0006395ea891608b, 0x00000014f33563a6, 0x0000000025ec2641,
  0x00064b49face7222, 0x00064b49fadb05ba, 0x00000014d14c56f7, 0x0000000026669106,
  0x00065d7985f20736, 0x00065d7985fe9acf, 0x00000014b05bb06a, 0x0000000026e76ba9,
  0x00066feaa4cca115, 0x00066feaa4d934ad, 0x0000001490595ae0, 0x00000000276e6f4c,
  0x0006829adabfc799, 0x0006829adacc5b31, 0x00000014713b741b, 0x0000000027fb4c98,
  0x0006958802f562cf, 0x000695880301f667, 0x0000001452f88080, 0x00000000288dac9b,
  0x0006a8b067a5b51b, 0x0006a8b067b248b3, 0x0000001435879427, 0x00000000292533b0,
  0x0006bc12b912dd3e, 0x0006bc12b91f70d6, 0x0000001418e06872, 0x0000000029c185d8,
  0x0006cfade37ce97e, 0x0006cfade3897d16, 0x00000013fcfb59b4, 0x000000002a624b93,
  0x0006e380cb5816e3, 0x0006e380cb64aa7b, 0x00000013e1d14d7c, 0x000000002b07361d,
  0x0006f789fdb9cf7e, 0x0006f789fdc66316, 0x00000013c75b873d, 0x000000002bb00225,
  0x00070bc766cb7f49, 0x00070bc766d812e1, 0x00000013ad93747c, 0x000000002c5c7860,
  0x000720362027f107, 0x000720362034849f, 0x0000001394727b85, 0x000000002d0c6bd2,
  0x000734d264fd263d, 0x000734d26509b9d5, 0x000000137bf1d6d1, 0x000000002dbfb621]

/-- The node `a = 7616` passes its test. -/
theorem periodNodeOk_node7616 : periodNodeOk periodBounds238 7616 = true := by
  cega

/-- The node `a = 7617` passes its test. -/
theorem periodNodeOk_node7617 : periodNodeOk periodBounds238 7617 = true := by
  cega

/-- The node `a = 7618` passes its test. -/
theorem periodNodeOk_node7618 : periodNodeOk periodBounds238 7618 = true := by
  cega

/-- The node `a = 7619` passes its test. -/
theorem periodNodeOk_node7619 : periodNodeOk periodBounds238 7619 = true := by
  cega

/-- The node `a = 7620` passes its test. -/
theorem periodNodeOk_node7620 : periodNodeOk periodBounds238 7620 = true := by
  cega

/-- The node `a = 7621` passes its test. -/
theorem periodNodeOk_node7621 : periodNodeOk periodBounds238 7621 = true := by
  cega

/-- The node `a = 7622` passes its test. -/
theorem periodNodeOk_node7622 : periodNodeOk periodBounds238 7622 = true := by
  cega

/-- The node `a = 7623` passes its test. -/
theorem periodNodeOk_node7623 : periodNodeOk periodBounds238 7623 = true := by
  cega

/-- The node `a = 7624` passes its test. -/
theorem periodNodeOk_node7624 : periodNodeOk periodBounds238 7624 = true := by
  cega

/-- The node `a = 7625` passes its test. -/
theorem periodNodeOk_node7625 : periodNodeOk periodBounds238 7625 = true := by
  cega

/-- The node `a = 7626` passes its test. -/
theorem periodNodeOk_node7626 : periodNodeOk periodBounds238 7626 = true := by
  cega

/-- The node `a = 7627` passes its test. -/
theorem periodNodeOk_node7627 : periodNodeOk periodBounds238 7627 = true := by
  cega

/-- The node `a = 7628` passes its test. -/
theorem periodNodeOk_node7628 : periodNodeOk periodBounds238 7628 = true := by
  cega

/-- The node `a = 7629` passes its test. -/
theorem periodNodeOk_node7629 : periodNodeOk periodBounds238 7629 = true := by
  cega

/-- The node `a = 7630` passes its test. -/
theorem periodNodeOk_node7630 : periodNodeOk periodBounds238 7630 = true := by
  cega

/-- The node `a = 7631` passes its test. -/
theorem periodNodeOk_node7631 : periodNodeOk periodBounds238 7631 = true := by
  cega

/-- The node `a = 7632` passes its test. -/
theorem periodNodeOk_node7632 : periodNodeOk periodBounds238 7632 = true := by
  cega

/-- The node `a = 7633` passes its test. -/
theorem periodNodeOk_node7633 : periodNodeOk periodBounds238 7633 = true := by
  cega

/-- The node `a = 7634` passes its test. -/
theorem periodNodeOk_node7634 : periodNodeOk periodBounds238 7634 = true := by
  cega

/-- The node `a = 7635` passes its test. -/
theorem periodNodeOk_node7635 : periodNodeOk periodBounds238 7635 = true := by
  cega

/-- The node `a = 7636` passes its test. -/
theorem periodNodeOk_node7636 : periodNodeOk periodBounds238 7636 = true := by
  cega

/-- The node `a = 7637` passes its test. -/
theorem periodNodeOk_node7637 : periodNodeOk periodBounds238 7637 = true := by
  cega

/-- The node `a = 7638` passes its test. -/
theorem periodNodeOk_node7638 : periodNodeOk periodBounds238 7638 = true := by
  cega

/-- The node `a = 7639` passes its test. -/
theorem periodNodeOk_node7639 : periodNodeOk periodBounds238 7639 = true := by
  cega

/-- The node `a = 7640` passes its test. -/
theorem periodNodeOk_node7640 : periodNodeOk periodBounds238 7640 = true := by
  cega

/-- The node `a = 7641` passes its test. -/
theorem periodNodeOk_node7641 : periodNodeOk periodBounds238 7641 = true := by
  cega

/-- The node `a = 7642` passes its test. -/
theorem periodNodeOk_node7642 : periodNodeOk periodBounds238 7642 = true := by
  cega

/-- The node `a = 7643` passes its test. -/
theorem periodNodeOk_node7643 : periodNodeOk periodBounds238 7643 = true := by
  cega

/-- The node `a = 7644` passes its test. -/
theorem periodNodeOk_node7644 : periodNodeOk periodBounds238 7644 = true := by
  cega

/-- The node `a = 7645` passes its test. -/
theorem periodNodeOk_node7645 : periodNodeOk periodBounds238 7645 = true := by
  cega

/-- The node `a = 7646` passes its test. -/
theorem periodNodeOk_node7646 : periodNodeOk periodBounds238 7646 = true := by
  cega

/-- The node `a = 7647` passes its test. -/
theorem periodNodeOk_node7647 : periodNodeOk periodBounds238 7647 = true := by
  cega

/-- The nodes `7616 ≤ a ≤ 7647` pass their tests. -/
theorem periodNodeOk_block238 (a : ℕ) (h₁ : 7616 ≤ a) (h₂ : a < 7648) :
    periodNodeOk periodBounds238 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7616, periodNodeOk_node7617, periodNodeOk_node7618, periodNodeOk_node7619,
    periodNodeOk_node7620, periodNodeOk_node7621, periodNodeOk_node7622, periodNodeOk_node7623,
    periodNodeOk_node7624, periodNodeOk_node7625, periodNodeOk_node7626, periodNodeOk_node7627,
    periodNodeOk_node7628, periodNodeOk_node7629, periodNodeOk_node7630, periodNodeOk_node7631,
    periodNodeOk_node7632, periodNodeOk_node7633, periodNodeOk_node7634, periodNodeOk_node7635,
    periodNodeOk_node7636, periodNodeOk_node7637, periodNodeOk_node7638, periodNodeOk_node7639,
    periodNodeOk_node7640, periodNodeOk_node7641, periodNodeOk_node7642, periodNodeOk_node7643,
    periodNodeOk_node7644, periodNodeOk_node7645, periodNodeOk_node7646, periodNodeOk_node7647]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
