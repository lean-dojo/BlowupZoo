/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes71
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2656 to 2687 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2656 ≤ a ≤ 2687`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `71` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds83`: the stored words of the 32 nodes.
* `periodNodeOk_node2656` to `periodNodeOk_node2687`: one node each.
* `periodNodeOk_block83`: the 32 nodes together.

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

/-- The stored words of the nodes `2656` to `2687`: four words of 64 bits a node, a node a line. -/
def periodBounds83 : List ℕ := [
  0x000013f7fa9e5ca1, 0x000013f7faaaf039, 0x00000001483d0552, 0x00000000003f0098,
  0x0000143709f18794, 0x0000143709fe1b2c, 0x000000014e4aec68, 0x00000000003f018c,
  0x000014770e354764, 0x000014770e41dafc, 0x000000015478b8de, 0x00000000003f0285,
  0x000014b80d161aaf, 0x000014b80d22ae47, 0x000000015ac73775, 0x00000000003f0383,
  0x000014fa03927185, 0x000014fa039f051d, 0x0000000161372f7a, 0x00000000003f048a,
  0x0000153ce71feefd, 0x0000153ce72c8295, 0x0000000167c96096, 0x00000000003f059d,
  0x00001580a881f875, 0x00001580a88e8c0d, 0x000000016e7e8351, 0x00000000003f06bd,
  0x000015c537b993f3, 0x000015c537c6278b, 0x0000000175574c38, 0x00000000003f07ed,
  0x0000160a88357481, 0x0000160a88420819, 0x000000017c54711d, 0x00000000003f092d,
  0x00001650945658ec, 0x000016509462ec85, 0x000000018376af38, 0x00000000003f0a7b,
  0x000016975f7d1995, 0x000016975f89ad2d, 0x000000018abed0f4, 0x00000000003f0bd5,
  0x000016def626f33a, 0x000016def63386d2, 0x00000001922db214, 0x00000000003f0d39,
  0x000017276c09084f, 0x000017276c159be7, 0x0000000199c44155, 0x00000000003f0ea4,
  0x00001770d88dc1eb, 0x00001770d89a5583, 0x00000001a1837f16, 0x00000000003f1015,
  0x000017bb5274188a, 0x000017bb5280ac22, 0x00000001a96c796e, 0x00000000003f118c,
  0x00001806eb84bf16, 0x00001806eb9152ae, 0x00000001b1804667, 0x00000000003f1308,
  0x00001853ad4fe504, 0x00001853ad5c789c, 0x00000001b9bffdc5, 0x00000000003f148c,
  0x000018a197afbb8f, 0x000018a197bc4f27, 0x00000001c22cb3b2, 0x00000000003f161c,
  0x000018f0a16b884e, 0x000018f0a1781be6, 0x00000001cac7758f, 0x00000000003f17bb,
  0x00001940bae11eb9, 0x00001940baedb251, 0x00000001d39149b5, 0x00000000003f196e,
  0x00001991d2282ada, 0x00001991d234be72, 0x00000001dc8b3249, 0x00000000003f1b37,
  0x000019e3d7ccab87, 0x000019e3d7d93f1f, 0x00000001e5b6329a, 0x00000000003f1d17,
  0x00001a36c317eaa1, 0x00001a36c3247e39, 0x00000001ef1355f3, 0x00000000003f1f0d,
  0x00001a8a94f2ff2e, 0x00001a8a94ff92c6, 0x00000001f8a3b66d, 0x00000000003f2117,
  0x00001adf58b8ab98, 0x00001adf58c53f30, 0x000000020268824a, 0x00000000003f2333,
  0x00001b3522bec7b3, 0x00001b3522cb5b4b, 0x000000020c62fea9, 0x00000000003f255c,
  0x00001b8c0ce052f8, 0x00001b8c0cece690, 0x0000000216948707, 0x00000000003f278f,
  0x00001be431c3e58f, 0x00001be431d07927, 0x0000000220fe8998, 0x00000000003f29cc,
  0x00001c3da7e49e70, 0x00001c3da7f13208, 0x000000022ba2814c, 0x00000000003f2c13,
  0x00001c987d750a24, 0x00001c987d819dbc, 0x000000023681eeda, 0x00000000003f2e66,
  0x00001cf4b607a510, 0x00001cf4b61438a8, 0x00000002419e5261, 0x00000000003f30ca,
  0x00001d524a88a619, 0x00001d524a9539b1, 0x000000024cf92717, 0x00000000003f3343]

/-- The node `a = 2656` passes its test. -/
theorem periodNodeOk_node2656 : periodNodeOk periodBounds83 2656 = true := by
  cega

/-- The node `a = 2657` passes its test. -/
theorem periodNodeOk_node2657 : periodNodeOk periodBounds83 2657 = true := by
  cega

/-- The node `a = 2658` passes its test. -/
theorem periodNodeOk_node2658 : periodNodeOk periodBounds83 2658 = true := by
  cega

/-- The node `a = 2659` passes its test. -/
theorem periodNodeOk_node2659 : periodNodeOk periodBounds83 2659 = true := by
  cega

/-- The node `a = 2660` passes its test. -/
theorem periodNodeOk_node2660 : periodNodeOk periodBounds83 2660 = true := by
  cega

/-- The node `a = 2661` passes its test. -/
theorem periodNodeOk_node2661 : periodNodeOk periodBounds83 2661 = true := by
  cega

/-- The node `a = 2662` passes its test. -/
theorem periodNodeOk_node2662 : periodNodeOk periodBounds83 2662 = true := by
  cega

/-- The node `a = 2663` passes its test. -/
theorem periodNodeOk_node2663 : periodNodeOk periodBounds83 2663 = true := by
  cega

/-- The node `a = 2664` passes its test. -/
theorem periodNodeOk_node2664 : periodNodeOk periodBounds83 2664 = true := by
  cega

/-- The node `a = 2665` passes its test. -/
theorem periodNodeOk_node2665 : periodNodeOk periodBounds83 2665 = true := by
  cega

/-- The node `a = 2666` passes its test. -/
theorem periodNodeOk_node2666 : periodNodeOk periodBounds83 2666 = true := by
  cega

/-- The node `a = 2667` passes its test. -/
theorem periodNodeOk_node2667 : periodNodeOk periodBounds83 2667 = true := by
  cega

/-- The node `a = 2668` passes its test. -/
theorem periodNodeOk_node2668 : periodNodeOk periodBounds83 2668 = true := by
  cega

/-- The node `a = 2669` passes its test. -/
theorem periodNodeOk_node2669 : periodNodeOk periodBounds83 2669 = true := by
  cega

/-- The node `a = 2670` passes its test. -/
theorem periodNodeOk_node2670 : periodNodeOk periodBounds83 2670 = true := by
  cega

/-- The node `a = 2671` passes its test. -/
theorem periodNodeOk_node2671 : periodNodeOk periodBounds83 2671 = true := by
  cega

/-- The node `a = 2672` passes its test. -/
theorem periodNodeOk_node2672 : periodNodeOk periodBounds83 2672 = true := by
  cega

/-- The node `a = 2673` passes its test. -/
theorem periodNodeOk_node2673 : periodNodeOk periodBounds83 2673 = true := by
  cega

/-- The node `a = 2674` passes its test. -/
theorem periodNodeOk_node2674 : periodNodeOk periodBounds83 2674 = true := by
  cega

/-- The node `a = 2675` passes its test. -/
theorem periodNodeOk_node2675 : periodNodeOk periodBounds83 2675 = true := by
  cega

/-- The node `a = 2676` passes its test. -/
theorem periodNodeOk_node2676 : periodNodeOk periodBounds83 2676 = true := by
  cega

/-- The node `a = 2677` passes its test. -/
theorem periodNodeOk_node2677 : periodNodeOk periodBounds83 2677 = true := by
  cega

/-- The node `a = 2678` passes its test. -/
theorem periodNodeOk_node2678 : periodNodeOk periodBounds83 2678 = true := by
  cega

/-- The node `a = 2679` passes its test. -/
theorem periodNodeOk_node2679 : periodNodeOk periodBounds83 2679 = true := by
  cega

/-- The node `a = 2680` passes its test. -/
theorem periodNodeOk_node2680 : periodNodeOk periodBounds83 2680 = true := by
  cega

/-- The node `a = 2681` passes its test. -/
theorem periodNodeOk_node2681 : periodNodeOk periodBounds83 2681 = true := by
  cega

/-- The node `a = 2682` passes its test. -/
theorem periodNodeOk_node2682 : periodNodeOk periodBounds83 2682 = true := by
  cega

/-- The node `a = 2683` passes its test. -/
theorem periodNodeOk_node2683 : periodNodeOk periodBounds83 2683 = true := by
  cega

/-- The node `a = 2684` passes its test. -/
theorem periodNodeOk_node2684 : periodNodeOk periodBounds83 2684 = true := by
  cega

/-- The node `a = 2685` passes its test. -/
theorem periodNodeOk_node2685 : periodNodeOk periodBounds83 2685 = true := by
  cega

/-- The node `a = 2686` passes its test. -/
theorem periodNodeOk_node2686 : periodNodeOk periodBounds83 2686 = true := by
  cega

/-- The node `a = 2687` passes its test. -/
theorem periodNodeOk_node2687 : periodNodeOk periodBounds83 2687 = true := by
  cega

/-- The nodes `2656 ≤ a ≤ 2687` pass their tests. -/
theorem periodNodeOk_block83 (a : ℕ) (h₁ : 2656 ≤ a) (h₂ : a < 2688) :
    periodNodeOk periodBounds83 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2656, periodNodeOk_node2657, periodNodeOk_node2658, periodNodeOk_node2659,
    periodNodeOk_node2660, periodNodeOk_node2661, periodNodeOk_node2662, periodNodeOk_node2663,
    periodNodeOk_node2664, periodNodeOk_node2665, periodNodeOk_node2666, periodNodeOk_node2667,
    periodNodeOk_node2668, periodNodeOk_node2669, periodNodeOk_node2670, periodNodeOk_node2671,
    periodNodeOk_node2672, periodNodeOk_node2673, periodNodeOk_node2674, periodNodeOk_node2675,
    periodNodeOk_node2676, periodNodeOk_node2677, periodNodeOk_node2678, periodNodeOk_node2679,
    periodNodeOk_node2680, periodNodeOk_node2681, periodNodeOk_node2682, periodNodeOk_node2683,
    periodNodeOk_node2684, periodNodeOk_node2685, periodNodeOk_node2686, periodNodeOk_node2687]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
