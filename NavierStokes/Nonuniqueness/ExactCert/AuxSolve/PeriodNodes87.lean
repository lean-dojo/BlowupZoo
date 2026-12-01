/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes75
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 2784 to 2815 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `2784 ≤ a ≤ 2815`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `75` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds87`: the stored words of the 32 nodes.
* `periodNodeOk_node2784` to `periodNodeOk_node2815`: one node each.
* `periodNodeOk_block87`: the 32 nodes together.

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

/-- The stored words of the nodes `2784` to `2815`: four words of 64 bits a node, a node a line. -/
def periodBounds87 : List ℕ := [
  0x000067e08277bfff, 0x000067e082845397, 0x000000131dccec8c, 0x000000000046e8f7,
  0x0000694efa047c8a, 0x0000694efa111022, 0x0000001397233cba, 0x000000000047336a,
  0x00006ac2a8fe6ea7, 0x00006ac2a90b023f, 0x0000001413cb73df, 0x00000000004780de,
  0x00006c3bda24f822, 0x00006c3bda318bba, 0x0000001493df05bb, 0x000000000047d14d,
  0x00006dbae4d00557, 0x00006dbae4dc98ef, 0x000000151778633a, 0x00000000004824ac,
  0x00006f402094fc1b, 0x00006f4020a18fb3, 0x000000159eb2f87c, 0x0000000000487af5,
  0x000070cbd7c936a3, 0x000070cbd7d5ca3b, 0x0000001629ab23b0, 0x000000000048d42c,
  0x0000725e3b97cd19, 0x0000725e3ba460b1, 0x00000016b87e2845, 0x000000000049306a,
  0x000073f75c20165e, 0x000073f75c2ca9f6, 0x000000174b4a2310, 0x0000000000498fdd,
  0x00007597264ad303, 0x000075972657669b, 0x00000017e22e03d1, 0x000000000049f2c7,
  0x0000773d67ddaeef, 0x0000773d67ea4287, 0x000000187d498fad, 0x00000000004a597a,
  0x000078e9d90c5863, 0x000078e9d918ebfb, 0x000000191cbd6e27, 0x00000000004ac44c,
  0x00007a9c29a0e3d8, 0x00007a9c29ad7770, 0x00000019c0ab4019, 0x00000000004b338f,
  0x00007c540f122c91, 0x00007c540f1ec029, 0x0000001a6935bdde, 0x00000000004ba78a,
  0x00007e1150aad584, 0x00007e1150b7691c, 0x0000001b1680d873, 0x00000000004c206c,
  0x00007fd3cf4d1c03, 0x00007fd3cf59af9b, 0x0000001bc8b1d882, 0x00000000004c9e50,
  0x0000819b8752a494, 0x0000819b875f382c, 0x0000001c7fef76d4, 0x00000000004d2141,
  0x000083688c4fdfbb, 0x000083688c5c7353, 0x0000001d3c61eb0b, 0x00000000004da93b,
  0x0000853affd82824, 0x0000853affe4bbbc, 0x0000001dfe32efbf, 0x00000000004e363f,
  0x000087130576256a, 0x000087130582b902, 0x0000001ec58dbd7f, 0x00000000004ec85a,
  0x000088f0b6a54c92, 0x000088f0b6b1e02a, 0x0000001f929f006f, 0x00000000004f5fae,
  0x00008ad41993c618, 0x00008ad419a059b0, 0x000000206594cd96, 0x00000000004ffc7c,
  0x00008cbd1cd10c9d, 0x00008cbd1cdda035, 0x000000213e9e9d41, 0x0000000000509f21,
  0x00008eab98f0e721, 0x00008eab98fd7ab9, 0x000000221ded4f0a, 0x0000000000514814,
  0x0000909f57d1bc8f, 0x0000909f57de5027, 0x0000002303b33a05, 0x000000000051f7d8,
  0x000092981feba598, 0x000092981ff83930, 0x00000023f024494a, 0x000000000052aef2,
  0x00009495c11bf2f3, 0x00009495c128868b, 0x00000024e3762247, 0x0000000000536dda,
  0x000096981ffe6e2c, 0x00009698200b01c4, 0x00000025dde0503d, 0x00000000005434f0,
  0x0000989f3d2b8279, 0x0000989f3d381611, 0x00000026df9c6f43, 0x0000000000550479,
  0x00009aab3694982c, 0x00009aab36a12bc4, 0x00000027e8e6511c, 0x000000000055dc9f,
  0x00009cbc4286117a, 0x00009cbc4292a513, 0x00000028f9fc17b6, 0x000000000056bd7c,
  0x00009ed2a54655b4, 0x00009ed2a552e94c, 0x0000002a131e438b, 0x000000000057a724]

/-- The node `a = 2784` passes its test. -/
theorem periodNodeOk_node2784 : periodNodeOk periodBounds87 2784 = true := by
  cega

/-- The node `a = 2785` passes its test. -/
theorem periodNodeOk_node2785 : periodNodeOk periodBounds87 2785 = true := by
  cega

/-- The node `a = 2786` passes its test. -/
theorem periodNodeOk_node2786 : periodNodeOk periodBounds87 2786 = true := by
  cega

/-- The node `a = 2787` passes its test. -/
theorem periodNodeOk_node2787 : periodNodeOk periodBounds87 2787 = true := by
  cega

/-- The node `a = 2788` passes its test. -/
theorem periodNodeOk_node2788 : periodNodeOk periodBounds87 2788 = true := by
  cega

/-- The node `a = 2789` passes its test. -/
theorem periodNodeOk_node2789 : periodNodeOk periodBounds87 2789 = true := by
  cega

/-- The node `a = 2790` passes its test. -/
theorem periodNodeOk_node2790 : periodNodeOk periodBounds87 2790 = true := by
  cega

/-- The node `a = 2791` passes its test. -/
theorem periodNodeOk_node2791 : periodNodeOk periodBounds87 2791 = true := by
  cega

/-- The node `a = 2792` passes its test. -/
theorem periodNodeOk_node2792 : periodNodeOk periodBounds87 2792 = true := by
  cega

/-- The node `a = 2793` passes its test. -/
theorem periodNodeOk_node2793 : periodNodeOk periodBounds87 2793 = true := by
  cega

/-- The node `a = 2794` passes its test. -/
theorem periodNodeOk_node2794 : periodNodeOk periodBounds87 2794 = true := by
  cega

/-- The node `a = 2795` passes its test. -/
theorem periodNodeOk_node2795 : periodNodeOk periodBounds87 2795 = true := by
  cega

/-- The node `a = 2796` passes its test. -/
theorem periodNodeOk_node2796 : periodNodeOk periodBounds87 2796 = true := by
  cega

/-- The node `a = 2797` passes its test. -/
theorem periodNodeOk_node2797 : periodNodeOk periodBounds87 2797 = true := by
  cega

/-- The node `a = 2798` passes its test. -/
theorem periodNodeOk_node2798 : periodNodeOk periodBounds87 2798 = true := by
  cega

/-- The node `a = 2799` passes its test. -/
theorem periodNodeOk_node2799 : periodNodeOk periodBounds87 2799 = true := by
  cega

/-- The node `a = 2800` passes its test. -/
theorem periodNodeOk_node2800 : periodNodeOk periodBounds87 2800 = true := by
  cega

/-- The node `a = 2801` passes its test. -/
theorem periodNodeOk_node2801 : periodNodeOk periodBounds87 2801 = true := by
  cega

/-- The node `a = 2802` passes its test. -/
theorem periodNodeOk_node2802 : periodNodeOk periodBounds87 2802 = true := by
  cega

/-- The node `a = 2803` passes its test. -/
theorem periodNodeOk_node2803 : periodNodeOk periodBounds87 2803 = true := by
  cega

/-- The node `a = 2804` passes its test. -/
theorem periodNodeOk_node2804 : periodNodeOk periodBounds87 2804 = true := by
  cega

/-- The node `a = 2805` passes its test. -/
theorem periodNodeOk_node2805 : periodNodeOk periodBounds87 2805 = true := by
  cega

/-- The node `a = 2806` passes its test. -/
theorem periodNodeOk_node2806 : periodNodeOk periodBounds87 2806 = true := by
  cega

/-- The node `a = 2807` passes its test. -/
theorem periodNodeOk_node2807 : periodNodeOk periodBounds87 2807 = true := by
  cega

/-- The node `a = 2808` passes its test. -/
theorem periodNodeOk_node2808 : periodNodeOk periodBounds87 2808 = true := by
  cega

/-- The node `a = 2809` passes its test. -/
theorem periodNodeOk_node2809 : periodNodeOk periodBounds87 2809 = true := by
  cega

/-- The node `a = 2810` passes its test. -/
theorem periodNodeOk_node2810 : periodNodeOk periodBounds87 2810 = true := by
  cega

/-- The node `a = 2811` passes its test. -/
theorem periodNodeOk_node2811 : periodNodeOk periodBounds87 2811 = true := by
  cega

/-- The node `a = 2812` passes its test. -/
theorem periodNodeOk_node2812 : periodNodeOk periodBounds87 2812 = true := by
  cega

/-- The node `a = 2813` passes its test. -/
theorem periodNodeOk_node2813 : periodNodeOk periodBounds87 2813 = true := by
  cega

/-- The node `a = 2814` passes its test. -/
theorem periodNodeOk_node2814 : periodNodeOk periodBounds87 2814 = true := by
  cega

/-- The node `a = 2815` passes its test. -/
theorem periodNodeOk_node2815 : periodNodeOk periodBounds87 2815 = true := by
  cega

/-- The nodes `2784 ≤ a ≤ 2815` pass their tests. -/
theorem periodNodeOk_block87 (a : ℕ) (h₁ : 2784 ≤ a) (h₂ : a < 2816) :
    periodNodeOk periodBounds87 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node2784, periodNodeOk_node2785, periodNodeOk_node2786, periodNodeOk_node2787,
    periodNodeOk_node2788, periodNodeOk_node2789, periodNodeOk_node2790, periodNodeOk_node2791,
    periodNodeOk_node2792, periodNodeOk_node2793, periodNodeOk_node2794, periodNodeOk_node2795,
    periodNodeOk_node2796, periodNodeOk_node2797, periodNodeOk_node2798, periodNodeOk_node2799,
    periodNodeOk_node2800, periodNodeOk_node2801, periodNodeOk_node2802, periodNodeOk_node2803,
    periodNodeOk_node2804, periodNodeOk_node2805, periodNodeOk_node2806, periodNodeOk_node2807,
    periodNodeOk_node2808, periodNodeOk_node2809, periodNodeOk_node2810, periodNodeOk_node2811,
    periodNodeOk_node2812, periodNodeOk_node2813, periodNodeOk_node2814, periodNodeOk_node2815]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
