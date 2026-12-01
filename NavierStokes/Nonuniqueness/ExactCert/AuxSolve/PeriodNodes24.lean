/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes12
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 768 to 799 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `768 ≤ a ≤ 799`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `12` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds24`: the stored words of the 32 nodes.
* `periodNodeOk_node768` to `periodNodeOk_node799`: one node each.
* `periodNodeOk_block24`: the 32 nodes together.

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

/-- The stored words of the nodes `768` to `799`: four words of 64 bits a node, a node a line. -/
def periodBounds24 : List ℕ := [
  0x0000fb44b44b275a, 0x0000fb44b457baf2, 0x0000a4218730dfda, 0x000007be8644a5f1,
  0x000108d179d86e66, 0x000108d179e501fe, 0x0000aa83e9ace7d9, 0x000007debf7ec73c,
  0x000116dc4d125076, 0x000116dc4d1ee40e, 0x0000b1392cb9d637, 0x000007ff45844d23,
  0x000125651a2e072c, 0x000125651a3a9ac4, 0x0000b845db07c0b1, 0x000008201ee98401,
  0x0001346b7293ed39, 0x0001346b72a080d1, 0x0000bfaebb8cc6fa, 0x0000084153548d4f,
  0x000143eeacfddefe, 0x000143eead0a7296, 0x0000c778d42a587b, 0x00000862eb93d1b4,
  0x000153ee02f7df5e, 0x000153ee030472f6, 0x0000cfa96c6676e0, 0x00000884f1b5589c,
  0x00016468a3e15ba1, 0x00016468a3edef39, 0x0000d846103967c3, 0x000008a7711f0b27,
  0x0001755db7a4169a, 0x0001755db7b0aa32, 0x0000e15492eff5fb, 0x000008ca76a7eb1e,
  0x000186cc4ee62955, 0x000186cc4ef2bced, 0x0000eadb1221e1c0, 0x000008ee10b246cb,
  0x000198b342b9faf1, 0x000198b342c68e89, 0x0000f4dff8bb7fdd, 0x000009124f46ef0d,
  0x0001ab1109bb60aa, 0x0001ab1109c7f442, 0x0000ff6a0218e5c6, 0x0000093744316ed0,
  0x0001bde38b3639b0, 0x0001bde38b42cd48, 0x00010a803d307498, 0x0000095d031d3ac8,
  0x0001d127f9bce5db, 0x0001d127f9c97973, 0x0001162a0fca3376, 0x00000983a1b3c859,
  0x0001e4dabd450d55, 0x0001e4dabd51a0ed, 0x0001226f39c13d6d, 0x000009ab37bb7443,
  0x0001f8f771b568cd, 0x0001f8f771c1fc65, 0x00012f57d84c8e49, 0x000009d3df371ec7,
  0x00020d78fa6c41f4, 0x00020d78fa78d58c, 0x00013cec694ca8e7, 0x000009fdb48663fa,
  0x00022259a698ed04, 0x00022259a6a5809c, 0x00014b35ce9bce91, 0x00000a28d6865ba7,
  0x000237935e53e19c, 0x000237935e607534, 0x00015a3d515eaa44, 0x00000a5566b2d2e1,
  0x00024d1fce2164ac, 0x00024d1fce2df844, 0x00016a0ca5534a0f, 0x00000a838947f85f,
  0x000262f88696f046, 0x000262f886a383de, 0x00017aadec1bebfd, 0x00000ab36564795a,
  0x00027917084e9476, 0x00027917085b280e, 0x00018c2bb882797e, 0x00000ae5252c0d64,
  0x00028f74b8b38bd0, 0x00028f74b8c01f68, 0x00019e9111b096fb, 0x00000b18f5ea6b47,
  0x0002a60ac1873bd6, 0x0002a60ac193cf6e, 0x0001b1e97657047b, 0x00000b4f083697ca,
  0x0002bcd1e2097754, 0x0002bcd1e2160aec, 0x0001c640dfbdd131, 0x00000b87901672dc,
  0x0002d3c23c420323, 0x0002d3c23c4e96bb, 0x0001dba3c4b5bbd8, 0x00000bc2c5225a7a,
  0x0002ead32a2b0cd6, 0x0002ead32a37a06e, 0x0001f21f1c6224cf, 0x00000c00e2a8af8d,
  0x000301fb251b6e3c, 0x000301fb252801d4, 0x000209c060d24d7e, 0x00000c4227d102a2,
  0x0003192fc6116603, 0x0003192fc61df99b, 0x000222959160483a, 0x00000c86d7beae06,
  0x00033065e02c76c6, 0x00033065e0390a5e, 0x00023cad34cbe49b, 0x00000ccf39b2a925,
  0x00034791b0e3d4a3, 0x00034791b0f0683b, 0x000258165b07e8bf, 0x00000d1b992c6bb1,
  0x00035ea71c9bfd68, 0x00035ea71ca89100, 0x000274e09eafd9a8, 0x00000d6c4609c446]

/-- The node `a = 768` passes its test. -/
theorem periodNodeOk_node768 : periodNodeOk periodBounds24 768 = true := by
  cega

/-- The node `a = 769` passes its test. -/
theorem periodNodeOk_node769 : periodNodeOk periodBounds24 769 = true := by
  cega

/-- The node `a = 770` passes its test. -/
theorem periodNodeOk_node770 : periodNodeOk periodBounds24 770 = true := by
  cega

/-- The node `a = 771` passes its test. -/
theorem periodNodeOk_node771 : periodNodeOk periodBounds24 771 = true := by
  cega

/-- The node `a = 772` passes its test. -/
theorem periodNodeOk_node772 : periodNodeOk periodBounds24 772 = true := by
  cega

/-- The node `a = 773` passes its test. -/
theorem periodNodeOk_node773 : periodNodeOk periodBounds24 773 = true := by
  cega

/-- The node `a = 774` passes its test. -/
theorem periodNodeOk_node774 : periodNodeOk periodBounds24 774 = true := by
  cega

/-- The node `a = 775` passes its test. -/
theorem periodNodeOk_node775 : periodNodeOk periodBounds24 775 = true := by
  cega

/-- The node `a = 776` passes its test. -/
theorem periodNodeOk_node776 : periodNodeOk periodBounds24 776 = true := by
  cega

/-- The node `a = 777` passes its test. -/
theorem periodNodeOk_node777 : periodNodeOk periodBounds24 777 = true := by
  cega

/-- The node `a = 778` passes its test. -/
theorem periodNodeOk_node778 : periodNodeOk periodBounds24 778 = true := by
  cega

/-- The node `a = 779` passes its test. -/
theorem periodNodeOk_node779 : periodNodeOk periodBounds24 779 = true := by
  cega

/-- The node `a = 780` passes its test. -/
theorem periodNodeOk_node780 : periodNodeOk periodBounds24 780 = true := by
  cega

/-- The node `a = 781` passes its test. -/
theorem periodNodeOk_node781 : periodNodeOk periodBounds24 781 = true := by
  cega

/-- The node `a = 782` passes its test. -/
theorem periodNodeOk_node782 : periodNodeOk periodBounds24 782 = true := by
  cega

/-- The node `a = 783` passes its test. -/
theorem periodNodeOk_node783 : periodNodeOk periodBounds24 783 = true := by
  cega

/-- The node `a = 784` passes its test. -/
theorem periodNodeOk_node784 : periodNodeOk periodBounds24 784 = true := by
  cega

/-- The node `a = 785` passes its test. -/
theorem periodNodeOk_node785 : periodNodeOk periodBounds24 785 = true := by
  cega

/-- The node `a = 786` passes its test. -/
theorem periodNodeOk_node786 : periodNodeOk periodBounds24 786 = true := by
  cega

/-- The node `a = 787` passes its test. -/
theorem periodNodeOk_node787 : periodNodeOk periodBounds24 787 = true := by
  cega

/-- The node `a = 788` passes its test. -/
theorem periodNodeOk_node788 : periodNodeOk periodBounds24 788 = true := by
  cega

/-- The node `a = 789` passes its test. -/
theorem periodNodeOk_node789 : periodNodeOk periodBounds24 789 = true := by
  cega

/-- The node `a = 790` passes its test. -/
theorem periodNodeOk_node790 : periodNodeOk periodBounds24 790 = true := by
  cega

/-- The node `a = 791` passes its test. -/
theorem periodNodeOk_node791 : periodNodeOk periodBounds24 791 = true := by
  cega

/-- The node `a = 792` passes its test. -/
theorem periodNodeOk_node792 : periodNodeOk periodBounds24 792 = true := by
  cega

/-- The node `a = 793` passes its test. -/
theorem periodNodeOk_node793 : periodNodeOk periodBounds24 793 = true := by
  cega

/-- The node `a = 794` passes its test. -/
theorem periodNodeOk_node794 : periodNodeOk periodBounds24 794 = true := by
  cega

/-- The node `a = 795` passes its test. -/
theorem periodNodeOk_node795 : periodNodeOk periodBounds24 795 = true := by
  cega

/-- The node `a = 796` passes its test. -/
theorem periodNodeOk_node796 : periodNodeOk periodBounds24 796 = true := by
  cega

/-- The node `a = 797` passes its test. -/
theorem periodNodeOk_node797 : periodNodeOk periodBounds24 797 = true := by
  cega

/-- The node `a = 798` passes its test. -/
theorem periodNodeOk_node798 : periodNodeOk periodBounds24 798 = true := by
  cega

/-- The node `a = 799` passes its test. -/
theorem periodNodeOk_node799 : periodNodeOk periodBounds24 799 = true := by
  cega

/-- The nodes `768 ≤ a ≤ 799` pass their tests. -/
theorem periodNodeOk_block24 (a : ℕ) (h₁ : 768 ≤ a) (h₂ : a < 800) :
    periodNodeOk periodBounds24 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node768, periodNodeOk_node769, periodNodeOk_node770, periodNodeOk_node771,
    periodNodeOk_node772, periodNodeOk_node773, periodNodeOk_node774, periodNodeOk_node775,
    periodNodeOk_node776, periodNodeOk_node777, periodNodeOk_node778, periodNodeOk_node779,
    periodNodeOk_node780, periodNodeOk_node781, periodNodeOk_node782, periodNodeOk_node783,
    periodNodeOk_node784, periodNodeOk_node785, periodNodeOk_node786, periodNodeOk_node787,
    periodNodeOk_node788, periodNodeOk_node789, periodNodeOk_node790, periodNodeOk_node791,
    periodNodeOk_node792, periodNodeOk_node793, periodNodeOk_node794, periodNodeOk_node795,
    periodNodeOk_node796, periodNodeOk_node797, periodNodeOk_node798, periodNodeOk_node799]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
