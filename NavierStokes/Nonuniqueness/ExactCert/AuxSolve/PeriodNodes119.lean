/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes107
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3808 to 3839 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3808 ≤ a ≤ 3839`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `107` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds119`: the stored words of the 32 nodes.
* `periodNodeOk_node3808` to `periodNodeOk_node3839`: one node each.
* `periodNodeOk_block119`: the 32 nodes together.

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

/-- The stored words of the nodes `3808` to `3839`: four words of 64 bits a node, a node a line. -/
def periodBounds119 : List ℕ := [
  0x0025f8e62d9c23b3, 0x0025f8e62da8b74b, 0x000000041fcb7886, 0x00000000442b2233,
  0x0025fcbb01599d34, 0x0025fcbb016630cc, 0x00000004101e6848, 0x00000000439489ca,
  0x002601026a2fecea, 0x002601026a3c8082, 0x00000004009c4284, 0x0000000042fd8a4c,
  0x002605c84081db2e, 0x002605c8408e6ec6, 0x00000003f142c371, 0x000000004265ff01,
  0x00260b190337d186, 0x00260b190344651e, 0x00000003e20fbd92, 0x0000000041cdc4dc,
  0x002610ffd20ab559, 0x002610ffd21748f1, 0x00000003d30184df, 0x000000004134c3fb,
  0x00261784ac1f230f, 0x00261784ac2bb6a8, 0x00000003c4173d09, 0x00000000409af6e1,
  0x00261eab5359b9fa, 0x00261eab53664d92, 0x00000003b550f9d4, 0x0000000040006da5,
  0x002626730e79a630, 0x002626730e8639c8, 0x00000003a6afaad1, 0x000000003f654c63,
  0x00262ed752884a08, 0x00262ed75294dda0, 0x000000039834d741, 0x000000003ec9c531,
  0x002637d129d584af, 0x002637d129e21847, 0x0000000389e23971, 0x000000003e2e0ef6,
  0x0026415905b4b878, 0x0026415905c14c11, 0x000000037bb94fcc, 0x000000003d925b1f,
  0x00264b689143b6a5, 0x00264b6891504a3d, 0x000000036dbafc0a, 0x000000003cf6cc6f,
  0x002655fc1c5dbac4, 0x002655fc1c6a4e5c, 0x000000035fe74576, 0x000000003c5b70f2,
  0x002661134f1a8387, 0x002661134f27171f, 0x00000003523d4b7f, 0x000000003bc04060,
  0x00266cb10243c00d, 0x00266cb1025053a5, 0x0000000344bb6b1a, 0x000000003b251f4c,
  0x002678da4cf96610, 0x002678da4d05f9a8, 0x00000003375f8e6b, 0x000000003a89e68e,
  0x0026859505ebbd08, 0x0026859505f850a0, 0x000000032a279502, 0x0000000039ee6d56,
  0x002692e613a7a807, 0x002692e613b43b9f, 0x000000031d11bdc8, 0x00000000395293bf,
  0x0026a0cfed6d17c2, 0x0026a0cfed79ab5a, 0x00000003101cfb65, 0x0000000038b64b9e,
  0x0026af519d8f018d, 0x0026af519d9b9525, 0x00000003034920d2, 0x0000000038199d70,
  0x0026be6675676149, 0x0026be667573f4e1, 0x00000002f696dc99, 0x00000000377ca85a,
  0x0026ce067a0fd15a, 0x0026ce067a1c64f2, 0x00000002ea078426, 0x0000000036df9d15,
  0x0026de276919c0dc, 0x0026de2769265474, 0x00000002dd9cbb12, 0x000000003642b4e8,
  0x0026eebe151da9de, 0x0026eebe152a3d76, 0x00000002d1580a21, 0x0000000035a626b1,
  0x0026ffbfc930c432, 0x0026ffbfc93d57ca, 0x00000002c53a7d03, 0x00000000350a1c5f,
  0x0027112363df1a0b, 0x0027112363ebada3, 0x00000002b9445c47, 0x00000000346eab24,
  0x002722e1ee5be767, 0x002722e1ee687aff, 0x00000002ad751280, 0x0000000033d3d01b,
  0x002734f696b81e59, 0x002734f696c4b1f1, 0x00000002a1cb421f, 0x0000000033397214,
  0x0027475e1b346fbd, 0x0027475e1b410355, 0x00000002964506d5, 0x00000000329f683e,
  0x00275a15d64b1db8, 0x00275a15d657b150, 0x000000028ae053f3, 0x0000000032058459,
  0x00276d1aadbe6e1b, 0x00276d1aadcb01b3, 0x000000027f9b5af9, 0x00000000316b9e3a]

/-- The node `a = 3808` passes its test. -/
theorem periodNodeOk_node3808 : periodNodeOk periodBounds119 3808 = true := by
  cega

/-- The node `a = 3809` passes its test. -/
theorem periodNodeOk_node3809 : periodNodeOk periodBounds119 3809 = true := by
  cega

/-- The node `a = 3810` passes its test. -/
theorem periodNodeOk_node3810 : periodNodeOk periodBounds119 3810 = true := by
  cega

/-- The node `a = 3811` passes its test. -/
theorem periodNodeOk_node3811 : periodNodeOk periodBounds119 3811 = true := by
  cega

/-- The node `a = 3812` passes its test. -/
theorem periodNodeOk_node3812 : periodNodeOk periodBounds119 3812 = true := by
  cega

/-- The node `a = 3813` passes its test. -/
theorem periodNodeOk_node3813 : periodNodeOk periodBounds119 3813 = true := by
  cega

/-- The node `a = 3814` passes its test. -/
theorem periodNodeOk_node3814 : periodNodeOk periodBounds119 3814 = true := by
  cega

/-- The node `a = 3815` passes its test. -/
theorem periodNodeOk_node3815 : periodNodeOk periodBounds119 3815 = true := by
  cega

/-- The node `a = 3816` passes its test. -/
theorem periodNodeOk_node3816 : periodNodeOk periodBounds119 3816 = true := by
  cega

/-- The node `a = 3817` passes its test. -/
theorem periodNodeOk_node3817 : periodNodeOk periodBounds119 3817 = true := by
  cega

/-- The node `a = 3818` passes its test. -/
theorem periodNodeOk_node3818 : periodNodeOk periodBounds119 3818 = true := by
  cega

/-- The node `a = 3819` passes its test. -/
theorem periodNodeOk_node3819 : periodNodeOk periodBounds119 3819 = true := by
  cega

/-- The node `a = 3820` passes its test. -/
theorem periodNodeOk_node3820 : periodNodeOk periodBounds119 3820 = true := by
  cega

/-- The node `a = 3821` passes its test. -/
theorem periodNodeOk_node3821 : periodNodeOk periodBounds119 3821 = true := by
  cega

/-- The node `a = 3822` passes its test. -/
theorem periodNodeOk_node3822 : periodNodeOk periodBounds119 3822 = true := by
  cega

/-- The node `a = 3823` passes its test. -/
theorem periodNodeOk_node3823 : periodNodeOk periodBounds119 3823 = true := by
  cega

/-- The node `a = 3824` passes its test. -/
theorem periodNodeOk_node3824 : periodNodeOk periodBounds119 3824 = true := by
  cega

/-- The node `a = 3825` passes its test. -/
theorem periodNodeOk_node3825 : periodNodeOk periodBounds119 3825 = true := by
  cega

/-- The node `a = 3826` passes its test. -/
theorem periodNodeOk_node3826 : periodNodeOk periodBounds119 3826 = true := by
  cega

/-- The node `a = 3827` passes its test. -/
theorem periodNodeOk_node3827 : periodNodeOk periodBounds119 3827 = true := by
  cega

/-- The node `a = 3828` passes its test. -/
theorem periodNodeOk_node3828 : periodNodeOk periodBounds119 3828 = true := by
  cega

/-- The node `a = 3829` passes its test. -/
theorem periodNodeOk_node3829 : periodNodeOk periodBounds119 3829 = true := by
  cega

/-- The node `a = 3830` passes its test. -/
theorem periodNodeOk_node3830 : periodNodeOk periodBounds119 3830 = true := by
  cega

/-- The node `a = 3831` passes its test. -/
theorem periodNodeOk_node3831 : periodNodeOk periodBounds119 3831 = true := by
  cega

/-- The node `a = 3832` passes its test. -/
theorem periodNodeOk_node3832 : periodNodeOk periodBounds119 3832 = true := by
  cega

/-- The node `a = 3833` passes its test. -/
theorem periodNodeOk_node3833 : periodNodeOk periodBounds119 3833 = true := by
  cega

/-- The node `a = 3834` passes its test. -/
theorem periodNodeOk_node3834 : periodNodeOk periodBounds119 3834 = true := by
  cega

/-- The node `a = 3835` passes its test. -/
theorem periodNodeOk_node3835 : periodNodeOk periodBounds119 3835 = true := by
  cega

/-- The node `a = 3836` passes its test. -/
theorem periodNodeOk_node3836 : periodNodeOk periodBounds119 3836 = true := by
  cega

/-- The node `a = 3837` passes its test. -/
theorem periodNodeOk_node3837 : periodNodeOk periodBounds119 3837 = true := by
  cega

/-- The node `a = 3838` passes its test. -/
theorem periodNodeOk_node3838 : periodNodeOk periodBounds119 3838 = true := by
  cega

/-- The node `a = 3839` passes its test. -/
theorem periodNodeOk_node3839 : periodNodeOk periodBounds119 3839 = true := by
  cega

/-- The nodes `3808 ≤ a ≤ 3839` pass their tests. -/
theorem periodNodeOk_block119 (a : ℕ) (h₁ : 3808 ≤ a) (h₂ : a < 3840) :
    periodNodeOk periodBounds119 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3808, periodNodeOk_node3809, periodNodeOk_node3810, periodNodeOk_node3811,
    periodNodeOk_node3812, periodNodeOk_node3813, periodNodeOk_node3814, periodNodeOk_node3815,
    periodNodeOk_node3816, periodNodeOk_node3817, periodNodeOk_node3818, periodNodeOk_node3819,
    periodNodeOk_node3820, periodNodeOk_node3821, periodNodeOk_node3822, periodNodeOk_node3823,
    periodNodeOk_node3824, periodNodeOk_node3825, periodNodeOk_node3826, periodNodeOk_node3827,
    periodNodeOk_node3828, periodNodeOk_node3829, periodNodeOk_node3830, periodNodeOk_node3831,
    periodNodeOk_node3832, periodNodeOk_node3833, periodNodeOk_node3834, periodNodeOk_node3835,
    periodNodeOk_node3836, periodNodeOk_node3837, periodNodeOk_node3838, periodNodeOk_node3839]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
