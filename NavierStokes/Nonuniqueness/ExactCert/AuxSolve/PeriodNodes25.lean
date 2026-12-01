/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes13
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 800 to 831 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `800 ≤ a ≤ 831`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `13` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds25`: the stored words of the 32 nodes.
* `periodNodeOk_node800` to `periodNodeOk_node831`: one node each.
* `periodNodeOk_block25`: the 32 nodes together.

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

/-- The stored words of the nodes `800` to `831`: four words of 64 bits a node, a node a line. -/
def periodBounds25 : List ℕ := [
  0x00037599eb4e138c, 0x00037599eb5aa724, 0x0002931c261c44ca, 0x00000dc194a59177,
  0x00038c5df8be0ef3, 0x00038c5df8caa28b, 0x0002b2d9a40acb6f, 0x00000e1bddf552d9,
  0x0003a2e74e683fa4, 0x0003a2e74e74d33c, 0x0002d42a57ce0e0f, 0x00000e7b7fa586c8,
  0x0003b92a225366ad, 0x0003b92a225ffa45, 0x0002f7200cf809ac, 0x00000ee0dc34c10a,
  0x0003cf1abc34e777, 0x0003cf1abc417b10, 0x00031bcd1a6f9d7b, 0x00000f4c5b0d56e6,
  0x0003e4ad485e7afb, 0x0003e4ad486b0e93, 0x0003424460dff1f9, 0x00000fbe689d6a53,
  0x0003f9d5a4564e27, 0x0003f9d5a462e1bf, 0x00036a99486e9605, 0x00001037766d0b6c,
  0x00040e8732ba6fa9, 0x00040e8732c70341, 0x000394dfbda3937a, 0x000010b7fb3219eb,
  0x000422b4c2bc511a, 0x000422b4c2c8e4b2, 0x0003c12c2d6da3d3, 0x0000114072e18bab,
  0x0004365093610f6e, 0x00043650936da306, 0x0003ef93802c1ac5, 0x000011d15ebdc2c8,
  0x0004494c74adc25b, 0x0004494c74ba55f3, 0x0004202b13a7fcae, 0x0000126b4561ad7b,
  0x00045b9a024dcaee, 0x00045b9a025a5e86, 0x00045308b3e5e06c, 0x0000130eb2c88008,
  0x00046d2aed8a75cb, 0x00046d2aed970963, 0x0004884292ba7937, 0x000013bc3851f1ad,
  0x00047df148e4b642, 0x00047df148f149da, 0x0004bfef3e0bbd6f, 0x000014746cc2fae7,
  0x00048ddfc7258584, 0x00048ddfc732191c, 0x0004fa2594a86501, 0x00001537ec432069,
  0x00049ce9e276d301, 0x00049ce9e2836699, 0x000536fcb99ecf5f, 0x0000160758565862,
  0x0004ab03e57d461b, 0x0004ab03e589d9b3, 0x0005768c05fb4913, 0x000016e357d38dd3,
  0x0004b822d74387f3, 0x0004b822d7501b8b, 0x0005b8eaf8d44a9b, 0x000017cc96d7b32e,
  0x0004c43c517cb73d, 0x0004c43c51894ad5, 0x0005fe312589eccb, 0x000018c3c6b53e5d,
  0x0004cf464da4076b, 0x0004cf464db09b03, 0x00064676201ccabd, 0x000019c99ddfd3c0,
  0x0004d936f7a202ff, 0x0004d936f7ae9697, 0x000691d167802e3c, 0x00001aded7d3d9af,
  0x0004e2049368d78a, 0x0004e20493756b22, 0x0006e05a4dcbecfe, 0x00001c0434f9afb3,
  0x0004e9a57eb2bdf8, 0x0004e9a57ebf5190, 0x00073227de33e4a6, 0x00001d3a7a8455d5,
  0x0004f01051b11204, 0x0004f01051bda59c, 0x00078750c0ad859b, 0x00001e82724b6fee,
  0x0004f53c1a74cf37, 0x0004f53c1a8162cf, 0x0007dfeb1b2f347f, 0x00001fdceaa0ba05,
  0x0004f920a8baf3dd, 0x0004f920a8c78775, 0x00083c0c70793b72, 0x0000214ab6212e54,
  0x0004fbb6dbf13364, 0x0004fbb6dbfdc6fc, 0x00089bc97c5c3ff9, 0x000022ccab824430,
  0x0004fcf8e49cb526, 0x0004fcf8e4a948be, 0x0008ff360d757263, 0x00002463a55bc96c,
  0x0004fce26cfcf98e, 0x0004fce26d098d26, 0x00096664dc5cc73e, 0x0000261081eee22d,
  0x0004fb70a23a45e3, 0x0004fb70a246d97b, 0x0009d16760458600, 0x000027d422eab557,
  0x0004f8a21e699125, 0x0004f8a21e7624bd, 0x000a404da1158bdd, 0x000029af6d2f38e5,
  0x0004f476ba90287b, 0x0004f476ba9cbc13, 0x000ab32606fc206c, 0x00002ba3488e7959]

/-- The node `a = 800` passes its test. -/
theorem periodNodeOk_node800 : periodNodeOk periodBounds25 800 = true := by
  cega

/-- The node `a = 801` passes its test. -/
theorem periodNodeOk_node801 : periodNodeOk periodBounds25 801 = true := by
  cega

/-- The node `a = 802` passes its test. -/
theorem periodNodeOk_node802 : periodNodeOk periodBounds25 802 = true := by
  cega

/-- The node `a = 803` passes its test. -/
theorem periodNodeOk_node803 : periodNodeOk periodBounds25 803 = true := by
  cega

/-- The node `a = 804` passes its test. -/
theorem periodNodeOk_node804 : periodNodeOk periodBounds25 804 = true := by
  cega

/-- The node `a = 805` passes its test. -/
theorem periodNodeOk_node805 : periodNodeOk periodBounds25 805 = true := by
  cega

/-- The node `a = 806` passes its test. -/
theorem periodNodeOk_node806 : periodNodeOk periodBounds25 806 = true := by
  cega

/-- The node `a = 807` passes its test. -/
theorem periodNodeOk_node807 : periodNodeOk periodBounds25 807 = true := by
  cega

/-- The node `a = 808` passes its test. -/
theorem periodNodeOk_node808 : periodNodeOk periodBounds25 808 = true := by
  cega

/-- The node `a = 809` passes its test. -/
theorem periodNodeOk_node809 : periodNodeOk periodBounds25 809 = true := by
  cega

/-- The node `a = 810` passes its test. -/
theorem periodNodeOk_node810 : periodNodeOk periodBounds25 810 = true := by
  cega

/-- The node `a = 811` passes its test. -/
theorem periodNodeOk_node811 : periodNodeOk periodBounds25 811 = true := by
  cega

/-- The node `a = 812` passes its test. -/
theorem periodNodeOk_node812 : periodNodeOk periodBounds25 812 = true := by
  cega

/-- The node `a = 813` passes its test. -/
theorem periodNodeOk_node813 : periodNodeOk periodBounds25 813 = true := by
  cega

/-- The node `a = 814` passes its test. -/
theorem periodNodeOk_node814 : periodNodeOk periodBounds25 814 = true := by
  cega

/-- The node `a = 815` passes its test. -/
theorem periodNodeOk_node815 : periodNodeOk periodBounds25 815 = true := by
  cega

/-- The node `a = 816` passes its test. -/
theorem periodNodeOk_node816 : periodNodeOk periodBounds25 816 = true := by
  cega

/-- The node `a = 817` passes its test. -/
theorem periodNodeOk_node817 : periodNodeOk periodBounds25 817 = true := by
  cega

/-- The node `a = 818` passes its test. -/
theorem periodNodeOk_node818 : periodNodeOk periodBounds25 818 = true := by
  cega

/-- The node `a = 819` passes its test. -/
theorem periodNodeOk_node819 : periodNodeOk periodBounds25 819 = true := by
  cega

/-- The node `a = 820` passes its test. -/
theorem periodNodeOk_node820 : periodNodeOk periodBounds25 820 = true := by
  cega

/-- The node `a = 821` passes its test. -/
theorem periodNodeOk_node821 : periodNodeOk periodBounds25 821 = true := by
  cega

/-- The node `a = 822` passes its test. -/
theorem periodNodeOk_node822 : periodNodeOk periodBounds25 822 = true := by
  cega

/-- The node `a = 823` passes its test. -/
theorem periodNodeOk_node823 : periodNodeOk periodBounds25 823 = true := by
  cega

/-- The node `a = 824` passes its test. -/
theorem periodNodeOk_node824 : periodNodeOk periodBounds25 824 = true := by
  cega

/-- The node `a = 825` passes its test. -/
theorem periodNodeOk_node825 : periodNodeOk periodBounds25 825 = true := by
  cega

/-- The node `a = 826` passes its test. -/
theorem periodNodeOk_node826 : periodNodeOk periodBounds25 826 = true := by
  cega

/-- The node `a = 827` passes its test. -/
theorem periodNodeOk_node827 : periodNodeOk periodBounds25 827 = true := by
  cega

/-- The node `a = 828` passes its test. -/
theorem periodNodeOk_node828 : periodNodeOk periodBounds25 828 = true := by
  cega

/-- The node `a = 829` passes its test. -/
theorem periodNodeOk_node829 : periodNodeOk periodBounds25 829 = true := by
  cega

/-- The node `a = 830` passes its test. -/
theorem periodNodeOk_node830 : periodNodeOk periodBounds25 830 = true := by
  cega

/-- The node `a = 831` passes its test. -/
theorem periodNodeOk_node831 : periodNodeOk periodBounds25 831 = true := by
  cega

/-- The nodes `800 ≤ a ≤ 831` pass their tests. -/
theorem periodNodeOk_block25 (a : ℕ) (h₁ : 800 ≤ a) (h₂ : a < 832) :
    periodNodeOk periodBounds25 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node800, periodNodeOk_node801, periodNodeOk_node802, periodNodeOk_node803,
    periodNodeOk_node804, periodNodeOk_node805, periodNodeOk_node806, periodNodeOk_node807,
    periodNodeOk_node808, periodNodeOk_node809, periodNodeOk_node810, periodNodeOk_node811,
    periodNodeOk_node812, periodNodeOk_node813, periodNodeOk_node814, periodNodeOk_node815,
    periodNodeOk_node816, periodNodeOk_node817, periodNodeOk_node818, periodNodeOk_node819,
    periodNodeOk_node820, periodNodeOk_node821, periodNodeOk_node822, periodNodeOk_node823,
    periodNodeOk_node824, periodNodeOk_node825, periodNodeOk_node826, periodNodeOk_node827,
    periodNodeOk_node828, periodNodeOk_node829, periodNodeOk_node830, periodNodeOk_node831]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
