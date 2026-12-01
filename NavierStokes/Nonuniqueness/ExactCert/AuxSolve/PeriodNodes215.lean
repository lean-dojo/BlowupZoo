/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes203
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 6880 to 6911 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `6880 ≤ a ≤ 6911`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `203` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds215`: the stored words of the 32 nodes.
* `periodNodeOk_node6880` to `periodNodeOk_node6911`: one node each.
* `periodNodeOk_block215`: the 32 nodes together.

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

/-- The stored words of the nodes `6880` to `6911`: four words of 64 bits a node, a node a line. -/
def periodBounds215 : List ℕ := [
  0x0001216df4d5c8e7, 0x0001216df4e25c7f, 0x000000a9657dac17, 0x0000000000ec1c87,
  0x000125248e311fd5, 0x000125248e3db36d, 0x000000aea6c930b4, 0x0000000000f3a412,
  0x000128e7ac1a4fb6, 0x000128e7ac26e34e, 0x000000b4164636ff, 0x0000000000fb8739,
  0x00012cb7c5bb31fa, 0x00012cb7c5c7c592, 0x000000b9b5b4c240, 0x000000000103c9da,
  0x000130956a4ef3ef, 0x000130956a5b8787, 0x000000bf86e7deaa, 0x00000000010c6fd7,
  0x000134812d88b2ec, 0x000134812d954684, 0x000000c58bc6608c, 0x0000000001157d4c,
  0x0001387b92e054d2, 0x0001387b92ece86a, 0x000000cbc64b9f93, 0x00000000011ef6cb,
  0x00013c84fc5b70f8, 0x00013c84fc680490, 0x000000d238883806, 0x000000000128e18c,
  0x0001409da0b12206, 0x0001409da0bdb59e, 0x000000d8e4a2dd7c, 0x000000000133438d,
  0x000144c58b143d80, 0x000144c58b20d119, 0x000000dfccd949ce, 0x00000000013e239b,
  0x000148fca4d5bfc8, 0x000148fca4e25360, 0x000000e6f3815000, 0x000000000149893e,
  0x00014d42c6e4e9f5, 0x00014d42c6f17d8d, 0x000000ee5b0a1616, 0x0000000001557c94,
  0x00015197cf6d0bed, 0x00015197cf799f85, 0x000000f605fd738d, 0x0000000001620617,
  0x000155fbb6d7f798, 0x000155fbb6e48b30, 0x000000fdf7016d70, 0x00000000016f2e66,
  0x00015a6e9f8b0c0d, 0x00015a6e9f979fa5, 0x0000010630d9c5d7, 0x00000000017cfe1d,
  0x00015ef0dccde550, 0x00015ef0dcda78e8, 0x0000010eb669940b, 0x00000000018b7dc2,
  0x00016382ef334286, 0x00016382ef3fd61e, 0x000001178ab4dc36, 0x00000000019ab5d0,
  0x00016825772c20fa, 0x000168257738b492, 0x00000120b0e221e1, 0x0000000001aaaee8,
  0x00016cd9209ecd67, 0x00016cd920ab60ff, 0x0000012a2c3bf610, 0x0000000001bb7213,
  0x0001719e8bf1880d, 0x0001719e8bfe1ba5, 0x00000134003287d8, 0x0000000001cd0914,
  0x00017676399688e2, 0x0001767639a31c7a, 0x0000013e305d4316, 0x0000000001df7eb6,
  0x00017b607ca8fad3, 0x00017b607cb58e6c, 0x00000148c07c8bcd, 0x0000000001f2df0c,
  0x0001805d77a9a1ff, 0x0001805d77b63597, 0x00000153b47ba471, 0x000000000207378b,
  0x0001856d2438439d, 0x0001856d2444d735, 0x0000015f1072ca97, 0x00000000021c9707,
  0x00018a8f643d20ec, 0x00018a8f6449b484, 0x0000016ad8a99043, 0x0000000002330d8c,
  0x00018fc418da1b28, 0x00018fc418e6aec0, 0x00000177119971e2, 0x00000000024aac1e,
  0x0001950b3a25458f, 0x0001950b3a31d927, 0x00000183bff0a2d2, 0x0000000002638471,
  0x00019a64ea6e3989, 0x00019a64ea7acd21, 0x00000190e8950603, 0x00000000027da8af,
  0x00019fd180b88091, 0x00019fd180c51429, 0x0000019e90a7465e, 0x0000000002992b54,
  0x0001a55187f99550, 0x0001a551880628e8, 0x000001acbd86043a, 0x0000000002b61f36,
  0x0001aae5b320057d, 0x0001aae5b32c9915, 0x000001bb74d111a4, 0x0000000002d497bd,
  0x0001b08ec86769d7, 0x0001b08ec873fd6f, 0x000001cabc6cbdf1, 0x0000000002f4a93c]

/-- The node `a = 6880` passes its test. -/
theorem periodNodeOk_node6880 : periodNodeOk periodBounds215 6880 = true := by
  cega

/-- The node `a = 6881` passes its test. -/
theorem periodNodeOk_node6881 : periodNodeOk periodBounds215 6881 = true := by
  cega

/-- The node `a = 6882` passes its test. -/
theorem periodNodeOk_node6882 : periodNodeOk periodBounds215 6882 = true := by
  cega

/-- The node `a = 6883` passes its test. -/
theorem periodNodeOk_node6883 : periodNodeOk periodBounds215 6883 = true := by
  cega

/-- The node `a = 6884` passes its test. -/
theorem periodNodeOk_node6884 : periodNodeOk periodBounds215 6884 = true := by
  cega

/-- The node `a = 6885` passes its test. -/
theorem periodNodeOk_node6885 : periodNodeOk periodBounds215 6885 = true := by
  cega

/-- The node `a = 6886` passes its test. -/
theorem periodNodeOk_node6886 : periodNodeOk periodBounds215 6886 = true := by
  cega

/-- The node `a = 6887` passes its test. -/
theorem periodNodeOk_node6887 : periodNodeOk periodBounds215 6887 = true := by
  cega

/-- The node `a = 6888` passes its test. -/
theorem periodNodeOk_node6888 : periodNodeOk periodBounds215 6888 = true := by
  cega

/-- The node `a = 6889` passes its test. -/
theorem periodNodeOk_node6889 : periodNodeOk periodBounds215 6889 = true := by
  cega

/-- The node `a = 6890` passes its test. -/
theorem periodNodeOk_node6890 : periodNodeOk periodBounds215 6890 = true := by
  cega

/-- The node `a = 6891` passes its test. -/
theorem periodNodeOk_node6891 : periodNodeOk periodBounds215 6891 = true := by
  cega

/-- The node `a = 6892` passes its test. -/
theorem periodNodeOk_node6892 : periodNodeOk periodBounds215 6892 = true := by
  cega

/-- The node `a = 6893` passes its test. -/
theorem periodNodeOk_node6893 : periodNodeOk periodBounds215 6893 = true := by
  cega

/-- The node `a = 6894` passes its test. -/
theorem periodNodeOk_node6894 : periodNodeOk periodBounds215 6894 = true := by
  cega

/-- The node `a = 6895` passes its test. -/
theorem periodNodeOk_node6895 : periodNodeOk periodBounds215 6895 = true := by
  cega

/-- The node `a = 6896` passes its test. -/
theorem periodNodeOk_node6896 : periodNodeOk periodBounds215 6896 = true := by
  cega

/-- The node `a = 6897` passes its test. -/
theorem periodNodeOk_node6897 : periodNodeOk periodBounds215 6897 = true := by
  cega

/-- The node `a = 6898` passes its test. -/
theorem periodNodeOk_node6898 : periodNodeOk periodBounds215 6898 = true := by
  cega

/-- The node `a = 6899` passes its test. -/
theorem periodNodeOk_node6899 : periodNodeOk periodBounds215 6899 = true := by
  cega

/-- The node `a = 6900` passes its test. -/
theorem periodNodeOk_node6900 : periodNodeOk periodBounds215 6900 = true := by
  cega

/-- The node `a = 6901` passes its test. -/
theorem periodNodeOk_node6901 : periodNodeOk periodBounds215 6901 = true := by
  cega

/-- The node `a = 6902` passes its test. -/
theorem periodNodeOk_node6902 : periodNodeOk periodBounds215 6902 = true := by
  cega

/-- The node `a = 6903` passes its test. -/
theorem periodNodeOk_node6903 : periodNodeOk periodBounds215 6903 = true := by
  cega

/-- The node `a = 6904` passes its test. -/
theorem periodNodeOk_node6904 : periodNodeOk periodBounds215 6904 = true := by
  cega

/-- The node `a = 6905` passes its test. -/
theorem periodNodeOk_node6905 : periodNodeOk periodBounds215 6905 = true := by
  cega

/-- The node `a = 6906` passes its test. -/
theorem periodNodeOk_node6906 : periodNodeOk periodBounds215 6906 = true := by
  cega

/-- The node `a = 6907` passes its test. -/
theorem periodNodeOk_node6907 : periodNodeOk periodBounds215 6907 = true := by
  cega

/-- The node `a = 6908` passes its test. -/
theorem periodNodeOk_node6908 : periodNodeOk periodBounds215 6908 = true := by
  cega

/-- The node `a = 6909` passes its test. -/
theorem periodNodeOk_node6909 : periodNodeOk periodBounds215 6909 = true := by
  cega

/-- The node `a = 6910` passes its test. -/
theorem periodNodeOk_node6910 : periodNodeOk periodBounds215 6910 = true := by
  cega

/-- The node `a = 6911` passes its test. -/
theorem periodNodeOk_node6911 : periodNodeOk periodBounds215 6911 = true := by
  cega

/-- The nodes `6880 ≤ a ≤ 6911` pass their tests. -/
theorem periodNodeOk_block215 (a : ℕ) (h₁ : 6880 ≤ a) (h₂ : a < 6912) :
    periodNodeOk periodBounds215 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node6880, periodNodeOk_node6881, periodNodeOk_node6882, periodNodeOk_node6883,
    periodNodeOk_node6884, periodNodeOk_node6885, periodNodeOk_node6886, periodNodeOk_node6887,
    periodNodeOk_node6888, periodNodeOk_node6889, periodNodeOk_node6890, periodNodeOk_node6891,
    periodNodeOk_node6892, periodNodeOk_node6893, periodNodeOk_node6894, periodNodeOk_node6895,
    periodNodeOk_node6896, periodNodeOk_node6897, periodNodeOk_node6898, periodNodeOk_node6899,
    periodNodeOk_node6900, periodNodeOk_node6901, periodNodeOk_node6902, periodNodeOk_node6903,
    periodNodeOk_node6904, periodNodeOk_node6905, periodNodeOk_node6906, periodNodeOk_node6907,
    periodNodeOk_node6908, periodNodeOk_node6909, periodNodeOk_node6910, periodNodeOk_node6911]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
