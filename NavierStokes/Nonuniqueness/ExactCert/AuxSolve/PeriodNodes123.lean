/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes111
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 3936 to 3967 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `3936 ≤ a ≤ 3967`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `111` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds123`: the stored words of the 32 nodes.
* `periodNodeOk_node3936` to `periodNodeOk_node3967`: one node each.
* `periodNodeOk_block123`: the 32 nodes together.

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

/-- The stored words of the nodes `3936` to `3967`: four words of 64 bits a node, a node a line. -/
def periodBounds123 : List ℕ := [
  0x003526b585c62436, 0x003526b585d2b7ce, 0x000000003472112d, 0x0000000006de19c9,
  0x003566705fcc8005, 0x003566705fd9139d, 0x00000000324cad7c, 0x0000000006a4622b,
  0x0035a20dbbdd77fd, 0x0035a20dbbea0b95, 0x00000000303675f7, 0x00000000066c2397,
  0x0035d92ca37cb1cb, 0x0035d92ca3894563, 0x000000002e304acd, 0x000000000635aed6,
  0x00360b62a51e9ac6, 0x00360b62a52b2e5e, 0x000000002c3a9846, 0x00000000060131c5,
  0x0036383bb39a2ade, 0x0036383bb3a6be77, 0x000000002a5537b0, 0x0000000005ceacee,
  0x00365f3c29b1a9fd, 0x00365f3c29be3d95, 0x00000000287f70a7, 0x00000000059df2e2,
  0x00367fe48a18014f, 0x00367fe48a2494e7, 0x0000000026b819ff, 0x00000000056eb165,
  0x003699b63b55ea0f, 0x003699b63b627da7, 0x0000000024fdd2e6, 0x00000000054082a0,
  0x0036ac384eab97b4, 0x0036ac384eb82b4c, 0x00000000234f47d7, 0x00000000051302f5,
  0x0036b6fb5e13198b, 0x0036b6fb5e1fad23, 0x0000000021ab7445, 0x0000000004e5e6c8,
  0x0036b99bba9391bb, 0x0036b99bbaa02553, 0x000000002011d284, 0x0000000004b90b43,
  0x0036b3c17fca3542, 0x0036b3c17fd6c8da, 0x000000001e826f40, 0x00000000048c7e03,
  0x0036a51e9f2d1f08, 0x0036a51e9f39b2a0, 0x000000001cfddc38, 0x0000000004607990,
  0x00368d6b78659bff, 0x00368d6b78722f97, 0x000000001b850583, 0x0000000004355777,
  0x00366c62f53fc5d4, 0x00366c62f54c596c, 0x000000001a18f38b, 0x00000000040b7b6d,
  0x003641bf3daa2ea9, 0x003641bf3db6c241, 0x0000000018ba8812, 0x0000000003e33c94,
  0x00360d37e8443d90, 0x00360d37e850d128, 0x00000000176a4555, 0x0000000003bcd215,
  0x0035ce822058a288, 0x0035ce8220653620, 0x0000000016282b6e, 0x000000000398472a,
  0x00358552b92d0c48, 0x00358552b9399fe0, 0x0000000014f3b2cd, 0x00000000037578be,
  0x00353161b74d2cc1, 0x00353161b759c059, 0x0000000013cbe416, 0x0000000003541cdc,
  0x0034d26e91fe00c5, 0x0034d26e920a945d, 0x0000000012af87af, 0x000000000333d254,
  0x0034684454e185ef, 0x0034684454ee1987, 0x00000000119d6274, 0x000000000314357c,
  0x0033f2bcd53abaa0, 0x0033f2bcd5474e38, 0x000000001094723a, 0x0000000002f4f5cc,
  0x003371c25a231f61, 0x003371c25a2fb2f9, 0x000000000f941cd8, 0x0000000002d5e77f,
  0x0032e54f6351d8ad, 0x0032e54f635e6c45, 0x000000000e9c4712, 0x0000000002b70cdf,
  0x00324d6ca371e501, 0x00324d6ca37e789a, 0x000000000dad4e4d, 0x00000000029894ac,
  0x0031aa2db727c39c, 0x0031aa2db7345734, 0x000000000cc7e6d0, 0x00000000027acdf0,
  0x0030fbad7dc40ee6, 0x0030fbad7dd0a27e, 0x000000000bece721, 0x00000000025e146f,
  0x0030420b1656ed03, 0x0030420b1663809b, 0x000000000b1d0d41, 0x000000000242bae4,
  0x002f7d68511d5e45, 0x002f7d685129f1dd, 0x000000000a58cb9e, 0x000000000228f86c,
  0x002eade9f21aca54, 0x002eade9f2275dec, 0x0000000009a028b9, 0x000000000210dd15]

/-- The node `a = 3936` passes its test. -/
theorem periodNodeOk_node3936 : periodNodeOk periodBounds123 3936 = true := by
  cega

/-- The node `a = 3937` passes its test. -/
theorem periodNodeOk_node3937 : periodNodeOk periodBounds123 3937 = true := by
  cega

/-- The node `a = 3938` passes its test. -/
theorem periodNodeOk_node3938 : periodNodeOk periodBounds123 3938 = true := by
  cega

/-- The node `a = 3939` passes its test. -/
theorem periodNodeOk_node3939 : periodNodeOk periodBounds123 3939 = true := by
  cega

/-- The node `a = 3940` passes its test. -/
theorem periodNodeOk_node3940 : periodNodeOk periodBounds123 3940 = true := by
  cega

/-- The node `a = 3941` passes its test. -/
theorem periodNodeOk_node3941 : periodNodeOk periodBounds123 3941 = true := by
  cega

/-- The node `a = 3942` passes its test. -/
theorem periodNodeOk_node3942 : periodNodeOk periodBounds123 3942 = true := by
  cega

/-- The node `a = 3943` passes its test. -/
theorem periodNodeOk_node3943 : periodNodeOk periodBounds123 3943 = true := by
  cega

/-- The node `a = 3944` passes its test. -/
theorem periodNodeOk_node3944 : periodNodeOk periodBounds123 3944 = true := by
  cega

/-- The node `a = 3945` passes its test. -/
theorem periodNodeOk_node3945 : periodNodeOk periodBounds123 3945 = true := by
  cega

/-- The node `a = 3946` passes its test. -/
theorem periodNodeOk_node3946 : periodNodeOk periodBounds123 3946 = true := by
  cega

/-- The node `a = 3947` passes its test. -/
theorem periodNodeOk_node3947 : periodNodeOk periodBounds123 3947 = true := by
  cega

/-- The node `a = 3948` passes its test. -/
theorem periodNodeOk_node3948 : periodNodeOk periodBounds123 3948 = true := by
  cega

/-- The node `a = 3949` passes its test. -/
theorem periodNodeOk_node3949 : periodNodeOk periodBounds123 3949 = true := by
  cega

/-- The node `a = 3950` passes its test. -/
theorem periodNodeOk_node3950 : periodNodeOk periodBounds123 3950 = true := by
  cega

/-- The node `a = 3951` passes its test. -/
theorem periodNodeOk_node3951 : periodNodeOk periodBounds123 3951 = true := by
  cega

/-- The node `a = 3952` passes its test. -/
theorem periodNodeOk_node3952 : periodNodeOk periodBounds123 3952 = true := by
  cega

/-- The node `a = 3953` passes its test. -/
theorem periodNodeOk_node3953 : periodNodeOk periodBounds123 3953 = true := by
  cega

/-- The node `a = 3954` passes its test. -/
theorem periodNodeOk_node3954 : periodNodeOk periodBounds123 3954 = true := by
  cega

/-- The node `a = 3955` passes its test. -/
theorem periodNodeOk_node3955 : periodNodeOk periodBounds123 3955 = true := by
  cega

/-- The node `a = 3956` passes its test. -/
theorem periodNodeOk_node3956 : periodNodeOk periodBounds123 3956 = true := by
  cega

/-- The node `a = 3957` passes its test. -/
theorem periodNodeOk_node3957 : periodNodeOk periodBounds123 3957 = true := by
  cega

/-- The node `a = 3958` passes its test. -/
theorem periodNodeOk_node3958 : periodNodeOk periodBounds123 3958 = true := by
  cega

/-- The node `a = 3959` passes its test. -/
theorem periodNodeOk_node3959 : periodNodeOk periodBounds123 3959 = true := by
  cega

/-- The node `a = 3960` passes its test. -/
theorem periodNodeOk_node3960 : periodNodeOk periodBounds123 3960 = true := by
  cega

/-- The node `a = 3961` passes its test. -/
theorem periodNodeOk_node3961 : periodNodeOk periodBounds123 3961 = true := by
  cega

/-- The node `a = 3962` passes its test. -/
theorem periodNodeOk_node3962 : periodNodeOk periodBounds123 3962 = true := by
  cega

/-- The node `a = 3963` passes its test. -/
theorem periodNodeOk_node3963 : periodNodeOk periodBounds123 3963 = true := by
  cega

/-- The node `a = 3964` passes its test. -/
theorem periodNodeOk_node3964 : periodNodeOk periodBounds123 3964 = true := by
  cega

/-- The node `a = 3965` passes its test. -/
theorem periodNodeOk_node3965 : periodNodeOk periodBounds123 3965 = true := by
  cega

/-- The node `a = 3966` passes its test. -/
theorem periodNodeOk_node3966 : periodNodeOk periodBounds123 3966 = true := by
  cega

/-- The node `a = 3967` passes its test. -/
theorem periodNodeOk_node3967 : periodNodeOk periodBounds123 3967 = true := by
  cega

/-- The nodes `3936 ≤ a ≤ 3967` pass their tests. -/
theorem periodNodeOk_block123 (a : ℕ) (h₁ : 3936 ≤ a) (h₂ : a < 3968) :
    periodNodeOk periodBounds123 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node3936, periodNodeOk_node3937, periodNodeOk_node3938, periodNodeOk_node3939,
    periodNodeOk_node3940, periodNodeOk_node3941, periodNodeOk_node3942, periodNodeOk_node3943,
    periodNodeOk_node3944, periodNodeOk_node3945, periodNodeOk_node3946, periodNodeOk_node3947,
    periodNodeOk_node3948, periodNodeOk_node3949, periodNodeOk_node3950, periodNodeOk_node3951,
    periodNodeOk_node3952, periodNodeOk_node3953, periodNodeOk_node3954, periodNodeOk_node3955,
    periodNodeOk_node3956, periodNodeOk_node3957, periodNodeOk_node3958, periodNodeOk_node3959,
    periodNodeOk_node3960, periodNodeOk_node3961, periodNodeOk_node3962, periodNodeOk_node3963,
    periodNodeOk_node3964, periodNodeOk_node3965, periodNodeOk_node3966, periodNodeOk_node3967]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
