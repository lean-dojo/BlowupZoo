/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes230
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 7744 to 7775 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `7744 ≤ a ≤ 7775`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `230` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds242`: the stored words of the 32 nodes.
* `periodNodeOk_node7744` to `periodNodeOk_node7775`: one node each.
* `periodNodeOk_block242`: the 32 nodes together.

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

/-- The stored words of the nodes `7744` to `7775`: four words of 64 bits a node, a node a line. -/
def periodBounds242 : List ℕ := [
  0x000da8ce05a682be, 0x000da8ce05b31656, 0x0000000c903def9a, 0x000000006101cbde,
  0x000dc6079a0f34f2, 0x000dc6079a1bc88a, 0x0000000c7a1a5d87, 0x000000006101cfdf,
  0x000de44079f61368, 0x000de4407a02a700, 0x0000000c63dc08e0, 0x0000000060fede63,
  0x000e038321f26618, 0x000e038321fef9b0, 0x0000000c4d8309a0, 0x0000000060f8de2f,
  0x000e23dad3c08849, 0x000e23dad3cd1be1, 0x0000000c370faa7f, 0x0000000060efb6bd,
  0x000e45525c7622a2, 0x000e45525c82b63a, 0x0000000c20827cad, 0x0000000060e356cf,
  0x000e67f2e980ea32, 0x000e67f2e98d7dca, 0x0000000c09dc5da0, 0x0000000060d3b98a,
  0x000e8bc32d31974a, 0x000e8bc32d3e2ae2, 0x0000000bf31e6d90, 0x0000000060c0e8e1,
  0x000eb0c702a186b3, 0x000eb0c702ae1a4b, 0x0000000bdc49f893, 0x0000000060aafcd3,
  0x000ed6ffa5e5d3d3, 0x000ed6ffa5f2676b, 0x0000000bc560570d, 0x000000006092178c,
  0x000efe6c760b6342, 0x000efe6c7617f6da, 0x0000000bae62cc0d, 0x0000000060765f4f,
  0x000f270c186d505f, 0x000f270c1879e3f7, 0x0000000b975268b5, 0x000000006057f77d,
  0x000f50ddbed8607f, 0x000f50ddbee4f417, 0x0000000b802ffaa8, 0x000000006036fa32,
  0x000f7be248d41e62, 0x000f7be248e0b1fa, 0x0000000b68fc094d, 0x00000000601373f1,
  0x000fa81cff22e93e, 0x000fa81cff2f7cd6, 0x0000000b51b6e26d, 0x000000005fed623d,
  0x000fd593be44437e, 0x000fd593be50d716, 0x0000000b3a60b39e, 0x000000005fc4b583,
  0x0010044e84cbb7ed, 0x0010044e84d84b85, 0x0000000b22f9ab15, 0x000000005f9955dd,
  0x001034567d2eee82, 0x001034567d3b821a, 0x0000000b0b821903, 0x000000005f6b29cb,
  0x001065b4b814f995, 0x001065b4b8218d2d, 0x0000000af3fa8a62, 0x000000005f3a1d55,
  0x00109870dd9afa2b, 0x00109870dda78dc3, 0x0000000adc63d779, 0x000000005f062818,
  0x0010cc901e009d98, 0x0010cc901e0d3130, 0x0000000ac4bf22e6, 0x000000005ecf50da,
  0x001102149cd3ba8a, 0x001102149ce04e22, 0x0000000aad0dc936, 0x000000005e95add3,
  0x001138fd7800904d, 0x001138fd780d23e5, 0x0000000a95514465, 0x000000005e59618e,
  0x001171476b38944f, 0x001171476b4527e7, 0x0000000a7d8b093a, 0x000000005e1a951a,
  0x0011aaedee4c0c4a, 0x0011aaedee589fe2, 0x0000000a65bc65c8, 0x000000005dd970bd,
  0x0011e5ec91444cae, 0x0011e5ec9150e046, 0x0000000a4de66842, 0x000000005d9614d8,
  0x0012224049a36f07, 0x0012224049b0029f, 0x0000000a3609d36f, 0x000000005d50947a,
  0x00125fe86574fa9f, 0x00125fe865818e37, 0x0000000a1e27234d, 0x000000005d08f2d7,
  0x00129ee6eb78cb0c, 0x00129ee6eb855ea4, 0x0000000a063ea0fa, 0x000000005cbf242c,
  0x0012df404fe835a3, 0x0012df404ff4c93b, 0x00000009ee5081ad, 0x000000005c7311f7,
  0x001320fa8baf74bd, 0x001320fa8bbc0855, 0x00000009d65d0a4d, 0x000000005c24a18c,
  0x0013641bc755a3fc, 0x0013641bc7623794, 0x00000009be64b00d, 0x000000005bd3bbb4]

/-- The node `a = 7744` passes its test. -/
theorem periodNodeOk_node7744 : periodNodeOk periodBounds242 7744 = true := by
  cega

/-- The node `a = 7745` passes its test. -/
theorem periodNodeOk_node7745 : periodNodeOk periodBounds242 7745 = true := by
  cega

/-- The node `a = 7746` passes its test. -/
theorem periodNodeOk_node7746 : periodNodeOk periodBounds242 7746 = true := by
  cega

/-- The node `a = 7747` passes its test. -/
theorem periodNodeOk_node7747 : periodNodeOk periodBounds242 7747 = true := by
  cega

/-- The node `a = 7748` passes its test. -/
theorem periodNodeOk_node7748 : periodNodeOk periodBounds242 7748 = true := by
  cega

/-- The node `a = 7749` passes its test. -/
theorem periodNodeOk_node7749 : periodNodeOk periodBounds242 7749 = true := by
  cega

/-- The node `a = 7750` passes its test. -/
theorem periodNodeOk_node7750 : periodNodeOk periodBounds242 7750 = true := by
  cega

/-- The node `a = 7751` passes its test. -/
theorem periodNodeOk_node7751 : periodNodeOk periodBounds242 7751 = true := by
  cega

/-- The node `a = 7752` passes its test. -/
theorem periodNodeOk_node7752 : periodNodeOk periodBounds242 7752 = true := by
  cega

/-- The node `a = 7753` passes its test. -/
theorem periodNodeOk_node7753 : periodNodeOk periodBounds242 7753 = true := by
  cega

/-- The node `a = 7754` passes its test. -/
theorem periodNodeOk_node7754 : periodNodeOk periodBounds242 7754 = true := by
  cega

/-- The node `a = 7755` passes its test. -/
theorem periodNodeOk_node7755 : periodNodeOk periodBounds242 7755 = true := by
  cega

/-- The node `a = 7756` passes its test. -/
theorem periodNodeOk_node7756 : periodNodeOk periodBounds242 7756 = true := by
  cega

/-- The node `a = 7757` passes its test. -/
theorem periodNodeOk_node7757 : periodNodeOk periodBounds242 7757 = true := by
  cega

/-- The node `a = 7758` passes its test. -/
theorem periodNodeOk_node7758 : periodNodeOk periodBounds242 7758 = true := by
  cega

/-- The node `a = 7759` passes its test. -/
theorem periodNodeOk_node7759 : periodNodeOk periodBounds242 7759 = true := by
  cega

/-- The node `a = 7760` passes its test. -/
theorem periodNodeOk_node7760 : periodNodeOk periodBounds242 7760 = true := by
  cega

/-- The node `a = 7761` passes its test. -/
theorem periodNodeOk_node7761 : periodNodeOk periodBounds242 7761 = true := by
  cega

/-- The node `a = 7762` passes its test. -/
theorem periodNodeOk_node7762 : periodNodeOk periodBounds242 7762 = true := by
  cega

/-- The node `a = 7763` passes its test. -/
theorem periodNodeOk_node7763 : periodNodeOk periodBounds242 7763 = true := by
  cega

/-- The node `a = 7764` passes its test. -/
theorem periodNodeOk_node7764 : periodNodeOk periodBounds242 7764 = true := by
  cega

/-- The node `a = 7765` passes its test. -/
theorem periodNodeOk_node7765 : periodNodeOk periodBounds242 7765 = true := by
  cega

/-- The node `a = 7766` passes its test. -/
theorem periodNodeOk_node7766 : periodNodeOk periodBounds242 7766 = true := by
  cega

/-- The node `a = 7767` passes its test. -/
theorem periodNodeOk_node7767 : periodNodeOk periodBounds242 7767 = true := by
  cega

/-- The node `a = 7768` passes its test. -/
theorem periodNodeOk_node7768 : periodNodeOk periodBounds242 7768 = true := by
  cega

/-- The node `a = 7769` passes its test. -/
theorem periodNodeOk_node7769 : periodNodeOk periodBounds242 7769 = true := by
  cega

/-- The node `a = 7770` passes its test. -/
theorem periodNodeOk_node7770 : periodNodeOk periodBounds242 7770 = true := by
  cega

/-- The node `a = 7771` passes its test. -/
theorem periodNodeOk_node7771 : periodNodeOk periodBounds242 7771 = true := by
  cega

/-- The node `a = 7772` passes its test. -/
theorem periodNodeOk_node7772 : periodNodeOk periodBounds242 7772 = true := by
  cega

/-- The node `a = 7773` passes its test. -/
theorem periodNodeOk_node7773 : periodNodeOk periodBounds242 7773 = true := by
  cega

/-- The node `a = 7774` passes its test. -/
theorem periodNodeOk_node7774 : periodNodeOk periodBounds242 7774 = true := by
  cega

/-- The node `a = 7775` passes its test. -/
theorem periodNodeOk_node7775 : periodNodeOk periodBounds242 7775 = true := by
  cega

/-- The nodes `7744 ≤ a ≤ 7775` pass their tests. -/
theorem periodNodeOk_block242 (a : ℕ) (h₁ : 7744 ≤ a) (h₂ : a < 7776) :
    periodNodeOk periodBounds242 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node7744, periodNodeOk_node7745, periodNodeOk_node7746, periodNodeOk_node7747,
    periodNodeOk_node7748, periodNodeOk_node7749, periodNodeOk_node7750, periodNodeOk_node7751,
    periodNodeOk_node7752, periodNodeOk_node7753, periodNodeOk_node7754, periodNodeOk_node7755,
    periodNodeOk_node7756, periodNodeOk_node7757, periodNodeOk_node7758, periodNodeOk_node7759,
    periodNodeOk_node7760, periodNodeOk_node7761, periodNodeOk_node7762, periodNodeOk_node7763,
    periodNodeOk_node7764, periodNodeOk_node7765, periodNodeOk_node7766, periodNodeOk_node7767,
    periodNodeOk_node7768, periodNodeOk_node7769, periodNodeOk_node7770, periodNodeOk_node7771,
    periodNodeOk_node7772, periodNodeOk_node7773, periodNodeOk_node7774, periodNodeOk_node7775]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
