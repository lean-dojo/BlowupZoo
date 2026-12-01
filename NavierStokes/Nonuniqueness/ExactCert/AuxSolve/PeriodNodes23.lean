/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes11
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 736 to 767 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `736 ≤ a ≤ 767`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `11` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds23`: the stored words of the 32 nodes.
* `periodNodeOk_node736` to `periodNodeOk_node767`: one node each.
* `periodNodeOk_block23`: the 32 nodes together.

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

/-- The stored words of the nodes `736` to `767`: four words of 64 bits a node, a node a line. -/
def periodBounds23 : List ℕ := [
  0x00001d9bd4cad131, 0x00001d9bd4d764c9, 0x00003c3024ee05f0, 0x00000435f3844415,
  0x0000200449b5249e, 0x0000200449c1b836, 0x00003dc36b65cccc, 0x0000044de5f9d17f,
  0x0000229cd88c2ead, 0x0000229cd898c245, 0x00003f65ba39b7b5, 0x000004662f1cdeea,
  0x00002567ff1d36f9, 0x00002567ff29ca91, 0x00004117da0b7fa8, 0x0000047ecdb2c5d1,
  0x000028684b6bbf30, 0x000028684b7852c8, 0x000042da9f61195a, 0x00000497c0668b10,
  0x00002ba04ec25c2d, 0x00002ba04eceefc5, 0x000044aeeb55ce89, 0x000004b105c9e2f9,
  0x00002f1293915172, 0x00002f12939de50a, 0x00004695ac544075, 0x000004ca9c5693e2,
  0x000032c1988f0048, 0x000032c1989b93e0, 0x0000488fded9908f, 0x000004e482703ce3,
  0x000036afd2821678, 0x000036afd28eaa10, 0x00004a9e8e4205f7, 0x000004feb66680e4,
  0x00003adfb4a03340, 0x00003adfb4acc6d8, 0x00004cc2d59fa76a, 0x0000051936779239,
  0x00003f53bdc7e62f, 0x00003f53bdd479c7, 0x00004efde09b62d9, 0x0000053400d31949,
  0x0000440e87767367, 0x0000440e878306ff, 0x00005150ec617630, 0x0000054f139d71da,
  0x00004912d29741e1, 0x00004912d2a3d579, 0x000053bd4899d904, 0x0000056a6cf33e53,
  0x00004e638e73c737, 0x00004e638e805acf, 0x00005644586d616c, 0x000005860aed55a0,
  0x00005403d729fdf3, 0x00005403d736918b, 0x000058e7939847bb, 0x000005a1eba5164f,
  0x000059f6eae96420, 0x000059f6eaf5f7b8, 0x00005ba8878a897a, 0x000005be0d392e43,
  0x000060401759757b, 0x0000604017660913, 0x00005e88d89682ea, 0x000005da6dd2e95d,
  0x000066e2a2734448, 0x000066e2a27fd7e0, 0x0000618a432df06c, 0x000005f70bac1964,
  0x00006de1b34e24d5, 0x00006de1b35ab86d, 0x000064ae9d2d6f49, 0x00000613e515a704,
  0x000075403f9bd4dd, 0x000075403fa86875, 0x000067f7d7368fdf, 0x00000630f87ed6dd,
  0x00007d0101be7aa0, 0x00007d0101cb0e38, 0x00006b67fe189dc0, 0x0000064e447d482a,
  0x0000852679a27e46, 0x0000852679af11de, 0x00006f013c486a95, 0x0000066bc7d5ad61,
  0x00008db2f828a000, 0x00008db2f8353398, 0x000072c5db679e77, 0x0000068981853bd4,
  0x000096a8b26bcac6, 0x000096a8b2785e5e, 0x000076b845dc4754, 0x000006a770cbcea2,
  0x0000a009d81bf9cf, 0x0000a009d8288d67, 0x00007adb08798bb6, 0x000006c59536bb1a,
  0x0000a9d8a70f640b, 0x0000a9d8a71bf7a3, 0x00007f30d43a78f2, 0x000006e3eeac58d6,
  0x0000b4177669d19a, 0x0000b41776766532, 0x000083bc800fdaeb, 0x000007027d7844f7,
  0x0000bec8b55b1c72, 0x0000bec8b567b00a, 0x000088810ac1e288, 0x0000072142586ccb,
  0x0000c9eedc272260, 0x0000c9eedc33b5f8, 0x00008d819ce61cc1, 0x000007403e8aef4f,
  0x0000d58c514cb6bd, 0x0000d58c51594a55, 0x000092c18ae9e9bb, 0x0000075f73dce5ae,
  0x0000e1a3477752af, 0x0000e1a34783e647, 0x0000984457315258, 0x0000077ee4ba20b4,
  0x0000ee359ac33557, 0x0000ee359acfc8ef, 0x00009e0db449dc6b, 0x0000079e943de482]

/-- The node `a = 736` passes its test. -/
theorem periodNodeOk_node736 : periodNodeOk periodBounds23 736 = true := by
  cega

/-- The node `a = 737` passes its test. -/
theorem periodNodeOk_node737 : periodNodeOk periodBounds23 737 = true := by
  cega

/-- The node `a = 738` passes its test. -/
theorem periodNodeOk_node738 : periodNodeOk periodBounds23 738 = true := by
  cega

/-- The node `a = 739` passes its test. -/
theorem periodNodeOk_node739 : periodNodeOk periodBounds23 739 = true := by
  cega

/-- The node `a = 740` passes its test. -/
theorem periodNodeOk_node740 : periodNodeOk periodBounds23 740 = true := by
  cega

/-- The node `a = 741` passes its test. -/
theorem periodNodeOk_node741 : periodNodeOk periodBounds23 741 = true := by
  cega

/-- The node `a = 742` passes its test. -/
theorem periodNodeOk_node742 : periodNodeOk periodBounds23 742 = true := by
  cega

/-- The node `a = 743` passes its test. -/
theorem periodNodeOk_node743 : periodNodeOk periodBounds23 743 = true := by
  cega

/-- The node `a = 744` passes its test. -/
theorem periodNodeOk_node744 : periodNodeOk periodBounds23 744 = true := by
  cega

/-- The node `a = 745` passes its test. -/
theorem periodNodeOk_node745 : periodNodeOk periodBounds23 745 = true := by
  cega

/-- The node `a = 746` passes its test. -/
theorem periodNodeOk_node746 : periodNodeOk periodBounds23 746 = true := by
  cega

/-- The node `a = 747` passes its test. -/
theorem periodNodeOk_node747 : periodNodeOk periodBounds23 747 = true := by
  cega

/-- The node `a = 748` passes its test. -/
theorem periodNodeOk_node748 : periodNodeOk periodBounds23 748 = true := by
  cega

/-- The node `a = 749` passes its test. -/
theorem periodNodeOk_node749 : periodNodeOk periodBounds23 749 = true := by
  cega

/-- The node `a = 750` passes its test. -/
theorem periodNodeOk_node750 : periodNodeOk periodBounds23 750 = true := by
  cega

/-- The node `a = 751` passes its test. -/
theorem periodNodeOk_node751 : periodNodeOk periodBounds23 751 = true := by
  cega

/-- The node `a = 752` passes its test. -/
theorem periodNodeOk_node752 : periodNodeOk periodBounds23 752 = true := by
  cega

/-- The node `a = 753` passes its test. -/
theorem periodNodeOk_node753 : periodNodeOk periodBounds23 753 = true := by
  cega

/-- The node `a = 754` passes its test. -/
theorem periodNodeOk_node754 : periodNodeOk periodBounds23 754 = true := by
  cega

/-- The node `a = 755` passes its test. -/
theorem periodNodeOk_node755 : periodNodeOk periodBounds23 755 = true := by
  cega

/-- The node `a = 756` passes its test. -/
theorem periodNodeOk_node756 : periodNodeOk periodBounds23 756 = true := by
  cega

/-- The node `a = 757` passes its test. -/
theorem periodNodeOk_node757 : periodNodeOk periodBounds23 757 = true := by
  cega

/-- The node `a = 758` passes its test. -/
theorem periodNodeOk_node758 : periodNodeOk periodBounds23 758 = true := by
  cega

/-- The node `a = 759` passes its test. -/
theorem periodNodeOk_node759 : periodNodeOk periodBounds23 759 = true := by
  cega

/-- The node `a = 760` passes its test. -/
theorem periodNodeOk_node760 : periodNodeOk periodBounds23 760 = true := by
  cega

/-- The node `a = 761` passes its test. -/
theorem periodNodeOk_node761 : periodNodeOk periodBounds23 761 = true := by
  cega

/-- The node `a = 762` passes its test. -/
theorem periodNodeOk_node762 : periodNodeOk periodBounds23 762 = true := by
  cega

/-- The node `a = 763` passes its test. -/
theorem periodNodeOk_node763 : periodNodeOk periodBounds23 763 = true := by
  cega

/-- The node `a = 764` passes its test. -/
theorem periodNodeOk_node764 : periodNodeOk periodBounds23 764 = true := by
  cega

/-- The node `a = 765` passes its test. -/
theorem periodNodeOk_node765 : periodNodeOk periodBounds23 765 = true := by
  cega

/-- The node `a = 766` passes its test. -/
theorem periodNodeOk_node766 : periodNodeOk periodBounds23 766 = true := by
  cega

/-- The node `a = 767` passes its test. -/
theorem periodNodeOk_node767 : periodNodeOk periodBounds23 767 = true := by
  cega

/-- The nodes `736 ≤ a ≤ 767` pass their tests. -/
theorem periodNodeOk_block23 (a : ℕ) (h₁ : 736 ≤ a) (h₂ : a < 768) :
    periodNodeOk periodBounds23 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node736, periodNodeOk_node737, periodNodeOk_node738, periodNodeOk_node739,
    periodNodeOk_node740, periodNodeOk_node741, periodNodeOk_node742, periodNodeOk_node743,
    periodNodeOk_node744, periodNodeOk_node745, periodNodeOk_node746, periodNodeOk_node747,
    periodNodeOk_node748, periodNodeOk_node749, periodNodeOk_node750, periodNodeOk_node751,
    periodNodeOk_node752, periodNodeOk_node753, periodNodeOk_node754, periodNodeOk_node755,
    periodNodeOk_node756, periodNodeOk_node757, periodNodeOk_node758, periodNodeOk_node759,
    periodNodeOk_node760, periodNodeOk_node761, periodNodeOk_node762, periodNodeOk_node763,
    periodNodeOk_node764, periodNodeOk_node765, periodNodeOk_node766, periodNodeOk_node767]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
