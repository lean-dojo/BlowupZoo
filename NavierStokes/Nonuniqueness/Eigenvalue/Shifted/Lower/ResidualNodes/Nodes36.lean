/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 540 to 554

For every node `j` of this range, `nodeLit540` to `nodeLit554` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `540`. -/
def nodeLit540 : ℕ := precomputed% 26775 0xb6e2f962754e77ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 540)
    (fun v ↦ residualKernel.profStage1 v 540) 540)

/-- The check of the node `540`. -/
theorem nodeLit540_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 540)
      (fun v ↦ residualKernel.profStage1 v 540) 540 nodeLit540 = true := by
  decide +kernel

/-- The packed pairings at the node `541`. -/
def nodeLit541 : ℕ := precomputed% 26775 0x47916d69bc471a88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 541)
    (fun v ↦ residualKernel.profStage1 v 541) 541)

/-- The check of the node `541`. -/
theorem nodeLit541_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 541)
      (fun v ↦ residualKernel.profStage1 v 541) 541 nodeLit541 = true := by
  decide +kernel

/-- The packed pairings at the node `542`. -/
def nodeLit542 : ℕ := precomputed% 26775 0xe15f1035019f57bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 542)
    (fun v ↦ residualKernel.profStage1 v 542) 542)

/-- The check of the node `542`. -/
theorem nodeLit542_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 542)
      (fun v ↦ residualKernel.profStage1 v 542) 542 nodeLit542 = true := by
  decide +kernel

/-- The packed pairings at the node `543`. -/
def nodeLit543 : ℕ := precomputed% 26775 0x5e6c53ef6b466c11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 543)
    (fun v ↦ residualKernel.profStage1 v 543) 543)

/-- The check of the node `543`. -/
theorem nodeLit543_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 543)
      (fun v ↦ residualKernel.profStage1 v 543) 543 nodeLit543 = true := by
  decide +kernel

/-- The packed pairings at the node `544`. -/
def nodeLit544 : ℕ := precomputed% 26775 0xc37827180afbc283
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 544)
    (fun v ↦ residualKernel.profStage1 v 544) 544)

/-- The check of the node `544`. -/
theorem nodeLit544_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 544)
      (fun v ↦ residualKernel.profStage1 v 544) 544 nodeLit544 = true := by
  decide +kernel

/-- The packed pairings at the node `545`. -/
def nodeLit545 : ℕ := precomputed% 26775 0x1d60d03096936e63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 545)
    (fun v ↦ residualKernel.profStage1 v 545) 545)

/-- The check of the node `545`. -/
theorem nodeLit545_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 545)
      (fun v ↦ residualKernel.profStage1 v 545) 545 nodeLit545 = true := by
  decide +kernel

/-- The packed pairings at the node `546`. -/
def nodeLit546 : ℕ := precomputed% 26775 0x9fc6274deb621e95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 546)
    (fun v ↦ residualKernel.profStage1 v 546) 546)

/-- The check of the node `546`. -/
theorem nodeLit546_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 546)
      (fun v ↦ residualKernel.profStage1 v 546) 546 nodeLit546 = true := by
  decide +kernel

/-- The packed pairings at the node `547`. -/
def nodeLit547 : ℕ := precomputed% 26775 0xf77ddd4b395d7fb3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 547)
    (fun v ↦ residualKernel.profStage1 v 547) 547)

/-- The check of the node `547`. -/
theorem nodeLit547_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 547)
      (fun v ↦ residualKernel.profStage1 v 547) 547 nodeLit547 = true := by
  decide +kernel

/-- The packed pairings at the node `548`. -/
def nodeLit548 : ℕ := precomputed% 26775 0xa4b4f98c06952b80
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 548)
    (fun v ↦ residualKernel.profStage1 v 548) 548)

/-- The check of the node `548`. -/
theorem nodeLit548_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 548)
      (fun v ↦ residualKernel.profStage1 v 548) 548 nodeLit548 = true := by
  decide +kernel

/-- The packed pairings at the node `549`. -/
def nodeLit549 : ℕ := precomputed% 26775 0x73f7abd87c6fc2c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 549)
    (fun v ↦ residualKernel.profStage1 v 549) 549)

/-- The check of the node `549`. -/
theorem nodeLit549_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 549)
      (fun v ↦ residualKernel.profStage1 v 549) 549 nodeLit549 = true := by
  decide +kernel

/-- The packed pairings at the node `550`. -/
def nodeLit550 : ℕ := precomputed% 26775 0x525a09d01dcc9ae2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 550)
    (fun v ↦ residualKernel.profStage1 v 550) 550)

/-- The check of the node `550`. -/
theorem nodeLit550_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 550)
      (fun v ↦ residualKernel.profStage1 v 550) 550 nodeLit550 = true := by
  decide +kernel

/-- The packed pairings at the node `551`. -/
def nodeLit551 : ℕ := precomputed% 26775 0x2067df3f13f1610d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 551)
    (fun v ↦ residualKernel.profStage1 v 551) 551)

/-- The check of the node `551`. -/
theorem nodeLit551_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 551)
      (fun v ↦ residualKernel.profStage1 v 551) 551 nodeLit551 = true := by
  decide +kernel

/-- The packed pairings at the node `552`. -/
def nodeLit552 : ℕ := precomputed% 26775 0xc23ef01460acaab0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 552)
    (fun v ↦ residualKernel.profStage1 v 552) 552)

/-- The check of the node `552`. -/
theorem nodeLit552_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 552)
      (fun v ↦ residualKernel.profStage1 v 552) 552 nodeLit552 = true := by
  decide +kernel

/-- The packed pairings at the node `553`. -/
def nodeLit553 : ℕ := precomputed% 26775 0xaa79f2d66628381f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 553)
    (fun v ↦ residualKernel.profStage1 v 553) 553)

/-- The check of the node `553`. -/
theorem nodeLit553_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 553)
      (fun v ↦ residualKernel.profStage1 v 553) 553 nodeLit553 = true := by
  decide +kernel

/-- The packed pairings at the node `554`. -/
def nodeLit554 : ℕ := precomputed% 26775 0x551eb27c71d6a320
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 554)
    (fun v ↦ residualKernel.profStage1 v 554) 554)

/-- The check of the node `554`. -/
theorem nodeLit554_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 554)
      (fun v ↦ residualKernel.profStage1 v 554) 554 nodeLit554 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
