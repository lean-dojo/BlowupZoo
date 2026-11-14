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
# The residual pairings of the lower family at the nodes 1530 to 1544

For every node `j` of this range, `nodeLit1530` to `nodeLit1544` store the packed pairings of the 25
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

/-- The packed pairings at the node `1530`. -/
def nodeLit1530 : ℕ := precomputed% 26775 0x6e95fcea0987b125
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1530)
    (fun v ↦ residualKernel.profStage1 v 1530) 1530)

/-- The check of the node `1530`. -/
theorem nodeLit1530_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1530)
      (fun v ↦ residualKernel.profStage1 v 1530) 1530 nodeLit1530 = true := by
  decide +kernel

/-- The packed pairings at the node `1531`. -/
def nodeLit1531 : ℕ := precomputed% 26775 0x6dda956a04b1cd8f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1531)
    (fun v ↦ residualKernel.profStage1 v 1531) 1531)

/-- The check of the node `1531`. -/
theorem nodeLit1531_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1531)
      (fun v ↦ residualKernel.profStage1 v 1531) 1531 nodeLit1531 = true := by
  decide +kernel

/-- The packed pairings at the node `1532`. -/
def nodeLit1532 : ℕ := precomputed% 26775 0x92f1c222e36ff659
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1532)
    (fun v ↦ residualKernel.profStage1 v 1532) 1532)

/-- The check of the node `1532`. -/
theorem nodeLit1532_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1532)
      (fun v ↦ residualKernel.profStage1 v 1532) 1532 nodeLit1532 = true := by
  decide +kernel

/-- The packed pairings at the node `1533`. -/
def nodeLit1533 : ℕ := precomputed% 26775 0x8770ec3b6f7b4efc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1533)
    (fun v ↦ residualKernel.profStage1 v 1533) 1533)

/-- The check of the node `1533`. -/
theorem nodeLit1533_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1533)
      (fun v ↦ residualKernel.profStage1 v 1533) 1533 nodeLit1533 = true := by
  decide +kernel

/-- The packed pairings at the node `1534`. -/
def nodeLit1534 : ℕ := precomputed% 26775 0x2f25e0f832fdfd87
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1534)
    (fun v ↦ residualKernel.profStage1 v 1534) 1534)

/-- The check of the node `1534`. -/
theorem nodeLit1534_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1534)
      (fun v ↦ residualKernel.profStage1 v 1534) 1534 nodeLit1534 = true := by
  decide +kernel

/-- The packed pairings at the node `1535`. -/
def nodeLit1535 : ℕ := precomputed% 26775 0x0a0d7080f911dffc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1535)
    (fun v ↦ residualKernel.profStage1 v 1535) 1535)

/-- The check of the node `1535`. -/
theorem nodeLit1535_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1535)
      (fun v ↦ residualKernel.profStage1 v 1535) 1535 nodeLit1535 = true := by
  decide +kernel

/-- The packed pairings at the node `1536`. -/
def nodeLit1536 : ℕ := precomputed% 26775 0x3761be8f1bf2d81b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1536)
    (fun v ↦ residualKernel.profStage1 v 1536) 1536)

/-- The check of the node `1536`. -/
theorem nodeLit1536_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1536)
      (fun v ↦ residualKernel.profStage1 v 1536) 1536 nodeLit1536 = true := by
  decide +kernel

/-- The packed pairings at the node `1537`. -/
def nodeLit1537 : ℕ := precomputed% 26775 0x844114debb1f5ad0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1537)
    (fun v ↦ residualKernel.profStage1 v 1537) 1537)

/-- The check of the node `1537`. -/
theorem nodeLit1537_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1537)
      (fun v ↦ residualKernel.profStage1 v 1537) 1537 nodeLit1537 = true := by
  decide +kernel

/-- The packed pairings at the node `1538`. -/
def nodeLit1538 : ℕ := precomputed% 26775 0x96b88947e2809498
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1538)
    (fun v ↦ residualKernel.profStage1 v 1538) 1538)

/-- The check of the node `1538`. -/
theorem nodeLit1538_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1538)
      (fun v ↦ residualKernel.profStage1 v 1538) 1538 nodeLit1538 = true := by
  decide +kernel

/-- The packed pairings at the node `1539`. -/
def nodeLit1539 : ℕ := precomputed% 26775 0x2fbd2a51e8a58a29
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1539)
    (fun v ↦ residualKernel.profStage1 v 1539) 1539)

/-- The check of the node `1539`. -/
theorem nodeLit1539_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1539)
      (fun v ↦ residualKernel.profStage1 v 1539) 1539 nodeLit1539 = true := by
  decide +kernel

/-- The packed pairings at the node `1540`. -/
def nodeLit1540 : ℕ := precomputed% 26775 0x947c90accbb8a8a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1540)
    (fun v ↦ residualKernel.profStage1 v 1540) 1540)

/-- The check of the node `1540`. -/
theorem nodeLit1540_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1540)
      (fun v ↦ residualKernel.profStage1 v 1540) 1540 nodeLit1540 = true := by
  decide +kernel

/-- The packed pairings at the node `1541`. -/
def nodeLit1541 : ℕ := precomputed% 26775 0x72185340dd9ad431
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1541)
    (fun v ↦ residualKernel.profStage1 v 1541) 1541)

/-- The check of the node `1541`. -/
theorem nodeLit1541_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1541)
      (fun v ↦ residualKernel.profStage1 v 1541) 1541 nodeLit1541 = true := by
  decide +kernel

/-- The packed pairings at the node `1542`. -/
def nodeLit1542 : ℕ := precomputed% 26775 0x8ded3d34055dfea1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1542)
    (fun v ↦ residualKernel.profStage1 v 1542) 1542)

/-- The check of the node `1542`. -/
theorem nodeLit1542_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1542)
      (fun v ↦ residualKernel.profStage1 v 1542) 1542 nodeLit1542 = true := by
  decide +kernel

/-- The packed pairings at the node `1543`. -/
def nodeLit1543 : ℕ := precomputed% 26775 0xcdbc8ba86c638433
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1543)
    (fun v ↦ residualKernel.profStage1 v 1543) 1543)

/-- The check of the node `1543`. -/
theorem nodeLit1543_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1543)
      (fun v ↦ residualKernel.profStage1 v 1543) 1543 nodeLit1543 = true := by
  decide +kernel

/-- The packed pairings at the node `1544`. -/
def nodeLit1544 : ℕ := precomputed% 26775 0xb639bc0064b61a98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1544)
    (fun v ↦ residualKernel.profStage1 v 1544) 1544)

/-- The check of the node `1544`. -/
theorem nodeLit1544_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1544)
      (fun v ↦ residualKernel.profStage1 v 1544) 1544 nodeLit1544 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
