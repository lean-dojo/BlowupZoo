/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the lower family at the nodes 1530 to 1559

For every node `j` of this range, `nodeLit1530` to `nodeLit1559` store the packed pairings of the 25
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

/-- The packed pairings at the node `1545`. -/
def nodeLit1545 : ℕ := precomputed% 26775 0xf0b36964edf9ee71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1545)
    (fun v ↦ residualKernel.profStage1 v 1545) 1545)

/-- The check of the node `1545`. -/
theorem nodeLit1545_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1545)
      (fun v ↦ residualKernel.profStage1 v 1545) 1545 nodeLit1545 = true := by
  decide +kernel

/-- The packed pairings at the node `1546`. -/
def nodeLit1546 : ℕ := precomputed% 26775 0x6f48abb254ce8596
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1546)
    (fun v ↦ residualKernel.profStage1 v 1546) 1546)

/-- The check of the node `1546`. -/
theorem nodeLit1546_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1546)
      (fun v ↦ residualKernel.profStage1 v 1546) 1546 nodeLit1546 = true := by
  decide +kernel

/-- The packed pairings at the node `1547`. -/
def nodeLit1547 : ℕ := precomputed% 26775 0x8381d4063ef6fbb9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1547)
    (fun v ↦ residualKernel.profStage1 v 1547) 1547)

/-- The check of the node `1547`. -/
theorem nodeLit1547_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1547)
      (fun v ↦ residualKernel.profStage1 v 1547) 1547 nodeLit1547 = true := by
  decide +kernel

/-- The packed pairings at the node `1548`. -/
def nodeLit1548 : ℕ := precomputed% 26775 0x50b8c6fe1462b36f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1548)
    (fun v ↦ residualKernel.profStage1 v 1548) 1548)

/-- The check of the node `1548`. -/
theorem nodeLit1548_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1548)
      (fun v ↦ residualKernel.profStage1 v 1548) 1548 nodeLit1548 = true := by
  decide +kernel

/-- The packed pairings at the node `1549`. -/
def nodeLit1549 : ℕ := precomputed% 26775 0xd688390134ec6840
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1549)
    (fun v ↦ residualKernel.profStage1 v 1549) 1549)

/-- The check of the node `1549`. -/
theorem nodeLit1549_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1549)
      (fun v ↦ residualKernel.profStage1 v 1549) 1549 nodeLit1549 = true := by
  decide +kernel

/-- The packed pairings at the node `1550`. -/
def nodeLit1550 : ℕ := precomputed% 26775 0x1695e5009e3c6d76
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1550)
    (fun v ↦ residualKernel.profStage1 v 1550) 1550)

/-- The check of the node `1550`. -/
theorem nodeLit1550_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1550)
      (fun v ↦ residualKernel.profStage1 v 1550) 1550 nodeLit1550 = true := by
  decide +kernel

/-- The packed pairings at the node `1551`. -/
def nodeLit1551 : ℕ := precomputed% 26775 0x7351d25b99032cf6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1551)
    (fun v ↦ residualKernel.profStage1 v 1551) 1551)

/-- The check of the node `1551`. -/
theorem nodeLit1551_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1551)
      (fun v ↦ residualKernel.profStage1 v 1551) 1551 nodeLit1551 = true := by
  decide +kernel

/-- The packed pairings at the node `1552`. -/
def nodeLit1552 : ℕ := precomputed% 26775 0x312d19be1b64c960
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1552)
    (fun v ↦ residualKernel.profStage1 v 1552) 1552)

/-- The check of the node `1552`. -/
theorem nodeLit1552_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1552)
      (fun v ↦ residualKernel.profStage1 v 1552) 1552 nodeLit1552 = true := by
  decide +kernel

/-- The packed pairings at the node `1553`. -/
def nodeLit1553 : ℕ := precomputed% 26775 0x3f53038015bcb1b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1553)
    (fun v ↦ residualKernel.profStage1 v 1553) 1553)

/-- The check of the node `1553`. -/
theorem nodeLit1553_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1553)
      (fun v ↦ residualKernel.profStage1 v 1553) 1553 nodeLit1553 = true := by
  decide +kernel

/-- The packed pairings at the node `1554`. -/
def nodeLit1554 : ℕ := precomputed% 26775 0x03d2b6744c6e06c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1554)
    (fun v ↦ residualKernel.profStage1 v 1554) 1554)

/-- The check of the node `1554`. -/
theorem nodeLit1554_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1554)
      (fun v ↦ residualKernel.profStage1 v 1554) 1554 nodeLit1554 = true := by
  decide +kernel

/-- The packed pairings at the node `1555`. -/
def nodeLit1555 : ℕ := precomputed% 26775 0x31617655ae17b0bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1555)
    (fun v ↦ residualKernel.profStage1 v 1555) 1555)

/-- The check of the node `1555`. -/
theorem nodeLit1555_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1555)
      (fun v ↦ residualKernel.profStage1 v 1555) 1555 nodeLit1555 = true := by
  decide +kernel

/-- The packed pairings at the node `1556`. -/
def nodeLit1556 : ℕ := precomputed% 26775 0x4449f75ce544bb3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1556)
    (fun v ↦ residualKernel.profStage1 v 1556) 1556)

/-- The check of the node `1556`. -/
theorem nodeLit1556_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1556)
      (fun v ↦ residualKernel.profStage1 v 1556) 1556 nodeLit1556 = true := by
  decide +kernel

/-- The packed pairings at the node `1557`. -/
def nodeLit1557 : ℕ := precomputed% 26775 0x49194ea1d3cf8518
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1557)
    (fun v ↦ residualKernel.profStage1 v 1557) 1557)

/-- The check of the node `1557`. -/
theorem nodeLit1557_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1557)
      (fun v ↦ residualKernel.profStage1 v 1557) 1557 nodeLit1557 = true := by
  decide +kernel

/-- The packed pairings at the node `1558`. -/
def nodeLit1558 : ℕ := precomputed% 26775 0x9ed2acc1511c836d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1558)
    (fun v ↦ residualKernel.profStage1 v 1558) 1558)

/-- The check of the node `1558`. -/
theorem nodeLit1558_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1558)
      (fun v ↦ residualKernel.profStage1 v 1558) 1558 nodeLit1558 = true := by
  decide +kernel

/-- The packed pairings at the node `1559`. -/
def nodeLit1559 : ℕ := precomputed% 26775 0x5a4e1177616a62b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1559)
    (fun v ↦ residualKernel.profStage1 v 1559) 1559)

/-- The check of the node `1559`. -/
theorem nodeLit1559_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1559)
      (fun v ↦ residualKernel.profStage1 v 1559) 1559 nodeLit1559 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
