/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 1440 to 1469

For every node `j` of this range, `nodeLit1440` to `nodeLit1469` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1440`. -/
def nodeLit1440 : ℕ := precomputed% 26775 0x99dea238a5cc4a87
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1440)
    (fun v ↦ residualKernel.profStage1 v 1440) 1440)

/-- The check of the node `1440`. -/
theorem nodeLit1440_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1440)
      (fun v ↦ residualKernel.profStage1 v 1440) 1440 nodeLit1440 = true := by
  decide +kernel

/-- The packed pairings at the node `1441`. -/
def nodeLit1441 : ℕ := precomputed% 26775 0xbacc34345b28a09e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1441)
    (fun v ↦ residualKernel.profStage1 v 1441) 1441)

/-- The check of the node `1441`. -/
theorem nodeLit1441_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1441)
      (fun v ↦ residualKernel.profStage1 v 1441) 1441 nodeLit1441 = true := by
  decide +kernel

/-- The packed pairings at the node `1442`. -/
def nodeLit1442 : ℕ := precomputed% 26775 0x08d5a3f6be924269
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1442)
    (fun v ↦ residualKernel.profStage1 v 1442) 1442)

/-- The check of the node `1442`. -/
theorem nodeLit1442_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1442)
      (fun v ↦ residualKernel.profStage1 v 1442) 1442 nodeLit1442 = true := by
  decide +kernel

/-- The packed pairings at the node `1443`. -/
def nodeLit1443 : ℕ := precomputed% 26775 0xd7cdfce6fb6a23f8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1443)
    (fun v ↦ residualKernel.profStage1 v 1443) 1443)

/-- The check of the node `1443`. -/
theorem nodeLit1443_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1443)
      (fun v ↦ residualKernel.profStage1 v 1443) 1443 nodeLit1443 = true := by
  decide +kernel

/-- The packed pairings at the node `1444`. -/
def nodeLit1444 : ℕ := precomputed% 26775 0x64c84cf88eb274b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1444)
    (fun v ↦ residualKernel.profStage1 v 1444) 1444)

/-- The check of the node `1444`. -/
theorem nodeLit1444_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1444)
      (fun v ↦ residualKernel.profStage1 v 1444) 1444 nodeLit1444 = true := by
  decide +kernel

/-- The packed pairings at the node `1445`. -/
def nodeLit1445 : ℕ := precomputed% 26775 0x50fe4cede0acdc3f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1445)
    (fun v ↦ residualKernel.profStage1 v 1445) 1445)

/-- The check of the node `1445`. -/
theorem nodeLit1445_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1445)
      (fun v ↦ residualKernel.profStage1 v 1445) 1445 nodeLit1445 = true := by
  decide +kernel

/-- The packed pairings at the node `1446`. -/
def nodeLit1446 : ℕ := precomputed% 26775 0x698609f480a95d92
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1446)
    (fun v ↦ residualKernel.profStage1 v 1446) 1446)

/-- The check of the node `1446`. -/
theorem nodeLit1446_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1446)
      (fun v ↦ residualKernel.profStage1 v 1446) 1446 nodeLit1446 = true := by
  decide +kernel

/-- The packed pairings at the node `1447`. -/
def nodeLit1447 : ℕ := precomputed% 26775 0x8fd04387206e97b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1447)
    (fun v ↦ residualKernel.profStage1 v 1447) 1447)

/-- The check of the node `1447`. -/
theorem nodeLit1447_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1447)
      (fun v ↦ residualKernel.profStage1 v 1447) 1447 nodeLit1447 = true := by
  decide +kernel

/-- The packed pairings at the node `1448`. -/
def nodeLit1448 : ℕ := precomputed% 26775 0xbc32deec09d33361
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1448)
    (fun v ↦ residualKernel.profStage1 v 1448) 1448)

/-- The check of the node `1448`. -/
theorem nodeLit1448_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1448)
      (fun v ↦ residualKernel.profStage1 v 1448) 1448 nodeLit1448 = true := by
  decide +kernel

/-- The packed pairings at the node `1449`. -/
def nodeLit1449 : ℕ := precomputed% 26775 0xf94b7d1a7663041e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1449)
    (fun v ↦ residualKernel.profStage1 v 1449) 1449)

/-- The check of the node `1449`. -/
theorem nodeLit1449_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1449)
      (fun v ↦ residualKernel.profStage1 v 1449) 1449 nodeLit1449 = true := by
  decide +kernel

/-- The packed pairings at the node `1450`. -/
def nodeLit1450 : ℕ := precomputed% 26775 0x5687453c972dcf06
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1450)
    (fun v ↦ residualKernel.profStage1 v 1450) 1450)

/-- The check of the node `1450`. -/
theorem nodeLit1450_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1450)
      (fun v ↦ residualKernel.profStage1 v 1450) 1450 nodeLit1450 = true := by
  decide +kernel

/-- The packed pairings at the node `1451`. -/
def nodeLit1451 : ℕ := precomputed% 26775 0xcdaaabc29d8dc94a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1451)
    (fun v ↦ residualKernel.profStage1 v 1451) 1451)

/-- The check of the node `1451`. -/
theorem nodeLit1451_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1451)
      (fun v ↦ residualKernel.profStage1 v 1451) 1451 nodeLit1451 = true := by
  decide +kernel

/-- The packed pairings at the node `1452`. -/
def nodeLit1452 : ℕ := precomputed% 26775 0x8034673548e47cee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1452)
    (fun v ↦ residualKernel.profStage1 v 1452) 1452)

/-- The check of the node `1452`. -/
theorem nodeLit1452_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1452)
      (fun v ↦ residualKernel.profStage1 v 1452) 1452 nodeLit1452 = true := by
  decide +kernel

/-- The packed pairings at the node `1453`. -/
def nodeLit1453 : ℕ := precomputed% 26775 0x51ab9587ce2f9340
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1453)
    (fun v ↦ residualKernel.profStage1 v 1453) 1453)

/-- The check of the node `1453`. -/
theorem nodeLit1453_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1453)
      (fun v ↦ residualKernel.profStage1 v 1453) 1453 nodeLit1453 = true := by
  decide +kernel

/-- The packed pairings at the node `1454`. -/
def nodeLit1454 : ℕ := precomputed% 26775 0x09c5b3cb35579f17
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1454)
    (fun v ↦ residualKernel.profStage1 v 1454) 1454)

/-- The check of the node `1454`. -/
theorem nodeLit1454_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1454)
      (fun v ↦ residualKernel.profStage1 v 1454) 1454 nodeLit1454 = true := by
  decide +kernel

/-- The packed pairings at the node `1455`. -/
def nodeLit1455 : ℕ := precomputed% 26775 0xc853ee109a4958da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1455)
    (fun v ↦ residualKernel.profStage1 v 1455) 1455)

/-- The check of the node `1455`. -/
theorem nodeLit1455_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1455)
      (fun v ↦ residualKernel.profStage1 v 1455) 1455 nodeLit1455 = true := by
  decide +kernel

/-- The packed pairings at the node `1456`. -/
def nodeLit1456 : ℕ := precomputed% 26775 0xcacd0e036229466c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1456)
    (fun v ↦ residualKernel.profStage1 v 1456) 1456)

/-- The check of the node `1456`. -/
theorem nodeLit1456_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1456)
      (fun v ↦ residualKernel.profStage1 v 1456) 1456 nodeLit1456 = true := by
  decide +kernel

/-- The packed pairings at the node `1457`. -/
def nodeLit1457 : ℕ := precomputed% 26775 0x683195a05d933b0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1457)
    (fun v ↦ residualKernel.profStage1 v 1457) 1457)

/-- The check of the node `1457`. -/
theorem nodeLit1457_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1457)
      (fun v ↦ residualKernel.profStage1 v 1457) 1457 nodeLit1457 = true := by
  decide +kernel

/-- The packed pairings at the node `1458`. -/
def nodeLit1458 : ℕ := precomputed% 26775 0xd7846f7428bddc76
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1458)
    (fun v ↦ residualKernel.profStage1 v 1458) 1458)

/-- The check of the node `1458`. -/
theorem nodeLit1458_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1458)
      (fun v ↦ residualKernel.profStage1 v 1458) 1458 nodeLit1458 = true := by
  decide +kernel

/-- The packed pairings at the node `1459`. -/
def nodeLit1459 : ℕ := precomputed% 26775 0xc51828850a7b0c80
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1459)
    (fun v ↦ residualKernel.profStage1 v 1459) 1459)

/-- The check of the node `1459`. -/
theorem nodeLit1459_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1459)
      (fun v ↦ residualKernel.profStage1 v 1459) 1459 nodeLit1459 = true := by
  decide +kernel

/-- The packed pairings at the node `1460`. -/
def nodeLit1460 : ℕ := precomputed% 26775 0x33b3287981c109d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1460)
    (fun v ↦ residualKernel.profStage1 v 1460) 1460)

/-- The check of the node `1460`. -/
theorem nodeLit1460_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1460)
      (fun v ↦ residualKernel.profStage1 v 1460) 1460 nodeLit1460 = true := by
  decide +kernel

/-- The packed pairings at the node `1461`. -/
def nodeLit1461 : ℕ := precomputed% 26775 0x1ddb83ba0a99bcca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1461)
    (fun v ↦ residualKernel.profStage1 v 1461) 1461)

/-- The check of the node `1461`. -/
theorem nodeLit1461_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1461)
      (fun v ↦ residualKernel.profStage1 v 1461) 1461 nodeLit1461 = true := by
  decide +kernel

/-- The packed pairings at the node `1462`. -/
def nodeLit1462 : ℕ := precomputed% 26775 0x63b5f4943476ba78
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1462)
    (fun v ↦ residualKernel.profStage1 v 1462) 1462)

/-- The check of the node `1462`. -/
theorem nodeLit1462_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1462)
      (fun v ↦ residualKernel.profStage1 v 1462) 1462 nodeLit1462 = true := by
  decide +kernel

/-- The packed pairings at the node `1463`. -/
def nodeLit1463 : ℕ := precomputed% 26775 0x4fb4a34e6a644322
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1463)
    (fun v ↦ residualKernel.profStage1 v 1463) 1463)

/-- The check of the node `1463`. -/
theorem nodeLit1463_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1463)
      (fun v ↦ residualKernel.profStage1 v 1463) 1463 nodeLit1463 = true := by
  decide +kernel

/-- The packed pairings at the node `1464`. -/
def nodeLit1464 : ℕ := precomputed% 26775 0xf0ade8c85019871d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1464)
    (fun v ↦ residualKernel.profStage1 v 1464) 1464)

/-- The check of the node `1464`. -/
theorem nodeLit1464_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1464)
      (fun v ↦ residualKernel.profStage1 v 1464) 1464 nodeLit1464 = true := by
  decide +kernel

/-- The packed pairings at the node `1465`. -/
def nodeLit1465 : ℕ := precomputed% 26775 0x974df805c9c6cc8f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1465)
    (fun v ↦ residualKernel.profStage1 v 1465) 1465)

/-- The check of the node `1465`. -/
theorem nodeLit1465_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1465)
      (fun v ↦ residualKernel.profStage1 v 1465) 1465 nodeLit1465 = true := by
  decide +kernel

/-- The packed pairings at the node `1466`. -/
def nodeLit1466 : ℕ := precomputed% 26775 0x2596beca6bba11dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1466)
    (fun v ↦ residualKernel.profStage1 v 1466) 1466)

/-- The check of the node `1466`. -/
theorem nodeLit1466_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1466)
      (fun v ↦ residualKernel.profStage1 v 1466) 1466 nodeLit1466 = true := by
  decide +kernel

/-- The packed pairings at the node `1467`. -/
def nodeLit1467 : ℕ := precomputed% 26775 0x369fd209fbf9ab71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1467)
    (fun v ↦ residualKernel.profStage1 v 1467) 1467)

/-- The check of the node `1467`. -/
theorem nodeLit1467_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1467)
      (fun v ↦ residualKernel.profStage1 v 1467) 1467 nodeLit1467 = true := by
  decide +kernel

/-- The packed pairings at the node `1468`. -/
def nodeLit1468 : ℕ := precomputed% 26775 0x4403437219f62a55
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1468)
    (fun v ↦ residualKernel.profStage1 v 1468) 1468)

/-- The check of the node `1468`. -/
theorem nodeLit1468_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1468)
      (fun v ↦ residualKernel.profStage1 v 1468) 1468 nodeLit1468 = true := by
  decide +kernel

/-- The packed pairings at the node `1469`. -/
def nodeLit1469 : ℕ := precomputed% 26775 0xe89787eb1061d535
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1469)
    (fun v ↦ residualKernel.profStage1 v 1469) 1469)

/-- The check of the node `1469`. -/
theorem nodeLit1469_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1469)
      (fun v ↦ residualKernel.profStage1 v 1469) 1469 nodeLit1469 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
