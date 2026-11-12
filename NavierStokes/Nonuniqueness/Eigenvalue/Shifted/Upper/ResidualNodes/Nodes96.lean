/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the upper family at the nodes 1440 to 1454

For every node `j` of this range, `nodeLit1440` to `nodeLit1454` store the packed pairings of the 25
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

end NavierStokes.Nonuniqueness.Shifted.Upper
