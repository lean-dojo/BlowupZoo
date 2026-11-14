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
# The residual pairings of the lower family at the nodes 1425 to 1439

For every node `j` of this range, `nodeLit1425` to `nodeLit1439` store the packed pairings of the 25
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

/-- The packed pairings at the node `1425`. -/
def nodeLit1425 : ℕ := precomputed% 26775 0xf6cb6b3c3a9ab77c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1425)
    (fun v ↦ residualKernel.profStage1 v 1425) 1425)

/-- The check of the node `1425`. -/
theorem nodeLit1425_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1425)
      (fun v ↦ residualKernel.profStage1 v 1425) 1425 nodeLit1425 = true := by
  decide +kernel

/-- The packed pairings at the node `1426`. -/
def nodeLit1426 : ℕ := precomputed% 26775 0xc2054c3303621e00
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1426)
    (fun v ↦ residualKernel.profStage1 v 1426) 1426)

/-- The check of the node `1426`. -/
theorem nodeLit1426_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1426)
      (fun v ↦ residualKernel.profStage1 v 1426) 1426 nodeLit1426 = true := by
  decide +kernel

/-- The packed pairings at the node `1427`. -/
def nodeLit1427 : ℕ := precomputed% 26775 0x9cf02a81f6987d48
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1427)
    (fun v ↦ residualKernel.profStage1 v 1427) 1427)

/-- The check of the node `1427`. -/
theorem nodeLit1427_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1427)
      (fun v ↦ residualKernel.profStage1 v 1427) 1427 nodeLit1427 = true := by
  decide +kernel

/-- The packed pairings at the node `1428`. -/
def nodeLit1428 : ℕ := precomputed% 26775 0x5e3900c4e49f89b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1428)
    (fun v ↦ residualKernel.profStage1 v 1428) 1428)

/-- The check of the node `1428`. -/
theorem nodeLit1428_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1428)
      (fun v ↦ residualKernel.profStage1 v 1428) 1428 nodeLit1428 = true := by
  decide +kernel

/-- The packed pairings at the node `1429`. -/
def nodeLit1429 : ℕ := precomputed% 26775 0xbb9e512093d12575
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1429)
    (fun v ↦ residualKernel.profStage1 v 1429) 1429)

/-- The check of the node `1429`. -/
theorem nodeLit1429_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1429)
      (fun v ↦ residualKernel.profStage1 v 1429) 1429 nodeLit1429 = true := by
  decide +kernel

/-- The packed pairings at the node `1430`. -/
def nodeLit1430 : ℕ := precomputed% 26775 0xba618fcabb3195ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1430)
    (fun v ↦ residualKernel.profStage1 v 1430) 1430)

/-- The check of the node `1430`. -/
theorem nodeLit1430_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1430)
      (fun v ↦ residualKernel.profStage1 v 1430) 1430 nodeLit1430 = true := by
  decide +kernel

/-- The packed pairings at the node `1431`. -/
def nodeLit1431 : ℕ := precomputed% 26775 0xd2a699971634e1d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1431)
    (fun v ↦ residualKernel.profStage1 v 1431) 1431)

/-- The check of the node `1431`. -/
theorem nodeLit1431_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1431)
      (fun v ↦ residualKernel.profStage1 v 1431) 1431 nodeLit1431 = true := by
  decide +kernel

/-- The packed pairings at the node `1432`. -/
def nodeLit1432 : ℕ := precomputed% 26775 0xf98d0e6fa6ef1183
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1432)
    (fun v ↦ residualKernel.profStage1 v 1432) 1432)

/-- The check of the node `1432`. -/
theorem nodeLit1432_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1432)
      (fun v ↦ residualKernel.profStage1 v 1432) 1432 nodeLit1432 = true := by
  decide +kernel

/-- The packed pairings at the node `1433`. -/
def nodeLit1433 : ℕ := precomputed% 26775 0x7c8bd53b6d688abb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1433)
    (fun v ↦ residualKernel.profStage1 v 1433) 1433)

/-- The check of the node `1433`. -/
theorem nodeLit1433_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1433)
      (fun v ↦ residualKernel.profStage1 v 1433) 1433 nodeLit1433 = true := by
  decide +kernel

/-- The packed pairings at the node `1434`. -/
def nodeLit1434 : ℕ := precomputed% 26775 0x3d940804aaeb70ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1434)
    (fun v ↦ residualKernel.profStage1 v 1434) 1434)

/-- The check of the node `1434`. -/
theorem nodeLit1434_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1434)
      (fun v ↦ residualKernel.profStage1 v 1434) 1434 nodeLit1434 = true := by
  decide +kernel

/-- The packed pairings at the node `1435`. -/
def nodeLit1435 : ℕ := precomputed% 26775 0x4f7031f4bd6072db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1435)
    (fun v ↦ residualKernel.profStage1 v 1435) 1435)

/-- The check of the node `1435`. -/
theorem nodeLit1435_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1435)
      (fun v ↦ residualKernel.profStage1 v 1435) 1435 nodeLit1435 = true := by
  decide +kernel

/-- The packed pairings at the node `1436`. -/
def nodeLit1436 : ℕ := precomputed% 26775 0x118ea110edfca0ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1436)
    (fun v ↦ residualKernel.profStage1 v 1436) 1436)

/-- The check of the node `1436`. -/
theorem nodeLit1436_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1436)
      (fun v ↦ residualKernel.profStage1 v 1436) 1436 nodeLit1436 = true := by
  decide +kernel

/-- The packed pairings at the node `1437`. -/
def nodeLit1437 : ℕ := precomputed% 26775 0x8266e6be8f7ca778
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1437)
    (fun v ↦ residualKernel.profStage1 v 1437) 1437)

/-- The check of the node `1437`. -/
theorem nodeLit1437_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1437)
      (fun v ↦ residualKernel.profStage1 v 1437) 1437 nodeLit1437 = true := by
  decide +kernel

/-- The packed pairings at the node `1438`. -/
def nodeLit1438 : ℕ := precomputed% 26775 0xf01c0adee1afa478
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1438)
    (fun v ↦ residualKernel.profStage1 v 1438) 1438)

/-- The check of the node `1438`. -/
theorem nodeLit1438_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1438)
      (fun v ↦ residualKernel.profStage1 v 1438) 1438 nodeLit1438 = true := by
  decide +kernel

/-- The packed pairings at the node `1439`. -/
def nodeLit1439 : ℕ := precomputed% 26775 0xb1ba5325be425309
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1439)
    (fun v ↦ residualKernel.profStage1 v 1439) 1439)

/-- The check of the node `1439`. -/
theorem nodeLit1439_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1439)
      (fun v ↦ residualKernel.profStage1 v 1439) 1439 nodeLit1439 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
