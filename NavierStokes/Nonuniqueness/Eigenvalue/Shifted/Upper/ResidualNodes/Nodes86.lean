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
# The residual pairings of the upper family at the nodes 1290 to 1304

For every node `j` of this range, `nodeLit1290` to `nodeLit1304` store the packed pairings of the 25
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

/-- The packed pairings at the node `1290`. -/
def nodeLit1290 : ℕ := precomputed% 26775 0x61b8ef9906547d25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1290)
    (fun v ↦ residualKernel.profStage1 v 1290) 1290)

/-- The check of the node `1290`. -/
theorem nodeLit1290_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1290)
      (fun v ↦ residualKernel.profStage1 v 1290) 1290 nodeLit1290 = true := by
  decide +kernel

/-- The packed pairings at the node `1291`. -/
def nodeLit1291 : ℕ := precomputed% 26775 0x3d4c54173ece3696
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1291)
    (fun v ↦ residualKernel.profStage1 v 1291) 1291)

/-- The check of the node `1291`. -/
theorem nodeLit1291_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1291)
      (fun v ↦ residualKernel.profStage1 v 1291) 1291 nodeLit1291 = true := by
  decide +kernel

/-- The packed pairings at the node `1292`. -/
def nodeLit1292 : ℕ := precomputed% 26775 0xc849e8fa777926d8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1292)
    (fun v ↦ residualKernel.profStage1 v 1292) 1292)

/-- The check of the node `1292`. -/
theorem nodeLit1292_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1292)
      (fun v ↦ residualKernel.profStage1 v 1292) 1292 nodeLit1292 = true := by
  decide +kernel

/-- The packed pairings at the node `1293`. -/
def nodeLit1293 : ℕ := precomputed% 26775 0x19c81feeed4ec81f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1293)
    (fun v ↦ residualKernel.profStage1 v 1293) 1293)

/-- The check of the node `1293`. -/
theorem nodeLit1293_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1293)
      (fun v ↦ residualKernel.profStage1 v 1293) 1293 nodeLit1293 = true := by
  decide +kernel

/-- The packed pairings at the node `1294`. -/
def nodeLit1294 : ℕ := precomputed% 26775 0x22bd24355ffe1622
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1294)
    (fun v ↦ residualKernel.profStage1 v 1294) 1294)

/-- The check of the node `1294`. -/
theorem nodeLit1294_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1294)
      (fun v ↦ residualKernel.profStage1 v 1294) 1294 nodeLit1294 = true := by
  decide +kernel

/-- The packed pairings at the node `1295`. -/
def nodeLit1295 : ℕ := precomputed% 26775 0xfaa5524485e930cb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1295)
    (fun v ↦ residualKernel.profStage1 v 1295) 1295)

/-- The check of the node `1295`. -/
theorem nodeLit1295_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1295)
      (fun v ↦ residualKernel.profStage1 v 1295) 1295 nodeLit1295 = true := by
  decide +kernel

/-- The packed pairings at the node `1296`. -/
def nodeLit1296 : ℕ := precomputed% 26775 0x1521bb398fdb8a4b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1296)
    (fun v ↦ residualKernel.profStage1 v 1296) 1296)

/-- The check of the node `1296`. -/
theorem nodeLit1296_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1296)
      (fun v ↦ residualKernel.profStage1 v 1296) 1296 nodeLit1296 = true := by
  decide +kernel

/-- The packed pairings at the node `1297`. -/
def nodeLit1297 : ℕ := precomputed% 26775 0x7df2ef38220a7fcc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1297)
    (fun v ↦ residualKernel.profStage1 v 1297) 1297)

/-- The check of the node `1297`. -/
theorem nodeLit1297_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1297)
      (fun v ↦ residualKernel.profStage1 v 1297) 1297 nodeLit1297 = true := by
  decide +kernel

/-- The packed pairings at the node `1298`. -/
def nodeLit1298 : ℕ := precomputed% 26775 0x5f6d1231f105f116
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1298)
    (fun v ↦ residualKernel.profStage1 v 1298) 1298)

/-- The check of the node `1298`. -/
theorem nodeLit1298_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1298)
      (fun v ↦ residualKernel.profStage1 v 1298) 1298 nodeLit1298 = true := by
  decide +kernel

/-- The packed pairings at the node `1299`. -/
def nodeLit1299 : ℕ := precomputed% 26775 0x1e438f57105363c8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1299)
    (fun v ↦ residualKernel.profStage1 v 1299) 1299)

/-- The check of the node `1299`. -/
theorem nodeLit1299_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1299)
      (fun v ↦ residualKernel.profStage1 v 1299) 1299 nodeLit1299 = true := by
  decide +kernel

/-- The packed pairings at the node `1300`. -/
def nodeLit1300 : ℕ := precomputed% 26775 0xe30f24414eae00f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1300)
    (fun v ↦ residualKernel.profStage1 v 1300) 1300)

/-- The check of the node `1300`. -/
theorem nodeLit1300_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1300)
      (fun v ↦ residualKernel.profStage1 v 1300) 1300 nodeLit1300 = true := by
  decide +kernel

/-- The packed pairings at the node `1301`. -/
def nodeLit1301 : ℕ := precomputed% 26775 0xecc40ce696a65832
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1301)
    (fun v ↦ residualKernel.profStage1 v 1301) 1301)

/-- The check of the node `1301`. -/
theorem nodeLit1301_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1301)
      (fun v ↦ residualKernel.profStage1 v 1301) 1301 nodeLit1301 = true := by
  decide +kernel

/-- The packed pairings at the node `1302`. -/
def nodeLit1302 : ℕ := precomputed% 26775 0x7670568aba12f021
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1302)
    (fun v ↦ residualKernel.profStage1 v 1302) 1302)

/-- The check of the node `1302`. -/
theorem nodeLit1302_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1302)
      (fun v ↦ residualKernel.profStage1 v 1302) 1302 nodeLit1302 = true := by
  decide +kernel

/-- The packed pairings at the node `1303`. -/
def nodeLit1303 : ℕ := precomputed% 26775 0xd8300e5c78a0e36d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1303)
    (fun v ↦ residualKernel.profStage1 v 1303) 1303)

/-- The check of the node `1303`. -/
theorem nodeLit1303_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1303)
      (fun v ↦ residualKernel.profStage1 v 1303) 1303 nodeLit1303 = true := by
  decide +kernel

/-- The packed pairings at the node `1304`. -/
def nodeLit1304 : ℕ := precomputed% 26775 0x081fcae4ee2d5448
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1304)
    (fun v ↦ residualKernel.profStage1 v 1304) 1304)

/-- The check of the node `1304`. -/
theorem nodeLit1304_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1304)
      (fun v ↦ residualKernel.profStage1 v 1304) 1304 nodeLit1304 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
