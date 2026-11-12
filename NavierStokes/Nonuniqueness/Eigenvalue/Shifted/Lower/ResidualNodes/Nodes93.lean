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
# The residual pairings of the lower family at the nodes 1395 to 1409

For every node `j` of this range, `nodeLit1395` to `nodeLit1409` store the packed pairings of the 25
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

/-- The packed pairings at the node `1395`. -/
def nodeLit1395 : ℕ := precomputed% 26775 0x7d72574df021a090
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1395)
    (fun v ↦ residualKernel.profStage1 v 1395) 1395)

/-- The check of the node `1395`. -/
theorem nodeLit1395_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1395)
      (fun v ↦ residualKernel.profStage1 v 1395) 1395 nodeLit1395 = true := by
  decide +kernel

/-- The packed pairings at the node `1396`. -/
def nodeLit1396 : ℕ := precomputed% 26775 0x4047e17848cf8c99
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1396)
    (fun v ↦ residualKernel.profStage1 v 1396) 1396)

/-- The check of the node `1396`. -/
theorem nodeLit1396_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1396)
      (fun v ↦ residualKernel.profStage1 v 1396) 1396 nodeLit1396 = true := by
  decide +kernel

/-- The packed pairings at the node `1397`. -/
def nodeLit1397 : ℕ := precomputed% 26775 0xcbe372c775abaedd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1397)
    (fun v ↦ residualKernel.profStage1 v 1397) 1397)

/-- The check of the node `1397`. -/
theorem nodeLit1397_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1397)
      (fun v ↦ residualKernel.profStage1 v 1397) 1397 nodeLit1397 = true := by
  decide +kernel

/-- The packed pairings at the node `1398`. -/
def nodeLit1398 : ℕ := precomputed% 26775 0x9169d9a12ecb56c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1398)
    (fun v ↦ residualKernel.profStage1 v 1398) 1398)

/-- The check of the node `1398`. -/
theorem nodeLit1398_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1398)
      (fun v ↦ residualKernel.profStage1 v 1398) 1398 nodeLit1398 = true := by
  decide +kernel

/-- The packed pairings at the node `1399`. -/
def nodeLit1399 : ℕ := precomputed% 26775 0xe34f6c93ea63e390
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1399)
    (fun v ↦ residualKernel.profStage1 v 1399) 1399)

/-- The check of the node `1399`. -/
theorem nodeLit1399_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1399)
      (fun v ↦ residualKernel.profStage1 v 1399) 1399 nodeLit1399 = true := by
  decide +kernel

/-- The packed pairings at the node `1400`. -/
def nodeLit1400 : ℕ := precomputed% 26775 0xca19ce0072b0694a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1400)
    (fun v ↦ residualKernel.profStage1 v 1400) 1400)

/-- The check of the node `1400`. -/
theorem nodeLit1400_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1400)
      (fun v ↦ residualKernel.profStage1 v 1400) 1400 nodeLit1400 = true := by
  decide +kernel

/-- The packed pairings at the node `1401`. -/
def nodeLit1401 : ℕ := precomputed% 26775 0xbf834dfd06eb8b88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1401)
    (fun v ↦ residualKernel.profStage1 v 1401) 1401)

/-- The check of the node `1401`. -/
theorem nodeLit1401_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1401)
      (fun v ↦ residualKernel.profStage1 v 1401) 1401 nodeLit1401 = true := by
  decide +kernel

/-- The packed pairings at the node `1402`. -/
def nodeLit1402 : ℕ := precomputed% 26775 0xf2d03bccc8cff712
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1402)
    (fun v ↦ residualKernel.profStage1 v 1402) 1402)

/-- The check of the node `1402`. -/
theorem nodeLit1402_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1402)
      (fun v ↦ residualKernel.profStage1 v 1402) 1402 nodeLit1402 = true := by
  decide +kernel

/-- The packed pairings at the node `1403`. -/
def nodeLit1403 : ℕ := precomputed% 26775 0xf5b94eb9b268aae6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1403)
    (fun v ↦ residualKernel.profStage1 v 1403) 1403)

/-- The check of the node `1403`. -/
theorem nodeLit1403_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1403)
      (fun v ↦ residualKernel.profStage1 v 1403) 1403 nodeLit1403 = true := by
  decide +kernel

/-- The packed pairings at the node `1404`. -/
def nodeLit1404 : ℕ := precomputed% 26775 0xf4456474d8a258f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1404)
    (fun v ↦ residualKernel.profStage1 v 1404) 1404)

/-- The check of the node `1404`. -/
theorem nodeLit1404_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1404)
      (fun v ↦ residualKernel.profStage1 v 1404) 1404 nodeLit1404 = true := by
  decide +kernel

/-- The packed pairings at the node `1405`. -/
def nodeLit1405 : ℕ := precomputed% 26775 0x0f98546369c75017
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1405)
    (fun v ↦ residualKernel.profStage1 v 1405) 1405)

/-- The check of the node `1405`. -/
theorem nodeLit1405_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1405)
      (fun v ↦ residualKernel.profStage1 v 1405) 1405 nodeLit1405 = true := by
  decide +kernel

/-- The packed pairings at the node `1406`. -/
def nodeLit1406 : ℕ := precomputed% 26775 0x199086d24f4d95c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1406)
    (fun v ↦ residualKernel.profStage1 v 1406) 1406)

/-- The check of the node `1406`. -/
theorem nodeLit1406_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1406)
      (fun v ↦ residualKernel.profStage1 v 1406) 1406 nodeLit1406 = true := by
  decide +kernel

/-- The packed pairings at the node `1407`. -/
def nodeLit1407 : ℕ := precomputed% 26775 0x0c2d594527bf45e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1407)
    (fun v ↦ residualKernel.profStage1 v 1407) 1407)

/-- The check of the node `1407`. -/
theorem nodeLit1407_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1407)
      (fun v ↦ residualKernel.profStage1 v 1407) 1407 nodeLit1407 = true := by
  decide +kernel

/-- The packed pairings at the node `1408`. -/
def nodeLit1408 : ℕ := precomputed% 26775 0xe810ae7ab4d09a1c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1408)
    (fun v ↦ residualKernel.profStage1 v 1408) 1408)

/-- The check of the node `1408`. -/
theorem nodeLit1408_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1408)
      (fun v ↦ residualKernel.profStage1 v 1408) 1408 nodeLit1408 = true := by
  decide +kernel

/-- The packed pairings at the node `1409`. -/
def nodeLit1409 : ℕ := precomputed% 26775 0x7452120f2e0cbe55
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1409)
    (fun v ↦ residualKernel.profStage1 v 1409) 1409)

/-- The check of the node `1409`. -/
theorem nodeLit1409_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1409)
      (fun v ↦ residualKernel.profStage1 v 1409) 1409 nodeLit1409 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
