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
# The residual pairings of the upper family at the nodes 390 to 404

For every node `j` of this range, `nodeLit390` to `nodeLit404` store the packed pairings of the 25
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

/-- The packed pairings at the node `390`. -/
def nodeLit390 : ℕ := precomputed% 26775 0x0da551ae52b0f658
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 390)
    (fun v ↦ residualKernel.profStage1 v 390) 390)

/-- The check of the node `390`. -/
theorem nodeLit390_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 390)
      (fun v ↦ residualKernel.profStage1 v 390) 390 nodeLit390 = true := by
  decide +kernel

/-- The packed pairings at the node `391`. -/
def nodeLit391 : ℕ := precomputed% 26775 0x92c53d49d85c6eef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 391)
    (fun v ↦ residualKernel.profStage1 v 391) 391)

/-- The check of the node `391`. -/
theorem nodeLit391_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 391)
      (fun v ↦ residualKernel.profStage1 v 391) 391 nodeLit391 = true := by
  decide +kernel

/-- The packed pairings at the node `392`. -/
def nodeLit392 : ℕ := precomputed% 26775 0x6ef68ddff0b46e40
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 392)
    (fun v ↦ residualKernel.profStage1 v 392) 392)

/-- The check of the node `392`. -/
theorem nodeLit392_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 392)
      (fun v ↦ residualKernel.profStage1 v 392) 392 nodeLit392 = true := by
  decide +kernel

/-- The packed pairings at the node `393`. -/
def nodeLit393 : ℕ := precomputed% 26775 0x296298c5bcf75dc4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 393)
    (fun v ↦ residualKernel.profStage1 v 393) 393)

/-- The check of the node `393`. -/
theorem nodeLit393_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 393)
      (fun v ↦ residualKernel.profStage1 v 393) 393 nodeLit393 = true := by
  decide +kernel

/-- The packed pairings at the node `394`. -/
def nodeLit394 : ℕ := precomputed% 26775 0x9f9565cc844ee292
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 394)
    (fun v ↦ residualKernel.profStage1 v 394) 394)

/-- The check of the node `394`. -/
theorem nodeLit394_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 394)
      (fun v ↦ residualKernel.profStage1 v 394) 394 nodeLit394 = true := by
  decide +kernel

/-- The packed pairings at the node `395`. -/
def nodeLit395 : ℕ := precomputed% 26775 0xde95abbe2def3d41
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 395)
    (fun v ↦ residualKernel.profStage1 v 395) 395)

/-- The check of the node `395`. -/
theorem nodeLit395_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 395)
      (fun v ↦ residualKernel.profStage1 v 395) 395 nodeLit395 = true := by
  decide +kernel

/-- The packed pairings at the node `396`. -/
def nodeLit396 : ℕ := precomputed% 26775 0xd2c135acf4157a86
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 396)
    (fun v ↦ residualKernel.profStage1 v 396) 396)

/-- The check of the node `396`. -/
theorem nodeLit396_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 396)
      (fun v ↦ residualKernel.profStage1 v 396) 396 nodeLit396 = true := by
  decide +kernel

/-- The packed pairings at the node `397`. -/
def nodeLit397 : ℕ := precomputed% 26775 0x5490703639fd909f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 397)
    (fun v ↦ residualKernel.profStage1 v 397) 397)

/-- The check of the node `397`. -/
theorem nodeLit397_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 397)
      (fun v ↦ residualKernel.profStage1 v 397) 397 nodeLit397 = true := by
  decide +kernel

/-- The packed pairings at the node `398`. -/
def nodeLit398 : ℕ := precomputed% 26775 0x777febccdd43ccbb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 398)
    (fun v ↦ residualKernel.profStage1 v 398) 398)

/-- The check of the node `398`. -/
theorem nodeLit398_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 398)
      (fun v ↦ residualKernel.profStage1 v 398) 398 nodeLit398 = true := by
  decide +kernel

/-- The packed pairings at the node `399`. -/
def nodeLit399 : ℕ := precomputed% 26775 0x513d7e37df2ce85b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 399)
    (fun v ↦ residualKernel.profStage1 v 399) 399)

/-- The check of the node `399`. -/
theorem nodeLit399_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 399)
      (fun v ↦ residualKernel.profStage1 v 399) 399 nodeLit399 = true := by
  decide +kernel

/-- The packed pairings at the node `400`. -/
def nodeLit400 : ℕ := precomputed% 26775 0x0130a05a753f8336
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 400)
    (fun v ↦ residualKernel.profStage1 v 400) 400)

/-- The check of the node `400`. -/
theorem nodeLit400_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 400)
      (fun v ↦ residualKernel.profStage1 v 400) 400 nodeLit400 = true := by
  decide +kernel

/-- The packed pairings at the node `401`. -/
def nodeLit401 : ℕ := precomputed% 26775 0x6309d7df5f938344
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 401)
    (fun v ↦ residualKernel.profStage1 v 401) 401)

/-- The check of the node `401`. -/
theorem nodeLit401_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 401)
      (fun v ↦ residualKernel.profStage1 v 401) 401 nodeLit401 = true := by
  decide +kernel

/-- The packed pairings at the node `402`. -/
def nodeLit402 : ℕ := precomputed% 26775 0xd0677f8af3eb57b8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 402)
    (fun v ↦ residualKernel.profStage1 v 402) 402)

/-- The check of the node `402`. -/
theorem nodeLit402_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 402)
      (fun v ↦ residualKernel.profStage1 v 402) 402 nodeLit402 = true := by
  decide +kernel

/-- The packed pairings at the node `403`. -/
def nodeLit403 : ℕ := precomputed% 26775 0xdd1ef75c96bd9e4d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 403)
    (fun v ↦ residualKernel.profStage1 v 403) 403)

/-- The check of the node `403`. -/
theorem nodeLit403_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 403)
      (fun v ↦ residualKernel.profStage1 v 403) 403 nodeLit403 = true := by
  decide +kernel

/-- The packed pairings at the node `404`. -/
def nodeLit404 : ℕ := precomputed% 26775 0xd15140e17aad833e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 404)
    (fun v ↦ residualKernel.profStage1 v 404) 404)

/-- The check of the node `404`. -/
theorem nodeLit404_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 404)
      (fun v ↦ residualKernel.profStage1 v 404) 404 nodeLit404 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
