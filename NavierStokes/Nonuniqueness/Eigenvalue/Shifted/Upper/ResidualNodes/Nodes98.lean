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
# The residual pairings of the upper family at the nodes 1470 to 1484

For every node `j` of this range, `nodeLit1470` to `nodeLit1484` store the packed pairings of the 25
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

/-- The packed pairings at the node `1470`. -/
def nodeLit1470 : ℕ := precomputed% 26775 0xf0e9de4b0ca87cc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
    (fun v ↦ residualKernel.profStage1 v 1470) 1470)

/-- The check of the node `1470`. -/
theorem nodeLit1470_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
      (fun v ↦ residualKernel.profStage1 v 1470) 1470 nodeLit1470 = true := by
  decide +kernel

/-- The packed pairings at the node `1471`. -/
def nodeLit1471 : ℕ := precomputed% 26775 0x29e23ed82f36d98d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
    (fun v ↦ residualKernel.profStage1 v 1471) 1471)

/-- The check of the node `1471`. -/
theorem nodeLit1471_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
      (fun v ↦ residualKernel.profStage1 v 1471) 1471 nodeLit1471 = true := by
  decide +kernel

/-- The packed pairings at the node `1472`. -/
def nodeLit1472 : ℕ := precomputed% 26775 0x6947f1a822cf7e99
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
    (fun v ↦ residualKernel.profStage1 v 1472) 1472)

/-- The check of the node `1472`. -/
theorem nodeLit1472_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
      (fun v ↦ residualKernel.profStage1 v 1472) 1472 nodeLit1472 = true := by
  decide +kernel

/-- The packed pairings at the node `1473`. -/
def nodeLit1473 : ℕ := precomputed% 26775 0x4ad4bfa430ebccdb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
    (fun v ↦ residualKernel.profStage1 v 1473) 1473)

/-- The check of the node `1473`. -/
theorem nodeLit1473_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
      (fun v ↦ residualKernel.profStage1 v 1473) 1473 nodeLit1473 = true := by
  decide +kernel

/-- The packed pairings at the node `1474`. -/
def nodeLit1474 : ℕ := precomputed% 26775 0xfcb9a2bd12a7996f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
    (fun v ↦ residualKernel.profStage1 v 1474) 1474)

/-- The check of the node `1474`. -/
theorem nodeLit1474_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
      (fun v ↦ residualKernel.profStage1 v 1474) 1474 nodeLit1474 = true := by
  decide +kernel

/-- The packed pairings at the node `1475`. -/
def nodeLit1475 : ℕ := precomputed% 26775 0x8a6ddad64ffae865
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
    (fun v ↦ residualKernel.profStage1 v 1475) 1475)

/-- The check of the node `1475`. -/
theorem nodeLit1475_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
      (fun v ↦ residualKernel.profStage1 v 1475) 1475 nodeLit1475 = true := by
  decide +kernel

/-- The packed pairings at the node `1476`. -/
def nodeLit1476 : ℕ := precomputed% 26775 0xcd226cd1ccb7068b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
    (fun v ↦ residualKernel.profStage1 v 1476) 1476)

/-- The check of the node `1476`. -/
theorem nodeLit1476_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
      (fun v ↦ residualKernel.profStage1 v 1476) 1476 nodeLit1476 = true := by
  decide +kernel

/-- The packed pairings at the node `1477`. -/
def nodeLit1477 : ℕ := precomputed% 26775 0x515d94438c44e623
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
    (fun v ↦ residualKernel.profStage1 v 1477) 1477)

/-- The check of the node `1477`. -/
theorem nodeLit1477_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
      (fun v ↦ residualKernel.profStage1 v 1477) 1477 nodeLit1477 = true := by
  decide +kernel

/-- The packed pairings at the node `1478`. -/
def nodeLit1478 : ℕ := precomputed% 26775 0x971827cd4635c85e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
    (fun v ↦ residualKernel.profStage1 v 1478) 1478)

/-- The check of the node `1478`. -/
theorem nodeLit1478_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
      (fun v ↦ residualKernel.profStage1 v 1478) 1478 nodeLit1478 = true := by
  decide +kernel

/-- The packed pairings at the node `1479`. -/
def nodeLit1479 : ℕ := precomputed% 26775 0x601cce7c420532bb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
    (fun v ↦ residualKernel.profStage1 v 1479) 1479)

/-- The check of the node `1479`. -/
theorem nodeLit1479_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
      (fun v ↦ residualKernel.profStage1 v 1479) 1479 nodeLit1479 = true := by
  decide +kernel

/-- The packed pairings at the node `1480`. -/
def nodeLit1480 : ℕ := precomputed% 26775 0x9ad9475f87bac950
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
    (fun v ↦ residualKernel.profStage1 v 1480) 1480)

/-- The check of the node `1480`. -/
theorem nodeLit1480_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
      (fun v ↦ residualKernel.profStage1 v 1480) 1480 nodeLit1480 = true := by
  decide +kernel

/-- The packed pairings at the node `1481`. -/
def nodeLit1481 : ℕ := precomputed% 26775 0xfc73b95f791529ce
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
    (fun v ↦ residualKernel.profStage1 v 1481) 1481)

/-- The check of the node `1481`. -/
theorem nodeLit1481_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
      (fun v ↦ residualKernel.profStage1 v 1481) 1481 nodeLit1481 = true := by
  decide +kernel

/-- The packed pairings at the node `1482`. -/
def nodeLit1482 : ℕ := precomputed% 26775 0xf7c7d22c6b8ae488
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
    (fun v ↦ residualKernel.profStage1 v 1482) 1482)

/-- The check of the node `1482`. -/
theorem nodeLit1482_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
      (fun v ↦ residualKernel.profStage1 v 1482) 1482 nodeLit1482 = true := by
  decide +kernel

/-- The packed pairings at the node `1483`. -/
def nodeLit1483 : ℕ := precomputed% 26775 0x17d8c1aaacacc25e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
    (fun v ↦ residualKernel.profStage1 v 1483) 1483)

/-- The check of the node `1483`. -/
theorem nodeLit1483_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
      (fun v ↦ residualKernel.profStage1 v 1483) 1483 nodeLit1483 = true := by
  decide +kernel

/-- The packed pairings at the node `1484`. -/
def nodeLit1484 : ℕ := precomputed% 26775 0x6ab86ac7da0ca164
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
    (fun v ↦ residualKernel.profStage1 v 1484) 1484)

/-- The check of the node `1484`. -/
theorem nodeLit1484_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
      (fun v ↦ residualKernel.profStage1 v 1484) 1484 nodeLit1484 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
