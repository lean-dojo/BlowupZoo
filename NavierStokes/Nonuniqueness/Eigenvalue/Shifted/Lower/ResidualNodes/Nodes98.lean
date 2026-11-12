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
# The residual pairings of the lower family at the nodes 1470 to 1484

For every node `j` of this range, `nodeLit1470` to `nodeLit1484` store the packed pairings of the 25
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

/-- The packed pairings at the node `1470`. -/
def nodeLit1470 : ℕ := precomputed% 26775 0x78c218cb149ccb2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
    (fun v ↦ residualKernel.profStage1 v 1470) 1470)

/-- The check of the node `1470`. -/
theorem nodeLit1470_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
      (fun v ↦ residualKernel.profStage1 v 1470) 1470 nodeLit1470 = true := by
  decide +kernel

/-- The packed pairings at the node `1471`. -/
def nodeLit1471 : ℕ := precomputed% 26775 0x4e617d1bda195773
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
    (fun v ↦ residualKernel.profStage1 v 1471) 1471)

/-- The check of the node `1471`. -/
theorem nodeLit1471_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
      (fun v ↦ residualKernel.profStage1 v 1471) 1471 nodeLit1471 = true := by
  decide +kernel

/-- The packed pairings at the node `1472`. -/
def nodeLit1472 : ℕ := precomputed% 26775 0xfa5615ecd679fa8c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
    (fun v ↦ residualKernel.profStage1 v 1472) 1472)

/-- The check of the node `1472`. -/
theorem nodeLit1472_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
      (fun v ↦ residualKernel.profStage1 v 1472) 1472 nodeLit1472 = true := by
  decide +kernel

/-- The packed pairings at the node `1473`. -/
def nodeLit1473 : ℕ := precomputed% 26775 0x1a299a29e6914111
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
    (fun v ↦ residualKernel.profStage1 v 1473) 1473)

/-- The check of the node `1473`. -/
theorem nodeLit1473_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
      (fun v ↦ residualKernel.profStage1 v 1473) 1473 nodeLit1473 = true := by
  decide +kernel

/-- The packed pairings at the node `1474`. -/
def nodeLit1474 : ℕ := precomputed% 26775 0x2a26a65c419d338f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
    (fun v ↦ residualKernel.profStage1 v 1474) 1474)

/-- The check of the node `1474`. -/
theorem nodeLit1474_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
      (fun v ↦ residualKernel.profStage1 v 1474) 1474 nodeLit1474 = true := by
  decide +kernel

/-- The packed pairings at the node `1475`. -/
def nodeLit1475 : ℕ := precomputed% 26775 0x2790b1a3850e41af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
    (fun v ↦ residualKernel.profStage1 v 1475) 1475)

/-- The check of the node `1475`. -/
theorem nodeLit1475_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
      (fun v ↦ residualKernel.profStage1 v 1475) 1475 nodeLit1475 = true := by
  decide +kernel

/-- The packed pairings at the node `1476`. -/
def nodeLit1476 : ℕ := precomputed% 26775 0x841ac7138f086d19
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
    (fun v ↦ residualKernel.profStage1 v 1476) 1476)

/-- The check of the node `1476`. -/
theorem nodeLit1476_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
      (fun v ↦ residualKernel.profStage1 v 1476) 1476 nodeLit1476 = true := by
  decide +kernel

/-- The packed pairings at the node `1477`. -/
def nodeLit1477 : ℕ := precomputed% 26775 0x653be30db0414b4d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
    (fun v ↦ residualKernel.profStage1 v 1477) 1477)

/-- The check of the node `1477`. -/
theorem nodeLit1477_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
      (fun v ↦ residualKernel.profStage1 v 1477) 1477 nodeLit1477 = true := by
  decide +kernel

/-- The packed pairings at the node `1478`. -/
def nodeLit1478 : ℕ := precomputed% 26775 0x79bece5c9bb54dcf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
    (fun v ↦ residualKernel.profStage1 v 1478) 1478)

/-- The check of the node `1478`. -/
theorem nodeLit1478_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
      (fun v ↦ residualKernel.profStage1 v 1478) 1478 nodeLit1478 = true := by
  decide +kernel

/-- The packed pairings at the node `1479`. -/
def nodeLit1479 : ℕ := precomputed% 26775 0xcbfe056aa359970a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
    (fun v ↦ residualKernel.profStage1 v 1479) 1479)

/-- The check of the node `1479`. -/
theorem nodeLit1479_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
      (fun v ↦ residualKernel.profStage1 v 1479) 1479 nodeLit1479 = true := by
  decide +kernel

/-- The packed pairings at the node `1480`. -/
def nodeLit1480 : ℕ := precomputed% 26775 0x1450eb8261207b2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
    (fun v ↦ residualKernel.profStage1 v 1480) 1480)

/-- The check of the node `1480`. -/
theorem nodeLit1480_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
      (fun v ↦ residualKernel.profStage1 v 1480) 1480 nodeLit1480 = true := by
  decide +kernel

/-- The packed pairings at the node `1481`. -/
def nodeLit1481 : ℕ := precomputed% 26775 0xc90ef1f1f42e5914
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
    (fun v ↦ residualKernel.profStage1 v 1481) 1481)

/-- The check of the node `1481`. -/
theorem nodeLit1481_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
      (fun v ↦ residualKernel.profStage1 v 1481) 1481 nodeLit1481 = true := by
  decide +kernel

/-- The packed pairings at the node `1482`. -/
def nodeLit1482 : ℕ := precomputed% 26775 0xda818bc592a7c5d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
    (fun v ↦ residualKernel.profStage1 v 1482) 1482)

/-- The check of the node `1482`. -/
theorem nodeLit1482_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
      (fun v ↦ residualKernel.profStage1 v 1482) 1482 nodeLit1482 = true := by
  decide +kernel

/-- The packed pairings at the node `1483`. -/
def nodeLit1483 : ℕ := precomputed% 26775 0xaf0b89e5c4a63c9f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
    (fun v ↦ residualKernel.profStage1 v 1483) 1483)

/-- The check of the node `1483`. -/
theorem nodeLit1483_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
      (fun v ↦ residualKernel.profStage1 v 1483) 1483 nodeLit1483 = true := by
  decide +kernel

/-- The packed pairings at the node `1484`. -/
def nodeLit1484 : ℕ := precomputed% 26775 0x408b1306a2d43fde
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
    (fun v ↦ residualKernel.profStage1 v 1484) 1484)

/-- The check of the node `1484`. -/
theorem nodeLit1484_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
      (fun v ↦ residualKernel.profStage1 v 1484) 1484 nodeLit1484 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
