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
# The residual pairings of the lower family at the nodes 465 to 479

For every node `j` of this range, `nodeLit465` to `nodeLit479` store the packed pairings of the 25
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

/-- The packed pairings at the node `465`. -/
def nodeLit465 : ℕ := precomputed% 26775 0xc31cea054fb1bfd0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 465)
    (fun v ↦ residualKernel.profStage1 v 465) 465)

/-- The check of the node `465`. -/
theorem nodeLit465_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 465)
      (fun v ↦ residualKernel.profStage1 v 465) 465 nodeLit465 = true := by
  decide +kernel

/-- The packed pairings at the node `466`. -/
def nodeLit466 : ℕ := precomputed% 26775 0xad03481deba05b8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 466)
    (fun v ↦ residualKernel.profStage1 v 466) 466)

/-- The check of the node `466`. -/
theorem nodeLit466_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 466)
      (fun v ↦ residualKernel.profStage1 v 466) 466 nodeLit466 = true := by
  decide +kernel

/-- The packed pairings at the node `467`. -/
def nodeLit467 : ℕ := precomputed% 26775 0x55f34e5f9c123a97
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 467)
    (fun v ↦ residualKernel.profStage1 v 467) 467)

/-- The check of the node `467`. -/
theorem nodeLit467_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 467)
      (fun v ↦ residualKernel.profStage1 v 467) 467 nodeLit467 = true := by
  decide +kernel

/-- The packed pairings at the node `468`. -/
def nodeLit468 : ℕ := precomputed% 26775 0xd77324112a18add9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 468)
    (fun v ↦ residualKernel.profStage1 v 468) 468)

/-- The check of the node `468`. -/
theorem nodeLit468_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 468)
      (fun v ↦ residualKernel.profStage1 v 468) 468 nodeLit468 = true := by
  decide +kernel

/-- The packed pairings at the node `469`. -/
def nodeLit469 : ℕ := precomputed% 26775 0x6f653e635bedb550
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 469)
    (fun v ↦ residualKernel.profStage1 v 469) 469)

/-- The check of the node `469`. -/
theorem nodeLit469_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 469)
      (fun v ↦ residualKernel.profStage1 v 469) 469 nodeLit469 = true := by
  decide +kernel

/-- The packed pairings at the node `470`. -/
def nodeLit470 : ℕ := precomputed% 26775 0xb35ec3d513bef0a0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 470)
    (fun v ↦ residualKernel.profStage1 v 470) 470)

/-- The check of the node `470`. -/
theorem nodeLit470_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 470)
      (fun v ↦ residualKernel.profStage1 v 470) 470 nodeLit470 = true := by
  decide +kernel

/-- The packed pairings at the node `471`. -/
def nodeLit471 : ℕ := precomputed% 26775 0xb7715fef368222d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 471)
    (fun v ↦ residualKernel.profStage1 v 471) 471)

/-- The check of the node `471`. -/
theorem nodeLit471_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 471)
      (fun v ↦ residualKernel.profStage1 v 471) 471 nodeLit471 = true := by
  decide +kernel

/-- The packed pairings at the node `472`. -/
def nodeLit472 : ℕ := precomputed% 26775 0xc70c643ea9cd5f54
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 472)
    (fun v ↦ residualKernel.profStage1 v 472) 472)

/-- The check of the node `472`. -/
theorem nodeLit472_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 472)
      (fun v ↦ residualKernel.profStage1 v 472) 472 nodeLit472 = true := by
  decide +kernel

/-- The packed pairings at the node `473`. -/
def nodeLit473 : ℕ := precomputed% 26775 0x43fcc88d87c81ead
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 473)
    (fun v ↦ residualKernel.profStage1 v 473) 473)

/-- The check of the node `473`. -/
theorem nodeLit473_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 473)
      (fun v ↦ residualKernel.profStage1 v 473) 473 nodeLit473 = true := by
  decide +kernel

/-- The packed pairings at the node `474`. -/
def nodeLit474 : ℕ := precomputed% 26775 0x249325a27c007092
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 474)
    (fun v ↦ residualKernel.profStage1 v 474) 474)

/-- The check of the node `474`. -/
theorem nodeLit474_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 474)
      (fun v ↦ residualKernel.profStage1 v 474) 474 nodeLit474 = true := by
  decide +kernel

/-- The packed pairings at the node `475`. -/
def nodeLit475 : ℕ := precomputed% 26775 0x49c9df08da0c0106
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 475)
    (fun v ↦ residualKernel.profStage1 v 475) 475)

/-- The check of the node `475`. -/
theorem nodeLit475_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 475)
      (fun v ↦ residualKernel.profStage1 v 475) 475 nodeLit475 = true := by
  decide +kernel

/-- The packed pairings at the node `476`. -/
def nodeLit476 : ℕ := precomputed% 26775 0x3f576b579ef09730
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 476)
    (fun v ↦ residualKernel.profStage1 v 476) 476)

/-- The check of the node `476`. -/
theorem nodeLit476_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 476)
      (fun v ↦ residualKernel.profStage1 v 476) 476 nodeLit476 = true := by
  decide +kernel

/-- The packed pairings at the node `477`. -/
def nodeLit477 : ℕ := precomputed% 26775 0xcd8a6f74b685d08c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 477)
    (fun v ↦ residualKernel.profStage1 v 477) 477)

/-- The check of the node `477`. -/
theorem nodeLit477_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 477)
      (fun v ↦ residualKernel.profStage1 v 477) 477 nodeLit477 = true := by
  decide +kernel

/-- The packed pairings at the node `478`. -/
def nodeLit478 : ℕ := precomputed% 26775 0xb32fb34414d6b64b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 478)
    (fun v ↦ residualKernel.profStage1 v 478) 478)

/-- The check of the node `478`. -/
theorem nodeLit478_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 478)
      (fun v ↦ residualKernel.profStage1 v 478) 478 nodeLit478 = true := by
  decide +kernel

/-- The packed pairings at the node `479`. -/
def nodeLit479 : ℕ := precomputed% 26775 0xa3cd217f1f655a6f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 479)
    (fun v ↦ residualKernel.profStage1 v 479) 479)

/-- The check of the node `479`. -/
theorem nodeLit479_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 479)
      (fun v ↦ residualKernel.profStage1 v 479) 479 nodeLit479 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
