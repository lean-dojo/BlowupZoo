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
# The residual pairings of the lower family at the nodes 570 to 584

For every node `j` of this range, `nodeLit570` to `nodeLit584` store the packed pairings of the 25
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

/-- The packed pairings at the node `570`. -/
def nodeLit570 : ℕ := precomputed% 26775 0x0602263e5f662331
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 570)
    (fun v ↦ residualKernel.profStage1 v 570) 570)

/-- The check of the node `570`. -/
theorem nodeLit570_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 570)
      (fun v ↦ residualKernel.profStage1 v 570) 570 nodeLit570 = true := by
  decide +kernel

/-- The packed pairings at the node `571`. -/
def nodeLit571 : ℕ := precomputed% 26775 0x00c10e1a7cb151e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 571)
    (fun v ↦ residualKernel.profStage1 v 571) 571)

/-- The check of the node `571`. -/
theorem nodeLit571_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 571)
      (fun v ↦ residualKernel.profStage1 v 571) 571 nodeLit571 = true := by
  decide +kernel

/-- The packed pairings at the node `572`. -/
def nodeLit572 : ℕ := precomputed% 26775 0xcad9e8eb0e7833e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 572)
    (fun v ↦ residualKernel.profStage1 v 572) 572)

/-- The check of the node `572`. -/
theorem nodeLit572_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 572)
      (fun v ↦ residualKernel.profStage1 v 572) 572 nodeLit572 = true := by
  decide +kernel

/-- The packed pairings at the node `573`. -/
def nodeLit573 : ℕ := precomputed% 26775 0x28299c419b443902
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 573)
    (fun v ↦ residualKernel.profStage1 v 573) 573)

/-- The check of the node `573`. -/
theorem nodeLit573_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 573)
      (fun v ↦ residualKernel.profStage1 v 573) 573 nodeLit573 = true := by
  decide +kernel

/-- The packed pairings at the node `574`. -/
def nodeLit574 : ℕ := precomputed% 26775 0xf53f3ecaa9a8a313
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 574)
    (fun v ↦ residualKernel.profStage1 v 574) 574)

/-- The check of the node `574`. -/
theorem nodeLit574_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 574)
      (fun v ↦ residualKernel.profStage1 v 574) 574 nodeLit574 = true := by
  decide +kernel

/-- The packed pairings at the node `575`. -/
def nodeLit575 : ℕ := precomputed% 26775 0xb2be0d219a7f01db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 575)
    (fun v ↦ residualKernel.profStage1 v 575) 575)

/-- The check of the node `575`. -/
theorem nodeLit575_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 575)
      (fun v ↦ residualKernel.profStage1 v 575) 575 nodeLit575 = true := by
  decide +kernel

/-- The packed pairings at the node `576`. -/
def nodeLit576 : ℕ := precomputed% 26775 0x88e5823cd563bce5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 576)
    (fun v ↦ residualKernel.profStage1 v 576) 576)

/-- The check of the node `576`. -/
theorem nodeLit576_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 576)
      (fun v ↦ residualKernel.profStage1 v 576) 576 nodeLit576 = true := by
  decide +kernel

/-- The packed pairings at the node `577`. -/
def nodeLit577 : ℕ := precomputed% 26775 0x0f500fa8473bdf5b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 577)
    (fun v ↦ residualKernel.profStage1 v 577) 577)

/-- The check of the node `577`. -/
theorem nodeLit577_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 577)
      (fun v ↦ residualKernel.profStage1 v 577) 577 nodeLit577 = true := by
  decide +kernel

/-- The packed pairings at the node `578`. -/
def nodeLit578 : ℕ := precomputed% 26775 0x9136a1aac782d63b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 578)
    (fun v ↦ residualKernel.profStage1 v 578) 578)

/-- The check of the node `578`. -/
theorem nodeLit578_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 578)
      (fun v ↦ residualKernel.profStage1 v 578) 578 nodeLit578 = true := by
  decide +kernel

/-- The packed pairings at the node `579`. -/
def nodeLit579 : ℕ := precomputed% 26775 0xccc6e9c7d1ad00ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 579)
    (fun v ↦ residualKernel.profStage1 v 579) 579)

/-- The check of the node `579`. -/
theorem nodeLit579_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 579)
      (fun v ↦ residualKernel.profStage1 v 579) 579 nodeLit579 = true := by
  decide +kernel

/-- The packed pairings at the node `580`. -/
def nodeLit580 : ℕ := precomputed% 26775 0xb87e495fcdb8c4d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 580)
    (fun v ↦ residualKernel.profStage1 v 580) 580)

/-- The check of the node `580`. -/
theorem nodeLit580_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 580)
      (fun v ↦ residualKernel.profStage1 v 580) 580 nodeLit580 = true := by
  decide +kernel

/-- The packed pairings at the node `581`. -/
def nodeLit581 : ℕ := precomputed% 26775 0x202c34bf33cb62ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 581)
    (fun v ↦ residualKernel.profStage1 v 581) 581)

/-- The check of the node `581`. -/
theorem nodeLit581_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 581)
      (fun v ↦ residualKernel.profStage1 v 581) 581 nodeLit581 = true := by
  decide +kernel

/-- The packed pairings at the node `582`. -/
def nodeLit582 : ℕ := precomputed% 26775 0x165d9ddb8d1fd88b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 582)
    (fun v ↦ residualKernel.profStage1 v 582) 582)

/-- The check of the node `582`. -/
theorem nodeLit582_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 582)
      (fun v ↦ residualKernel.profStage1 v 582) 582 nodeLit582 = true := by
  decide +kernel

/-- The packed pairings at the node `583`. -/
def nodeLit583 : ℕ := precomputed% 26775 0x2e3e2415f6f382c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 583)
    (fun v ↦ residualKernel.profStage1 v 583) 583)

/-- The check of the node `583`. -/
theorem nodeLit583_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 583)
      (fun v ↦ residualKernel.profStage1 v 583) 583 nodeLit583 = true := by
  decide +kernel

/-- The packed pairings at the node `584`. -/
def nodeLit584 : ℕ := precomputed% 26775 0x2e07539e9d940fd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 584)
    (fun v ↦ residualKernel.profStage1 v 584) 584)

/-- The check of the node `584`. -/
theorem nodeLit584_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 584)
      (fun v ↦ residualKernel.profStage1 v 584) 584 nodeLit584 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
