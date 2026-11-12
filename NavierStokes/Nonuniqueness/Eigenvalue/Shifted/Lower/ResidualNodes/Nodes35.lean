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
# The residual pairings of the lower family at the nodes 525 to 539

For every node `j` of this range, `nodeLit525` to `nodeLit539` store the packed pairings of the 25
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

/-- The packed pairings at the node `525`. -/
def nodeLit525 : ℕ := precomputed% 26775 0x0466af5e914dffb9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 525)
    (fun v ↦ residualKernel.profStage1 v 525) 525)

/-- The check of the node `525`. -/
theorem nodeLit525_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 525)
      (fun v ↦ residualKernel.profStage1 v 525) 525 nodeLit525 = true := by
  decide +kernel

/-- The packed pairings at the node `526`. -/
def nodeLit526 : ℕ := precomputed% 26775 0x9c381b3cd67ecec3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 526)
    (fun v ↦ residualKernel.profStage1 v 526) 526)

/-- The check of the node `526`. -/
theorem nodeLit526_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 526)
      (fun v ↦ residualKernel.profStage1 v 526) 526 nodeLit526 = true := by
  decide +kernel

/-- The packed pairings at the node `527`. -/
def nodeLit527 : ℕ := precomputed% 26775 0x7d61aaf6537d658e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 527)
    (fun v ↦ residualKernel.profStage1 v 527) 527)

/-- The check of the node `527`. -/
theorem nodeLit527_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 527)
      (fun v ↦ residualKernel.profStage1 v 527) 527 nodeLit527 = true := by
  decide +kernel

/-- The packed pairings at the node `528`. -/
def nodeLit528 : ℕ := precomputed% 26775 0x1c69daaf33eb9ffb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 528)
    (fun v ↦ residualKernel.profStage1 v 528) 528)

/-- The check of the node `528`. -/
theorem nodeLit528_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 528)
      (fun v ↦ residualKernel.profStage1 v 528) 528 nodeLit528 = true := by
  decide +kernel

/-- The packed pairings at the node `529`. -/
def nodeLit529 : ℕ := precomputed% 26775 0xcd62e1025cd842d7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 529)
    (fun v ↦ residualKernel.profStage1 v 529) 529)

/-- The check of the node `529`. -/
theorem nodeLit529_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 529)
      (fun v ↦ residualKernel.profStage1 v 529) 529 nodeLit529 = true := by
  decide +kernel

/-- The packed pairings at the node `530`. -/
def nodeLit530 : ℕ := precomputed% 26775 0x40f7ec865c23df0f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 530)
    (fun v ↦ residualKernel.profStage1 v 530) 530)

/-- The check of the node `530`. -/
theorem nodeLit530_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 530)
      (fun v ↦ residualKernel.profStage1 v 530) 530 nodeLit530 = true := by
  decide +kernel

/-- The packed pairings at the node `531`. -/
def nodeLit531 : ℕ := precomputed% 26775 0x1b956086dc5d72b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 531)
    (fun v ↦ residualKernel.profStage1 v 531) 531)

/-- The check of the node `531`. -/
theorem nodeLit531_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 531)
      (fun v ↦ residualKernel.profStage1 v 531) 531 nodeLit531 = true := by
  decide +kernel

/-- The packed pairings at the node `532`. -/
def nodeLit532 : ℕ := precomputed% 26775 0xd914dd91a738ca95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 532)
    (fun v ↦ residualKernel.profStage1 v 532) 532)

/-- The check of the node `532`. -/
theorem nodeLit532_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 532)
      (fun v ↦ residualKernel.profStage1 v 532) 532 nodeLit532 = true := by
  decide +kernel

/-- The packed pairings at the node `533`. -/
def nodeLit533 : ℕ := precomputed% 26775 0xe86952cb2a88ae63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 533)
    (fun v ↦ residualKernel.profStage1 v 533) 533)

/-- The check of the node `533`. -/
theorem nodeLit533_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 533)
      (fun v ↦ residualKernel.profStage1 v 533) 533 nodeLit533 = true := by
  decide +kernel

/-- The packed pairings at the node `534`. -/
def nodeLit534 : ℕ := precomputed% 26775 0x9b32d295b5ed6ef5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 534)
    (fun v ↦ residualKernel.profStage1 v 534) 534)

/-- The check of the node `534`. -/
theorem nodeLit534_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 534)
      (fun v ↦ residualKernel.profStage1 v 534) 534 nodeLit534 = true := by
  decide +kernel

/-- The packed pairings at the node `535`. -/
def nodeLit535 : ℕ := precomputed% 26775 0x8c8108781730f92f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 535)
    (fun v ↦ residualKernel.profStage1 v 535) 535)

/-- The check of the node `535`. -/
theorem nodeLit535_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 535)
      (fun v ↦ residualKernel.profStage1 v 535) 535 nodeLit535 = true := by
  decide +kernel

/-- The packed pairings at the node `536`. -/
def nodeLit536 : ℕ := precomputed% 26775 0x3c610d6502551f35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 536)
    (fun v ↦ residualKernel.profStage1 v 536) 536)

/-- The check of the node `536`. -/
theorem nodeLit536_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 536)
      (fun v ↦ residualKernel.profStage1 v 536) 536 nodeLit536 = true := by
  decide +kernel

/-- The packed pairings at the node `537`. -/
def nodeLit537 : ℕ := precomputed% 26775 0x80b8f2dba373bc6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 537)
    (fun v ↦ residualKernel.profStage1 v 537) 537)

/-- The check of the node `537`. -/
theorem nodeLit537_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 537)
      (fun v ↦ residualKernel.profStage1 v 537) 537 nodeLit537 = true := by
  decide +kernel

/-- The packed pairings at the node `538`. -/
def nodeLit538 : ℕ := precomputed% 26775 0xff0aae05adf57203
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 538)
    (fun v ↦ residualKernel.profStage1 v 538) 538)

/-- The check of the node `538`. -/
theorem nodeLit538_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 538)
      (fun v ↦ residualKernel.profStage1 v 538) 538 nodeLit538 = true := by
  decide +kernel

/-- The packed pairings at the node `539`. -/
def nodeLit539 : ℕ := precomputed% 26775 0x772255b042c09087
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 539)
    (fun v ↦ residualKernel.profStage1 v 539) 539)

/-- The check of the node `539`. -/
theorem nodeLit539_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 539)
      (fun v ↦ residualKernel.profStage1 v 539) 539 nodeLit539 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
