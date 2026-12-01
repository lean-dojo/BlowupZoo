/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 510 to 539

For every node `j` of this range, `nodeLit510` to `nodeLit539` store the packed pairings of the 25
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

/-- The packed pairings at the node `510`. -/
def nodeLit510 : ℕ := precomputed% 26775 0x322977a34949b1f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 510)
    (fun v ↦ residualKernel.profStage1 v 510) 510)

/-- The check of the node `510`. -/
theorem nodeLit510_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 510)
      (fun v ↦ residualKernel.profStage1 v 510) 510 nodeLit510 = true := by
  decide +kernel

/-- The packed pairings at the node `511`. -/
def nodeLit511 : ℕ := precomputed% 26775 0x21779a87af5e1f2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 511)
    (fun v ↦ residualKernel.profStage1 v 511) 511)

/-- The check of the node `511`. -/
theorem nodeLit511_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 511)
      (fun v ↦ residualKernel.profStage1 v 511) 511 nodeLit511 = true := by
  decide +kernel

/-- The packed pairings at the node `512`. -/
def nodeLit512 : ℕ := precomputed% 26775 0x88f1d71b8d363bca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 512)
    (fun v ↦ residualKernel.profStage1 v 512) 512)

/-- The check of the node `512`. -/
theorem nodeLit512_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 512)
      (fun v ↦ residualKernel.profStage1 v 512) 512 nodeLit512 = true := by
  decide +kernel

/-- The packed pairings at the node `513`. -/
def nodeLit513 : ℕ := precomputed% 26775 0x24ee43df9bb3aa4a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 513)
    (fun v ↦ residualKernel.profStage1 v 513) 513)

/-- The check of the node `513`. -/
theorem nodeLit513_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 513)
      (fun v ↦ residualKernel.profStage1 v 513) 513 nodeLit513 = true := by
  decide +kernel

/-- The packed pairings at the node `514`. -/
def nodeLit514 : ℕ := precomputed% 26775 0x1d7eb3164580abee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 514)
    (fun v ↦ residualKernel.profStage1 v 514) 514)

/-- The check of the node `514`. -/
theorem nodeLit514_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 514)
      (fun v ↦ residualKernel.profStage1 v 514) 514 nodeLit514 = true := by
  decide +kernel

/-- The packed pairings at the node `515`. -/
def nodeLit515 : ℕ := precomputed% 26775 0x323033008ae49b2b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 515)
    (fun v ↦ residualKernel.profStage1 v 515) 515)

/-- The check of the node `515`. -/
theorem nodeLit515_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 515)
      (fun v ↦ residualKernel.profStage1 v 515) 515 nodeLit515 = true := by
  decide +kernel

/-- The packed pairings at the node `516`. -/
def nodeLit516 : ℕ := precomputed% 26775 0x792f1f3d182e9882
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 516)
    (fun v ↦ residualKernel.profStage1 v 516) 516)

/-- The check of the node `516`. -/
theorem nodeLit516_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 516)
      (fun v ↦ residualKernel.profStage1 v 516) 516 nodeLit516 = true := by
  decide +kernel

/-- The packed pairings at the node `517`. -/
def nodeLit517 : ℕ := precomputed% 26775 0x53b4929d0b0152b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 517)
    (fun v ↦ residualKernel.profStage1 v 517) 517)

/-- The check of the node `517`. -/
theorem nodeLit517_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 517)
      (fun v ↦ residualKernel.profStage1 v 517) 517 nodeLit517 = true := by
  decide +kernel

/-- The packed pairings at the node `518`. -/
def nodeLit518 : ℕ := precomputed% 26775 0x2e7fc841de1bdcfc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 518)
    (fun v ↦ residualKernel.profStage1 v 518) 518)

/-- The check of the node `518`. -/
theorem nodeLit518_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 518)
      (fun v ↦ residualKernel.profStage1 v 518) 518 nodeLit518 = true := by
  decide +kernel

/-- The packed pairings at the node `519`. -/
def nodeLit519 : ℕ := precomputed% 26775 0x1d4482b1350fac9d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 519)
    (fun v ↦ residualKernel.profStage1 v 519) 519)

/-- The check of the node `519`. -/
theorem nodeLit519_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 519)
      (fun v ↦ residualKernel.profStage1 v 519) 519 nodeLit519 = true := by
  decide +kernel

/-- The packed pairings at the node `520`. -/
def nodeLit520 : ℕ := precomputed% 26775 0x2b21923eb4ac1d72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 520)
    (fun v ↦ residualKernel.profStage1 v 520) 520)

/-- The check of the node `520`. -/
theorem nodeLit520_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 520)
      (fun v ↦ residualKernel.profStage1 v 520) 520 nodeLit520 = true := by
  decide +kernel

/-- The packed pairings at the node `521`. -/
def nodeLit521 : ℕ := precomputed% 26775 0x0e4a4236d3a08ae2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 521)
    (fun v ↦ residualKernel.profStage1 v 521) 521)

/-- The check of the node `521`. -/
theorem nodeLit521_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 521)
      (fun v ↦ residualKernel.profStage1 v 521) 521 nodeLit521 = true := by
  decide +kernel

/-- The packed pairings at the node `522`. -/
def nodeLit522 : ℕ := precomputed% 26775 0x178b3c51281d45d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 522)
    (fun v ↦ residualKernel.profStage1 v 522) 522)

/-- The check of the node `522`. -/
theorem nodeLit522_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 522)
      (fun v ↦ residualKernel.profStage1 v 522) 522 nodeLit522 = true := by
  decide +kernel

/-- The packed pairings at the node `523`. -/
def nodeLit523 : ℕ := precomputed% 26775 0x7e5af15576a84980
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 523)
    (fun v ↦ residualKernel.profStage1 v 523) 523)

/-- The check of the node `523`. -/
theorem nodeLit523_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 523)
      (fun v ↦ residualKernel.profStage1 v 523) 523 nodeLit523 = true := by
  decide +kernel

/-- The packed pairings at the node `524`. -/
def nodeLit524 : ℕ := precomputed% 26775 0x6423a62d535fe3c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 524)
    (fun v ↦ residualKernel.profStage1 v 524) 524)

/-- The check of the node `524`. -/
theorem nodeLit524_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 524)
      (fun v ↦ residualKernel.profStage1 v 524) 524 nodeLit524 = true := by
  decide +kernel

/-- The packed pairings at the node `525`. -/
def nodeLit525 : ℕ := precomputed% 26775 0x0451a36f48060b96
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 525)
    (fun v ↦ residualKernel.profStage1 v 525) 525)

/-- The check of the node `525`. -/
theorem nodeLit525_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 525)
      (fun v ↦ residualKernel.profStage1 v 525) 525 nodeLit525 = true := by
  decide +kernel

/-- The packed pairings at the node `526`. -/
def nodeLit526 : ℕ := precomputed% 26775 0xb6e21fbe0491dfb8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 526)
    (fun v ↦ residualKernel.profStage1 v 526) 526)

/-- The check of the node `526`. -/
theorem nodeLit526_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 526)
      (fun v ↦ residualKernel.profStage1 v 526) 526 nodeLit526 = true := by
  decide +kernel

/-- The packed pairings at the node `527`. -/
def nodeLit527 : ℕ := precomputed% 26775 0xf41b7f7f70a32dec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 527)
    (fun v ↦ residualKernel.profStage1 v 527) 527)

/-- The check of the node `527`. -/
theorem nodeLit527_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 527)
      (fun v ↦ residualKernel.profStage1 v 527) 527 nodeLit527 = true := by
  decide +kernel

/-- The packed pairings at the node `528`. -/
def nodeLit528 : ℕ := precomputed% 26775 0x2eb918c509802a15
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 528)
    (fun v ↦ residualKernel.profStage1 v 528) 528)

/-- The check of the node `528`. -/
theorem nodeLit528_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 528)
      (fun v ↦ residualKernel.profStage1 v 528) 528 nodeLit528 = true := by
  decide +kernel

/-- The packed pairings at the node `529`. -/
def nodeLit529 : ℕ := precomputed% 26775 0xeea6b943bfd3653e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 529)
    (fun v ↦ residualKernel.profStage1 v 529) 529)

/-- The check of the node `529`. -/
theorem nodeLit529_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 529)
      (fun v ↦ residualKernel.profStage1 v 529) 529 nodeLit529 = true := by
  decide +kernel

/-- The packed pairings at the node `530`. -/
def nodeLit530 : ℕ := precomputed% 26775 0x149f0d74bbc97f7e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 530)
    (fun v ↦ residualKernel.profStage1 v 530) 530)

/-- The check of the node `530`. -/
theorem nodeLit530_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 530)
      (fun v ↦ residualKernel.profStage1 v 530) 530 nodeLit530 = true := by
  decide +kernel

/-- The packed pairings at the node `531`. -/
def nodeLit531 : ℕ := precomputed% 26775 0x630ad6f8bf4f3443
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 531)
    (fun v ↦ residualKernel.profStage1 v 531) 531)

/-- The check of the node `531`. -/
theorem nodeLit531_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 531)
      (fun v ↦ residualKernel.profStage1 v 531) 531 nodeLit531 = true := by
  decide +kernel

/-- The packed pairings at the node `532`. -/
def nodeLit532 : ℕ := precomputed% 26775 0x28932ad341025e7e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 532)
    (fun v ↦ residualKernel.profStage1 v 532) 532)

/-- The check of the node `532`. -/
theorem nodeLit532_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 532)
      (fun v ↦ residualKernel.profStage1 v 532) 532 nodeLit532 = true := by
  decide +kernel

/-- The packed pairings at the node `533`. -/
def nodeLit533 : ℕ := precomputed% 26775 0xa0bf8d08ffbd5e78
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 533)
    (fun v ↦ residualKernel.profStage1 v 533) 533)

/-- The check of the node `533`. -/
theorem nodeLit533_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 533)
      (fun v ↦ residualKernel.profStage1 v 533) 533 nodeLit533 = true := by
  decide +kernel

/-- The packed pairings at the node `534`. -/
def nodeLit534 : ℕ := precomputed% 26775 0xdf67763a89017332
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 534)
    (fun v ↦ residualKernel.profStage1 v 534) 534)

/-- The check of the node `534`. -/
theorem nodeLit534_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 534)
      (fun v ↦ residualKernel.profStage1 v 534) 534 nodeLit534 = true := by
  decide +kernel

/-- The packed pairings at the node `535`. -/
def nodeLit535 : ℕ := precomputed% 26775 0xc99beda71506e64d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 535)
    (fun v ↦ residualKernel.profStage1 v 535) 535)

/-- The check of the node `535`. -/
theorem nodeLit535_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 535)
      (fun v ↦ residualKernel.profStage1 v 535) 535 nodeLit535 = true := by
  decide +kernel

/-- The packed pairings at the node `536`. -/
def nodeLit536 : ℕ := precomputed% 26775 0xb6865ec0efd9cdb7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 536)
    (fun v ↦ residualKernel.profStage1 v 536) 536)

/-- The check of the node `536`. -/
theorem nodeLit536_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 536)
      (fun v ↦ residualKernel.profStage1 v 536) 536 nodeLit536 = true := by
  decide +kernel

/-- The packed pairings at the node `537`. -/
def nodeLit537 : ℕ := precomputed% 26775 0x0e1f8768d0090708
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 537)
    (fun v ↦ residualKernel.profStage1 v 537) 537)

/-- The check of the node `537`. -/
theorem nodeLit537_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 537)
      (fun v ↦ residualKernel.profStage1 v 537) 537 nodeLit537 = true := by
  decide +kernel

/-- The packed pairings at the node `538`. -/
def nodeLit538 : ℕ := precomputed% 26775 0x5229b6312a14ffdc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 538)
    (fun v ↦ residualKernel.profStage1 v 538) 538)

/-- The check of the node `538`. -/
theorem nodeLit538_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 538)
      (fun v ↦ residualKernel.profStage1 v 538) 538 nodeLit538 = true := by
  decide +kernel

/-- The packed pairings at the node `539`. -/
def nodeLit539 : ℕ := precomputed% 26775 0x54a74dee49a4c00f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 539)
    (fun v ↦ residualKernel.profStage1 v 539) 539)

/-- The check of the node `539`. -/
theorem nodeLit539_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 539)
      (fun v ↦ residualKernel.profStage1 v 539) 539 nodeLit539 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
