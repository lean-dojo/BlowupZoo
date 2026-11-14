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
# The residual pairings of the upper family at the nodes 510 to 524

For every node `j` of this range, `nodeLit510` to `nodeLit524` store the packed pairings of the 25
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

end NavierStokes.Nonuniqueness.Shifted.Upper
