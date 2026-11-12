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
# The residual pairings of the upper family at the nodes 75 to 89

For every node `j` of this range, `nodeLit75` to `nodeLit89` store the packed pairings of the 25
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

/-- The packed pairings at the node `75`. -/
def nodeLit75 : ℕ := precomputed% 26775 0x7ae009a2cb63dd07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 75)
    (fun v ↦ residualKernel.profStage1 v 75) 75)

/-- The check of the node `75`. -/
theorem nodeLit75_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 75)
      (fun v ↦ residualKernel.profStage1 v 75) 75 nodeLit75 = true := by
  decide +kernel

/-- The packed pairings at the node `76`. -/
def nodeLit76 : ℕ := precomputed% 26775 0xab7622cc5904b4e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 76)
    (fun v ↦ residualKernel.profStage1 v 76) 76)

/-- The check of the node `76`. -/
theorem nodeLit76_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 76)
      (fun v ↦ residualKernel.profStage1 v 76) 76 nodeLit76 = true := by
  decide +kernel

/-- The packed pairings at the node `77`. -/
def nodeLit77 : ℕ := precomputed% 26775 0x856f5f66c47959ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 77)
    (fun v ↦ residualKernel.profStage1 v 77) 77)

/-- The check of the node `77`. -/
theorem nodeLit77_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 77)
      (fun v ↦ residualKernel.profStage1 v 77) 77 nodeLit77 = true := by
  decide +kernel

/-- The packed pairings at the node `78`. -/
def nodeLit78 : ℕ := precomputed% 26775 0xdd81f18aac4eb643
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 78)
    (fun v ↦ residualKernel.profStage1 v 78) 78)

/-- The check of the node `78`. -/
theorem nodeLit78_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 78)
      (fun v ↦ residualKernel.profStage1 v 78) 78 nodeLit78 = true := by
  decide +kernel

/-- The packed pairings at the node `79`. -/
def nodeLit79 : ℕ := precomputed% 26775 0xa70867cb0ac005e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 79)
    (fun v ↦ residualKernel.profStage1 v 79) 79)

/-- The check of the node `79`. -/
theorem nodeLit79_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 79)
      (fun v ↦ residualKernel.profStage1 v 79) 79 nodeLit79 = true := by
  decide +kernel

/-- The packed pairings at the node `80`. -/
def nodeLit80 : ℕ := precomputed% 26775 0xc2ae562abe5f3b21
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 80)
    (fun v ↦ residualKernel.profStage1 v 80) 80)

/-- The check of the node `80`. -/
theorem nodeLit80_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 80)
      (fun v ↦ residualKernel.profStage1 v 80) 80 nodeLit80 = true := by
  decide +kernel

/-- The packed pairings at the node `81`. -/
def nodeLit81 : ℕ := precomputed% 26775 0x59159f502419432b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 81)
    (fun v ↦ residualKernel.profStage1 v 81) 81)

/-- The check of the node `81`. -/
theorem nodeLit81_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 81)
      (fun v ↦ residualKernel.profStage1 v 81) 81 nodeLit81 = true := by
  decide +kernel

/-- The packed pairings at the node `82`. -/
def nodeLit82 : ℕ := precomputed% 26775 0xee3c99f7ccb352b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 82)
    (fun v ↦ residualKernel.profStage1 v 82) 82)

/-- The check of the node `82`. -/
theorem nodeLit82_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 82)
      (fun v ↦ residualKernel.profStage1 v 82) 82 nodeLit82 = true := by
  decide +kernel

/-- The packed pairings at the node `83`. -/
def nodeLit83 : ℕ := precomputed% 26775 0xc8efeadb89dfb716
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 83)
    (fun v ↦ residualKernel.profStage1 v 83) 83)

/-- The check of the node `83`. -/
theorem nodeLit83_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 83)
      (fun v ↦ residualKernel.profStage1 v 83) 83 nodeLit83 = true := by
  decide +kernel

/-- The packed pairings at the node `84`. -/
def nodeLit84 : ℕ := precomputed% 26775 0x4415a8c10df23a2c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 84)
    (fun v ↦ residualKernel.profStage1 v 84) 84)

/-- The check of the node `84`. -/
theorem nodeLit84_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 84)
      (fun v ↦ residualKernel.profStage1 v 84) 84 nodeLit84 = true := by
  decide +kernel

/-- The packed pairings at the node `85`. -/
def nodeLit85 : ℕ := precomputed% 26775 0xb96f9c9e0d6075b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 85)
    (fun v ↦ residualKernel.profStage1 v 85) 85)

/-- The check of the node `85`. -/
theorem nodeLit85_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 85)
      (fun v ↦ residualKernel.profStage1 v 85) 85 nodeLit85 = true := by
  decide +kernel

/-- The packed pairings at the node `86`. -/
def nodeLit86 : ℕ := precomputed% 26775 0x30f69559e093ddbc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 86)
    (fun v ↦ residualKernel.profStage1 v 86) 86)

/-- The check of the node `86`. -/
theorem nodeLit86_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 86)
      (fun v ↦ residualKernel.profStage1 v 86) 86 nodeLit86 = true := by
  decide +kernel

/-- The packed pairings at the node `87`. -/
def nodeLit87 : ℕ := precomputed% 26775 0xc60e0301b23b6038
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 87)
    (fun v ↦ residualKernel.profStage1 v 87) 87)

/-- The check of the node `87`. -/
theorem nodeLit87_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 87)
      (fun v ↦ residualKernel.profStage1 v 87) 87 nodeLit87 = true := by
  decide +kernel

/-- The packed pairings at the node `88`. -/
def nodeLit88 : ℕ := precomputed% 26775 0xce881bf0641905ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 88)
    (fun v ↦ residualKernel.profStage1 v 88) 88)

/-- The check of the node `88`. -/
theorem nodeLit88_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 88)
      (fun v ↦ residualKernel.profStage1 v 88) 88 nodeLit88 = true := by
  decide +kernel

/-- The packed pairings at the node `89`. -/
def nodeLit89 : ℕ := precomputed% 26775 0x02c4faa3b4fc8969
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 89)
    (fun v ↦ residualKernel.profStage1 v 89) 89)

/-- The check of the node `89`. -/
theorem nodeLit89_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 89)
      (fun v ↦ residualKernel.profStage1 v 89) 89 nodeLit89 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
