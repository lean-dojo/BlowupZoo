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
# The residual pairings of the upper family at the nodes 60 to 89

For every node `j` of this range, `nodeLit60` to `nodeLit89` store the packed pairings of the 25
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

/-- The packed pairings at the node `60`. -/
def nodeLit60 : ℕ := precomputed% 26775 0xf51210cb8056eace
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 60)
    (fun v ↦ residualKernel.profStage1 v 60) 60)

/-- The check of the node `60`. -/
theorem nodeLit60_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 60)
      (fun v ↦ residualKernel.profStage1 v 60) 60 nodeLit60 = true := by
  decide +kernel

/-- The packed pairings at the node `61`. -/
def nodeLit61 : ℕ := precomputed% 26775 0x91ea2867f30d5c1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 61)
    (fun v ↦ residualKernel.profStage1 v 61) 61)

/-- The check of the node `61`. -/
theorem nodeLit61_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 61)
      (fun v ↦ residualKernel.profStage1 v 61) 61 nodeLit61 = true := by
  decide +kernel

/-- The packed pairings at the node `62`. -/
def nodeLit62 : ℕ := precomputed% 26775 0x7cad4272d503d6e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 62)
    (fun v ↦ residualKernel.profStage1 v 62) 62)

/-- The check of the node `62`. -/
theorem nodeLit62_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 62)
      (fun v ↦ residualKernel.profStage1 v 62) 62 nodeLit62 = true := by
  decide +kernel

/-- The packed pairings at the node `63`. -/
def nodeLit63 : ℕ := precomputed% 26775 0x59fa1876847a3783
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 63)
    (fun v ↦ residualKernel.profStage1 v 63) 63)

/-- The check of the node `63`. -/
theorem nodeLit63_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 63)
      (fun v ↦ residualKernel.profStage1 v 63) 63 nodeLit63 = true := by
  decide +kernel

/-- The packed pairings at the node `64`. -/
def nodeLit64 : ℕ := precomputed% 26775 0x588a270f5a032f95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 64)
    (fun v ↦ residualKernel.profStage1 v 64) 64)

/-- The check of the node `64`. -/
theorem nodeLit64_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 64)
      (fun v ↦ residualKernel.profStage1 v 64) 64 nodeLit64 = true := by
  decide +kernel

/-- The packed pairings at the node `65`. -/
def nodeLit65 : ℕ := precomputed% 26775 0x5c11a7112ae79340
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 65)
    (fun v ↦ residualKernel.profStage1 v 65) 65)

/-- The check of the node `65`. -/
theorem nodeLit65_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 65)
      (fun v ↦ residualKernel.profStage1 v 65) 65 nodeLit65 = true := by
  decide +kernel

/-- The packed pairings at the node `66`. -/
def nodeLit66 : ℕ := precomputed% 26775 0xc1389790b4557e95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 66)
    (fun v ↦ residualKernel.profStage1 v 66) 66)

/-- The check of the node `66`. -/
theorem nodeLit66_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 66)
      (fun v ↦ residualKernel.profStage1 v 66) 66 nodeLit66 = true := by
  decide +kernel

/-- The packed pairings at the node `67`. -/
def nodeLit67 : ℕ := precomputed% 26775 0x178f478cc5bffbdd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 67)
    (fun v ↦ residualKernel.profStage1 v 67) 67)

/-- The check of the node `67`. -/
theorem nodeLit67_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 67)
      (fun v ↦ residualKernel.profStage1 v 67) 67 nodeLit67 = true := by
  decide +kernel

/-- The packed pairings at the node `68`. -/
def nodeLit68 : ℕ := precomputed% 26775 0xe0189760189ad741
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 68)
    (fun v ↦ residualKernel.profStage1 v 68) 68)

/-- The check of the node `68`. -/
theorem nodeLit68_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 68)
      (fun v ↦ residualKernel.profStage1 v 68) 68 nodeLit68 = true := by
  decide +kernel

/-- The packed pairings at the node `69`. -/
def nodeLit69 : ℕ := precomputed% 26775 0x28a3602f0e9395e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 69)
    (fun v ↦ residualKernel.profStage1 v 69) 69)

/-- The check of the node `69`. -/
theorem nodeLit69_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 69)
      (fun v ↦ residualKernel.profStage1 v 69) 69 nodeLit69 = true := by
  decide +kernel

/-- The packed pairings at the node `70`. -/
def nodeLit70 : ℕ := precomputed% 26775 0xff988f5fea9b5cfd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 70)
    (fun v ↦ residualKernel.profStage1 v 70) 70)

/-- The check of the node `70`. -/
theorem nodeLit70_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 70)
      (fun v ↦ residualKernel.profStage1 v 70) 70 nodeLit70 = true := by
  decide +kernel

/-- The packed pairings at the node `71`. -/
def nodeLit71 : ℕ := precomputed% 26775 0xab5d202967b992db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 71)
    (fun v ↦ residualKernel.profStage1 v 71) 71)

/-- The check of the node `71`. -/
theorem nodeLit71_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 71)
      (fun v ↦ residualKernel.profStage1 v 71) 71 nodeLit71 = true := by
  decide +kernel

/-- The packed pairings at the node `72`. -/
def nodeLit72 : ℕ := precomputed% 26775 0xf63ab4dd1bdea15a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 72)
    (fun v ↦ residualKernel.profStage1 v 72) 72)

/-- The check of the node `72`. -/
theorem nodeLit72_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 72)
      (fun v ↦ residualKernel.profStage1 v 72) 72 nodeLit72 = true := by
  decide +kernel

/-- The packed pairings at the node `73`. -/
def nodeLit73 : ℕ := precomputed% 26775 0x1c508dd02fcb030f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 73)
    (fun v ↦ residualKernel.profStage1 v 73) 73)

/-- The check of the node `73`. -/
theorem nodeLit73_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 73)
      (fun v ↦ residualKernel.profStage1 v 73) 73 nodeLit73 = true := by
  decide +kernel

/-- The packed pairings at the node `74`. -/
def nodeLit74 : ℕ := precomputed% 26775 0x9a549b01e440003d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 74)
    (fun v ↦ residualKernel.profStage1 v 74) 74)

/-- The check of the node `74`. -/
theorem nodeLit74_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 74)
      (fun v ↦ residualKernel.profStage1 v 74) 74 nodeLit74 = true := by
  decide +kernel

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
