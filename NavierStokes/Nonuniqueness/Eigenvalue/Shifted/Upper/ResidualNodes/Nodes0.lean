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
# The residual pairings of the upper family at the nodes 0 to 14

For every node `j` of this range, `nodeLit0` to `nodeLit14` store the packed pairings of the 25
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

/-- The packed pairings at the node `0`. -/
def nodeLit0 : ℕ := precomputed% 26775 0x8fbec37e26069fb2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 0)
    (fun v ↦ residualKernel.profStage1 v 0) 0)

/-- The check of the node `0`. -/
theorem nodeLit0_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 0)
      (fun v ↦ residualKernel.profStage1 v 0) 0 nodeLit0 = true := by
  decide +kernel

/-- The packed pairings at the node `1`. -/
def nodeLit1 : ℕ := precomputed% 26775 0xb357280d94834740
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1)
    (fun v ↦ residualKernel.profStage1 v 1) 1)

/-- The check of the node `1`. -/
theorem nodeLit1_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1)
      (fun v ↦ residualKernel.profStage1 v 1) 1 nodeLit1 = true := by
  decide +kernel

/-- The packed pairings at the node `2`. -/
def nodeLit2 : ℕ := precomputed% 26775 0x50a400f9d6136f1d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 2)
    (fun v ↦ residualKernel.profStage1 v 2) 2)

/-- The check of the node `2`. -/
theorem nodeLit2_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 2)
      (fun v ↦ residualKernel.profStage1 v 2) 2 nodeLit2 = true := by
  decide +kernel

/-- The packed pairings at the node `3`. -/
def nodeLit3 : ℕ := precomputed% 26775 0x203195d920091cb5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 3)
    (fun v ↦ residualKernel.profStage1 v 3) 3)

/-- The check of the node `3`. -/
theorem nodeLit3_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 3)
      (fun v ↦ residualKernel.profStage1 v 3) 3 nodeLit3 = true := by
  decide +kernel

/-- The packed pairings at the node `4`. -/
def nodeLit4 : ℕ := precomputed% 26775 0x6164ad439fede5c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 4)
    (fun v ↦ residualKernel.profStage1 v 4) 4)

/-- The check of the node `4`. -/
theorem nodeLit4_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 4)
      (fun v ↦ residualKernel.profStage1 v 4) 4 nodeLit4 = true := by
  decide +kernel

/-- The packed pairings at the node `5`. -/
def nodeLit5 : ℕ := precomputed% 26775 0xf119d398c8ec2805
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 5)
    (fun v ↦ residualKernel.profStage1 v 5) 5)

/-- The check of the node `5`. -/
theorem nodeLit5_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 5)
      (fun v ↦ residualKernel.profStage1 v 5) 5 nodeLit5 = true := by
  decide +kernel

/-- The packed pairings at the node `6`. -/
def nodeLit6 : ℕ := precomputed% 26775 0xf6c3861693322332
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 6)
    (fun v ↦ residualKernel.profStage1 v 6) 6)

/-- The check of the node `6`. -/
theorem nodeLit6_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 6)
      (fun v ↦ residualKernel.profStage1 v 6) 6 nodeLit6 = true := by
  decide +kernel

/-- The packed pairings at the node `7`. -/
def nodeLit7 : ℕ := precomputed% 26775 0x1edce8ab8ac9aa39
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 7)
    (fun v ↦ residualKernel.profStage1 v 7) 7)

/-- The check of the node `7`. -/
theorem nodeLit7_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 7)
      (fun v ↦ residualKernel.profStage1 v 7) 7 nodeLit7 = true := by
  decide +kernel

/-- The packed pairings at the node `8`. -/
def nodeLit8 : ℕ := precomputed% 26775 0x4f82884e475e5f7b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 8)
    (fun v ↦ residualKernel.profStage1 v 8) 8)

/-- The check of the node `8`. -/
theorem nodeLit8_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 8)
      (fun v ↦ residualKernel.profStage1 v 8) 8 nodeLit8 = true := by
  decide +kernel

/-- The packed pairings at the node `9`. -/
def nodeLit9 : ℕ := precomputed% 26775 0xe9d428aff60ec1a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 9)
    (fun v ↦ residualKernel.profStage1 v 9) 9)

/-- The check of the node `9`. -/
theorem nodeLit9_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 9)
      (fun v ↦ residualKernel.profStage1 v 9) 9 nodeLit9 = true := by
  decide +kernel

/-- The packed pairings at the node `10`. -/
def nodeLit10 : ℕ := precomputed% 26775 0x1b4baa7b4c93c5d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 10)
    (fun v ↦ residualKernel.profStage1 v 10) 10)

/-- The check of the node `10`. -/
theorem nodeLit10_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 10)
      (fun v ↦ residualKernel.profStage1 v 10) 10 nodeLit10 = true := by
  decide +kernel

/-- The packed pairings at the node `11`. -/
def nodeLit11 : ℕ := precomputed% 26775 0xdc73349b173ccca0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 11)
    (fun v ↦ residualKernel.profStage1 v 11) 11)

/-- The check of the node `11`. -/
theorem nodeLit11_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 11)
      (fun v ↦ residualKernel.profStage1 v 11) 11 nodeLit11 = true := by
  decide +kernel

/-- The packed pairings at the node `12`. -/
def nodeLit12 : ℕ := precomputed% 26775 0xb3c88ae994066ddc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 12)
    (fun v ↦ residualKernel.profStage1 v 12) 12)

/-- The check of the node `12`. -/
theorem nodeLit12_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 12)
      (fun v ↦ residualKernel.profStage1 v 12) 12 nodeLit12 = true := by
  decide +kernel

/-- The packed pairings at the node `13`. -/
def nodeLit13 : ℕ := precomputed% 26775 0xfc7cf2d2383a87e1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 13)
    (fun v ↦ residualKernel.profStage1 v 13) 13)

/-- The check of the node `13`. -/
theorem nodeLit13_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 13)
      (fun v ↦ residualKernel.profStage1 v 13) 13 nodeLit13 = true := by
  decide +kernel

/-- The packed pairings at the node `14`. -/
def nodeLit14 : ℕ := precomputed% 26775 0xd49e38356247524b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 14)
    (fun v ↦ residualKernel.profStage1 v 14) 14)

/-- The check of the node `14`. -/
theorem nodeLit14_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 14)
      (fun v ↦ residualKernel.profStage1 v 14) 14 nodeLit14 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
