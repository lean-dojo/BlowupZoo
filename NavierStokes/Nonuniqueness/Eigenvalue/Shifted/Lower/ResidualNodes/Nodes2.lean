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
# The residual pairings of the lower family at the nodes 30 to 44

For every node `j` of this range, `nodeLit30` to `nodeLit44` store the packed pairings of the 25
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

/-- The packed pairings at the node `30`. -/
def nodeLit30 : ℕ := precomputed% 26775 0xe48ce29dd59fc04b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 30)
    (fun v ↦ residualKernel.profStage1 v 30) 30)

/-- The check of the node `30`. -/
theorem nodeLit30_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 30)
      (fun v ↦ residualKernel.profStage1 v 30) 30 nodeLit30 = true := by
  decide +kernel

/-- The packed pairings at the node `31`. -/
def nodeLit31 : ℕ := precomputed% 26775 0xbab2367ff74abef4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 31)
    (fun v ↦ residualKernel.profStage1 v 31) 31)

/-- The check of the node `31`. -/
theorem nodeLit31_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 31)
      (fun v ↦ residualKernel.profStage1 v 31) 31 nodeLit31 = true := by
  decide +kernel

/-- The packed pairings at the node `32`. -/
def nodeLit32 : ℕ := precomputed% 26775 0x22b63061f82db9b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 32)
    (fun v ↦ residualKernel.profStage1 v 32) 32)

/-- The check of the node `32`. -/
theorem nodeLit32_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 32)
      (fun v ↦ residualKernel.profStage1 v 32) 32 nodeLit32 = true := by
  decide +kernel

/-- The packed pairings at the node `33`. -/
def nodeLit33 : ℕ := precomputed% 26775 0x392c161d3fc16d2c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 33)
    (fun v ↦ residualKernel.profStage1 v 33) 33)

/-- The check of the node `33`. -/
theorem nodeLit33_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 33)
      (fun v ↦ residualKernel.profStage1 v 33) 33 nodeLit33 = true := by
  decide +kernel

/-- The packed pairings at the node `34`. -/
def nodeLit34 : ℕ := precomputed% 26775 0xa9e02724211ad8a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 34)
    (fun v ↦ residualKernel.profStage1 v 34) 34)

/-- The check of the node `34`. -/
theorem nodeLit34_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 34)
      (fun v ↦ residualKernel.profStage1 v 34) 34 nodeLit34 = true := by
  decide +kernel

/-- The packed pairings at the node `35`. -/
def nodeLit35 : ℕ := precomputed% 26775 0xa02affdac70294e1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 35)
    (fun v ↦ residualKernel.profStage1 v 35) 35)

/-- The check of the node `35`. -/
theorem nodeLit35_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 35)
      (fun v ↦ residualKernel.profStage1 v 35) 35 nodeLit35 = true := by
  decide +kernel

/-- The packed pairings at the node `36`. -/
def nodeLit36 : ℕ := precomputed% 26775 0xc7ba4d2dd173848e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 36)
    (fun v ↦ residualKernel.profStage1 v 36) 36)

/-- The check of the node `36`. -/
theorem nodeLit36_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 36)
      (fun v ↦ residualKernel.profStage1 v 36) 36 nodeLit36 = true := by
  decide +kernel

/-- The packed pairings at the node `37`. -/
def nodeLit37 : ℕ := precomputed% 26775 0x5b29fc350a0c9cd0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 37)
    (fun v ↦ residualKernel.profStage1 v 37) 37)

/-- The check of the node `37`. -/
theorem nodeLit37_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 37)
      (fun v ↦ residualKernel.profStage1 v 37) 37 nodeLit37 = true := by
  decide +kernel

/-- The packed pairings at the node `38`. -/
def nodeLit38 : ℕ := precomputed% 26775 0xb6d17346dbde4e1c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 38)
    (fun v ↦ residualKernel.profStage1 v 38) 38)

/-- The check of the node `38`. -/
theorem nodeLit38_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 38)
      (fun v ↦ residualKernel.profStage1 v 38) 38 nodeLit38 = true := by
  decide +kernel

/-- The packed pairings at the node `39`. -/
def nodeLit39 : ℕ := precomputed% 26775 0xb2659be6300300d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 39)
    (fun v ↦ residualKernel.profStage1 v 39) 39)

/-- The check of the node `39`. -/
theorem nodeLit39_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 39)
      (fun v ↦ residualKernel.profStage1 v 39) 39 nodeLit39 = true := by
  decide +kernel

/-- The packed pairings at the node `40`. -/
def nodeLit40 : ℕ := precomputed% 26775 0xb511ee12c9ebb398
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 40)
    (fun v ↦ residualKernel.profStage1 v 40) 40)

/-- The check of the node `40`. -/
theorem nodeLit40_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 40)
      (fun v ↦ residualKernel.profStage1 v 40) 40 nodeLit40 = true := by
  decide +kernel

/-- The packed pairings at the node `41`. -/
def nodeLit41 : ℕ := precomputed% 26775 0x85da1f745b023499
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 41)
    (fun v ↦ residualKernel.profStage1 v 41) 41)

/-- The check of the node `41`. -/
theorem nodeLit41_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 41)
      (fun v ↦ residualKernel.profStage1 v 41) 41 nodeLit41 = true := by
  decide +kernel

/-- The packed pairings at the node `42`. -/
def nodeLit42 : ℕ := precomputed% 26775 0x2490f314f55bb509
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 42)
    (fun v ↦ residualKernel.profStage1 v 42) 42)

/-- The check of the node `42`. -/
theorem nodeLit42_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 42)
      (fun v ↦ residualKernel.profStage1 v 42) 42 nodeLit42 = true := by
  decide +kernel

/-- The packed pairings at the node `43`. -/
def nodeLit43 : ℕ := precomputed% 26775 0xc82671ac5d10fbd0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 43)
    (fun v ↦ residualKernel.profStage1 v 43) 43)

/-- The check of the node `43`. -/
theorem nodeLit43_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 43)
      (fun v ↦ residualKernel.profStage1 v 43) 43 nodeLit43 = true := by
  decide +kernel

/-- The packed pairings at the node `44`. -/
def nodeLit44 : ℕ := precomputed% 26775 0x97b85e2cbc457e16
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 44)
    (fun v ↦ residualKernel.profStage1 v 44) 44)

/-- The check of the node `44`. -/
theorem nodeLit44_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 44)
      (fun v ↦ residualKernel.profStage1 v 44) 44 nodeLit44 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
