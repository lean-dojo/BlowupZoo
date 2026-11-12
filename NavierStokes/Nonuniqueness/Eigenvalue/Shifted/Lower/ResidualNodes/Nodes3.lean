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
# The residual pairings of the lower family at the nodes 45 to 59

For every node `j` of this range, `nodeLit45` to `nodeLit59` store the packed pairings of the 25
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

/-- The packed pairings at the node `45`. -/
def nodeLit45 : ℕ := precomputed% 26775 0x721cecc2dc52143b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 45)
    (fun v ↦ residualKernel.profStage1 v 45) 45)

/-- The check of the node `45`. -/
theorem nodeLit45_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 45)
      (fun v ↦ residualKernel.profStage1 v 45) 45 nodeLit45 = true := by
  decide +kernel

/-- The packed pairings at the node `46`. -/
def nodeLit46 : ℕ := precomputed% 26775 0x080ebb89f053e972
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 46)
    (fun v ↦ residualKernel.profStage1 v 46) 46)

/-- The check of the node `46`. -/
theorem nodeLit46_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 46)
      (fun v ↦ residualKernel.profStage1 v 46) 46 nodeLit46 = true := by
  decide +kernel

/-- The packed pairings at the node `47`. -/
def nodeLit47 : ℕ := precomputed% 26775 0x6312fa58f61dc87c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 47)
    (fun v ↦ residualKernel.profStage1 v 47) 47)

/-- The check of the node `47`. -/
theorem nodeLit47_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 47)
      (fun v ↦ residualKernel.profStage1 v 47) 47 nodeLit47 = true := by
  decide +kernel

/-- The packed pairings at the node `48`. -/
def nodeLit48 : ℕ := precomputed% 26775 0xcd420e862bad2549
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 48)
    (fun v ↦ residualKernel.profStage1 v 48) 48)

/-- The check of the node `48`. -/
theorem nodeLit48_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 48)
      (fun v ↦ residualKernel.profStage1 v 48) 48 nodeLit48 = true := by
  decide +kernel

/-- The packed pairings at the node `49`. -/
def nodeLit49 : ℕ := precomputed% 26775 0xdc94df5ad57ac01d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 49)
    (fun v ↦ residualKernel.profStage1 v 49) 49)

/-- The check of the node `49`. -/
theorem nodeLit49_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 49)
      (fun v ↦ residualKernel.profStage1 v 49) 49 nodeLit49 = true := by
  decide +kernel

/-- The packed pairings at the node `50`. -/
def nodeLit50 : ℕ := precomputed% 26775 0x4d4b35a68aabd3d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 50)
    (fun v ↦ residualKernel.profStage1 v 50) 50)

/-- The check of the node `50`. -/
theorem nodeLit50_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 50)
      (fun v ↦ residualKernel.profStage1 v 50) 50 nodeLit50 = true := by
  decide +kernel

/-- The packed pairings at the node `51`. -/
def nodeLit51 : ℕ := precomputed% 26775 0x2f8a6b7b6b269399
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 51)
    (fun v ↦ residualKernel.profStage1 v 51) 51)

/-- The check of the node `51`. -/
theorem nodeLit51_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 51)
      (fun v ↦ residualKernel.profStage1 v 51) 51 nodeLit51 = true := by
  decide +kernel

/-- The packed pairings at the node `52`. -/
def nodeLit52 : ℕ := precomputed% 26775 0xc2493f468eb08ecf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 52)
    (fun v ↦ residualKernel.profStage1 v 52) 52)

/-- The check of the node `52`. -/
theorem nodeLit52_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 52)
      (fun v ↦ residualKernel.profStage1 v 52) 52 nodeLit52 = true := by
  decide +kernel

/-- The packed pairings at the node `53`. -/
def nodeLit53 : ℕ := precomputed% 26775 0x7cb229aad3dd5f8b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 53)
    (fun v ↦ residualKernel.profStage1 v 53) 53)

/-- The check of the node `53`. -/
theorem nodeLit53_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 53)
      (fun v ↦ residualKernel.profStage1 v 53) 53 nodeLit53 = true := by
  decide +kernel

/-- The packed pairings at the node `54`. -/
def nodeLit54 : ℕ := precomputed% 26775 0x220b4ec372b4b6c5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 54)
    (fun v ↦ residualKernel.profStage1 v 54) 54)

/-- The check of the node `54`. -/
theorem nodeLit54_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 54)
      (fun v ↦ residualKernel.profStage1 v 54) 54 nodeLit54 = true := by
  decide +kernel

/-- The packed pairings at the node `55`. -/
def nodeLit55 : ℕ := precomputed% 26775 0x1c434c52f90f8c31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 55)
    (fun v ↦ residualKernel.profStage1 v 55) 55)

/-- The check of the node `55`. -/
theorem nodeLit55_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 55)
      (fun v ↦ residualKernel.profStage1 v 55) 55 nodeLit55 = true := by
  decide +kernel

/-- The packed pairings at the node `56`. -/
def nodeLit56 : ℕ := precomputed% 26775 0xcc604c7a785e4756
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 56)
    (fun v ↦ residualKernel.profStage1 v 56) 56)

/-- The check of the node `56`. -/
theorem nodeLit56_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 56)
      (fun v ↦ residualKernel.profStage1 v 56) 56 nodeLit56 = true := by
  decide +kernel

/-- The packed pairings at the node `57`. -/
def nodeLit57 : ℕ := precomputed% 26775 0x5ccbd0110edf5fae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 57)
    (fun v ↦ residualKernel.profStage1 v 57) 57)

/-- The check of the node `57`. -/
theorem nodeLit57_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 57)
      (fun v ↦ residualKernel.profStage1 v 57) 57 nodeLit57 = true := by
  decide +kernel

/-- The packed pairings at the node `58`. -/
def nodeLit58 : ℕ := precomputed% 26775 0x797f7921a4add78c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 58)
    (fun v ↦ residualKernel.profStage1 v 58) 58)

/-- The check of the node `58`. -/
theorem nodeLit58_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 58)
      (fun v ↦ residualKernel.profStage1 v 58) 58 nodeLit58 = true := by
  decide +kernel

/-- The packed pairings at the node `59`. -/
def nodeLit59 : ℕ := precomputed% 26775 0xad87a90e603b9ed2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 59)
    (fun v ↦ residualKernel.profStage1 v 59) 59)

/-- The check of the node `59`. -/
theorem nodeLit59_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 59)
      (fun v ↦ residualKernel.profStage1 v 59) 59 nodeLit59 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
