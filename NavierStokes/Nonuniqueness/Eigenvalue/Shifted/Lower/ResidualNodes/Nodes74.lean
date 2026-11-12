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
# The residual pairings of the lower family at the nodes 1110 to 1124

For every node `j` of this range, `nodeLit1110` to `nodeLit1124` store the packed pairings of the 25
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

/-- The packed pairings at the node `1110`. -/
def nodeLit1110 : ℕ := precomputed% 26775 0x8e25e19344f2d334
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1110)
    (fun v ↦ residualKernel.profStage1 v 1110) 1110)

/-- The check of the node `1110`. -/
theorem nodeLit1110_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1110)
      (fun v ↦ residualKernel.profStage1 v 1110) 1110 nodeLit1110 = true := by
  decide +kernel

/-- The packed pairings at the node `1111`. -/
def nodeLit1111 : ℕ := precomputed% 26775 0x3c5c012fb16c41cf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1111)
    (fun v ↦ residualKernel.profStage1 v 1111) 1111)

/-- The check of the node `1111`. -/
theorem nodeLit1111_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1111)
      (fun v ↦ residualKernel.profStage1 v 1111) 1111 nodeLit1111 = true := by
  decide +kernel

/-- The packed pairings at the node `1112`. -/
def nodeLit1112 : ℕ := precomputed% 26775 0xb67af818b06419a7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1112)
    (fun v ↦ residualKernel.profStage1 v 1112) 1112)

/-- The check of the node `1112`. -/
theorem nodeLit1112_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1112)
      (fun v ↦ residualKernel.profStage1 v 1112) 1112 nodeLit1112 = true := by
  decide +kernel

/-- The packed pairings at the node `1113`. -/
def nodeLit1113 : ℕ := precomputed% 26775 0x52c01252e613338c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1113)
    (fun v ↦ residualKernel.profStage1 v 1113) 1113)

/-- The check of the node `1113`. -/
theorem nodeLit1113_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1113)
      (fun v ↦ residualKernel.profStage1 v 1113) 1113 nodeLit1113 = true := by
  decide +kernel

/-- The packed pairings at the node `1114`. -/
def nodeLit1114 : ℕ := precomputed% 26775 0x2ca815485c448602
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1114)
    (fun v ↦ residualKernel.profStage1 v 1114) 1114)

/-- The check of the node `1114`. -/
theorem nodeLit1114_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1114)
      (fun v ↦ residualKernel.profStage1 v 1114) 1114 nodeLit1114 = true := by
  decide +kernel

/-- The packed pairings at the node `1115`. -/
def nodeLit1115 : ℕ := precomputed% 26775 0xc520b0eacfe0415a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1115)
    (fun v ↦ residualKernel.profStage1 v 1115) 1115)

/-- The check of the node `1115`. -/
theorem nodeLit1115_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1115)
      (fun v ↦ residualKernel.profStage1 v 1115) 1115 nodeLit1115 = true := by
  decide +kernel

/-- The packed pairings at the node `1116`. -/
def nodeLit1116 : ℕ := precomputed% 26775 0xc6a85e1f672cb886
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1116)
    (fun v ↦ residualKernel.profStage1 v 1116) 1116)

/-- The check of the node `1116`. -/
theorem nodeLit1116_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1116)
      (fun v ↦ residualKernel.profStage1 v 1116) 1116 nodeLit1116 = true := by
  decide +kernel

/-- The packed pairings at the node `1117`. -/
def nodeLit1117 : ℕ := precomputed% 26775 0x0d5b6432897e8c33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1117)
    (fun v ↦ residualKernel.profStage1 v 1117) 1117)

/-- The check of the node `1117`. -/
theorem nodeLit1117_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1117)
      (fun v ↦ residualKernel.profStage1 v 1117) 1117 nodeLit1117 = true := by
  decide +kernel

/-- The packed pairings at the node `1118`. -/
def nodeLit1118 : ℕ := precomputed% 26775 0x3bef57d6744b9a34
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1118)
    (fun v ↦ residualKernel.profStage1 v 1118) 1118)

/-- The check of the node `1118`. -/
theorem nodeLit1118_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1118)
      (fun v ↦ residualKernel.profStage1 v 1118) 1118 nodeLit1118 = true := by
  decide +kernel

/-- The packed pairings at the node `1119`. -/
def nodeLit1119 : ℕ := precomputed% 26775 0xd5caaada5e601d56
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1119)
    (fun v ↦ residualKernel.profStage1 v 1119) 1119)

/-- The check of the node `1119`. -/
theorem nodeLit1119_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1119)
      (fun v ↦ residualKernel.profStage1 v 1119) 1119 nodeLit1119 = true := by
  decide +kernel

/-- The packed pairings at the node `1120`. -/
def nodeLit1120 : ℕ := precomputed% 26775 0xdb9f60b6eeec5688
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1120)
    (fun v ↦ residualKernel.profStage1 v 1120) 1120)

/-- The check of the node `1120`. -/
theorem nodeLit1120_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1120)
      (fun v ↦ residualKernel.profStage1 v 1120) 1120 nodeLit1120 = true := by
  decide +kernel

/-- The packed pairings at the node `1121`. -/
def nodeLit1121 : ℕ := precomputed% 26775 0x07618316c110abb4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1121)
    (fun v ↦ residualKernel.profStage1 v 1121) 1121)

/-- The check of the node `1121`. -/
theorem nodeLit1121_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1121)
      (fun v ↦ residualKernel.profStage1 v 1121) 1121 nodeLit1121 = true := by
  decide +kernel

/-- The packed pairings at the node `1122`. -/
def nodeLit1122 : ℕ := precomputed% 26775 0x95d2c2e2a3cb6071
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1122)
    (fun v ↦ residualKernel.profStage1 v 1122) 1122)

/-- The check of the node `1122`. -/
theorem nodeLit1122_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1122)
      (fun v ↦ residualKernel.profStage1 v 1122) 1122 nodeLit1122 = true := by
  decide +kernel

/-- The packed pairings at the node `1123`. -/
def nodeLit1123 : ℕ := precomputed% 26775 0x04aaad5121378dca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1123)
    (fun v ↦ residualKernel.profStage1 v 1123) 1123)

/-- The check of the node `1123`. -/
theorem nodeLit1123_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1123)
      (fun v ↦ residualKernel.profStage1 v 1123) 1123 nodeLit1123 = true := by
  decide +kernel

/-- The packed pairings at the node `1124`. -/
def nodeLit1124 : ℕ := precomputed% 26775 0xe8512d8ea48633b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1124)
    (fun v ↦ residualKernel.profStage1 v 1124) 1124)

/-- The check of the node `1124`. -/
theorem nodeLit1124_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1124)
      (fun v ↦ residualKernel.profStage1 v 1124) 1124 nodeLit1124 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
