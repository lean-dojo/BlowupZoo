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
# The residual pairings of the upper family at the nodes 1110 to 1139

For every node `j` of this range, `nodeLit1110` to `nodeLit1139` store the packed pairings of the 25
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

/-- The packed pairings at the node `1110`. -/
def nodeLit1110 : ℕ := precomputed% 26775 0xc7a8ac16266e384a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1110)
    (fun v ↦ residualKernel.profStage1 v 1110) 1110)

/-- The check of the node `1110`. -/
theorem nodeLit1110_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1110)
      (fun v ↦ residualKernel.profStage1 v 1110) 1110 nodeLit1110 = true := by
  decide +kernel

/-- The packed pairings at the node `1111`. -/
def nodeLit1111 : ℕ := precomputed% 26775 0x4fbd8b39a302c7c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1111)
    (fun v ↦ residualKernel.profStage1 v 1111) 1111)

/-- The check of the node `1111`. -/
theorem nodeLit1111_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1111)
      (fun v ↦ residualKernel.profStage1 v 1111) 1111 nodeLit1111 = true := by
  decide +kernel

/-- The packed pairings at the node `1112`. -/
def nodeLit1112 : ℕ := precomputed% 26775 0x6fda42e027822e7c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1112)
    (fun v ↦ residualKernel.profStage1 v 1112) 1112)

/-- The check of the node `1112`. -/
theorem nodeLit1112_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1112)
      (fun v ↦ residualKernel.profStage1 v 1112) 1112 nodeLit1112 = true := by
  decide +kernel

/-- The packed pairings at the node `1113`. -/
def nodeLit1113 : ℕ := precomputed% 26775 0xc8e7dabb416c8eac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1113)
    (fun v ↦ residualKernel.profStage1 v 1113) 1113)

/-- The check of the node `1113`. -/
theorem nodeLit1113_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1113)
      (fun v ↦ residualKernel.profStage1 v 1113) 1113 nodeLit1113 = true := by
  decide +kernel

/-- The packed pairings at the node `1114`. -/
def nodeLit1114 : ℕ := precomputed% 26775 0x68bc97dd8f96d1e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1114)
    (fun v ↦ residualKernel.profStage1 v 1114) 1114)

/-- The check of the node `1114`. -/
theorem nodeLit1114_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1114)
      (fun v ↦ residualKernel.profStage1 v 1114) 1114 nodeLit1114 = true := by
  decide +kernel

/-- The packed pairings at the node `1115`. -/
def nodeLit1115 : ℕ := precomputed% 26775 0x24d2750fe30d54a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1115)
    (fun v ↦ residualKernel.profStage1 v 1115) 1115)

/-- The check of the node `1115`. -/
theorem nodeLit1115_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1115)
      (fun v ↦ residualKernel.profStage1 v 1115) 1115 nodeLit1115 = true := by
  decide +kernel

/-- The packed pairings at the node `1116`. -/
def nodeLit1116 : ℕ := precomputed% 26775 0xc74620d1ec1c7036
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1116)
    (fun v ↦ residualKernel.profStage1 v 1116) 1116)

/-- The check of the node `1116`. -/
theorem nodeLit1116_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1116)
      (fun v ↦ residualKernel.profStage1 v 1116) 1116 nodeLit1116 = true := by
  decide +kernel

/-- The packed pairings at the node `1117`. -/
def nodeLit1117 : ℕ := precomputed% 26775 0x3d9229bdcce93065
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1117)
    (fun v ↦ residualKernel.profStage1 v 1117) 1117)

/-- The check of the node `1117`. -/
theorem nodeLit1117_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1117)
      (fun v ↦ residualKernel.profStage1 v 1117) 1117 nodeLit1117 = true := by
  decide +kernel

/-- The packed pairings at the node `1118`. -/
def nodeLit1118 : ℕ := precomputed% 26775 0x07cdc36aa789ae60
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1118)
    (fun v ↦ residualKernel.profStage1 v 1118) 1118)

/-- The check of the node `1118`. -/
theorem nodeLit1118_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1118)
      (fun v ↦ residualKernel.profStage1 v 1118) 1118 nodeLit1118 = true := by
  decide +kernel

/-- The packed pairings at the node `1119`. -/
def nodeLit1119 : ℕ := precomputed% 26775 0xa0b8ba307845237b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1119)
    (fun v ↦ residualKernel.profStage1 v 1119) 1119)

/-- The check of the node `1119`. -/
theorem nodeLit1119_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1119)
      (fun v ↦ residualKernel.profStage1 v 1119) 1119 nodeLit1119 = true := by
  decide +kernel

/-- The packed pairings at the node `1120`. -/
def nodeLit1120 : ℕ := precomputed% 26775 0x9ff9b22e74b3c599
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1120)
    (fun v ↦ residualKernel.profStage1 v 1120) 1120)

/-- The check of the node `1120`. -/
theorem nodeLit1120_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1120)
      (fun v ↦ residualKernel.profStage1 v 1120) 1120 nodeLit1120 = true := by
  decide +kernel

/-- The packed pairings at the node `1121`. -/
def nodeLit1121 : ℕ := precomputed% 26775 0xa35e1f3683e631f9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1121)
    (fun v ↦ residualKernel.profStage1 v 1121) 1121)

/-- The check of the node `1121`. -/
theorem nodeLit1121_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1121)
      (fun v ↦ residualKernel.profStage1 v 1121) 1121 nodeLit1121 = true := by
  decide +kernel

/-- The packed pairings at the node `1122`. -/
def nodeLit1122 : ℕ := precomputed% 26775 0x8e924d2a0ebb43ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1122)
    (fun v ↦ residualKernel.profStage1 v 1122) 1122)

/-- The check of the node `1122`. -/
theorem nodeLit1122_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1122)
      (fun v ↦ residualKernel.profStage1 v 1122) 1122 nodeLit1122 = true := by
  decide +kernel

/-- The packed pairings at the node `1123`. -/
def nodeLit1123 : ℕ := precomputed% 26775 0x9b12a8d4a13af3c9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1123)
    (fun v ↦ residualKernel.profStage1 v 1123) 1123)

/-- The check of the node `1123`. -/
theorem nodeLit1123_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1123)
      (fun v ↦ residualKernel.profStage1 v 1123) 1123 nodeLit1123 = true := by
  decide +kernel

/-- The packed pairings at the node `1124`. -/
def nodeLit1124 : ℕ := precomputed% 26775 0x3b52412349c6ef2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1124)
    (fun v ↦ residualKernel.profStage1 v 1124) 1124)

/-- The check of the node `1124`. -/
theorem nodeLit1124_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1124)
      (fun v ↦ residualKernel.profStage1 v 1124) 1124 nodeLit1124 = true := by
  decide +kernel

/-- The packed pairings at the node `1125`. -/
def nodeLit1125 : ℕ := precomputed% 26775 0x3dea14f88299b28b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1125)
    (fun v ↦ residualKernel.profStage1 v 1125) 1125)

/-- The check of the node `1125`. -/
theorem nodeLit1125_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1125)
      (fun v ↦ residualKernel.profStage1 v 1125) 1125 nodeLit1125 = true := by
  decide +kernel

/-- The packed pairings at the node `1126`. -/
def nodeLit1126 : ℕ := precomputed% 26775 0x81adf3793182709e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1126)
    (fun v ↦ residualKernel.profStage1 v 1126) 1126)

/-- The check of the node `1126`. -/
theorem nodeLit1126_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1126)
      (fun v ↦ residualKernel.profStage1 v 1126) 1126 nodeLit1126 = true := by
  decide +kernel

/-- The packed pairings at the node `1127`. -/
def nodeLit1127 : ℕ := precomputed% 26775 0x7394200981ba9298
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1127)
    (fun v ↦ residualKernel.profStage1 v 1127) 1127)

/-- The check of the node `1127`. -/
theorem nodeLit1127_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1127)
      (fun v ↦ residualKernel.profStage1 v 1127) 1127 nodeLit1127 = true := by
  decide +kernel

/-- The packed pairings at the node `1128`. -/
def nodeLit1128 : ℕ := precomputed% 26775 0x93f6152e2eab2fbc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1128)
    (fun v ↦ residualKernel.profStage1 v 1128) 1128)

/-- The check of the node `1128`. -/
theorem nodeLit1128_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1128)
      (fun v ↦ residualKernel.profStage1 v 1128) 1128 nodeLit1128 = true := by
  decide +kernel

/-- The packed pairings at the node `1129`. -/
def nodeLit1129 : ℕ := precomputed% 26775 0x30eeda283ff5309a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1129)
    (fun v ↦ residualKernel.profStage1 v 1129) 1129)

/-- The check of the node `1129`. -/
theorem nodeLit1129_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1129)
      (fun v ↦ residualKernel.profStage1 v 1129) 1129 nodeLit1129 = true := by
  decide +kernel

/-- The packed pairings at the node `1130`. -/
def nodeLit1130 : ℕ := precomputed% 26775 0xbd02fa8233005807
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1130)
    (fun v ↦ residualKernel.profStage1 v 1130) 1130)

/-- The check of the node `1130`. -/
theorem nodeLit1130_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1130)
      (fun v ↦ residualKernel.profStage1 v 1130) 1130 nodeLit1130 = true := by
  decide +kernel

/-- The packed pairings at the node `1131`. -/
def nodeLit1131 : ℕ := precomputed% 26775 0xebbe7874a89ff4ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1131)
    (fun v ↦ residualKernel.profStage1 v 1131) 1131)

/-- The check of the node `1131`. -/
theorem nodeLit1131_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1131)
      (fun v ↦ residualKernel.profStage1 v 1131) 1131 nodeLit1131 = true := by
  decide +kernel

/-- The packed pairings at the node `1132`. -/
def nodeLit1132 : ℕ := precomputed% 26775 0xc42593c147c2ba6c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1132)
    (fun v ↦ residualKernel.profStage1 v 1132) 1132)

/-- The check of the node `1132`. -/
theorem nodeLit1132_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1132)
      (fun v ↦ residualKernel.profStage1 v 1132) 1132 nodeLit1132 = true := by
  decide +kernel

/-- The packed pairings at the node `1133`. -/
def nodeLit1133 : ℕ := precomputed% 26775 0xa7bf16ed1ae94e00
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1133)
    (fun v ↦ residualKernel.profStage1 v 1133) 1133)

/-- The check of the node `1133`. -/
theorem nodeLit1133_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1133)
      (fun v ↦ residualKernel.profStage1 v 1133) 1133 nodeLit1133 = true := by
  decide +kernel

/-- The packed pairings at the node `1134`. -/
def nodeLit1134 : ℕ := precomputed% 26775 0x7e9a5b1fe1513d23
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1134)
    (fun v ↦ residualKernel.profStage1 v 1134) 1134)

/-- The check of the node `1134`. -/
theorem nodeLit1134_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1134)
      (fun v ↦ residualKernel.profStage1 v 1134) 1134 nodeLit1134 = true := by
  decide +kernel

/-- The packed pairings at the node `1135`. -/
def nodeLit1135 : ℕ := precomputed% 26775 0xca5afa688b7e4918
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1135)
    (fun v ↦ residualKernel.profStage1 v 1135) 1135)

/-- The check of the node `1135`. -/
theorem nodeLit1135_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1135)
      (fun v ↦ residualKernel.profStage1 v 1135) 1135 nodeLit1135 = true := by
  decide +kernel

/-- The packed pairings at the node `1136`. -/
def nodeLit1136 : ℕ := precomputed% 26775 0x4f78fded8afb6141
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1136)
    (fun v ↦ residualKernel.profStage1 v 1136) 1136)

/-- The check of the node `1136`. -/
theorem nodeLit1136_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1136)
      (fun v ↦ residualKernel.profStage1 v 1136) 1136 nodeLit1136 = true := by
  decide +kernel

/-- The packed pairings at the node `1137`. -/
def nodeLit1137 : ℕ := precomputed% 26775 0x23f16db096b0f754
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1137)
    (fun v ↦ residualKernel.profStage1 v 1137) 1137)

/-- The check of the node `1137`. -/
theorem nodeLit1137_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1137)
      (fun v ↦ residualKernel.profStage1 v 1137) 1137 nodeLit1137 = true := by
  decide +kernel

/-- The packed pairings at the node `1138`. -/
def nodeLit1138 : ℕ := precomputed% 26775 0x0b37b45ea26ae1a6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1138)
    (fun v ↦ residualKernel.profStage1 v 1138) 1138)

/-- The check of the node `1138`. -/
theorem nodeLit1138_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1138)
      (fun v ↦ residualKernel.profStage1 v 1138) 1138 nodeLit1138 = true := by
  decide +kernel

/-- The packed pairings at the node `1139`. -/
def nodeLit1139 : ℕ := precomputed% 26775 0xe9cdcd10c22cf629
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1139)
    (fun v ↦ residualKernel.profStage1 v 1139) 1139)

/-- The check of the node `1139`. -/
theorem nodeLit1139_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1139)
      (fun v ↦ residualKernel.profStage1 v 1139) 1139 nodeLit1139 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
