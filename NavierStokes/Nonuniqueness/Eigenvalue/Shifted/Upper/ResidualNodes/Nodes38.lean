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
# The residual pairings of the upper family at the nodes 1140 to 1169

For every node `j` of this range, `nodeLit1140` to `nodeLit1169` store the packed pairings of the 25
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

/-- The packed pairings at the node `1140`. -/
def nodeLit1140 : ℕ := precomputed% 26775 0x231f6cfd69115b31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1140)
    (fun v ↦ residualKernel.profStage1 v 1140) 1140)

/-- The check of the node `1140`. -/
theorem nodeLit1140_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1140)
      (fun v ↦ residualKernel.profStage1 v 1140) 1140 nodeLit1140 = true := by
  decide +kernel

/-- The packed pairings at the node `1141`. -/
def nodeLit1141 : ℕ := precomputed% 26775 0x39fb7809accf06b5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1141)
    (fun v ↦ residualKernel.profStage1 v 1141) 1141)

/-- The check of the node `1141`. -/
theorem nodeLit1141_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1141)
      (fun v ↦ residualKernel.profStage1 v 1141) 1141 nodeLit1141 = true := by
  decide +kernel

/-- The packed pairings at the node `1142`. -/
def nodeLit1142 : ℕ := precomputed% 26775 0xb4b255440f1d5749
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1142)
    (fun v ↦ residualKernel.profStage1 v 1142) 1142)

/-- The check of the node `1142`. -/
theorem nodeLit1142_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1142)
      (fun v ↦ residualKernel.profStage1 v 1142) 1142 nodeLit1142 = true := by
  decide +kernel

/-- The packed pairings at the node `1143`. -/
def nodeLit1143 : ℕ := precomputed% 26775 0xc5ef948bf5363d20
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1143)
    (fun v ↦ residualKernel.profStage1 v 1143) 1143)

/-- The check of the node `1143`. -/
theorem nodeLit1143_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1143)
      (fun v ↦ residualKernel.profStage1 v 1143) 1143 nodeLit1143 = true := by
  decide +kernel

/-- The packed pairings at the node `1144`. -/
def nodeLit1144 : ℕ := precomputed% 26775 0xa0316d77a83e3442
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1144)
    (fun v ↦ residualKernel.profStage1 v 1144) 1144)

/-- The check of the node `1144`. -/
theorem nodeLit1144_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1144)
      (fun v ↦ residualKernel.profStage1 v 1144) 1144 nodeLit1144 = true := by
  decide +kernel

/-- The packed pairings at the node `1145`. -/
def nodeLit1145 : ℕ := precomputed% 26775 0x675f2e2c540fba10
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1145)
    (fun v ↦ residualKernel.profStage1 v 1145) 1145)

/-- The check of the node `1145`. -/
theorem nodeLit1145_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1145)
      (fun v ↦ residualKernel.profStage1 v 1145) 1145 nodeLit1145 = true := by
  decide +kernel

/-- The packed pairings at the node `1146`. -/
def nodeLit1146 : ℕ := precomputed% 26775 0x44d91323ac849767
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1146)
    (fun v ↦ residualKernel.profStage1 v 1146) 1146)

/-- The check of the node `1146`. -/
theorem nodeLit1146_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1146)
      (fun v ↦ residualKernel.profStage1 v 1146) 1146 nodeLit1146 = true := by
  decide +kernel

/-- The packed pairings at the node `1147`. -/
def nodeLit1147 : ℕ := precomputed% 26775 0x6baac770af38f4c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1147)
    (fun v ↦ residualKernel.profStage1 v 1147) 1147)

/-- The check of the node `1147`. -/
theorem nodeLit1147_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1147)
      (fun v ↦ residualKernel.profStage1 v 1147) 1147 nodeLit1147 = true := by
  decide +kernel

/-- The packed pairings at the node `1148`. -/
def nodeLit1148 : ℕ := precomputed% 26775 0x8a8e7247ef0caef4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1148)
    (fun v ↦ residualKernel.profStage1 v 1148) 1148)

/-- The check of the node `1148`. -/
theorem nodeLit1148_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1148)
      (fun v ↦ residualKernel.profStage1 v 1148) 1148 nodeLit1148 = true := by
  decide +kernel

/-- The packed pairings at the node `1149`. -/
def nodeLit1149 : ℕ := precomputed% 26775 0xb73a6f28e3852caf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1149)
    (fun v ↦ residualKernel.profStage1 v 1149) 1149)

/-- The check of the node `1149`. -/
theorem nodeLit1149_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1149)
      (fun v ↦ residualKernel.profStage1 v 1149) 1149 nodeLit1149 = true := by
  decide +kernel

/-- The packed pairings at the node `1150`. -/
def nodeLit1150 : ℕ := precomputed% 26775 0x8ac0195ac28aa314
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1150)
    (fun v ↦ residualKernel.profStage1 v 1150) 1150)

/-- The check of the node `1150`. -/
theorem nodeLit1150_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1150)
      (fun v ↦ residualKernel.profStage1 v 1150) 1150 nodeLit1150 = true := by
  decide +kernel

/-- The packed pairings at the node `1151`. -/
def nodeLit1151 : ℕ := precomputed% 26775 0x315ee7f56ea55680
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1151)
    (fun v ↦ residualKernel.profStage1 v 1151) 1151)

/-- The check of the node `1151`. -/
theorem nodeLit1151_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1151)
      (fun v ↦ residualKernel.profStage1 v 1151) 1151 nodeLit1151 = true := by
  decide +kernel

/-- The packed pairings at the node `1152`. -/
def nodeLit1152 : ℕ := precomputed% 26775 0xc4dcd67823f5a71b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1152)
    (fun v ↦ residualKernel.profStage1 v 1152) 1152)

/-- The check of the node `1152`. -/
theorem nodeLit1152_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1152)
      (fun v ↦ residualKernel.profStage1 v 1152) 1152 nodeLit1152 = true := by
  decide +kernel

/-- The packed pairings at the node `1153`. -/
def nodeLit1153 : ℕ := precomputed% 26775 0x20bcf3c1d1dad89d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1153)
    (fun v ↦ residualKernel.profStage1 v 1153) 1153)

/-- The check of the node `1153`. -/
theorem nodeLit1153_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1153)
      (fun v ↦ residualKernel.profStage1 v 1153) 1153 nodeLit1153 = true := by
  decide +kernel

/-- The packed pairings at the node `1154`. -/
def nodeLit1154 : ℕ := precomputed% 26775 0xc8560d2bb15c0f02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1154)
    (fun v ↦ residualKernel.profStage1 v 1154) 1154)

/-- The check of the node `1154`. -/
theorem nodeLit1154_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1154)
      (fun v ↦ residualKernel.profStage1 v 1154) 1154 nodeLit1154 = true := by
  decide +kernel

/-- The packed pairings at the node `1155`. -/
def nodeLit1155 : ℕ := precomputed% 26775 0xfcbe0504325962a1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1155)
    (fun v ↦ residualKernel.profStage1 v 1155) 1155)

/-- The check of the node `1155`. -/
theorem nodeLit1155_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1155)
      (fun v ↦ residualKernel.profStage1 v 1155) 1155 nodeLit1155 = true := by
  decide +kernel

/-- The packed pairings at the node `1156`. -/
def nodeLit1156 : ℕ := precomputed% 26775 0x35558f37e7450f61
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1156)
    (fun v ↦ residualKernel.profStage1 v 1156) 1156)

/-- The check of the node `1156`. -/
theorem nodeLit1156_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1156)
      (fun v ↦ residualKernel.profStage1 v 1156) 1156 nodeLit1156 = true := by
  decide +kernel

/-- The packed pairings at the node `1157`. -/
def nodeLit1157 : ℕ := precomputed% 26775 0x25ae2de4d1a81327
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1157)
    (fun v ↦ residualKernel.profStage1 v 1157) 1157)

/-- The check of the node `1157`. -/
theorem nodeLit1157_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1157)
      (fun v ↦ residualKernel.profStage1 v 1157) 1157 nodeLit1157 = true := by
  decide +kernel

/-- The packed pairings at the node `1158`. -/
def nodeLit1158 : ℕ := precomputed% 26775 0xd7db003ea01081e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1158)
    (fun v ↦ residualKernel.profStage1 v 1158) 1158)

/-- The check of the node `1158`. -/
theorem nodeLit1158_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1158)
      (fun v ↦ residualKernel.profStage1 v 1158) 1158 nodeLit1158 = true := by
  decide +kernel

/-- The packed pairings at the node `1159`. -/
def nodeLit1159 : ℕ := precomputed% 26775 0x0697c8bb71b57c11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1159)
    (fun v ↦ residualKernel.profStage1 v 1159) 1159)

/-- The check of the node `1159`. -/
theorem nodeLit1159_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1159)
      (fun v ↦ residualKernel.profStage1 v 1159) 1159 nodeLit1159 = true := by
  decide +kernel

/-- The packed pairings at the node `1160`. -/
def nodeLit1160 : ℕ := precomputed% 26775 0x61a48aff20be168d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1160)
    (fun v ↦ residualKernel.profStage1 v 1160) 1160)

/-- The check of the node `1160`. -/
theorem nodeLit1160_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1160)
      (fun v ↦ residualKernel.profStage1 v 1160) 1160 nodeLit1160 = true := by
  decide +kernel

/-- The packed pairings at the node `1161`. -/
def nodeLit1161 : ℕ := precomputed% 26775 0xe875df7de9159768
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1161)
    (fun v ↦ residualKernel.profStage1 v 1161) 1161)

/-- The check of the node `1161`. -/
theorem nodeLit1161_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1161)
      (fun v ↦ residualKernel.profStage1 v 1161) 1161 nodeLit1161 = true := by
  decide +kernel

/-- The packed pairings at the node `1162`. -/
def nodeLit1162 : ℕ := precomputed% 26775 0x85c1caef6d053b86
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1162)
    (fun v ↦ residualKernel.profStage1 v 1162) 1162)

/-- The check of the node `1162`. -/
theorem nodeLit1162_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1162)
      (fun v ↦ residualKernel.profStage1 v 1162) 1162 nodeLit1162 = true := by
  decide +kernel

/-- The packed pairings at the node `1163`. -/
def nodeLit1163 : ℕ := precomputed% 26775 0xffa3c6a432849c81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1163)
    (fun v ↦ residualKernel.profStage1 v 1163) 1163)

/-- The check of the node `1163`. -/
theorem nodeLit1163_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1163)
      (fun v ↦ residualKernel.profStage1 v 1163) 1163 nodeLit1163 = true := by
  decide +kernel

/-- The packed pairings at the node `1164`. -/
def nodeLit1164 : ℕ := precomputed% 26775 0xdfd8b39a91aafb7f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1164)
    (fun v ↦ residualKernel.profStage1 v 1164) 1164)

/-- The check of the node `1164`. -/
theorem nodeLit1164_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1164)
      (fun v ↦ residualKernel.profStage1 v 1164) 1164 nodeLit1164 = true := by
  decide +kernel

/-- The packed pairings at the node `1165`. -/
def nodeLit1165 : ℕ := precomputed% 26775 0x70920a263c40d1f8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1165)
    (fun v ↦ residualKernel.profStage1 v 1165) 1165)

/-- The check of the node `1165`. -/
theorem nodeLit1165_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1165)
      (fun v ↦ residualKernel.profStage1 v 1165) 1165 nodeLit1165 = true := by
  decide +kernel

/-- The packed pairings at the node `1166`. -/
def nodeLit1166 : ℕ := precomputed% 26775 0x054122acbf5378c6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1166)
    (fun v ↦ residualKernel.profStage1 v 1166) 1166)

/-- The check of the node `1166`. -/
theorem nodeLit1166_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1166)
      (fun v ↦ residualKernel.profStage1 v 1166) 1166 nodeLit1166 = true := by
  decide +kernel

/-- The packed pairings at the node `1167`. -/
def nodeLit1167 : ℕ := precomputed% 26775 0x0db34c4d45f1c29b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1167)
    (fun v ↦ residualKernel.profStage1 v 1167) 1167)

/-- The check of the node `1167`. -/
theorem nodeLit1167_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1167)
      (fun v ↦ residualKernel.profStage1 v 1167) 1167 nodeLit1167 = true := by
  decide +kernel

/-- The packed pairings at the node `1168`. -/
def nodeLit1168 : ℕ := precomputed% 26775 0x5be2191f54429bb9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1168)
    (fun v ↦ residualKernel.profStage1 v 1168) 1168)

/-- The check of the node `1168`. -/
theorem nodeLit1168_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1168)
      (fun v ↦ residualKernel.profStage1 v 1168) 1168 nodeLit1168 = true := by
  decide +kernel

/-- The packed pairings at the node `1169`. -/
def nodeLit1169 : ℕ := precomputed% 26775 0x5fce7ff56d078f05
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1169)
    (fun v ↦ residualKernel.profStage1 v 1169) 1169)

/-- The check of the node `1169`. -/
theorem nodeLit1169_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1169)
      (fun v ↦ residualKernel.profStage1 v 1169) 1169 nodeLit1169 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
