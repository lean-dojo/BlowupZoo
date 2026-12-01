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
# The residual pairings of the upper family at the nodes 1170 to 1199

For every node `j` of this range, `nodeLit1170` to `nodeLit1199` store the packed pairings of the 25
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

/-- The packed pairings at the node `1170`. -/
def nodeLit1170 : ℕ := precomputed% 26775 0xde156348bf74e9c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1170)
    (fun v ↦ residualKernel.profStage1 v 1170) 1170)

/-- The check of the node `1170`. -/
theorem nodeLit1170_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1170)
      (fun v ↦ residualKernel.profStage1 v 1170) 1170 nodeLit1170 = true := by
  decide +kernel

/-- The packed pairings at the node `1171`. -/
def nodeLit1171 : ℕ := precomputed% 26775 0x98234b1ee28a2199
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1171)
    (fun v ↦ residualKernel.profStage1 v 1171) 1171)

/-- The check of the node `1171`. -/
theorem nodeLit1171_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1171)
      (fun v ↦ residualKernel.profStage1 v 1171) 1171 nodeLit1171 = true := by
  decide +kernel

/-- The packed pairings at the node `1172`. -/
def nodeLit1172 : ℕ := precomputed% 26775 0x7810f234b4ad9ebb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1172)
    (fun v ↦ residualKernel.profStage1 v 1172) 1172)

/-- The check of the node `1172`. -/
theorem nodeLit1172_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1172)
      (fun v ↦ residualKernel.profStage1 v 1172) 1172 nodeLit1172 = true := by
  decide +kernel

/-- The packed pairings at the node `1173`. -/
def nodeLit1173 : ℕ := precomputed% 26775 0x289f8bbccbbbb59c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1173)
    (fun v ↦ residualKernel.profStage1 v 1173) 1173)

/-- The check of the node `1173`. -/
theorem nodeLit1173_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1173)
      (fun v ↦ residualKernel.profStage1 v 1173) 1173 nodeLit1173 = true := by
  decide +kernel

/-- The packed pairings at the node `1174`. -/
def nodeLit1174 : ℕ := precomputed% 26775 0xe4886c72e8075771
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1174)
    (fun v ↦ residualKernel.profStage1 v 1174) 1174)

/-- The check of the node `1174`. -/
theorem nodeLit1174_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1174)
      (fun v ↦ residualKernel.profStage1 v 1174) 1174 nodeLit1174 = true := by
  decide +kernel

/-- The packed pairings at the node `1175`. -/
def nodeLit1175 : ℕ := precomputed% 26775 0x011dfb5f37641389
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1175)
    (fun v ↦ residualKernel.profStage1 v 1175) 1175)

/-- The check of the node `1175`. -/
theorem nodeLit1175_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1175)
      (fun v ↦ residualKernel.profStage1 v 1175) 1175 nodeLit1175 = true := by
  decide +kernel

/-- The packed pairings at the node `1176`. -/
def nodeLit1176 : ℕ := precomputed% 26775 0xec10aa3f0cae5ccb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1176)
    (fun v ↦ residualKernel.profStage1 v 1176) 1176)

/-- The check of the node `1176`. -/
theorem nodeLit1176_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1176)
      (fun v ↦ residualKernel.profStage1 v 1176) 1176 nodeLit1176 = true := by
  decide +kernel

/-- The packed pairings at the node `1177`. -/
def nodeLit1177 : ℕ := precomputed% 26775 0x71766974f509dbb2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1177)
    (fun v ↦ residualKernel.profStage1 v 1177) 1177)

/-- The check of the node `1177`. -/
theorem nodeLit1177_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1177)
      (fun v ↦ residualKernel.profStage1 v 1177) 1177 nodeLit1177 = true := by
  decide +kernel

/-- The packed pairings at the node `1178`. -/
def nodeLit1178 : ℕ := precomputed% 26775 0x757b95e2584b3ff0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1178)
    (fun v ↦ residualKernel.profStage1 v 1178) 1178)

/-- The check of the node `1178`. -/
theorem nodeLit1178_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1178)
      (fun v ↦ residualKernel.profStage1 v 1178) 1178 nodeLit1178 = true := by
  decide +kernel

/-- The packed pairings at the node `1179`. -/
def nodeLit1179 : ℕ := precomputed% 26775 0x0f2b8c4aeaf3a323
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1179)
    (fun v ↦ residualKernel.profStage1 v 1179) 1179)

/-- The check of the node `1179`. -/
theorem nodeLit1179_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1179)
      (fun v ↦ residualKernel.profStage1 v 1179) 1179 nodeLit1179 = true := by
  decide +kernel

/-- The packed pairings at the node `1180`. -/
def nodeLit1180 : ℕ := precomputed% 26775 0x2c824196bc21bb49
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1180)
    (fun v ↦ residualKernel.profStage1 v 1180) 1180)

/-- The check of the node `1180`. -/
theorem nodeLit1180_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1180)
      (fun v ↦ residualKernel.profStage1 v 1180) 1180 nodeLit1180 = true := by
  decide +kernel

/-- The packed pairings at the node `1181`. -/
def nodeLit1181 : ℕ := precomputed% 26775 0xac56296342675f66
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1181)
    (fun v ↦ residualKernel.profStage1 v 1181) 1181)

/-- The check of the node `1181`. -/
theorem nodeLit1181_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1181)
      (fun v ↦ residualKernel.profStage1 v 1181) 1181 nodeLit1181 = true := by
  decide +kernel

/-- The packed pairings at the node `1182`. -/
def nodeLit1182 : ℕ := precomputed% 26775 0x0b596e02488f265e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1182)
    (fun v ↦ residualKernel.profStage1 v 1182) 1182)

/-- The check of the node `1182`. -/
theorem nodeLit1182_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1182)
      (fun v ↦ residualKernel.profStage1 v 1182) 1182 nodeLit1182 = true := by
  decide +kernel

/-- The packed pairings at the node `1183`. -/
def nodeLit1183 : ℕ := precomputed% 26775 0xc6a3388d4732ed28
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1183)
    (fun v ↦ residualKernel.profStage1 v 1183) 1183)

/-- The check of the node `1183`. -/
theorem nodeLit1183_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1183)
      (fun v ↦ residualKernel.profStage1 v 1183) 1183 nodeLit1183 = true := by
  decide +kernel

/-- The packed pairings at the node `1184`. -/
def nodeLit1184 : ℕ := precomputed% 26775 0xa333efa27810c56a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1184)
    (fun v ↦ residualKernel.profStage1 v 1184) 1184)

/-- The check of the node `1184`. -/
theorem nodeLit1184_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1184)
      (fun v ↦ residualKernel.profStage1 v 1184) 1184 nodeLit1184 = true := by
  decide +kernel

/-- The packed pairings at the node `1185`. -/
def nodeLit1185 : ℕ := precomputed% 26775 0xc22558988e9d6e32
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1185)
    (fun v ↦ residualKernel.profStage1 v 1185) 1185)

/-- The check of the node `1185`. -/
theorem nodeLit1185_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1185)
      (fun v ↦ residualKernel.profStage1 v 1185) 1185 nodeLit1185 = true := by
  decide +kernel

/-- The packed pairings at the node `1186`. -/
def nodeLit1186 : ℕ := precomputed% 26775 0x6018ad7b44e1681f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1186)
    (fun v ↦ residualKernel.profStage1 v 1186) 1186)

/-- The check of the node `1186`. -/
theorem nodeLit1186_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1186)
      (fun v ↦ residualKernel.profStage1 v 1186) 1186 nodeLit1186 = true := by
  decide +kernel

/-- The packed pairings at the node `1187`. -/
def nodeLit1187 : ℕ := precomputed% 26775 0xbae800377a9e26e1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1187)
    (fun v ↦ residualKernel.profStage1 v 1187) 1187)

/-- The check of the node `1187`. -/
theorem nodeLit1187_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1187)
      (fun v ↦ residualKernel.profStage1 v 1187) 1187 nodeLit1187 = true := by
  decide +kernel

/-- The packed pairings at the node `1188`. -/
def nodeLit1188 : ℕ := precomputed% 26775 0x3bda90b4a0005f91
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1188)
    (fun v ↦ residualKernel.profStage1 v 1188) 1188)

/-- The check of the node `1188`. -/
theorem nodeLit1188_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1188)
      (fun v ↦ residualKernel.profStage1 v 1188) 1188 nodeLit1188 = true := by
  decide +kernel

/-- The packed pairings at the node `1189`. -/
def nodeLit1189 : ℕ := precomputed% 26775 0x80edb87bedf90b12
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1189)
    (fun v ↦ residualKernel.profStage1 v 1189) 1189)

/-- The check of the node `1189`. -/
theorem nodeLit1189_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1189)
      (fun v ↦ residualKernel.profStage1 v 1189) 1189 nodeLit1189 = true := by
  decide +kernel

/-- The packed pairings at the node `1190`. -/
def nodeLit1190 : ℕ := precomputed% 26775 0x35f3b9ec9f9d2285
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1190)
    (fun v ↦ residualKernel.profStage1 v 1190) 1190)

/-- The check of the node `1190`. -/
theorem nodeLit1190_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1190)
      (fun v ↦ residualKernel.profStage1 v 1190) 1190 nodeLit1190 = true := by
  decide +kernel

/-- The packed pairings at the node `1191`. -/
def nodeLit1191 : ℕ := precomputed% 26775 0xcd0094edfd4d7c59
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1191)
    (fun v ↦ residualKernel.profStage1 v 1191) 1191)

/-- The check of the node `1191`. -/
theorem nodeLit1191_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1191)
      (fun v ↦ residualKernel.profStage1 v 1191) 1191 nodeLit1191 = true := by
  decide +kernel

/-- The packed pairings at the node `1192`. -/
def nodeLit1192 : ℕ := precomputed% 26775 0xc57a06abfe63fe8c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1192)
    (fun v ↦ residualKernel.profStage1 v 1192) 1192)

/-- The check of the node `1192`. -/
theorem nodeLit1192_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1192)
      (fun v ↦ residualKernel.profStage1 v 1192) 1192 nodeLit1192 = true := by
  decide +kernel

/-- The packed pairings at the node `1193`. -/
def nodeLit1193 : ℕ := precomputed% 26775 0x86e08fdcaef8d267
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1193)
    (fun v ↦ residualKernel.profStage1 v 1193) 1193)

/-- The check of the node `1193`. -/
theorem nodeLit1193_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1193)
      (fun v ↦ residualKernel.profStage1 v 1193) 1193 nodeLit1193 = true := by
  decide +kernel

/-- The packed pairings at the node `1194`. -/
def nodeLit1194 : ℕ := precomputed% 26775 0x1eb1fcc56515fab2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1194)
    (fun v ↦ residualKernel.profStage1 v 1194) 1194)

/-- The check of the node `1194`. -/
theorem nodeLit1194_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1194)
      (fun v ↦ residualKernel.profStage1 v 1194) 1194 nodeLit1194 = true := by
  decide +kernel

/-- The packed pairings at the node `1195`. -/
def nodeLit1195 : ℕ := precomputed% 26775 0x2a9d3b42c8dcbdd4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1195)
    (fun v ↦ residualKernel.profStage1 v 1195) 1195)

/-- The check of the node `1195`. -/
theorem nodeLit1195_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1195)
      (fun v ↦ residualKernel.profStage1 v 1195) 1195 nodeLit1195 = true := by
  decide +kernel

/-- The packed pairings at the node `1196`. -/
def nodeLit1196 : ℕ := precomputed% 26775 0xfe67cb22f3719cb1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1196)
    (fun v ↦ residualKernel.profStage1 v 1196) 1196)

/-- The check of the node `1196`. -/
theorem nodeLit1196_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1196)
      (fun v ↦ residualKernel.profStage1 v 1196) 1196 nodeLit1196 = true := by
  decide +kernel

/-- The packed pairings at the node `1197`. -/
def nodeLit1197 : ℕ := precomputed% 26775 0x04842c57d607585c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1197)
    (fun v ↦ residualKernel.profStage1 v 1197) 1197)

/-- The check of the node `1197`. -/
theorem nodeLit1197_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1197)
      (fun v ↦ residualKernel.profStage1 v 1197) 1197 nodeLit1197 = true := by
  decide +kernel

/-- The packed pairings at the node `1198`. -/
def nodeLit1198 : ℕ := precomputed% 26775 0x50b4523946ea2270
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1198)
    (fun v ↦ residualKernel.profStage1 v 1198) 1198)

/-- The check of the node `1198`. -/
theorem nodeLit1198_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1198)
      (fun v ↦ residualKernel.profStage1 v 1198) 1198 nodeLit1198 = true := by
  decide +kernel

/-- The packed pairings at the node `1199`. -/
def nodeLit1199 : ℕ := precomputed% 26775 0x8f8765f1f540d77b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1199)
    (fun v ↦ residualKernel.profStage1 v 1199) 1199)

/-- The check of the node `1199`. -/
theorem nodeLit1199_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1199)
      (fun v ↦ residualKernel.profStage1 v 1199) 1199 nodeLit1199 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
