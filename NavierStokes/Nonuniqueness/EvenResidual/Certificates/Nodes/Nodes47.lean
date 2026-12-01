/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1175 to 1199

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1175`. -/
def evNode1175 : ℕ := precomputed% 2280 0xa4f0155239e94145
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1175)
    (fun v ↦ evenKernel.profStage1 v 1175) 1175)

/-- At `β = 1175π/3612`, the stored values `evNode1175` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1175_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1175)
      (fun v ↦ evenKernel.profStage1 v 1175) 1175 evNode1175 = true := by
  decide +kernel

/-- The packed values at the node `1176`. -/
def evNode1176 : ℕ := precomputed% 2280 0x3f4bbc15dc42ef13
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1176)
    (fun v ↦ evenKernel.profStage1 v 1176) 1176)

/-- At `β = 1176π/3612`, the stored values `evNode1176` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1176_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1176)
      (fun v ↦ evenKernel.profStage1 v 1176) 1176 evNode1176 = true := by
  decide +kernel

/-- The packed values at the node `1177`. -/
def evNode1177 : ℕ := precomputed% 2280 0xcf59e81bef486a65
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1177)
    (fun v ↦ evenKernel.profStage1 v 1177) 1177)

/-- At `β = 1177π/3612`, the stored values `evNode1177` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1177_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1177)
      (fun v ↦ evenKernel.profStage1 v 1177) 1177 evNode1177 = true := by
  decide +kernel

/-- The packed values at the node `1178`. -/
def evNode1178 : ℕ := precomputed% 2280 0x86cea189e3f53003
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1178)
    (fun v ↦ evenKernel.profStage1 v 1178) 1178)

/-- At `β = 1178π/3612`, the stored values `evNode1178` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1178_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1178)
      (fun v ↦ evenKernel.profStage1 v 1178) 1178 evNode1178 = true := by
  decide +kernel

/-- The packed values at the node `1179`. -/
def evNode1179 : ℕ := precomputed% 2280 0xaedbf811f88b3e5e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1179)
    (fun v ↦ evenKernel.profStage1 v 1179) 1179)

/-- At `β = 1179π/3612`, the stored values `evNode1179` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1179_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1179)
      (fun v ↦ evenKernel.profStage1 v 1179) 1179 evNode1179 = true := by
  decide +kernel

/-- The packed values at the node `1180`. -/
def evNode1180 : ℕ := precomputed% 2280 0x68c318ee1bb22620
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1180)
    (fun v ↦ evenKernel.profStage1 v 1180) 1180)

/-- At `β = 1180π/3612`, the stored values `evNode1180` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1180_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1180)
      (fun v ↦ evenKernel.profStage1 v 1180) 1180 evNode1180 = true := by
  decide +kernel

/-- The packed values at the node `1181`. -/
def evNode1181 : ℕ := precomputed% 2280 0x6dfbc35faa841cc7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1181)
    (fun v ↦ evenKernel.profStage1 v 1181) 1181)

/-- At `β = 1181π/3612`, the stored values `evNode1181` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1181_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1181)
      (fun v ↦ evenKernel.profStage1 v 1181) 1181 evNode1181 = true := by
  decide +kernel

/-- The packed values at the node `1182`. -/
def evNode1182 : ℕ := precomputed% 2280 0xd313d33d35766967
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1182)
    (fun v ↦ evenKernel.profStage1 v 1182) 1182)

/-- At `β = 1182π/3612`, the stored values `evNode1182` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1182_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1182)
      (fun v ↦ evenKernel.profStage1 v 1182) 1182 evNode1182 = true := by
  decide +kernel

/-- The packed values at the node `1183`. -/
def evNode1183 : ℕ := precomputed% 2280 0xa0c991e106d7311c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1183)
    (fun v ↦ evenKernel.profStage1 v 1183) 1183)

/-- At `β = 1183π/3612`, the stored values `evNode1183` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1183_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1183)
      (fun v ↦ evenKernel.profStage1 v 1183) 1183 evNode1183 = true := by
  decide +kernel

/-- The packed values at the node `1184`. -/
def evNode1184 : ℕ := precomputed% 2280 0x32bc6da1652e43cd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1184)
    (fun v ↦ evenKernel.profStage1 v 1184) 1184)

/-- At `β = 1184π/3612`, the stored values `evNode1184` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1184_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1184)
      (fun v ↦ evenKernel.profStage1 v 1184) 1184 evNode1184 = true := by
  decide +kernel

/-- The packed values at the node `1185`. -/
def evNode1185 : ℕ := precomputed% 2280 0xd72e1103bacb8de8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1185)
    (fun v ↦ evenKernel.profStage1 v 1185) 1185)

/-- At `β = 1185π/3612`, the stored values `evNode1185` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1185_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1185)
      (fun v ↦ evenKernel.profStage1 v 1185) 1185 evNode1185 = true := by
  decide +kernel

/-- The packed values at the node `1186`. -/
def evNode1186 : ℕ := precomputed% 2280 0x6853847417e08ed2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1186)
    (fun v ↦ evenKernel.profStage1 v 1186) 1186)

/-- At `β = 1186π/3612`, the stored values `evNode1186` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1186_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1186)
      (fun v ↦ evenKernel.profStage1 v 1186) 1186 evNode1186 = true := by
  decide +kernel

/-- The packed values at the node `1187`. -/
def evNode1187 : ℕ := precomputed% 2280 0x99e1434160309e47
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1187)
    (fun v ↦ evenKernel.profStage1 v 1187) 1187)

/-- At `β = 1187π/3612`, the stored values `evNode1187` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1187_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1187)
      (fun v ↦ evenKernel.profStage1 v 1187) 1187 evNode1187 = true := by
  decide +kernel

/-- The packed values at the node `1188`. -/
def evNode1188 : ℕ := precomputed% 2280 0x51a6d1fcddb16eca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1188)
    (fun v ↦ evenKernel.profStage1 v 1188) 1188)

/-- At `β = 1188π/3612`, the stored values `evNode1188` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1188_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1188)
      (fun v ↦ evenKernel.profStage1 v 1188) 1188 evNode1188 = true := by
  decide +kernel

/-- The packed values at the node `1189`. -/
def evNode1189 : ℕ := precomputed% 2280 0x4027e2a3ebf8c943
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1189)
    (fun v ↦ evenKernel.profStage1 v 1189) 1189)

/-- At `β = 1189π/3612`, the stored values `evNode1189` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1189_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1189)
      (fun v ↦ evenKernel.profStage1 v 1189) 1189 evNode1189 = true := by
  decide +kernel

/-- The packed values at the node `1190`. -/
def evNode1190 : ℕ := precomputed% 2280 0xbd3230437f7b6b91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1190)
    (fun v ↦ evenKernel.profStage1 v 1190) 1190)

/-- At `β = 1190π/3612`, the stored values `evNode1190` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1190_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1190)
      (fun v ↦ evenKernel.profStage1 v 1190) 1190 evNode1190 = true := by
  decide +kernel

/-- The packed values at the node `1191`. -/
def evNode1191 : ℕ := precomputed% 2280 0x25a5dc16e912abaa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1191)
    (fun v ↦ evenKernel.profStage1 v 1191) 1191)

/-- At `β = 1191π/3612`, the stored values `evNode1191` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1191_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1191)
      (fun v ↦ evenKernel.profStage1 v 1191) 1191 evNode1191 = true := by
  decide +kernel

/-- The packed values at the node `1192`. -/
def evNode1192 : ℕ := precomputed% 2280 0x0b09fb1c3b5ab411
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1192)
    (fun v ↦ evenKernel.profStage1 v 1192) 1192)

/-- At `β = 1192π/3612`, the stored values `evNode1192` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1192_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1192)
      (fun v ↦ evenKernel.profStage1 v 1192) 1192 evNode1192 = true := by
  decide +kernel

/-- The packed values at the node `1193`. -/
def evNode1193 : ℕ := precomputed% 2280 0x3d38acbc1790379d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1193)
    (fun v ↦ evenKernel.profStage1 v 1193) 1193)

/-- At `β = 1193π/3612`, the stored values `evNode1193` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1193_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1193)
      (fun v ↦ evenKernel.profStage1 v 1193) 1193 evNode1193 = true := by
  decide +kernel

/-- The packed values at the node `1194`. -/
def evNode1194 : ℕ := precomputed% 2280 0x6ee95c11cbb17248
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1194)
    (fun v ↦ evenKernel.profStage1 v 1194) 1194)

/-- At `β = 1194π/3612`, the stored values `evNode1194` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1194_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1194)
      (fun v ↦ evenKernel.profStage1 v 1194) 1194 evNode1194 = true := by
  decide +kernel

/-- The packed values at the node `1195`. -/
def evNode1195 : ℕ := precomputed% 2280 0xb4542d25d9d7c76f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1195)
    (fun v ↦ evenKernel.profStage1 v 1195) 1195)

/-- At `β = 1195π/3612`, the stored values `evNode1195` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1195_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1195)
      (fun v ↦ evenKernel.profStage1 v 1195) 1195 evNode1195 = true := by
  decide +kernel

/-- The packed values at the node `1196`. -/
def evNode1196 : ℕ := precomputed% 2280 0xd6e80342061f1f14
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1196)
    (fun v ↦ evenKernel.profStage1 v 1196) 1196)

/-- At `β = 1196π/3612`, the stored values `evNode1196` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1196_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1196)
      (fun v ↦ evenKernel.profStage1 v 1196) 1196 evNode1196 = true := by
  decide +kernel

/-- The packed values at the node `1197`. -/
def evNode1197 : ℕ := precomputed% 2280 0xbd106b47ce7ab692
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1197)
    (fun v ↦ evenKernel.profStage1 v 1197) 1197)

/-- At `β = 1197π/3612`, the stored values `evNode1197` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1197_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1197)
      (fun v ↦ evenKernel.profStage1 v 1197) 1197 evNode1197 = true := by
  decide +kernel

/-- The packed values at the node `1198`. -/
def evNode1198 : ℕ := precomputed% 2280 0x22b666661173ef67
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1198)
    (fun v ↦ evenKernel.profStage1 v 1198) 1198)

/-- At `β = 1198π/3612`, the stored values `evNode1198` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1198_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1198)
      (fun v ↦ evenKernel.profStage1 v 1198) 1198 evNode1198 = true := by
  decide +kernel

/-- The packed values at the node `1199`. -/
def evNode1199 : ℕ := precomputed% 2280 0x87bc5714c8865125
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1199)
    (fun v ↦ evenKernel.profStage1 v 1199) 1199)

/-- At `β = 1199π/3612`, the stored values `evNode1199` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1199_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1199)
      (fun v ↦ evenKernel.profStage1 v 1199) 1199 evNode1199 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
