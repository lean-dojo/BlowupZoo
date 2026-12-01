/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 1175 to 1199

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1175`. -/
def resNode1175 : ℕ := precomputed% 26775 0x0c3358c144e60f6b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1175)
    (fun v ↦ residualKernel.profStage1 v 1175) 1175)

/-- At `β = 1175π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1175`. -/
theorem resNode1175_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1175)
      (fun v ↦ residualKernel.profStage1 v 1175) 1175 resNode1175 = true := by
  decide +kernel

/-- The packed pairings at the node `1176`. -/
def resNode1176 : ℕ := precomputed% 26775 0x50992e1ef872e0fd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1176)
    (fun v ↦ residualKernel.profStage1 v 1176) 1176)

/-- At `β = 1176π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1176`. -/
theorem resNode1176_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1176)
      (fun v ↦ residualKernel.profStage1 v 1176) 1176 resNode1176 = true := by
  decide +kernel

/-- The packed pairings at the node `1177`. -/
def resNode1177 : ℕ := precomputed% 26775 0xe3319353449f5506
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1177)
    (fun v ↦ residualKernel.profStage1 v 1177) 1177)

/-- At `β = 1177π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1177`. -/
theorem resNode1177_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1177)
      (fun v ↦ residualKernel.profStage1 v 1177) 1177 resNode1177 = true := by
  decide +kernel

/-- The packed pairings at the node `1178`. -/
def resNode1178 : ℕ := precomputed% 26775 0xef733578b5fa666a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1178)
    (fun v ↦ residualKernel.profStage1 v 1178) 1178)

/-- At `β = 1178π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1178`. -/
theorem resNode1178_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1178)
      (fun v ↦ residualKernel.profStage1 v 1178) 1178 resNode1178 = true := by
  decide +kernel

/-- The packed pairings at the node `1179`. -/
def resNode1179 : ℕ := precomputed% 26775 0x28d9aeaad74dcc10
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1179)
    (fun v ↦ residualKernel.profStage1 v 1179) 1179)

/-- At `β = 1179π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1179`. -/
theorem resNode1179_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1179)
      (fun v ↦ residualKernel.profStage1 v 1179) 1179 resNode1179 = true := by
  decide +kernel

/-- The packed pairings at the node `1180`. -/
def resNode1180 : ℕ := precomputed% 26775 0xd12f3d64f6cf0e38
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1180)
    (fun v ↦ residualKernel.profStage1 v 1180) 1180)

/-- At `β = 1180π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1180`. -/
theorem resNode1180_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1180)
      (fun v ↦ residualKernel.profStage1 v 1180) 1180 resNode1180 = true := by
  decide +kernel

/-- The packed pairings at the node `1181`. -/
def resNode1181 : ℕ := precomputed% 26775 0x95aee8ab6393c37e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1181)
    (fun v ↦ residualKernel.profStage1 v 1181) 1181)

/-- At `β = 1181π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1181`. -/
theorem resNode1181_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1181)
      (fun v ↦ residualKernel.profStage1 v 1181) 1181 resNode1181 = true := by
  decide +kernel

/-- The packed pairings at the node `1182`. -/
def resNode1182 : ℕ := precomputed% 26775 0x07839381d0dbb134
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1182)
    (fun v ↦ residualKernel.profStage1 v 1182) 1182)

/-- At `β = 1182π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1182`. -/
theorem resNode1182_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1182)
      (fun v ↦ residualKernel.profStage1 v 1182) 1182 resNode1182 = true := by
  decide +kernel

/-- The packed pairings at the node `1183`. -/
def resNode1183 : ℕ := precomputed% 26775 0xc3ed4aeb5b4ff616
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1183)
    (fun v ↦ residualKernel.profStage1 v 1183) 1183)

/-- At `β = 1183π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1183`. -/
theorem resNode1183_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1183)
      (fun v ↦ residualKernel.profStage1 v 1183) 1183 resNode1183 = true := by
  decide +kernel

/-- The packed pairings at the node `1184`. -/
def resNode1184 : ℕ := precomputed% 26775 0xcf4ab39a00c268bd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1184)
    (fun v ↦ residualKernel.profStage1 v 1184) 1184)

/-- At `β = 1184π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1184`. -/
theorem resNode1184_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1184)
      (fun v ↦ residualKernel.profStage1 v 1184) 1184 resNode1184 = true := by
  decide +kernel

/-- The packed pairings at the node `1185`. -/
def resNode1185 : ℕ := precomputed% 26775 0x2979893b76abcded
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1185)
    (fun v ↦ residualKernel.profStage1 v 1185) 1185)

/-- At `β = 1185π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1185`. -/
theorem resNode1185_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1185)
      (fun v ↦ residualKernel.profStage1 v 1185) 1185 resNode1185 = true := by
  decide +kernel

/-- The packed pairings at the node `1186`. -/
def resNode1186 : ℕ := precomputed% 26775 0x40d7ad775b27c779
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1186)
    (fun v ↦ residualKernel.profStage1 v 1186) 1186)

/-- At `β = 1186π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1186`. -/
theorem resNode1186_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1186)
      (fun v ↦ residualKernel.profStage1 v 1186) 1186 resNode1186 = true := by
  decide +kernel

/-- The packed pairings at the node `1187`. -/
def resNode1187 : ℕ := precomputed% 26775 0xf53ace034e41876e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1187)
    (fun v ↦ residualKernel.profStage1 v 1187) 1187)

/-- At `β = 1187π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1187`. -/
theorem resNode1187_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1187)
      (fun v ↦ residualKernel.profStage1 v 1187) 1187 resNode1187 = true := by
  decide +kernel

/-- The packed pairings at the node `1188`. -/
def resNode1188 : ℕ := precomputed% 26775 0x831723fa9754de90
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1188)
    (fun v ↦ residualKernel.profStage1 v 1188) 1188)

/-- At `β = 1188π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1188`. -/
theorem resNode1188_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1188)
      (fun v ↦ residualKernel.profStage1 v 1188) 1188 resNode1188 = true := by
  decide +kernel

/-- The packed pairings at the node `1189`. -/
def resNode1189 : ℕ := precomputed% 26775 0x2482a1f2888ab18d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1189)
    (fun v ↦ residualKernel.profStage1 v 1189) 1189)

/-- At `β = 1189π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1189`. -/
theorem resNode1189_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1189)
      (fun v ↦ residualKernel.profStage1 v 1189) 1189 resNode1189 = true := by
  decide +kernel

/-- The packed pairings at the node `1190`. -/
def resNode1190 : ℕ := precomputed% 26775 0xe4403d80ea39632c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1190)
    (fun v ↦ residualKernel.profStage1 v 1190) 1190)

/-- At `β = 1190π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1190`. -/
theorem resNode1190_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1190)
      (fun v ↦ residualKernel.profStage1 v 1190) 1190 resNode1190 = true := by
  decide +kernel

/-- The packed pairings at the node `1191`. -/
def resNode1191 : ℕ := precomputed% 26775 0x4221331a54591506
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1191)
    (fun v ↦ residualKernel.profStage1 v 1191) 1191)

/-- At `β = 1191π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1191`. -/
theorem resNode1191_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1191)
      (fun v ↦ residualKernel.profStage1 v 1191) 1191 resNode1191 = true := by
  decide +kernel

/-- The packed pairings at the node `1192`. -/
def resNode1192 : ℕ := precomputed% 26775 0x9a3fb621830afd9f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1192)
    (fun v ↦ residualKernel.profStage1 v 1192) 1192)

/-- At `β = 1192π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1192`. -/
theorem resNode1192_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1192)
      (fun v ↦ residualKernel.profStage1 v 1192) 1192 resNode1192 = true := by
  decide +kernel

/-- The packed pairings at the node `1193`. -/
def resNode1193 : ℕ := precomputed% 26775 0x0786334c91d7272a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1193)
    (fun v ↦ residualKernel.profStage1 v 1193) 1193)

/-- At `β = 1193π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1193`. -/
theorem resNode1193_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1193)
      (fun v ↦ residualKernel.profStage1 v 1193) 1193 resNode1193 = true := by
  decide +kernel

/-- The packed pairings at the node `1194`. -/
def resNode1194 : ℕ := precomputed% 26775 0x932e5330a0d6e974
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1194)
    (fun v ↦ residualKernel.profStage1 v 1194) 1194)

/-- At `β = 1194π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1194`. -/
theorem resNode1194_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1194)
      (fun v ↦ residualKernel.profStage1 v 1194) 1194 resNode1194 = true := by
  decide +kernel

/-- The packed pairings at the node `1195`. -/
def resNode1195 : ℕ := precomputed% 26775 0xcd25e3047bce220d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1195)
    (fun v ↦ residualKernel.profStage1 v 1195) 1195)

/-- At `β = 1195π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1195`. -/
theorem resNode1195_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1195)
      (fun v ↦ residualKernel.profStage1 v 1195) 1195 resNode1195 = true := by
  decide +kernel

/-- The packed pairings at the node `1196`. -/
def resNode1196 : ℕ := precomputed% 26775 0x434345b6d5a3fde4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1196)
    (fun v ↦ residualKernel.profStage1 v 1196) 1196)

/-- At `β = 1196π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1196`. -/
theorem resNode1196_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1196)
      (fun v ↦ residualKernel.profStage1 v 1196) 1196 resNode1196 = true := by
  decide +kernel

/-- The packed pairings at the node `1197`. -/
def resNode1197 : ℕ := precomputed% 26775 0xbaad8eb07377a14b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1197)
    (fun v ↦ residualKernel.profStage1 v 1197) 1197)

/-- At `β = 1197π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1197`. -/
theorem resNode1197_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1197)
      (fun v ↦ residualKernel.profStage1 v 1197) 1197 resNode1197 = true := by
  decide +kernel

/-- The packed pairings at the node `1198`. -/
def resNode1198 : ℕ := precomputed% 26775 0x866cb90f2d2204b5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1198)
    (fun v ↦ residualKernel.profStage1 v 1198) 1198)

/-- At `β = 1198π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1198`. -/
theorem resNode1198_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1198)
      (fun v ↦ residualKernel.profStage1 v 1198) 1198 resNode1198 = true := by
  decide +kernel

/-- The packed pairings at the node `1199`. -/
def resNode1199 : ℕ := precomputed% 26775 0xc37ca1e27bd4d1d4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1199)
    (fun v ↦ residualKernel.profStage1 v 1199) 1199)

/-- At `β = 1199π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1199`. -/
theorem resNode1199_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1199)
      (fun v ↦ residualKernel.profStage1 v 1199) 1199 resNode1199 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
