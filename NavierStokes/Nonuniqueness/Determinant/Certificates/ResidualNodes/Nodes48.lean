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
# The residual pairings at the nodes 1200 to 1224

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1200`. -/
def resNode1200 : ℕ := precomputed% 26775 0x1ba0c4127b31f1fb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1200)
    (fun v ↦ residualKernel.profStage1 v 1200) 1200)

/-- At `β = 1200π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1200`. -/
theorem resNode1200_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1200)
      (fun v ↦ residualKernel.profStage1 v 1200) 1200 resNode1200 = true := by
  decide +kernel

/-- The packed pairings at the node `1201`. -/
def resNode1201 : ℕ := precomputed% 26775 0xb15c849692b7f46d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1201)
    (fun v ↦ residualKernel.profStage1 v 1201) 1201)

/-- At `β = 1201π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1201`. -/
theorem resNode1201_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1201)
      (fun v ↦ residualKernel.profStage1 v 1201) 1201 resNode1201 = true := by
  decide +kernel

/-- The packed pairings at the node `1202`. -/
def resNode1202 : ℕ := precomputed% 26775 0x396d6d5504030e58
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1202)
    (fun v ↦ residualKernel.profStage1 v 1202) 1202)

/-- At `β = 1202π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1202`. -/
theorem resNode1202_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1202)
      (fun v ↦ residualKernel.profStage1 v 1202) 1202 resNode1202 = true := by
  decide +kernel

/-- The packed pairings at the node `1203`. -/
def resNode1203 : ℕ := precomputed% 26775 0xff2b50f37797f5ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1203)
    (fun v ↦ residualKernel.profStage1 v 1203) 1203)

/-- At `β = 1203π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1203`. -/
theorem resNode1203_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1203)
      (fun v ↦ residualKernel.profStage1 v 1203) 1203 resNode1203 = true := by
  decide +kernel

/-- The packed pairings at the node `1204`. -/
def resNode1204 : ℕ := precomputed% 26775 0xb19114eb8093d0fb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1204)
    (fun v ↦ residualKernel.profStage1 v 1204) 1204)

/-- At `β = 1204π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1204`. -/
theorem resNode1204_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1204)
      (fun v ↦ residualKernel.profStage1 v 1204) 1204 resNode1204 = true := by
  decide +kernel

/-- The packed pairings at the node `1205`. -/
def resNode1205 : ℕ := precomputed% 26775 0xf12f5928bda96129
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1205)
    (fun v ↦ residualKernel.profStage1 v 1205) 1205)

/-- At `β = 1205π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1205`. -/
theorem resNode1205_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1205)
      (fun v ↦ residualKernel.profStage1 v 1205) 1205 resNode1205 = true := by
  decide +kernel

/-- The packed pairings at the node `1206`. -/
def resNode1206 : ℕ := precomputed% 26775 0x01bffd5ebed97c1a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1206)
    (fun v ↦ residualKernel.profStage1 v 1206) 1206)

/-- At `β = 1206π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1206`. -/
theorem resNode1206_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1206)
      (fun v ↦ residualKernel.profStage1 v 1206) 1206 resNode1206 = true := by
  decide +kernel

/-- The packed pairings at the node `1207`. -/
def resNode1207 : ℕ := precomputed% 26775 0xa15f829c5660a4ab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1207)
    (fun v ↦ residualKernel.profStage1 v 1207) 1207)

/-- At `β = 1207π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1207`. -/
theorem resNode1207_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1207)
      (fun v ↦ residualKernel.profStage1 v 1207) 1207 resNode1207 = true := by
  decide +kernel

/-- The packed pairings at the node `1208`. -/
def resNode1208 : ℕ := precomputed% 26775 0xa61f583656237446
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1208)
    (fun v ↦ residualKernel.profStage1 v 1208) 1208)

/-- At `β = 1208π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1208`. -/
theorem resNode1208_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1208)
      (fun v ↦ residualKernel.profStage1 v 1208) 1208 resNode1208 = true := by
  decide +kernel

/-- The packed pairings at the node `1209`. -/
def resNode1209 : ℕ := precomputed% 26775 0x240ddad7d21d0bd7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1209)
    (fun v ↦ residualKernel.profStage1 v 1209) 1209)

/-- At `β = 1209π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1209`. -/
theorem resNode1209_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1209)
      (fun v ↦ residualKernel.profStage1 v 1209) 1209 resNode1209 = true := by
  decide +kernel

/-- The packed pairings at the node `1210`. -/
def resNode1210 : ℕ := precomputed% 26775 0x4e3333198442fc35
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1210)
    (fun v ↦ residualKernel.profStage1 v 1210) 1210)

/-- At `β = 1210π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1210`. -/
theorem resNode1210_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1210)
      (fun v ↦ residualKernel.profStage1 v 1210) 1210 resNode1210 = true := by
  decide +kernel

/-- The packed pairings at the node `1211`. -/
def resNode1211 : ℕ := precomputed% 26775 0x04547b3bc17c37f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1211)
    (fun v ↦ residualKernel.profStage1 v 1211) 1211)

/-- At `β = 1211π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1211`. -/
theorem resNode1211_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1211)
      (fun v ↦ residualKernel.profStage1 v 1211) 1211 resNode1211 = true := by
  decide +kernel

/-- The packed pairings at the node `1212`. -/
def resNode1212 : ℕ := precomputed% 26775 0xd8dfd1b0c7590303
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1212)
    (fun v ↦ residualKernel.profStage1 v 1212) 1212)

/-- At `β = 1212π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1212`. -/
theorem resNode1212_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1212)
      (fun v ↦ residualKernel.profStage1 v 1212) 1212 resNode1212 = true := by
  decide +kernel

/-- The packed pairings at the node `1213`. -/
def resNode1213 : ℕ := precomputed% 26775 0x3ee89783f166b5b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1213)
    (fun v ↦ residualKernel.profStage1 v 1213) 1213)

/-- At `β = 1213π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1213`. -/
theorem resNode1213_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1213)
      (fun v ↦ residualKernel.profStage1 v 1213) 1213 resNode1213 = true := by
  decide +kernel

/-- The packed pairings at the node `1214`. -/
def resNode1214 : ℕ := precomputed% 26775 0x2b28914e6e2e6bfb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1214)
    (fun v ↦ residualKernel.profStage1 v 1214) 1214)

/-- At `β = 1214π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1214`. -/
theorem resNode1214_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1214)
      (fun v ↦ residualKernel.profStage1 v 1214) 1214 resNode1214 = true := by
  decide +kernel

/-- The packed pairings at the node `1215`. -/
def resNode1215 : ℕ := precomputed% 26775 0x2492d16131498d6b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1215)
    (fun v ↦ residualKernel.profStage1 v 1215) 1215)

/-- At `β = 1215π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1215`. -/
theorem resNode1215_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1215)
      (fun v ↦ residualKernel.profStage1 v 1215) 1215 resNode1215 = true := by
  decide +kernel

/-- The packed pairings at the node `1216`. -/
def resNode1216 : ℕ := precomputed% 26775 0xa071ade7807cf38a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1216)
    (fun v ↦ residualKernel.profStage1 v 1216) 1216)

/-- At `β = 1216π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1216`. -/
theorem resNode1216_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1216)
      (fun v ↦ residualKernel.profStage1 v 1216) 1216 resNode1216 = true := by
  decide +kernel

/-- The packed pairings at the node `1217`. -/
def resNode1217 : ℕ := precomputed% 26775 0x8032f29408058751
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1217)
    (fun v ↦ residualKernel.profStage1 v 1217) 1217)

/-- At `β = 1217π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1217`. -/
theorem resNode1217_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1217)
      (fun v ↦ residualKernel.profStage1 v 1217) 1217 resNode1217 = true := by
  decide +kernel

/-- The packed pairings at the node `1218`. -/
def resNode1218 : ℕ := precomputed% 26775 0xa2951ce229a95287
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1218)
    (fun v ↦ residualKernel.profStage1 v 1218) 1218)

/-- At `β = 1218π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1218`. -/
theorem resNode1218_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1218)
      (fun v ↦ residualKernel.profStage1 v 1218) 1218 resNode1218 = true := by
  decide +kernel

/-- The packed pairings at the node `1219`. -/
def resNode1219 : ℕ := precomputed% 26775 0xb34a3415536645ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1219)
    (fun v ↦ residualKernel.profStage1 v 1219) 1219)

/-- At `β = 1219π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1219`. -/
theorem resNode1219_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1219)
      (fun v ↦ residualKernel.profStage1 v 1219) 1219 resNode1219 = true := by
  decide +kernel

/-- The packed pairings at the node `1220`. -/
def resNode1220 : ℕ := precomputed% 26775 0xc617b28e0db027d5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1220)
    (fun v ↦ residualKernel.profStage1 v 1220) 1220)

/-- At `β = 1220π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1220`. -/
theorem resNode1220_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1220)
      (fun v ↦ residualKernel.profStage1 v 1220) 1220 resNode1220 = true := by
  decide +kernel

/-- The packed pairings at the node `1221`. -/
def resNode1221 : ℕ := precomputed% 26775 0xcdd769ba1c81cd72
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1221)
    (fun v ↦ residualKernel.profStage1 v 1221) 1221)

/-- At `β = 1221π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1221`. -/
theorem resNode1221_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1221)
      (fun v ↦ residualKernel.profStage1 v 1221) 1221 resNode1221 = true := by
  decide +kernel

/-- The packed pairings at the node `1222`. -/
def resNode1222 : ℕ := precomputed% 26775 0x26fdb4aa32b6b0a7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1222)
    (fun v ↦ residualKernel.profStage1 v 1222) 1222)

/-- At `β = 1222π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1222`. -/
theorem resNode1222_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1222)
      (fun v ↦ residualKernel.profStage1 v 1222) 1222 resNode1222 = true := by
  decide +kernel

/-- The packed pairings at the node `1223`. -/
def resNode1223 : ℕ := precomputed% 26775 0x86d3b64bdff94430
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1223)
    (fun v ↦ residualKernel.profStage1 v 1223) 1223)

/-- At `β = 1223π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1223`. -/
theorem resNode1223_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1223)
      (fun v ↦ residualKernel.profStage1 v 1223) 1223 resNode1223 = true := by
  decide +kernel

/-- The packed pairings at the node `1224`. -/
def resNode1224 : ℕ := precomputed% 26775 0x4e70fcd20f31b1b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1224)
    (fun v ↦ residualKernel.profStage1 v 1224) 1224)

/-- At `β = 1224π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1224`. -/
theorem resNode1224_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1224)
      (fun v ↦ residualKernel.profStage1 v 1224) 1224 resNode1224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
