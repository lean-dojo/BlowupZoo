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
# The residual pairings at the nodes 1275 to 1299

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1275`. -/
def resNode1275 : ℕ := precomputed% 26775 0xfa410d19d99ba422
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1275)
    (fun v ↦ residualKernel.profStage1 v 1275) 1275)

/-- At `β = 1275π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1275`. -/
theorem resNode1275_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1275)
      (fun v ↦ residualKernel.profStage1 v 1275) 1275 resNode1275 = true := by
  decide +kernel

/-- The packed pairings at the node `1276`. -/
def resNode1276 : ℕ := precomputed% 26775 0x698e8b844f9cb60e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1276)
    (fun v ↦ residualKernel.profStage1 v 1276) 1276)

/-- At `β = 1276π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1276`. -/
theorem resNode1276_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1276)
      (fun v ↦ residualKernel.profStage1 v 1276) 1276 resNode1276 = true := by
  decide +kernel

/-- The packed pairings at the node `1277`. -/
def resNode1277 : ℕ := precomputed% 26775 0x15f7d5141b8b02d0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1277)
    (fun v ↦ residualKernel.profStage1 v 1277) 1277)

/-- At `β = 1277π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1277`. -/
theorem resNode1277_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1277)
      (fun v ↦ residualKernel.profStage1 v 1277) 1277 resNode1277 = true := by
  decide +kernel

/-- The packed pairings at the node `1278`. -/
def resNode1278 : ℕ := precomputed% 26775 0xe5a13601ec84c43b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1278)
    (fun v ↦ residualKernel.profStage1 v 1278) 1278)

/-- At `β = 1278π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1278`. -/
theorem resNode1278_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1278)
      (fun v ↦ residualKernel.profStage1 v 1278) 1278 resNode1278 = true := by
  decide +kernel

/-- The packed pairings at the node `1279`. -/
def resNode1279 : ℕ := precomputed% 26775 0x5d77e700214b88a4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1279)
    (fun v ↦ residualKernel.profStage1 v 1279) 1279)

/-- At `β = 1279π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1279`. -/
theorem resNode1279_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1279)
      (fun v ↦ residualKernel.profStage1 v 1279) 1279 resNode1279 = true := by
  decide +kernel

/-- The packed pairings at the node `1280`. -/
def resNode1280 : ℕ := precomputed% 26775 0x5f72eb1f36b81b5a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1280)
    (fun v ↦ residualKernel.profStage1 v 1280) 1280)

/-- At `β = 1280π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1280`. -/
theorem resNode1280_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1280)
      (fun v ↦ residualKernel.profStage1 v 1280) 1280 resNode1280 = true := by
  decide +kernel

/-- The packed pairings at the node `1281`. -/
def resNode1281 : ℕ := precomputed% 26775 0x2a78edaab90a7e05
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1281)
    (fun v ↦ residualKernel.profStage1 v 1281) 1281)

/-- At `β = 1281π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1281`. -/
theorem resNode1281_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1281)
      (fun v ↦ residualKernel.profStage1 v 1281) 1281 resNode1281 = true := by
  decide +kernel

/-- The packed pairings at the node `1282`. -/
def resNode1282 : ℕ := precomputed% 26775 0xb3fb406b61ebe457
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1282)
    (fun v ↦ residualKernel.profStage1 v 1282) 1282)

/-- At `β = 1282π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1282`. -/
theorem resNode1282_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1282)
      (fun v ↦ residualKernel.profStage1 v 1282) 1282 resNode1282 = true := by
  decide +kernel

/-- The packed pairings at the node `1283`. -/
def resNode1283 : ℕ := precomputed% 26775 0x7454829028ed0b44
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1283)
    (fun v ↦ residualKernel.profStage1 v 1283) 1283)

/-- At `β = 1283π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1283`. -/
theorem resNode1283_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1283)
      (fun v ↦ residualKernel.profStage1 v 1283) 1283 resNode1283 = true := by
  decide +kernel

/-- The packed pairings at the node `1284`. -/
def resNode1284 : ℕ := precomputed% 26775 0x8d14a6d2562dc455
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1284)
    (fun v ↦ residualKernel.profStage1 v 1284) 1284)

/-- At `β = 1284π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1284`. -/
theorem resNode1284_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1284)
      (fun v ↦ residualKernel.profStage1 v 1284) 1284 resNode1284 = true := by
  decide +kernel

/-- The packed pairings at the node `1285`. -/
def resNode1285 : ℕ := precomputed% 26775 0x54043f768c8491d5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1285)
    (fun v ↦ residualKernel.profStage1 v 1285) 1285)

/-- At `β = 1285π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1285`. -/
theorem resNode1285_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1285)
      (fun v ↦ residualKernel.profStage1 v 1285) 1285 resNode1285 = true := by
  decide +kernel

/-- The packed pairings at the node `1286`. -/
def resNode1286 : ℕ := precomputed% 26775 0x05b6dc032abebcc6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1286)
    (fun v ↦ residualKernel.profStage1 v 1286) 1286)

/-- At `β = 1286π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1286`. -/
theorem resNode1286_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1286)
      (fun v ↦ residualKernel.profStage1 v 1286) 1286 resNode1286 = true := by
  decide +kernel

/-- The packed pairings at the node `1287`. -/
def resNode1287 : ℕ := precomputed% 26775 0x28b40f61ae91c656
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1287)
    (fun v ↦ residualKernel.profStage1 v 1287) 1287)

/-- At `β = 1287π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1287`. -/
theorem resNode1287_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1287)
      (fun v ↦ residualKernel.profStage1 v 1287) 1287 resNode1287 = true := by
  decide +kernel

/-- The packed pairings at the node `1288`. -/
def resNode1288 : ℕ := precomputed% 26775 0x80b41a8c03a04fd5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1288)
    (fun v ↦ residualKernel.profStage1 v 1288) 1288)

/-- At `β = 1288π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1288`. -/
theorem resNode1288_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1288)
      (fun v ↦ residualKernel.profStage1 v 1288) 1288 resNode1288 = true := by
  decide +kernel

/-- The packed pairings at the node `1289`. -/
def resNode1289 : ℕ := precomputed% 26775 0x829b8f088778b490
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1289)
    (fun v ↦ residualKernel.profStage1 v 1289) 1289)

/-- At `β = 1289π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1289`. -/
theorem resNode1289_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1289)
      (fun v ↦ residualKernel.profStage1 v 1289) 1289 resNode1289 = true := by
  decide +kernel

/-- The packed pairings at the node `1290`. -/
def resNode1290 : ℕ := precomputed% 26775 0xf57307833f56bd33
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1290)
    (fun v ↦ residualKernel.profStage1 v 1290) 1290)

/-- At `β = 1290π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1290`. -/
theorem resNode1290_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1290)
      (fun v ↦ residualKernel.profStage1 v 1290) 1290 resNode1290 = true := by
  decide +kernel

/-- The packed pairings at the node `1291`. -/
def resNode1291 : ℕ := precomputed% 26775 0xa4bedfad0b331c53
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1291)
    (fun v ↦ residualKernel.profStage1 v 1291) 1291)

/-- At `β = 1291π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1291`. -/
theorem resNode1291_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1291)
      (fun v ↦ residualKernel.profStage1 v 1291) 1291 resNode1291 = true := by
  decide +kernel

/-- The packed pairings at the node `1292`. -/
def resNode1292 : ℕ := precomputed% 26775 0xcb845a6dff4599e6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1292)
    (fun v ↦ residualKernel.profStage1 v 1292) 1292)

/-- At `β = 1292π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1292`. -/
theorem resNode1292_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1292)
      (fun v ↦ residualKernel.profStage1 v 1292) 1292 resNode1292 = true := by
  decide +kernel

/-- The packed pairings at the node `1293`. -/
def resNode1293 : ℕ := precomputed% 26775 0x42b79607c216977e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1293)
    (fun v ↦ residualKernel.profStage1 v 1293) 1293)

/-- At `β = 1293π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1293`. -/
theorem resNode1293_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1293)
      (fun v ↦ residualKernel.profStage1 v 1293) 1293 resNode1293 = true := by
  decide +kernel

/-- The packed pairings at the node `1294`. -/
def resNode1294 : ℕ := precomputed% 26775 0xf078bd5cc33092f2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1294)
    (fun v ↦ residualKernel.profStage1 v 1294) 1294)

/-- At `β = 1294π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1294`. -/
theorem resNode1294_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1294)
      (fun v ↦ residualKernel.profStage1 v 1294) 1294 resNode1294 = true := by
  decide +kernel

/-- The packed pairings at the node `1295`. -/
def resNode1295 : ℕ := precomputed% 26775 0x5a929e032b756eef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1295)
    (fun v ↦ residualKernel.profStage1 v 1295) 1295)

/-- At `β = 1295π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1295`. -/
theorem resNode1295_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1295)
      (fun v ↦ residualKernel.profStage1 v 1295) 1295 resNode1295 = true := by
  decide +kernel

/-- The packed pairings at the node `1296`. -/
def resNode1296 : ℕ := precomputed% 26775 0x3854754a6cf2862c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1296)
    (fun v ↦ residualKernel.profStage1 v 1296) 1296)

/-- At `β = 1296π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1296`. -/
theorem resNode1296_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1296)
      (fun v ↦ residualKernel.profStage1 v 1296) 1296 resNode1296 = true := by
  decide +kernel

/-- The packed pairings at the node `1297`. -/
def resNode1297 : ℕ := precomputed% 26775 0x7e288f013fc01e70
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1297)
    (fun v ↦ residualKernel.profStage1 v 1297) 1297)

/-- At `β = 1297π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1297`. -/
theorem resNode1297_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1297)
      (fun v ↦ residualKernel.profStage1 v 1297) 1297 resNode1297 = true := by
  decide +kernel

/-- The packed pairings at the node `1298`. -/
def resNode1298 : ℕ := precomputed% 26775 0x230c8813664a1915
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1298)
    (fun v ↦ residualKernel.profStage1 v 1298) 1298)

/-- At `β = 1298π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1298`. -/
theorem resNode1298_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1298)
      (fun v ↦ residualKernel.profStage1 v 1298) 1298 resNode1298 = true := by
  decide +kernel

/-- The packed pairings at the node `1299`. -/
def resNode1299 : ℕ := precomputed% 26775 0x909afc52091167b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1299)
    (fun v ↦ residualKernel.profStage1 v 1299) 1299)

/-- At `β = 1299π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1299`. -/
theorem resNode1299_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1299)
      (fun v ↦ residualKernel.profStage1 v 1299) 1299 resNode1299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
