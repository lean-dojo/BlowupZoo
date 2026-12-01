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
# The residual pairings at the nodes 1350 to 1374

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1350`. -/
def resNode1350 : ℕ := precomputed% 26775 0x493a8a8145f4e38d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1350)
    (fun v ↦ residualKernel.profStage1 v 1350) 1350)

/-- At `β = 1350π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1350`. -/
theorem resNode1350_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1350)
      (fun v ↦ residualKernel.profStage1 v 1350) 1350 resNode1350 = true := by
  decide +kernel

/-- The packed pairings at the node `1351`. -/
def resNode1351 : ℕ := precomputed% 26775 0xbf8aad40c06b474f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1351)
    (fun v ↦ residualKernel.profStage1 v 1351) 1351)

/-- At `β = 1351π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1351`. -/
theorem resNode1351_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1351)
      (fun v ↦ residualKernel.profStage1 v 1351) 1351 resNode1351 = true := by
  decide +kernel

/-- The packed pairings at the node `1352`. -/
def resNode1352 : ℕ := precomputed% 26775 0x70a93b404233a4bc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1352)
    (fun v ↦ residualKernel.profStage1 v 1352) 1352)

/-- At `β = 1352π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1352`. -/
theorem resNode1352_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1352)
      (fun v ↦ residualKernel.profStage1 v 1352) 1352 resNode1352 = true := by
  decide +kernel

/-- The packed pairings at the node `1353`. -/
def resNode1353 : ℕ := precomputed% 26775 0x54eba5a80607ab3b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1353)
    (fun v ↦ residualKernel.profStage1 v 1353) 1353)

/-- At `β = 1353π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1353`. -/
theorem resNode1353_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1353)
      (fun v ↦ residualKernel.profStage1 v 1353) 1353 resNode1353 = true := by
  decide +kernel

/-- The packed pairings at the node `1354`. -/
def resNode1354 : ℕ := precomputed% 26775 0x2c1a8c531f4427ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1354)
    (fun v ↦ residualKernel.profStage1 v 1354) 1354)

/-- At `β = 1354π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1354`. -/
theorem resNode1354_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1354)
      (fun v ↦ residualKernel.profStage1 v 1354) 1354 resNode1354 = true := by
  decide +kernel

/-- The packed pairings at the node `1355`. -/
def resNode1355 : ℕ := precomputed% 26775 0x39c3ab5cc10d137f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1355)
    (fun v ↦ residualKernel.profStage1 v 1355) 1355)

/-- At `β = 1355π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1355`. -/
theorem resNode1355_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1355)
      (fun v ↦ residualKernel.profStage1 v 1355) 1355 resNode1355 = true := by
  decide +kernel

/-- The packed pairings at the node `1356`. -/
def resNode1356 : ℕ := precomputed% 26775 0xdf8f1e2522557c76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1356)
    (fun v ↦ residualKernel.profStage1 v 1356) 1356)

/-- At `β = 1356π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1356`. -/
theorem resNode1356_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1356)
      (fun v ↦ residualKernel.profStage1 v 1356) 1356 resNode1356 = true := by
  decide +kernel

/-- The packed pairings at the node `1357`. -/
def resNode1357 : ℕ := precomputed% 26775 0xe0a701679f28d9af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1357)
    (fun v ↦ residualKernel.profStage1 v 1357) 1357)

/-- At `β = 1357π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1357`. -/
theorem resNode1357_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1357)
      (fun v ↦ residualKernel.profStage1 v 1357) 1357 resNode1357 = true := by
  decide +kernel

/-- The packed pairings at the node `1358`. -/
def resNode1358 : ℕ := precomputed% 26775 0x73ce104e52bbf21d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1358)
    (fun v ↦ residualKernel.profStage1 v 1358) 1358)

/-- At `β = 1358π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1358`. -/
theorem resNode1358_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1358)
      (fun v ↦ residualKernel.profStage1 v 1358) 1358 resNode1358 = true := by
  decide +kernel

/-- The packed pairings at the node `1359`. -/
def resNode1359 : ℕ := precomputed% 26775 0x341bd9e9e273dad2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1359)
    (fun v ↦ residualKernel.profStage1 v 1359) 1359)

/-- At `β = 1359π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1359`. -/
theorem resNode1359_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1359)
      (fun v ↦ residualKernel.profStage1 v 1359) 1359 resNode1359 = true := by
  decide +kernel

/-- The packed pairings at the node `1360`. -/
def resNode1360 : ℕ := precomputed% 26775 0x17a4189e745eb7b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1360)
    (fun v ↦ residualKernel.profStage1 v 1360) 1360)

/-- At `β = 1360π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1360`. -/
theorem resNode1360_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1360)
      (fun v ↦ residualKernel.profStage1 v 1360) 1360 resNode1360 = true := by
  decide +kernel

/-- The packed pairings at the node `1361`. -/
def resNode1361 : ℕ := precomputed% 26775 0x1dff22e00daa2bbc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1361)
    (fun v ↦ residualKernel.profStage1 v 1361) 1361)

/-- At `β = 1361π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1361`. -/
theorem resNode1361_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1361)
      (fun v ↦ residualKernel.profStage1 v 1361) 1361 resNode1361 = true := by
  decide +kernel

/-- The packed pairings at the node `1362`. -/
def resNode1362 : ℕ := precomputed% 26775 0xc67a540517153377
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1362)
    (fun v ↦ residualKernel.profStage1 v 1362) 1362)

/-- At `β = 1362π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1362`. -/
theorem resNode1362_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1362)
      (fun v ↦ residualKernel.profStage1 v 1362) 1362 resNode1362 = true := by
  decide +kernel

/-- The packed pairings at the node `1363`. -/
def resNode1363 : ℕ := precomputed% 26775 0x501fcf8ab1d4fec2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1363)
    (fun v ↦ residualKernel.profStage1 v 1363) 1363)

/-- At `β = 1363π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1363`. -/
theorem resNode1363_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1363)
      (fun v ↦ residualKernel.profStage1 v 1363) 1363 resNode1363 = true := by
  decide +kernel

/-- The packed pairings at the node `1364`. -/
def resNode1364 : ℕ := precomputed% 26775 0x727783ee1171eca3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1364)
    (fun v ↦ residualKernel.profStage1 v 1364) 1364)

/-- At `β = 1364π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1364`. -/
theorem resNode1364_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1364)
      (fun v ↦ residualKernel.profStage1 v 1364) 1364 resNode1364 = true := by
  decide +kernel

/-- The packed pairings at the node `1365`. -/
def resNode1365 : ℕ := precomputed% 26775 0x4497498948fc6035
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1365)
    (fun v ↦ residualKernel.profStage1 v 1365) 1365)

/-- At `β = 1365π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1365`. -/
theorem resNode1365_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1365)
      (fun v ↦ residualKernel.profStage1 v 1365) 1365 resNode1365 = true := by
  decide +kernel

/-- The packed pairings at the node `1366`. -/
def resNode1366 : ℕ := precomputed% 26775 0x8a16a7f547d5b987
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1366)
    (fun v ↦ residualKernel.profStage1 v 1366) 1366)

/-- At `β = 1366π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1366`. -/
theorem resNode1366_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1366)
      (fun v ↦ residualKernel.profStage1 v 1366) 1366 resNode1366 = true := by
  decide +kernel

/-- The packed pairings at the node `1367`. -/
def resNode1367 : ℕ := precomputed% 26775 0x34b4231ff577e3bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1367)
    (fun v ↦ residualKernel.profStage1 v 1367) 1367)

/-- At `β = 1367π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1367`. -/
theorem resNode1367_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1367)
      (fun v ↦ residualKernel.profStage1 v 1367) 1367 resNode1367 = true := by
  decide +kernel

/-- The packed pairings at the node `1368`. -/
def resNode1368 : ℕ := precomputed% 26775 0x6cdd3fd438279e66
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1368)
    (fun v ↦ residualKernel.profStage1 v 1368) 1368)

/-- At `β = 1368π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1368`. -/
theorem resNode1368_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1368)
      (fun v ↦ residualKernel.profStage1 v 1368) 1368 resNode1368 = true := by
  decide +kernel

/-- The packed pairings at the node `1369`. -/
def resNode1369 : ℕ := precomputed% 26775 0xb0868ef5ff56408f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1369)
    (fun v ↦ residualKernel.profStage1 v 1369) 1369)

/-- At `β = 1369π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1369`. -/
theorem resNode1369_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1369)
      (fun v ↦ residualKernel.profStage1 v 1369) 1369 resNode1369 = true := by
  decide +kernel

/-- The packed pairings at the node `1370`. -/
def resNode1370 : ℕ := precomputed% 26775 0x4bd236a13c53449b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1370)
    (fun v ↦ residualKernel.profStage1 v 1370) 1370)

/-- At `β = 1370π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1370`. -/
theorem resNode1370_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1370)
      (fun v ↦ residualKernel.profStage1 v 1370) 1370 resNode1370 = true := by
  decide +kernel

/-- The packed pairings at the node `1371`. -/
def resNode1371 : ℕ := precomputed% 26775 0xb584d901f4f82fff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1371)
    (fun v ↦ residualKernel.profStage1 v 1371) 1371)

/-- At `β = 1371π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1371`. -/
theorem resNode1371_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1371)
      (fun v ↦ residualKernel.profStage1 v 1371) 1371 resNode1371 = true := by
  decide +kernel

/-- The packed pairings at the node `1372`. -/
def resNode1372 : ℕ := precomputed% 26775 0x0b3fc006ab88b043
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1372)
    (fun v ↦ residualKernel.profStage1 v 1372) 1372)

/-- At `β = 1372π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1372`. -/
theorem resNode1372_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1372)
      (fun v ↦ residualKernel.profStage1 v 1372) 1372 resNode1372 = true := by
  decide +kernel

/-- The packed pairings at the node `1373`. -/
def resNode1373 : ℕ := precomputed% 26775 0xd978a51de5aa6f4f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1373)
    (fun v ↦ residualKernel.profStage1 v 1373) 1373)

/-- At `β = 1373π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1373`. -/
theorem resNode1373_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1373)
      (fun v ↦ residualKernel.profStage1 v 1373) 1373 resNode1373 = true := by
  decide +kernel

/-- The packed pairings at the node `1374`. -/
def resNode1374 : ℕ := precomputed% 26775 0x128ccf3a2f392428
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1374)
    (fun v ↦ residualKernel.profStage1 v 1374) 1374)

/-- At `β = 1374π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1374`. -/
theorem resNode1374_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1374)
      (fun v ↦ residualKernel.profStage1 v 1374) 1374 resNode1374 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
