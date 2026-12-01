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
# The residual pairings at the nodes 1325 to 1349

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1325`. -/
def resNode1325 : ℕ := precomputed% 26775 0x0cef0e312a284274
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1325)
    (fun v ↦ residualKernel.profStage1 v 1325) 1325)

/-- At `β = 1325π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1325`. -/
theorem resNode1325_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1325)
      (fun v ↦ residualKernel.profStage1 v 1325) 1325 resNode1325 = true := by
  decide +kernel

/-- The packed pairings at the node `1326`. -/
def resNode1326 : ℕ := precomputed% 26775 0x9f19169a8a956e09
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1326)
    (fun v ↦ residualKernel.profStage1 v 1326) 1326)

/-- At `β = 1326π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1326`. -/
theorem resNode1326_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1326)
      (fun v ↦ residualKernel.profStage1 v 1326) 1326 resNode1326 = true := by
  decide +kernel

/-- The packed pairings at the node `1327`. -/
def resNode1327 : ℕ := precomputed% 26775 0x73937e50ef4cb0a8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1327)
    (fun v ↦ residualKernel.profStage1 v 1327) 1327)

/-- At `β = 1327π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1327`. -/
theorem resNode1327_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1327)
      (fun v ↦ residualKernel.profStage1 v 1327) 1327 resNode1327 = true := by
  decide +kernel

/-- The packed pairings at the node `1328`. -/
def resNode1328 : ℕ := precomputed% 26775 0x4cd20648b9743dd1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1328)
    (fun v ↦ residualKernel.profStage1 v 1328) 1328)

/-- At `β = 1328π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1328`. -/
theorem resNode1328_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1328)
      (fun v ↦ residualKernel.profStage1 v 1328) 1328 resNode1328 = true := by
  decide +kernel

/-- The packed pairings at the node `1329`. -/
def resNode1329 : ℕ := precomputed% 26775 0x8a3cc68ca4682e8d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1329)
    (fun v ↦ residualKernel.profStage1 v 1329) 1329)

/-- At `β = 1329π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1329`. -/
theorem resNode1329_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1329)
      (fun v ↦ residualKernel.profStage1 v 1329) 1329 resNode1329 = true := by
  decide +kernel

/-- The packed pairings at the node `1330`. -/
def resNode1330 : ℕ := precomputed% 26775 0xe2e773848b1d833b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1330)
    (fun v ↦ residualKernel.profStage1 v 1330) 1330)

/-- At `β = 1330π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1330`. -/
theorem resNode1330_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1330)
      (fun v ↦ residualKernel.profStage1 v 1330) 1330 resNode1330 = true := by
  decide +kernel

/-- The packed pairings at the node `1331`. -/
def resNode1331 : ℕ := precomputed% 26775 0xef81c64f53146e52
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1331)
    (fun v ↦ residualKernel.profStage1 v 1331) 1331)

/-- At `β = 1331π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1331`. -/
theorem resNode1331_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1331)
      (fun v ↦ residualKernel.profStage1 v 1331) 1331 resNode1331 = true := by
  decide +kernel

/-- The packed pairings at the node `1332`. -/
def resNode1332 : ℕ := precomputed% 26775 0x6944334ecba1850e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1332)
    (fun v ↦ residualKernel.profStage1 v 1332) 1332)

/-- At `β = 1332π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1332`. -/
theorem resNode1332_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1332)
      (fun v ↦ residualKernel.profStage1 v 1332) 1332 resNode1332 = true := by
  decide +kernel

/-- The packed pairings at the node `1333`. -/
def resNode1333 : ℕ := precomputed% 26775 0x5fca782309264650
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1333)
    (fun v ↦ residualKernel.profStage1 v 1333) 1333)

/-- At `β = 1333π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1333`. -/
theorem resNode1333_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1333)
      (fun v ↦ residualKernel.profStage1 v 1333) 1333 resNode1333 = true := by
  decide +kernel

/-- The packed pairings at the node `1334`. -/
def resNode1334 : ℕ := precomputed% 26775 0xfc28c6d2e816b601
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1334)
    (fun v ↦ residualKernel.profStage1 v 1334) 1334)

/-- At `β = 1334π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1334`. -/
theorem resNode1334_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1334)
      (fun v ↦ residualKernel.profStage1 v 1334) 1334 resNode1334 = true := by
  decide +kernel

/-- The packed pairings at the node `1335`. -/
def resNode1335 : ℕ := precomputed% 26775 0xa89a2ffa883669a7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1335)
    (fun v ↦ residualKernel.profStage1 v 1335) 1335)

/-- At `β = 1335π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1335`. -/
theorem resNode1335_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1335)
      (fun v ↦ residualKernel.profStage1 v 1335) 1335 resNode1335 = true := by
  decide +kernel

/-- The packed pairings at the node `1336`. -/
def resNode1336 : ℕ := precomputed% 26775 0x15891b1eef4d48e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1336)
    (fun v ↦ residualKernel.profStage1 v 1336) 1336)

/-- At `β = 1336π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1336`. -/
theorem resNode1336_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1336)
      (fun v ↦ residualKernel.profStage1 v 1336) 1336 resNode1336 = true := by
  decide +kernel

/-- The packed pairings at the node `1337`. -/
def resNode1337 : ℕ := precomputed% 26775 0x5d5c3b9be50314b0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1337)
    (fun v ↦ residualKernel.profStage1 v 1337) 1337)

/-- At `β = 1337π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1337`. -/
theorem resNode1337_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1337)
      (fun v ↦ residualKernel.profStage1 v 1337) 1337 resNode1337 = true := by
  decide +kernel

/-- The packed pairings at the node `1338`. -/
def resNode1338 : ℕ := precomputed% 26775 0x4de475b874c7322b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1338)
    (fun v ↦ residualKernel.profStage1 v 1338) 1338)

/-- At `β = 1338π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1338`. -/
theorem resNode1338_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1338)
      (fun v ↦ residualKernel.profStage1 v 1338) 1338 resNode1338 = true := by
  decide +kernel

/-- The packed pairings at the node `1339`. -/
def resNode1339 : ℕ := precomputed% 26775 0xa821db5f236ba2e9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1339)
    (fun v ↦ residualKernel.profStage1 v 1339) 1339)

/-- At `β = 1339π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1339`. -/
theorem resNode1339_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1339)
      (fun v ↦ residualKernel.profStage1 v 1339) 1339 resNode1339 = true := by
  decide +kernel

/-- The packed pairings at the node `1340`. -/
def resNode1340 : ℕ := precomputed% 26775 0x65915764ba032f64
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1340)
    (fun v ↦ residualKernel.profStage1 v 1340) 1340)

/-- At `β = 1340π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1340`. -/
theorem resNode1340_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1340)
      (fun v ↦ residualKernel.profStage1 v 1340) 1340 resNode1340 = true := by
  decide +kernel

/-- The packed pairings at the node `1341`. -/
def resNode1341 : ℕ := precomputed% 26775 0x7ccc995d94ffef91
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1341)
    (fun v ↦ residualKernel.profStage1 v 1341) 1341)

/-- At `β = 1341π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1341`. -/
theorem resNode1341_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1341)
      (fun v ↦ residualKernel.profStage1 v 1341) 1341 resNode1341 = true := by
  decide +kernel

/-- The packed pairings at the node `1342`. -/
def resNode1342 : ℕ := precomputed% 26775 0xa20540e7df10b034
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1342)
    (fun v ↦ residualKernel.profStage1 v 1342) 1342)

/-- At `β = 1342π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1342`. -/
theorem resNode1342_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1342)
      (fun v ↦ residualKernel.profStage1 v 1342) 1342 resNode1342 = true := by
  decide +kernel

/-- The packed pairings at the node `1343`. -/
def resNode1343 : ℕ := precomputed% 26775 0xb4663f5de6761661
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1343)
    (fun v ↦ residualKernel.profStage1 v 1343) 1343)

/-- At `β = 1343π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1343`. -/
theorem resNode1343_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1343)
      (fun v ↦ residualKernel.profStage1 v 1343) 1343 resNode1343 = true := by
  decide +kernel

/-- The packed pairings at the node `1344`. -/
def resNode1344 : ℕ := precomputed% 26775 0x3ef1f8f7468ae371
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1344)
    (fun v ↦ residualKernel.profStage1 v 1344) 1344)

/-- At `β = 1344π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1344`. -/
theorem resNode1344_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1344)
      (fun v ↦ residualKernel.profStage1 v 1344) 1344 resNode1344 = true := by
  decide +kernel

/-- The packed pairings at the node `1345`. -/
def resNode1345 : ℕ := precomputed% 26775 0x3a2500c911f873e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1345)
    (fun v ↦ residualKernel.profStage1 v 1345) 1345)

/-- At `β = 1345π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1345`. -/
theorem resNode1345_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1345)
      (fun v ↦ residualKernel.profStage1 v 1345) 1345 resNode1345 = true := by
  decide +kernel

/-- The packed pairings at the node `1346`. -/
def resNode1346 : ℕ := precomputed% 26775 0xfba4656803bd4dfa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1346)
    (fun v ↦ residualKernel.profStage1 v 1346) 1346)

/-- At `β = 1346π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1346`. -/
theorem resNode1346_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1346)
      (fun v ↦ residualKernel.profStage1 v 1346) 1346 resNode1346 = true := by
  decide +kernel

/-- The packed pairings at the node `1347`. -/
def resNode1347 : ℕ := precomputed% 26775 0x3da0a908802cabb8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1347)
    (fun v ↦ residualKernel.profStage1 v 1347) 1347)

/-- At `β = 1347π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1347`. -/
theorem resNode1347_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1347)
      (fun v ↦ residualKernel.profStage1 v 1347) 1347 resNode1347 = true := by
  decide +kernel

/-- The packed pairings at the node `1348`. -/
def resNode1348 : ℕ := precomputed% 26775 0xc60e81189d22935e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1348)
    (fun v ↦ residualKernel.profStage1 v 1348) 1348)

/-- At `β = 1348π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1348`. -/
theorem resNode1348_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1348)
      (fun v ↦ residualKernel.profStage1 v 1348) 1348 resNode1348 = true := by
  decide +kernel

/-- The packed pairings at the node `1349`. -/
def resNode1349 : ℕ := precomputed% 26775 0x322b39f19d5c5cab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1349)
    (fun v ↦ residualKernel.profStage1 v 1349) 1349)

/-- At `β = 1349π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1349`. -/
theorem resNode1349_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1349)
      (fun v ↦ residualKernel.profStage1 v 1349) 1349 resNode1349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
