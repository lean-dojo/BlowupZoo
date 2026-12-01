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
# The residual pairings at the nodes 1375 to 1399

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1375`. -/
def resNode1375 : ℕ := precomputed% 26775 0xfcc4078989db3f54
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1375)
    (fun v ↦ residualKernel.profStage1 v 1375) 1375)

/-- At `β = 1375π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1375`. -/
theorem resNode1375_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1375)
      (fun v ↦ residualKernel.profStage1 v 1375) 1375 resNode1375 = true := by
  decide +kernel

/-- The packed pairings at the node `1376`. -/
def resNode1376 : ℕ := precomputed% 26775 0xbde22a1f8afcaa18
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1376)
    (fun v ↦ residualKernel.profStage1 v 1376) 1376)

/-- At `β = 1376π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1376`. -/
theorem resNode1376_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1376)
      (fun v ↦ residualKernel.profStage1 v 1376) 1376 resNode1376 = true := by
  decide +kernel

/-- The packed pairings at the node `1377`. -/
def resNode1377 : ℕ := precomputed% 26775 0x839537da0ec901b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1377)
    (fun v ↦ residualKernel.profStage1 v 1377) 1377)

/-- At `β = 1377π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1377`. -/
theorem resNode1377_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1377)
      (fun v ↦ residualKernel.profStage1 v 1377) 1377 resNode1377 = true := by
  decide +kernel

/-- The packed pairings at the node `1378`. -/
def resNode1378 : ℕ := precomputed% 26775 0xbdf15cbe621d3c2d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1378)
    (fun v ↦ residualKernel.profStage1 v 1378) 1378)

/-- At `β = 1378π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1378`. -/
theorem resNode1378_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1378)
      (fun v ↦ residualKernel.profStage1 v 1378) 1378 resNode1378 = true := by
  decide +kernel

/-- The packed pairings at the node `1379`. -/
def resNode1379 : ℕ := precomputed% 26775 0x866692732a4f28ce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1379)
    (fun v ↦ residualKernel.profStage1 v 1379) 1379)

/-- At `β = 1379π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1379`. -/
theorem resNode1379_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1379)
      (fun v ↦ residualKernel.profStage1 v 1379) 1379 resNode1379 = true := by
  decide +kernel

/-- The packed pairings at the node `1380`. -/
def resNode1380 : ℕ := precomputed% 26775 0xe34f6ce62de29e8c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1380)
    (fun v ↦ residualKernel.profStage1 v 1380) 1380)

/-- At `β = 1380π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1380`. -/
theorem resNode1380_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1380)
      (fun v ↦ residualKernel.profStage1 v 1380) 1380 resNode1380 = true := by
  decide +kernel

/-- The packed pairings at the node `1381`. -/
def resNode1381 : ℕ := precomputed% 26775 0x9887d89ef02d8764
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1381)
    (fun v ↦ residualKernel.profStage1 v 1381) 1381)

/-- At `β = 1381π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1381`. -/
theorem resNode1381_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1381)
      (fun v ↦ residualKernel.profStage1 v 1381) 1381 resNode1381 = true := by
  decide +kernel

/-- The packed pairings at the node `1382`. -/
def resNode1382 : ℕ := precomputed% 26775 0x0de58cbf04171bdf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1382)
    (fun v ↦ residualKernel.profStage1 v 1382) 1382)

/-- At `β = 1382π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1382`. -/
theorem resNode1382_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1382)
      (fun v ↦ residualKernel.profStage1 v 1382) 1382 resNode1382 = true := by
  decide +kernel

/-- The packed pairings at the node `1383`. -/
def resNode1383 : ℕ := precomputed% 26775 0x3744a6b9d4c7d66f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1383)
    (fun v ↦ residualKernel.profStage1 v 1383) 1383)

/-- At `β = 1383π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1383`. -/
theorem resNode1383_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1383)
      (fun v ↦ residualKernel.profStage1 v 1383) 1383 resNode1383 = true := by
  decide +kernel

/-- The packed pairings at the node `1384`. -/
def resNode1384 : ℕ := precomputed% 26775 0x1ff2cd006c815b04
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1384)
    (fun v ↦ residualKernel.profStage1 v 1384) 1384)

/-- At `β = 1384π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1384`. -/
theorem resNode1384_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1384)
      (fun v ↦ residualKernel.profStage1 v 1384) 1384 resNode1384 = true := by
  decide +kernel

/-- The packed pairings at the node `1385`. -/
def resNode1385 : ℕ := precomputed% 26775 0xe80cf1eaee787239
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1385)
    (fun v ↦ residualKernel.profStage1 v 1385) 1385)

/-- At `β = 1385π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1385`. -/
theorem resNode1385_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1385)
      (fun v ↦ residualKernel.profStage1 v 1385) 1385 resNode1385 = true := by
  decide +kernel

/-- The packed pairings at the node `1386`. -/
def resNode1386 : ℕ := precomputed% 26775 0x115a8f78c99b65d3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1386)
    (fun v ↦ residualKernel.profStage1 v 1386) 1386)

/-- At `β = 1386π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1386`. -/
theorem resNode1386_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1386)
      (fun v ↦ residualKernel.profStage1 v 1386) 1386 resNode1386 = true := by
  decide +kernel

/-- The packed pairings at the node `1387`. -/
def resNode1387 : ℕ := precomputed% 26775 0x410e9c4b8ce548e0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1387)
    (fun v ↦ residualKernel.profStage1 v 1387) 1387)

/-- At `β = 1387π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1387`. -/
theorem resNode1387_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1387)
      (fun v ↦ residualKernel.profStage1 v 1387) 1387 resNode1387 = true := by
  decide +kernel

/-- The packed pairings at the node `1388`. -/
def resNode1388 : ℕ := precomputed% 26775 0x6c28f4047f17deaa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1388)
    (fun v ↦ residualKernel.profStage1 v 1388) 1388)

/-- At `β = 1388π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1388`. -/
theorem resNode1388_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1388)
      (fun v ↦ residualKernel.profStage1 v 1388) 1388 resNode1388 = true := by
  decide +kernel

/-- The packed pairings at the node `1389`. -/
def resNode1389 : ℕ := precomputed% 26775 0xe3165dfa239d6aa5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1389)
    (fun v ↦ residualKernel.profStage1 v 1389) 1389)

/-- At `β = 1389π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1389`. -/
theorem resNode1389_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1389)
      (fun v ↦ residualKernel.profStage1 v 1389) 1389 resNode1389 = true := by
  decide +kernel

/-- The packed pairings at the node `1390`. -/
def resNode1390 : ℕ := precomputed% 26775 0xbc75c77e5fabd113
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1390)
    (fun v ↦ residualKernel.profStage1 v 1390) 1390)

/-- At `β = 1390π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1390`. -/
theorem resNode1390_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1390)
      (fun v ↦ residualKernel.profStage1 v 1390) 1390 resNode1390 = true := by
  decide +kernel

/-- The packed pairings at the node `1391`. -/
def resNode1391 : ℕ := precomputed% 26775 0x56ba34581e58b35c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1391)
    (fun v ↦ residualKernel.profStage1 v 1391) 1391)

/-- At `β = 1391π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1391`. -/
theorem resNode1391_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1391)
      (fun v ↦ residualKernel.profStage1 v 1391) 1391 resNode1391 = true := by
  decide +kernel

/-- The packed pairings at the node `1392`. -/
def resNode1392 : ℕ := precomputed% 26775 0x0a52b84a153c1bfc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1392)
    (fun v ↦ residualKernel.profStage1 v 1392) 1392)

/-- At `β = 1392π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1392`. -/
theorem resNode1392_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1392)
      (fun v ↦ residualKernel.profStage1 v 1392) 1392 resNode1392 = true := by
  decide +kernel

/-- The packed pairings at the node `1393`. -/
def resNode1393 : ℕ := precomputed% 26775 0x68a4b66fae220ac3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1393)
    (fun v ↦ residualKernel.profStage1 v 1393) 1393)

/-- At `β = 1393π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1393`. -/
theorem resNode1393_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1393)
      (fun v ↦ residualKernel.profStage1 v 1393) 1393 resNode1393 = true := by
  decide +kernel

/-- The packed pairings at the node `1394`. -/
def resNode1394 : ℕ := precomputed% 26775 0x044498b4fb6e0c24
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1394)
    (fun v ↦ residualKernel.profStage1 v 1394) 1394)

/-- At `β = 1394π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1394`. -/
theorem resNode1394_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1394)
      (fun v ↦ residualKernel.profStage1 v 1394) 1394 resNode1394 = true := by
  decide +kernel

/-- The packed pairings at the node `1395`. -/
def resNode1395 : ℕ := precomputed% 26775 0xc06bbf5de9a83b22
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1395)
    (fun v ↦ residualKernel.profStage1 v 1395) 1395)

/-- At `β = 1395π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1395`. -/
theorem resNode1395_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1395)
      (fun v ↦ residualKernel.profStage1 v 1395) 1395 resNode1395 = true := by
  decide +kernel

/-- The packed pairings at the node `1396`. -/
def resNode1396 : ℕ := precomputed% 26775 0x9ec57cf5f07422d5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1396)
    (fun v ↦ residualKernel.profStage1 v 1396) 1396)

/-- At `β = 1396π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1396`. -/
theorem resNode1396_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1396)
      (fun v ↦ residualKernel.profStage1 v 1396) 1396 resNode1396 = true := by
  decide +kernel

/-- The packed pairings at the node `1397`. -/
def resNode1397 : ℕ := precomputed% 26775 0x7016977934f0febd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1397)
    (fun v ↦ residualKernel.profStage1 v 1397) 1397)

/-- At `β = 1397π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1397`. -/
theorem resNode1397_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1397)
      (fun v ↦ residualKernel.profStage1 v 1397) 1397 resNode1397 = true := by
  decide +kernel

/-- The packed pairings at the node `1398`. -/
def resNode1398 : ℕ := precomputed% 26775 0xf2b6f22ce98e6068
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1398)
    (fun v ↦ residualKernel.profStage1 v 1398) 1398)

/-- At `β = 1398π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1398`. -/
theorem resNode1398_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1398)
      (fun v ↦ residualKernel.profStage1 v 1398) 1398 resNode1398 = true := by
  decide +kernel

/-- The packed pairings at the node `1399`. -/
def resNode1399 : ℕ := precomputed% 26775 0x150423aa1b05040d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1399)
    (fun v ↦ residualKernel.profStage1 v 1399) 1399)

/-- At `β = 1399π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1399`. -/
theorem resNode1399_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1399)
      (fun v ↦ residualKernel.profStage1 v 1399) 1399 resNode1399 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
