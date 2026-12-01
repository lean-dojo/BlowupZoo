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
# The residual pairings at the nodes 1450 to 1474

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1450`. -/
def resNode1450 : ℕ := precomputed% 26775 0xfb5634e27cf11df2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1450)
    (fun v ↦ residualKernel.profStage1 v 1450) 1450)

/-- At `β = 1450π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1450`. -/
theorem resNode1450_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1450)
      (fun v ↦ residualKernel.profStage1 v 1450) 1450 resNode1450 = true := by
  decide +kernel

/-- The packed pairings at the node `1451`. -/
def resNode1451 : ℕ := precomputed% 26775 0x9e5b7ed65ab3be25
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1451)
    (fun v ↦ residualKernel.profStage1 v 1451) 1451)

/-- At `β = 1451π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1451`. -/
theorem resNode1451_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1451)
      (fun v ↦ residualKernel.profStage1 v 1451) 1451 resNode1451 = true := by
  decide +kernel

/-- The packed pairings at the node `1452`. -/
def resNode1452 : ℕ := precomputed% 26775 0x0453d637978e788c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1452)
    (fun v ↦ residualKernel.profStage1 v 1452) 1452)

/-- At `β = 1452π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1452`. -/
theorem resNode1452_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1452)
      (fun v ↦ residualKernel.profStage1 v 1452) 1452 resNode1452 = true := by
  decide +kernel

/-- The packed pairings at the node `1453`. -/
def resNode1453 : ℕ := precomputed% 26775 0x51aa504a28f59bdc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1453)
    (fun v ↦ residualKernel.profStage1 v 1453) 1453)

/-- At `β = 1453π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1453`. -/
theorem resNode1453_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1453)
      (fun v ↦ residualKernel.profStage1 v 1453) 1453 resNode1453 = true := by
  decide +kernel

/-- The packed pairings at the node `1454`. -/
def resNode1454 : ℕ := precomputed% 26775 0x242f8442f03b7544
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1454)
    (fun v ↦ residualKernel.profStage1 v 1454) 1454)

/-- At `β = 1454π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1454`. -/
theorem resNode1454_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1454)
      (fun v ↦ residualKernel.profStage1 v 1454) 1454 resNode1454 = true := by
  decide +kernel

/-- The packed pairings at the node `1455`. -/
def resNode1455 : ℕ := precomputed% 26775 0x54ff081b55712809
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1455)
    (fun v ↦ residualKernel.profStage1 v 1455) 1455)

/-- At `β = 1455π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1455`. -/
theorem resNode1455_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1455)
      (fun v ↦ residualKernel.profStage1 v 1455) 1455 resNode1455 = true := by
  decide +kernel

/-- The packed pairings at the node `1456`. -/
def resNode1456 : ℕ := precomputed% 26775 0xd8bd6e62a9229ecd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1456)
    (fun v ↦ residualKernel.profStage1 v 1456) 1456)

/-- At `β = 1456π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1456`. -/
theorem resNode1456_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1456)
      (fun v ↦ residualKernel.profStage1 v 1456) 1456 resNode1456 = true := by
  decide +kernel

/-- The packed pairings at the node `1457`. -/
def resNode1457 : ℕ := precomputed% 26775 0x2bafcee2c5024d77
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1457)
    (fun v ↦ residualKernel.profStage1 v 1457) 1457)

/-- At `β = 1457π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1457`. -/
theorem resNode1457_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1457)
      (fun v ↦ residualKernel.profStage1 v 1457) 1457 resNode1457 = true := by
  decide +kernel

/-- The packed pairings at the node `1458`. -/
def resNode1458 : ℕ := precomputed% 26775 0x4ef81f35c7672b2d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1458)
    (fun v ↦ residualKernel.profStage1 v 1458) 1458)

/-- At `β = 1458π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1458`. -/
theorem resNode1458_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1458)
      (fun v ↦ residualKernel.profStage1 v 1458) 1458 resNode1458 = true := by
  decide +kernel

/-- The packed pairings at the node `1459`. -/
def resNode1459 : ℕ := precomputed% 26775 0xcc937465efe96315
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1459)
    (fun v ↦ residualKernel.profStage1 v 1459) 1459)

/-- At `β = 1459π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1459`. -/
theorem resNode1459_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1459)
      (fun v ↦ residualKernel.profStage1 v 1459) 1459 resNode1459 = true := by
  decide +kernel

/-- The packed pairings at the node `1460`. -/
def resNode1460 : ℕ := precomputed% 26775 0x38b90decbc49bfc7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1460)
    (fun v ↦ residualKernel.profStage1 v 1460) 1460)

/-- At `β = 1460π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1460`. -/
theorem resNode1460_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1460)
      (fun v ↦ residualKernel.profStage1 v 1460) 1460 resNode1460 = true := by
  decide +kernel

/-- The packed pairings at the node `1461`. -/
def resNode1461 : ℕ := precomputed% 26775 0xf25970ef97b42882
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1461)
    (fun v ↦ residualKernel.profStage1 v 1461) 1461)

/-- At `β = 1461π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1461`. -/
theorem resNode1461_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1461)
      (fun v ↦ residualKernel.profStage1 v 1461) 1461 resNode1461 = true := by
  decide +kernel

/-- The packed pairings at the node `1462`. -/
def resNode1462 : ℕ := precomputed% 26775 0xb14464f1075e3126
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1462)
    (fun v ↦ residualKernel.profStage1 v 1462) 1462)

/-- At `β = 1462π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1462`. -/
theorem resNode1462_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1462)
      (fun v ↦ residualKernel.profStage1 v 1462) 1462 resNode1462 = true := by
  decide +kernel

/-- The packed pairings at the node `1463`. -/
def resNode1463 : ℕ := precomputed% 26775 0xa4c89abcdd1510bb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1463)
    (fun v ↦ residualKernel.profStage1 v 1463) 1463)

/-- At `β = 1463π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1463`. -/
theorem resNode1463_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1463)
      (fun v ↦ residualKernel.profStage1 v 1463) 1463 resNode1463 = true := by
  decide +kernel

/-- The packed pairings at the node `1464`. -/
def resNode1464 : ℕ := precomputed% 26775 0x18f488ca574ca5a2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1464)
    (fun v ↦ residualKernel.profStage1 v 1464) 1464)

/-- At `β = 1464π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1464`. -/
theorem resNode1464_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1464)
      (fun v ↦ residualKernel.profStage1 v 1464) 1464 resNode1464 = true := by
  decide +kernel

/-- The packed pairings at the node `1465`. -/
def resNode1465 : ℕ := precomputed% 26775 0x7941e4fc5148857e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1465)
    (fun v ↦ residualKernel.profStage1 v 1465) 1465)

/-- At `β = 1465π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1465`. -/
theorem resNode1465_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1465)
      (fun v ↦ residualKernel.profStage1 v 1465) 1465 resNode1465 = true := by
  decide +kernel

/-- The packed pairings at the node `1466`. -/
def resNode1466 : ℕ := precomputed% 26775 0x09763d8cf686cc5e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1466)
    (fun v ↦ residualKernel.profStage1 v 1466) 1466)

/-- At `β = 1466π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1466`. -/
theorem resNode1466_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1466)
      (fun v ↦ residualKernel.profStage1 v 1466) 1466 resNode1466 = true := by
  decide +kernel

/-- The packed pairings at the node `1467`. -/
def resNode1467 : ℕ := precomputed% 26775 0xba82853ece216d98
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1467)
    (fun v ↦ residualKernel.profStage1 v 1467) 1467)

/-- At `β = 1467π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1467`. -/
theorem resNode1467_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1467)
      (fun v ↦ residualKernel.profStage1 v 1467) 1467 resNode1467 = true := by
  decide +kernel

/-- The packed pairings at the node `1468`. -/
def resNode1468 : ℕ := precomputed% 26775 0x67cfa32da4d93739
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1468)
    (fun v ↦ residualKernel.profStage1 v 1468) 1468)

/-- At `β = 1468π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1468`. -/
theorem resNode1468_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1468)
      (fun v ↦ residualKernel.profStage1 v 1468) 1468 resNode1468 = true := by
  decide +kernel

/-- The packed pairings at the node `1469`. -/
def resNode1469 : ℕ := precomputed% 26775 0x9a5a2eb3da5e8358
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1469)
    (fun v ↦ residualKernel.profStage1 v 1469) 1469)

/-- At `β = 1469π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1469`. -/
theorem resNode1469_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1469)
      (fun v ↦ residualKernel.profStage1 v 1469) 1469 resNode1469 = true := by
  decide +kernel

/-- The packed pairings at the node `1470`. -/
def resNode1470 : ℕ := precomputed% 26775 0x8e7b0ffe9447358a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1470)
    (fun v ↦ residualKernel.profStage1 v 1470) 1470)

/-- At `β = 1470π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1470`. -/
theorem resNode1470_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1470)
      (fun v ↦ residualKernel.profStage1 v 1470) 1470 resNode1470 = true := by
  decide +kernel

/-- The packed pairings at the node `1471`. -/
def resNode1471 : ℕ := precomputed% 26775 0x2d78e4c3dab78a0d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1471)
    (fun v ↦ residualKernel.profStage1 v 1471) 1471)

/-- At `β = 1471π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1471`. -/
theorem resNode1471_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1471)
      (fun v ↦ residualKernel.profStage1 v 1471) 1471 resNode1471 = true := by
  decide +kernel

/-- The packed pairings at the node `1472`. -/
def resNode1472 : ℕ := precomputed% 26775 0xbabc1321f64d8a38
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1472)
    (fun v ↦ residualKernel.profStage1 v 1472) 1472)

/-- At `β = 1472π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1472`. -/
theorem resNode1472_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1472)
      (fun v ↦ residualKernel.profStage1 v 1472) 1472 resNode1472 = true := by
  decide +kernel

/-- The packed pairings at the node `1473`. -/
def resNode1473 : ℕ := precomputed% 26775 0xd14fe14c753a068f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1473)
    (fun v ↦ residualKernel.profStage1 v 1473) 1473)

/-- At `β = 1473π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1473`. -/
theorem resNode1473_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1473)
      (fun v ↦ residualKernel.profStage1 v 1473) 1473 resNode1473 = true := by
  decide +kernel

/-- The packed pairings at the node `1474`. -/
def resNode1474 : ℕ := precomputed% 26775 0xdf2479d7c7dc7b7e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1474)
    (fun v ↦ residualKernel.profStage1 v 1474) 1474)

/-- At `β = 1474π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1474`. -/
theorem resNode1474_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1474)
      (fun v ↦ residualKernel.profStage1 v 1474) 1474 resNode1474 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
