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
# The residual pairings at the nodes 1500 to 1524

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1500`. -/
def resNode1500 : ℕ := precomputed% 26775 0xf83a60026075d4c9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1500)
    (fun v ↦ residualKernel.profStage1 v 1500) 1500)

/-- At `β = 1500π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1500`. -/
theorem resNode1500_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1500)
      (fun v ↦ residualKernel.profStage1 v 1500) 1500 resNode1500 = true := by
  decide +kernel

/-- The packed pairings at the node `1501`. -/
def resNode1501 : ℕ := precomputed% 26775 0x446b6dcdc7e9298d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1501)
    (fun v ↦ residualKernel.profStage1 v 1501) 1501)

/-- At `β = 1501π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1501`. -/
theorem resNode1501_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1501)
      (fun v ↦ residualKernel.profStage1 v 1501) 1501 resNode1501 = true := by
  decide +kernel

/-- The packed pairings at the node `1502`. -/
def resNode1502 : ℕ := precomputed% 26775 0x5c6f5ccda52ae7bb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1502)
    (fun v ↦ residualKernel.profStage1 v 1502) 1502)

/-- At `β = 1502π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1502`. -/
theorem resNode1502_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1502)
      (fun v ↦ residualKernel.profStage1 v 1502) 1502 resNode1502 = true := by
  decide +kernel

/-- The packed pairings at the node `1503`. -/
def resNode1503 : ℕ := precomputed% 26775 0x3fe7f904e5dcb45e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1503)
    (fun v ↦ residualKernel.profStage1 v 1503) 1503)

/-- At `β = 1503π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1503`. -/
theorem resNode1503_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1503)
      (fun v ↦ residualKernel.profStage1 v 1503) 1503 resNode1503 = true := by
  decide +kernel

/-- The packed pairings at the node `1504`. -/
def resNode1504 : ℕ := precomputed% 26775 0x2e3402f621295656
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1504)
    (fun v ↦ residualKernel.profStage1 v 1504) 1504)

/-- At `β = 1504π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1504`. -/
theorem resNode1504_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1504)
      (fun v ↦ residualKernel.profStage1 v 1504) 1504 resNode1504 = true := by
  decide +kernel

/-- The packed pairings at the node `1505`. -/
def resNode1505 : ℕ := precomputed% 26775 0x447bb7a49b7f42a4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1505)
    (fun v ↦ residualKernel.profStage1 v 1505) 1505)

/-- At `β = 1505π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1505`. -/
theorem resNode1505_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1505)
      (fun v ↦ residualKernel.profStage1 v 1505) 1505 resNode1505 = true := by
  decide +kernel

/-- The packed pairings at the node `1506`. -/
def resNode1506 : ℕ := precomputed% 26775 0xc318eba439b44541
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1506)
    (fun v ↦ residualKernel.profStage1 v 1506) 1506)

/-- At `β = 1506π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1506`. -/
theorem resNode1506_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1506)
      (fun v ↦ residualKernel.profStage1 v 1506) 1506 resNode1506 = true := by
  decide +kernel

/-- The packed pairings at the node `1507`. -/
def resNode1507 : ℕ := precomputed% 26775 0x611742b2b1f7d9a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1507)
    (fun v ↦ residualKernel.profStage1 v 1507) 1507)

/-- At `β = 1507π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1507`. -/
theorem resNode1507_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1507)
      (fun v ↦ residualKernel.profStage1 v 1507) 1507 resNode1507 = true := by
  decide +kernel

/-- The packed pairings at the node `1508`. -/
def resNode1508 : ℕ := precomputed% 26775 0x168341875bd41f4c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1508)
    (fun v ↦ residualKernel.profStage1 v 1508) 1508)

/-- At `β = 1508π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1508`. -/
theorem resNode1508_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1508)
      (fun v ↦ residualKernel.profStage1 v 1508) 1508 resNode1508 = true := by
  decide +kernel

/-- The packed pairings at the node `1509`. -/
def resNode1509 : ℕ := precomputed% 26775 0x45264986ddd9c9ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1509)
    (fun v ↦ residualKernel.profStage1 v 1509) 1509)

/-- At `β = 1509π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1509`. -/
theorem resNode1509_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1509)
      (fun v ↦ residualKernel.profStage1 v 1509) 1509 resNode1509 = true := by
  decide +kernel

/-- The packed pairings at the node `1510`. -/
def resNode1510 : ℕ := precomputed% 26775 0x221212b79e7744ef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1510)
    (fun v ↦ residualKernel.profStage1 v 1510) 1510)

/-- At `β = 1510π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1510`. -/
theorem resNode1510_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1510)
      (fun v ↦ residualKernel.profStage1 v 1510) 1510 resNode1510 = true := by
  decide +kernel

/-- The packed pairings at the node `1511`. -/
def resNode1511 : ℕ := precomputed% 26775 0xa3286731f9e5ed7e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1511)
    (fun v ↦ residualKernel.profStage1 v 1511) 1511)

/-- At `β = 1511π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1511`. -/
theorem resNode1511_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1511)
      (fun v ↦ residualKernel.profStage1 v 1511) 1511 resNode1511 = true := by
  decide +kernel

/-- The packed pairings at the node `1512`. -/
def resNode1512 : ℕ := precomputed% 26775 0xc94ffa9c43fd61bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1512)
    (fun v ↦ residualKernel.profStage1 v 1512) 1512)

/-- At `β = 1512π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1512`. -/
theorem resNode1512_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1512)
      (fun v ↦ residualKernel.profStage1 v 1512) 1512 resNode1512 = true := by
  decide +kernel

/-- The packed pairings at the node `1513`. -/
def resNode1513 : ℕ := precomputed% 26775 0x38e771861bf55613
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1513)
    (fun v ↦ residualKernel.profStage1 v 1513) 1513)

/-- At `β = 1513π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1513`. -/
theorem resNode1513_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1513)
      (fun v ↦ residualKernel.profStage1 v 1513) 1513 resNode1513 = true := by
  decide +kernel

/-- The packed pairings at the node `1514`. -/
def resNode1514 : ℕ := precomputed% 26775 0x57c9c3f49245bc52
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1514)
    (fun v ↦ residualKernel.profStage1 v 1514) 1514)

/-- At `β = 1514π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1514`. -/
theorem resNode1514_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1514)
      (fun v ↦ residualKernel.profStage1 v 1514) 1514 resNode1514 = true := by
  decide +kernel

/-- The packed pairings at the node `1515`. -/
def resNode1515 : ℕ := precomputed% 26775 0x497f481c33153efb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1515)
    (fun v ↦ residualKernel.profStage1 v 1515) 1515)

/-- At `β = 1515π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1515`. -/
theorem resNode1515_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1515)
      (fun v ↦ residualKernel.profStage1 v 1515) 1515 resNode1515 = true := by
  decide +kernel

/-- The packed pairings at the node `1516`. -/
def resNode1516 : ℕ := precomputed% 26775 0x4cd729b17c293b48
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1516)
    (fun v ↦ residualKernel.profStage1 v 1516) 1516)

/-- At `β = 1516π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1516`. -/
theorem resNode1516_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1516)
      (fun v ↦ residualKernel.profStage1 v 1516) 1516 resNode1516 = true := by
  decide +kernel

/-- The packed pairings at the node `1517`. -/
def resNode1517 : ℕ := precomputed% 26775 0x336fd9f1b8858ab1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1517)
    (fun v ↦ residualKernel.profStage1 v 1517) 1517)

/-- At `β = 1517π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1517`. -/
theorem resNode1517_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1517)
      (fun v ↦ residualKernel.profStage1 v 1517) 1517 resNode1517 = true := by
  decide +kernel

/-- The packed pairings at the node `1518`. -/
def resNode1518 : ℕ := precomputed% 26775 0x471f23cb6e782edf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1518)
    (fun v ↦ residualKernel.profStage1 v 1518) 1518)

/-- At `β = 1518π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1518`. -/
theorem resNode1518_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1518)
      (fun v ↦ residualKernel.profStage1 v 1518) 1518 resNode1518 = true := by
  decide +kernel

/-- The packed pairings at the node `1519`. -/
def resNode1519 : ℕ := precomputed% 26775 0x00ae4a2c2f45ff2a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1519)
    (fun v ↦ residualKernel.profStage1 v 1519) 1519)

/-- At `β = 1519π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1519`. -/
theorem resNode1519_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1519)
      (fun v ↦ residualKernel.profStage1 v 1519) 1519 resNode1519 = true := by
  decide +kernel

/-- The packed pairings at the node `1520`. -/
def resNode1520 : ℕ := precomputed% 26775 0x27fd7f6f21773fce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1520)
    (fun v ↦ residualKernel.profStage1 v 1520) 1520)

/-- At `β = 1520π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1520`. -/
theorem resNode1520_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1520)
      (fun v ↦ residualKernel.profStage1 v 1520) 1520 resNode1520 = true := by
  decide +kernel

/-- The packed pairings at the node `1521`. -/
def resNode1521 : ℕ := precomputed% 26775 0x9eff8dcb67fd1f4a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1521)
    (fun v ↦ residualKernel.profStage1 v 1521) 1521)

/-- At `β = 1521π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1521`. -/
theorem resNode1521_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1521)
      (fun v ↦ residualKernel.profStage1 v 1521) 1521 resNode1521 = true := by
  decide +kernel

/-- The packed pairings at the node `1522`. -/
def resNode1522 : ℕ := precomputed% 26775 0xbf235b9ef3cdb1af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1522)
    (fun v ↦ residualKernel.profStage1 v 1522) 1522)

/-- At `β = 1522π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1522`. -/
theorem resNode1522_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1522)
      (fun v ↦ residualKernel.profStage1 v 1522) 1522 resNode1522 = true := by
  decide +kernel

/-- The packed pairings at the node `1523`. -/
def resNode1523 : ℕ := precomputed% 26775 0x5f499fbc01d8c3c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1523)
    (fun v ↦ residualKernel.profStage1 v 1523) 1523)

/-- At `β = 1523π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1523`. -/
theorem resNode1523_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1523)
      (fun v ↦ residualKernel.profStage1 v 1523) 1523 resNode1523 = true := by
  decide +kernel

/-- The packed pairings at the node `1524`. -/
def resNode1524 : ℕ := precomputed% 26775 0x20e18842c24387d1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1524)
    (fun v ↦ residualKernel.profStage1 v 1524) 1524)

/-- At `β = 1524π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1524`. -/
theorem resNode1524_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1524)
      (fun v ↦ residualKernel.profStage1 v 1524) 1524 resNode1524 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
