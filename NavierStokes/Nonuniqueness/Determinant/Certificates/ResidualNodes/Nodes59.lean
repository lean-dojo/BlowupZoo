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
# The residual pairings at the nodes 1475 to 1499

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1475`. -/
def resNode1475 : ℕ := precomputed% 26775 0x4c7003c6fa98416c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1475)
    (fun v ↦ residualKernel.profStage1 v 1475) 1475)

/-- At `β = 1475π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1475`. -/
theorem resNode1475_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1475)
      (fun v ↦ residualKernel.profStage1 v 1475) 1475 resNode1475 = true := by
  decide +kernel

/-- The packed pairings at the node `1476`. -/
def resNode1476 : ℕ := precomputed% 26775 0x1bf9239df0094a80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1476)
    (fun v ↦ residualKernel.profStage1 v 1476) 1476)

/-- At `β = 1476π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1476`. -/
theorem resNode1476_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1476)
      (fun v ↦ residualKernel.profStage1 v 1476) 1476 resNode1476 = true := by
  decide +kernel

/-- The packed pairings at the node `1477`. -/
def resNode1477 : ℕ := precomputed% 26775 0x62900edbf0939528
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1477)
    (fun v ↦ residualKernel.profStage1 v 1477) 1477)

/-- At `β = 1477π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1477`. -/
theorem resNode1477_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1477)
      (fun v ↦ residualKernel.profStage1 v 1477) 1477 resNode1477 = true := by
  decide +kernel

/-- The packed pairings at the node `1478`. -/
def resNode1478 : ℕ := precomputed% 26775 0xebebd38d2d0abcdb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1478)
    (fun v ↦ residualKernel.profStage1 v 1478) 1478)

/-- At `β = 1478π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1478`. -/
theorem resNode1478_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1478)
      (fun v ↦ residualKernel.profStage1 v 1478) 1478 resNode1478 = true := by
  decide +kernel

/-- The packed pairings at the node `1479`. -/
def resNode1479 : ℕ := precomputed% 26775 0xdb486566bfa9d1cf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1479)
    (fun v ↦ residualKernel.profStage1 v 1479) 1479)

/-- At `β = 1479π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1479`. -/
theorem resNode1479_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1479)
      (fun v ↦ residualKernel.profStage1 v 1479) 1479 resNode1479 = true := by
  decide +kernel

/-- The packed pairings at the node `1480`. -/
def resNode1480 : ℕ := precomputed% 26775 0x1773d203bdc9b365
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1480)
    (fun v ↦ residualKernel.profStage1 v 1480) 1480)

/-- At `β = 1480π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1480`. -/
theorem resNode1480_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1480)
      (fun v ↦ residualKernel.profStage1 v 1480) 1480 resNode1480 = true := by
  decide +kernel

/-- The packed pairings at the node `1481`. -/
def resNode1481 : ℕ := precomputed% 26775 0xa4d31da5302eed13
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1481)
    (fun v ↦ residualKernel.profStage1 v 1481) 1481)

/-- At `β = 1481π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1481`. -/
theorem resNode1481_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1481)
      (fun v ↦ residualKernel.profStage1 v 1481) 1481 resNode1481 = true := by
  decide +kernel

/-- The packed pairings at the node `1482`. -/
def resNode1482 : ℕ := precomputed% 26775 0x7b2e7434f1aefcc3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1482)
    (fun v ↦ residualKernel.profStage1 v 1482) 1482)

/-- At `β = 1482π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1482`. -/
theorem resNode1482_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1482)
      (fun v ↦ residualKernel.profStage1 v 1482) 1482 resNode1482 = true := by
  decide +kernel

/-- The packed pairings at the node `1483`. -/
def resNode1483 : ℕ := precomputed% 26775 0xdd6adcb54c523f61
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1483)
    (fun v ↦ residualKernel.profStage1 v 1483) 1483)

/-- At `β = 1483π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1483`. -/
theorem resNode1483_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1483)
      (fun v ↦ residualKernel.profStage1 v 1483) 1483 resNode1483 = true := by
  decide +kernel

/-- The packed pairings at the node `1484`. -/
def resNode1484 : ℕ := precomputed% 26775 0x23437c36709642c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1484)
    (fun v ↦ residualKernel.profStage1 v 1484) 1484)

/-- At `β = 1484π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1484`. -/
theorem resNode1484_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1484)
      (fun v ↦ residualKernel.profStage1 v 1484) 1484 resNode1484 = true := by
  decide +kernel

/-- The packed pairings at the node `1485`. -/
def resNode1485 : ℕ := precomputed% 26775 0x3f434b4dd8c610f3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1485)
    (fun v ↦ residualKernel.profStage1 v 1485) 1485)

/-- At `β = 1485π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1485`. -/
theorem resNode1485_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1485)
      (fun v ↦ residualKernel.profStage1 v 1485) 1485 resNode1485 = true := by
  decide +kernel

/-- The packed pairings at the node `1486`. -/
def resNode1486 : ℕ := precomputed% 26775 0x185f6d82f22ebde2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1486)
    (fun v ↦ residualKernel.profStage1 v 1486) 1486)

/-- At `β = 1486π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1486`. -/
theorem resNode1486_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1486)
      (fun v ↦ residualKernel.profStage1 v 1486) 1486 resNode1486 = true := by
  decide +kernel

/-- The packed pairings at the node `1487`. -/
def resNode1487 : ℕ := precomputed% 26775 0xc8debb99d74c2be7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1487)
    (fun v ↦ residualKernel.profStage1 v 1487) 1487)

/-- At `β = 1487π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1487`. -/
theorem resNode1487_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1487)
      (fun v ↦ residualKernel.profStage1 v 1487) 1487 resNode1487 = true := by
  decide +kernel

/-- The packed pairings at the node `1488`. -/
def resNode1488 : ℕ := precomputed% 26775 0x3824ac0ad40c6f40
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1488)
    (fun v ↦ residualKernel.profStage1 v 1488) 1488)

/-- At `β = 1488π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1488`. -/
theorem resNode1488_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1488)
      (fun v ↦ residualKernel.profStage1 v 1488) 1488 resNode1488 = true := by
  decide +kernel

/-- The packed pairings at the node `1489`. -/
def resNode1489 : ℕ := precomputed% 26775 0xda6875c2ba71d1ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1489)
    (fun v ↦ residualKernel.profStage1 v 1489) 1489)

/-- At `β = 1489π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1489`. -/
theorem resNode1489_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1489)
      (fun v ↦ residualKernel.profStage1 v 1489) 1489 resNode1489 = true := by
  decide +kernel

/-- The packed pairings at the node `1490`. -/
def resNode1490 : ℕ := precomputed% 26775 0xbe8592f3cb025cb3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1490)
    (fun v ↦ residualKernel.profStage1 v 1490) 1490)

/-- At `β = 1490π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1490`. -/
theorem resNode1490_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1490)
      (fun v ↦ residualKernel.profStage1 v 1490) 1490 resNode1490 = true := by
  decide +kernel

/-- The packed pairings at the node `1491`. -/
def resNode1491 : ℕ := precomputed% 26775 0x1b43837ea252fbe1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1491)
    (fun v ↦ residualKernel.profStage1 v 1491) 1491)

/-- At `β = 1491π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1491`. -/
theorem resNode1491_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1491)
      (fun v ↦ residualKernel.profStage1 v 1491) 1491 resNode1491 = true := by
  decide +kernel

/-- The packed pairings at the node `1492`. -/
def resNode1492 : ℕ := precomputed% 26775 0x419eb4a89f051635
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1492)
    (fun v ↦ residualKernel.profStage1 v 1492) 1492)

/-- At `β = 1492π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1492`. -/
theorem resNode1492_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1492)
      (fun v ↦ residualKernel.profStage1 v 1492) 1492 resNode1492 = true := by
  decide +kernel

/-- The packed pairings at the node `1493`. -/
def resNode1493 : ℕ := precomputed% 26775 0x85f241033531feec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1493)
    (fun v ↦ residualKernel.profStage1 v 1493) 1493)

/-- At `β = 1493π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1493`. -/
theorem resNode1493_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1493)
      (fun v ↦ residualKernel.profStage1 v 1493) 1493 resNode1493 = true := by
  decide +kernel

/-- The packed pairings at the node `1494`. -/
def resNode1494 : ℕ := precomputed% 26775 0xb9a329e47a2e0706
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1494)
    (fun v ↦ residualKernel.profStage1 v 1494) 1494)

/-- At `β = 1494π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1494`. -/
theorem resNode1494_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1494)
      (fun v ↦ residualKernel.profStage1 v 1494) 1494 resNode1494 = true := by
  decide +kernel

/-- The packed pairings at the node `1495`. -/
def resNode1495 : ℕ := precomputed% 26775 0xf6cd86afa8002c15
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1495)
    (fun v ↦ residualKernel.profStage1 v 1495) 1495)

/-- At `β = 1495π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1495`. -/
theorem resNode1495_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1495)
      (fun v ↦ residualKernel.profStage1 v 1495) 1495 resNode1495 = true := by
  decide +kernel

/-- The packed pairings at the node `1496`. -/
def resNode1496 : ℕ := precomputed% 26775 0xc5574eb74a3abb44
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1496)
    (fun v ↦ residualKernel.profStage1 v 1496) 1496)

/-- At `β = 1496π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1496`. -/
theorem resNode1496_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1496)
      (fun v ↦ residualKernel.profStage1 v 1496) 1496 resNode1496 = true := by
  decide +kernel

/-- The packed pairings at the node `1497`. -/
def resNode1497 : ℕ := precomputed% 26775 0x6b1493cbd99bf105
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1497)
    (fun v ↦ residualKernel.profStage1 v 1497) 1497)

/-- At `β = 1497π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1497`. -/
theorem resNode1497_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1497)
      (fun v ↦ residualKernel.profStage1 v 1497) 1497 resNode1497 = true := by
  decide +kernel

/-- The packed pairings at the node `1498`. -/
def resNode1498 : ℕ := precomputed% 26775 0xf707e748a0ee75c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1498)
    (fun v ↦ residualKernel.profStage1 v 1498) 1498)

/-- At `β = 1498π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1498`. -/
theorem resNode1498_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1498)
      (fun v ↦ residualKernel.profStage1 v 1498) 1498 resNode1498 = true := by
  decide +kernel

/-- The packed pairings at the node `1499`. -/
def resNode1499 : ℕ := precomputed% 26775 0x0c3d5880da8d3f94
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1499)
    (fun v ↦ residualKernel.profStage1 v 1499) 1499)

/-- At `β = 1499π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1499`. -/
theorem resNode1499_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1499)
      (fun v ↦ residualKernel.profStage1 v 1499) 1499 resNode1499 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
