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
# The residual pairings at the nodes 1550 to 1574

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1550`. -/
def resNode1550 : ℕ := precomputed% 26775 0xd1253de9809f862e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1550)
    (fun v ↦ residualKernel.profStage1 v 1550) 1550)

/-- At `β = 1550π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1550`. -/
theorem resNode1550_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1550)
      (fun v ↦ residualKernel.profStage1 v 1550) 1550 resNode1550 = true := by
  decide +kernel

/-- The packed pairings at the node `1551`. -/
def resNode1551 : ℕ := precomputed% 26775 0xd075464163414126
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1551)
    (fun v ↦ residualKernel.profStage1 v 1551) 1551)

/-- At `β = 1551π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1551`. -/
theorem resNode1551_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1551)
      (fun v ↦ residualKernel.profStage1 v 1551) 1551 resNode1551 = true := by
  decide +kernel

/-- The packed pairings at the node `1552`. -/
def resNode1552 : ℕ := precomputed% 26775 0x3b0bf983aca50255
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1552)
    (fun v ↦ residualKernel.profStage1 v 1552) 1552)

/-- At `β = 1552π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1552`. -/
theorem resNode1552_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1552)
      (fun v ↦ residualKernel.profStage1 v 1552) 1552 resNode1552 = true := by
  decide +kernel

/-- The packed pairings at the node `1553`. -/
def resNode1553 : ℕ := precomputed% 26775 0x0d1c76d517631773
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1553)
    (fun v ↦ residualKernel.profStage1 v 1553) 1553)

/-- At `β = 1553π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1553`. -/
theorem resNode1553_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1553)
      (fun v ↦ residualKernel.profStage1 v 1553) 1553 resNode1553 = true := by
  decide +kernel

/-- The packed pairings at the node `1554`. -/
def resNode1554 : ℕ := precomputed% 26775 0x2b3bd524d0ff414d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1554)
    (fun v ↦ residualKernel.profStage1 v 1554) 1554)

/-- At `β = 1554π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1554`. -/
theorem resNode1554_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1554)
      (fun v ↦ residualKernel.profStage1 v 1554) 1554 resNode1554 = true := by
  decide +kernel

/-- The packed pairings at the node `1555`. -/
def resNode1555 : ℕ := precomputed% 26775 0xf68ab281af5ff8dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1555)
    (fun v ↦ residualKernel.profStage1 v 1555) 1555)

/-- At `β = 1555π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1555`. -/
theorem resNode1555_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1555)
      (fun v ↦ residualKernel.profStage1 v 1555) 1555 resNode1555 = true := by
  decide +kernel

/-- The packed pairings at the node `1556`. -/
def resNode1556 : ℕ := precomputed% 26775 0xd48c514980a8b4f0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1556)
    (fun v ↦ residualKernel.profStage1 v 1556) 1556)

/-- At `β = 1556π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1556`. -/
theorem resNode1556_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1556)
      (fun v ↦ residualKernel.profStage1 v 1556) 1556 resNode1556 = true := by
  decide +kernel

/-- The packed pairings at the node `1557`. -/
def resNode1557 : ℕ := precomputed% 26775 0xf144f98ac0c7b2f1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1557)
    (fun v ↦ residualKernel.profStage1 v 1557) 1557)

/-- At `β = 1557π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1557`. -/
theorem resNode1557_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1557)
      (fun v ↦ residualKernel.profStage1 v 1557) 1557 resNode1557 = true := by
  decide +kernel

/-- The packed pairings at the node `1558`. -/
def resNode1558 : ℕ := precomputed% 26775 0x9d72342a46d3f894
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1558)
    (fun v ↦ residualKernel.profStage1 v 1558) 1558)

/-- At `β = 1558π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1558`. -/
theorem resNode1558_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1558)
      (fun v ↦ residualKernel.profStage1 v 1558) 1558 resNode1558 = true := by
  decide +kernel

/-- The packed pairings at the node `1559`. -/
def resNode1559 : ℕ := precomputed% 26775 0xb4565c4ed2c0cea6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1559)
    (fun v ↦ residualKernel.profStage1 v 1559) 1559)

/-- At `β = 1559π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1559`. -/
theorem resNode1559_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1559)
      (fun v ↦ residualKernel.profStage1 v 1559) 1559 resNode1559 = true := by
  decide +kernel

/-- The packed pairings at the node `1560`. -/
def resNode1560 : ℕ := precomputed% 26775 0xaa77474484539dfe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1560)
    (fun v ↦ residualKernel.profStage1 v 1560) 1560)

/-- At `β = 1560π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1560`. -/
theorem resNode1560_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1560)
      (fun v ↦ residualKernel.profStage1 v 1560) 1560 resNode1560 = true := by
  decide +kernel

/-- The packed pairings at the node `1561`. -/
def resNode1561 : ℕ := precomputed% 26775 0x98ce86142cd8fa28
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1561)
    (fun v ↦ residualKernel.profStage1 v 1561) 1561)

/-- At `β = 1561π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1561`. -/
theorem resNode1561_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1561)
      (fun v ↦ residualKernel.profStage1 v 1561) 1561 resNode1561 = true := by
  decide +kernel

/-- The packed pairings at the node `1562`. -/
def resNode1562 : ℕ := precomputed% 26775 0x03e040ff6cd4bdc6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1562)
    (fun v ↦ residualKernel.profStage1 v 1562) 1562)

/-- At `β = 1562π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1562`. -/
theorem resNode1562_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1562)
      (fun v ↦ residualKernel.profStage1 v 1562) 1562 resNode1562 = true := by
  decide +kernel

/-- The packed pairings at the node `1563`. -/
def resNode1563 : ℕ := precomputed% 26775 0xfefd46f9f0bf9248
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1563)
    (fun v ↦ residualKernel.profStage1 v 1563) 1563)

/-- At `β = 1563π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1563`. -/
theorem resNode1563_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1563)
      (fun v ↦ residualKernel.profStage1 v 1563) 1563 resNode1563 = true := by
  decide +kernel

/-- The packed pairings at the node `1564`. -/
def resNode1564 : ℕ := precomputed% 26775 0x8eee80ca85536c3d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1564)
    (fun v ↦ residualKernel.profStage1 v 1564) 1564)

/-- At `β = 1564π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1564`. -/
theorem resNode1564_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1564)
      (fun v ↦ residualKernel.profStage1 v 1564) 1564 resNode1564 = true := by
  decide +kernel

/-- The packed pairings at the node `1565`. -/
def resNode1565 : ℕ := precomputed% 26775 0x21d1832570425ef1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1565)
    (fun v ↦ residualKernel.profStage1 v 1565) 1565)

/-- At `β = 1565π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1565`. -/
theorem resNode1565_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1565)
      (fun v ↦ residualKernel.profStage1 v 1565) 1565 resNode1565 = true := by
  decide +kernel

/-- The packed pairings at the node `1566`. -/
def resNode1566 : ℕ := precomputed% 26775 0x41431f1b11b7f071
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1566)
    (fun v ↦ residualKernel.profStage1 v 1566) 1566)

/-- At `β = 1566π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1566`. -/
theorem resNode1566_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1566)
      (fun v ↦ residualKernel.profStage1 v 1566) 1566 resNode1566 = true := by
  decide +kernel

/-- The packed pairings at the node `1567`. -/
def resNode1567 : ℕ := precomputed% 26775 0x8fac04912a5dfaae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1567)
    (fun v ↦ residualKernel.profStage1 v 1567) 1567)

/-- At `β = 1567π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1567`. -/
theorem resNode1567_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1567)
      (fun v ↦ residualKernel.profStage1 v 1567) 1567 resNode1567 = true := by
  decide +kernel

/-- The packed pairings at the node `1568`. -/
def resNode1568 : ℕ := precomputed% 26775 0x027d6640bc7df7ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1568)
    (fun v ↦ residualKernel.profStage1 v 1568) 1568)

/-- At `β = 1568π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1568`. -/
theorem resNode1568_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1568)
      (fun v ↦ residualKernel.profStage1 v 1568) 1568 resNode1568 = true := by
  decide +kernel

/-- The packed pairings at the node `1569`. -/
def resNode1569 : ℕ := precomputed% 26775 0xbae883e625375981
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1569)
    (fun v ↦ residualKernel.profStage1 v 1569) 1569)

/-- At `β = 1569π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1569`. -/
theorem resNode1569_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1569)
      (fun v ↦ residualKernel.profStage1 v 1569) 1569 resNode1569 = true := by
  decide +kernel

/-- The packed pairings at the node `1570`. -/
def resNode1570 : ℕ := precomputed% 26775 0xa9eebed0cfdaab82
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1570)
    (fun v ↦ residualKernel.profStage1 v 1570) 1570)

/-- At `β = 1570π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1570`. -/
theorem resNode1570_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1570)
      (fun v ↦ residualKernel.profStage1 v 1570) 1570 resNode1570 = true := by
  decide +kernel

/-- The packed pairings at the node `1571`. -/
def resNode1571 : ℕ := precomputed% 26775 0xbe32eb32b397103b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1571)
    (fun v ↦ residualKernel.profStage1 v 1571) 1571)

/-- At `β = 1571π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1571`. -/
theorem resNode1571_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1571)
      (fun v ↦ residualKernel.profStage1 v 1571) 1571 resNode1571 = true := by
  decide +kernel

/-- The packed pairings at the node `1572`. -/
def resNode1572 : ℕ := precomputed% 26775 0x1bd5c9d7f46c39f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1572)
    (fun v ↦ residualKernel.profStage1 v 1572) 1572)

/-- At `β = 1572π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1572`. -/
theorem resNode1572_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1572)
      (fun v ↦ residualKernel.profStage1 v 1572) 1572 resNode1572 = true := by
  decide +kernel

/-- The packed pairings at the node `1573`. -/
def resNode1573 : ℕ := precomputed% 26775 0xe821f3d71c6ab33f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1573)
    (fun v ↦ residualKernel.profStage1 v 1573) 1573)

/-- At `β = 1573π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1573`. -/
theorem resNode1573_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1573)
      (fun v ↦ residualKernel.profStage1 v 1573) 1573 resNode1573 = true := by
  decide +kernel

/-- The packed pairings at the node `1574`. -/
def resNode1574 : ℕ := precomputed% 26775 0xf60c7d9a6eb45411
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1574)
    (fun v ↦ residualKernel.profStage1 v 1574) 1574)

/-- At `β = 1574π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1574`. -/
theorem resNode1574_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1574)
      (fun v ↦ residualKernel.profStage1 v 1574) 1574 resNode1574 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
