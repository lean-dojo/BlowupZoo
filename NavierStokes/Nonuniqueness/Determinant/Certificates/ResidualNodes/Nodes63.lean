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
# The residual pairings at the nodes 1575 to 1599

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1575`. -/
def resNode1575 : ℕ := precomputed% 26775 0x0b121d25b140558c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1575)
    (fun v ↦ residualKernel.profStage1 v 1575) 1575)

/-- At `β = 1575π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1575`. -/
theorem resNode1575_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1575)
      (fun v ↦ residualKernel.profStage1 v 1575) 1575 resNode1575 = true := by
  decide +kernel

/-- The packed pairings at the node `1576`. -/
def resNode1576 : ℕ := precomputed% 26775 0xf5967dbc3169d49d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1576)
    (fun v ↦ residualKernel.profStage1 v 1576) 1576)

/-- At `β = 1576π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1576`. -/
theorem resNode1576_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1576)
      (fun v ↦ residualKernel.profStage1 v 1576) 1576 resNode1576 = true := by
  decide +kernel

/-- The packed pairings at the node `1577`. -/
def resNode1577 : ℕ := precomputed% 26775 0x03fc298e85141e67
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1577)
    (fun v ↦ residualKernel.profStage1 v 1577) 1577)

/-- At `β = 1577π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1577`. -/
theorem resNode1577_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1577)
      (fun v ↦ residualKernel.profStage1 v 1577) 1577 resNode1577 = true := by
  decide +kernel

/-- The packed pairings at the node `1578`. -/
def resNode1578 : ℕ := precomputed% 26775 0xb6d5b7d99a781051
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1578)
    (fun v ↦ residualKernel.profStage1 v 1578) 1578)

/-- At `β = 1578π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1578`. -/
theorem resNode1578_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1578)
      (fun v ↦ residualKernel.profStage1 v 1578) 1578 resNode1578 = true := by
  decide +kernel

/-- The packed pairings at the node `1579`. -/
def resNode1579 : ℕ := precomputed% 26775 0x2c58297ea40320de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1579)
    (fun v ↦ residualKernel.profStage1 v 1579) 1579)

/-- At `β = 1579π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1579`. -/
theorem resNode1579_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1579)
      (fun v ↦ residualKernel.profStage1 v 1579) 1579 resNode1579 = true := by
  decide +kernel

/-- The packed pairings at the node `1580`. -/
def resNode1580 : ℕ := precomputed% 26775 0x95efdd968d862a03
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1580)
    (fun v ↦ residualKernel.profStage1 v 1580) 1580)

/-- At `β = 1580π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1580`. -/
theorem resNode1580_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1580)
      (fun v ↦ residualKernel.profStage1 v 1580) 1580 resNode1580 = true := by
  decide +kernel

/-- The packed pairings at the node `1581`. -/
def resNode1581 : ℕ := precomputed% 26775 0x3edab80080d128d1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1581)
    (fun v ↦ residualKernel.profStage1 v 1581) 1581)

/-- At `β = 1581π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1581`. -/
theorem resNode1581_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1581)
      (fun v ↦ residualKernel.profStage1 v 1581) 1581 resNode1581 = true := by
  decide +kernel

/-- The packed pairings at the node `1582`. -/
def resNode1582 : ℕ := precomputed% 26775 0xb5dd300198b16697
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1582)
    (fun v ↦ residualKernel.profStage1 v 1582) 1582)

/-- At `β = 1582π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1582`. -/
theorem resNode1582_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1582)
      (fun v ↦ residualKernel.profStage1 v 1582) 1582 resNode1582 = true := by
  decide +kernel

/-- The packed pairings at the node `1583`. -/
def resNode1583 : ℕ := precomputed% 26775 0x3dab9175bce27908
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1583)
    (fun v ↦ residualKernel.profStage1 v 1583) 1583)

/-- At `β = 1583π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1583`. -/
theorem resNode1583_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1583)
      (fun v ↦ residualKernel.profStage1 v 1583) 1583 resNode1583 = true := by
  decide +kernel

/-- The packed pairings at the node `1584`. -/
def resNode1584 : ℕ := precomputed% 26775 0x28ef68df48a12a1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1584)
    (fun v ↦ residualKernel.profStage1 v 1584) 1584)

/-- At `β = 1584π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1584`. -/
theorem resNode1584_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1584)
      (fun v ↦ residualKernel.profStage1 v 1584) 1584 resNode1584 = true := by
  decide +kernel

/-- The packed pairings at the node `1585`. -/
def resNode1585 : ℕ := precomputed% 26775 0x12af6b660d12a161
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1585)
    (fun v ↦ residualKernel.profStage1 v 1585) 1585)

/-- At `β = 1585π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1585`. -/
theorem resNode1585_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1585)
      (fun v ↦ residualKernel.profStage1 v 1585) 1585 resNode1585 = true := by
  decide +kernel

/-- The packed pairings at the node `1586`. -/
def resNode1586 : ℕ := precomputed% 26775 0x102f57f4b1c14075
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1586)
    (fun v ↦ residualKernel.profStage1 v 1586) 1586)

/-- At `β = 1586π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1586`. -/
theorem resNode1586_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1586)
      (fun v ↦ residualKernel.profStage1 v 1586) 1586 resNode1586 = true := by
  decide +kernel

/-- The packed pairings at the node `1587`. -/
def resNode1587 : ℕ := precomputed% 26775 0xe84564271ec882c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1587)
    (fun v ↦ residualKernel.profStage1 v 1587) 1587)

/-- At `β = 1587π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1587`. -/
theorem resNode1587_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1587)
      (fun v ↦ residualKernel.profStage1 v 1587) 1587 resNode1587 = true := by
  decide +kernel

/-- The packed pairings at the node `1588`. -/
def resNode1588 : ℕ := precomputed% 26775 0x7863af116e02191f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1588)
    (fun v ↦ residualKernel.profStage1 v 1588) 1588)

/-- At `β = 1588π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1588`. -/
theorem resNode1588_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1588)
      (fun v ↦ residualKernel.profStage1 v 1588) 1588 resNode1588 = true := by
  decide +kernel

/-- The packed pairings at the node `1589`. -/
def resNode1589 : ℕ := precomputed% 26775 0x82e2a61fd6441fb5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1589)
    (fun v ↦ residualKernel.profStage1 v 1589) 1589)

/-- At `β = 1589π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1589`. -/
theorem resNode1589_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1589)
      (fun v ↦ residualKernel.profStage1 v 1589) 1589 resNode1589 = true := by
  decide +kernel

/-- The packed pairings at the node `1590`. -/
def resNode1590 : ℕ := precomputed% 26775 0x3abd430940561ac8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1590)
    (fun v ↦ residualKernel.profStage1 v 1590) 1590)

/-- At `β = 1590π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1590`. -/
theorem resNode1590_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1590)
      (fun v ↦ residualKernel.profStage1 v 1590) 1590 resNode1590 = true := by
  decide +kernel

/-- The packed pairings at the node `1591`. -/
def resNode1591 : ℕ := precomputed% 26775 0x8f9e123ccea24450
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1591)
    (fun v ↦ residualKernel.profStage1 v 1591) 1591)

/-- At `β = 1591π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1591`. -/
theorem resNode1591_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1591)
      (fun v ↦ residualKernel.profStage1 v 1591) 1591 resNode1591 = true := by
  decide +kernel

/-- The packed pairings at the node `1592`. -/
def resNode1592 : ℕ := precomputed% 26775 0xb360bb6856b42bd4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1592)
    (fun v ↦ residualKernel.profStage1 v 1592) 1592)

/-- At `β = 1592π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1592`. -/
theorem resNode1592_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1592)
      (fun v ↦ residualKernel.profStage1 v 1592) 1592 resNode1592 = true := by
  decide +kernel

/-- The packed pairings at the node `1593`. -/
def resNode1593 : ℕ := precomputed% 26775 0x9d9119c01debd2f8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1593)
    (fun v ↦ residualKernel.profStage1 v 1593) 1593)

/-- At `β = 1593π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1593`. -/
theorem resNode1593_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1593)
      (fun v ↦ residualKernel.profStage1 v 1593) 1593 resNode1593 = true := by
  decide +kernel

/-- The packed pairings at the node `1594`. -/
def resNode1594 : ℕ := precomputed% 26775 0x8817bd82a64a2d2f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1594)
    (fun v ↦ residualKernel.profStage1 v 1594) 1594)

/-- At `β = 1594π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1594`. -/
theorem resNode1594_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1594)
      (fun v ↦ residualKernel.profStage1 v 1594) 1594 resNode1594 = true := by
  decide +kernel

/-- The packed pairings at the node `1595`. -/
def resNode1595 : ℕ := precomputed% 26775 0xca1c1bbf1fcb2131
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1595)
    (fun v ↦ residualKernel.profStage1 v 1595) 1595)

/-- At `β = 1595π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1595`. -/
theorem resNode1595_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1595)
      (fun v ↦ residualKernel.profStage1 v 1595) 1595 resNode1595 = true := by
  decide +kernel

/-- The packed pairings at the node `1596`. -/
def resNode1596 : ℕ := precomputed% 26775 0x982977a592fa262c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1596)
    (fun v ↦ residualKernel.profStage1 v 1596) 1596)

/-- At `β = 1596π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1596`. -/
theorem resNode1596_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1596)
      (fun v ↦ residualKernel.profStage1 v 1596) 1596 resNode1596 = true := by
  decide +kernel

/-- The packed pairings at the node `1597`. -/
def resNode1597 : ℕ := precomputed% 26775 0x1acfb0eb95f28d7f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1597)
    (fun v ↦ residualKernel.profStage1 v 1597) 1597)

/-- At `β = 1597π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1597`. -/
theorem resNode1597_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1597)
      (fun v ↦ residualKernel.profStage1 v 1597) 1597 resNode1597 = true := by
  decide +kernel

/-- The packed pairings at the node `1598`. -/
def resNode1598 : ℕ := precomputed% 26775 0xebeaf4613c7a2a13
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1598)
    (fun v ↦ residualKernel.profStage1 v 1598) 1598)

/-- At `β = 1598π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1598`. -/
theorem resNode1598_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1598)
      (fun v ↦ residualKernel.profStage1 v 1598) 1598 resNode1598 = true := by
  decide +kernel

/-- The packed pairings at the node `1599`. -/
def resNode1599 : ℕ := precomputed% 26775 0x0cdbe43bc15b4c1d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1599)
    (fun v ↦ residualKernel.profStage1 v 1599) 1599)

/-- At `β = 1599π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1599`. -/
theorem resNode1599_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1599)
      (fun v ↦ residualKernel.profStage1 v 1599) 1599 resNode1599 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
