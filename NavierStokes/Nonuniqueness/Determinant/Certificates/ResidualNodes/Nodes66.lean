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
# The residual pairings at the nodes 1650 to 1674

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1650`. -/
def resNode1650 : ℕ := precomputed% 26775 0x15287a8e916d17e1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1650)
    (fun v ↦ residualKernel.profStage1 v 1650) 1650)

/-- At `β = 1650π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1650`. -/
theorem resNode1650_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1650)
      (fun v ↦ residualKernel.profStage1 v 1650) 1650 resNode1650 = true := by
  decide +kernel

/-- The packed pairings at the node `1651`. -/
def resNode1651 : ℕ := precomputed% 26775 0x85116e4f572ba2bb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1651)
    (fun v ↦ residualKernel.profStage1 v 1651) 1651)

/-- At `β = 1651π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1651`. -/
theorem resNode1651_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1651)
      (fun v ↦ residualKernel.profStage1 v 1651) 1651 resNode1651 = true := by
  decide +kernel

/-- The packed pairings at the node `1652`. -/
def resNode1652 : ℕ := precomputed% 26775 0xad3b2df014282ad3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1652)
    (fun v ↦ residualKernel.profStage1 v 1652) 1652)

/-- At `β = 1652π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1652`. -/
theorem resNode1652_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1652)
      (fun v ↦ residualKernel.profStage1 v 1652) 1652 resNode1652 = true := by
  decide +kernel

/-- The packed pairings at the node `1653`. -/
def resNode1653 : ℕ := precomputed% 26775 0xd50456fb96c9f978
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1653)
    (fun v ↦ residualKernel.profStage1 v 1653) 1653)

/-- At `β = 1653π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1653`. -/
theorem resNode1653_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1653)
      (fun v ↦ residualKernel.profStage1 v 1653) 1653 resNode1653 = true := by
  decide +kernel

/-- The packed pairings at the node `1654`. -/
def resNode1654 : ℕ := precomputed% 26775 0xc25e4787b689160e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1654)
    (fun v ↦ residualKernel.profStage1 v 1654) 1654)

/-- At `β = 1654π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1654`. -/
theorem resNode1654_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1654)
      (fun v ↦ residualKernel.profStage1 v 1654) 1654 resNode1654 = true := by
  decide +kernel

/-- The packed pairings at the node `1655`. -/
def resNode1655 : ℕ := precomputed% 26775 0x2860fec62b063551
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1655)
    (fun v ↦ residualKernel.profStage1 v 1655) 1655)

/-- At `β = 1655π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1655`. -/
theorem resNode1655_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1655)
      (fun v ↦ residualKernel.profStage1 v 1655) 1655 resNode1655 = true := by
  decide +kernel

/-- The packed pairings at the node `1656`. -/
def resNode1656 : ℕ := precomputed% 26775 0x716c4ca34373f4fc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1656)
    (fun v ↦ residualKernel.profStage1 v 1656) 1656)

/-- At `β = 1656π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1656`. -/
theorem resNode1656_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1656)
      (fun v ↦ residualKernel.profStage1 v 1656) 1656 resNode1656 = true := by
  decide +kernel

/-- The packed pairings at the node `1657`. -/
def resNode1657 : ℕ := precomputed% 26775 0xc85da3a8380c329b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1657)
    (fun v ↦ residualKernel.profStage1 v 1657) 1657)

/-- At `β = 1657π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1657`. -/
theorem resNode1657_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1657)
      (fun v ↦ residualKernel.profStage1 v 1657) 1657 resNode1657 = true := by
  decide +kernel

/-- The packed pairings at the node `1658`. -/
def resNode1658 : ℕ := precomputed% 26775 0x7a0a856114594372
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1658)
    (fun v ↦ residualKernel.profStage1 v 1658) 1658)

/-- At `β = 1658π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1658`. -/
theorem resNode1658_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1658)
      (fun v ↦ residualKernel.profStage1 v 1658) 1658 resNode1658 = true := by
  decide +kernel

/-- The packed pairings at the node `1659`. -/
def resNode1659 : ℕ := precomputed% 26775 0xf6cb4cc85966b93e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1659)
    (fun v ↦ residualKernel.profStage1 v 1659) 1659)

/-- At `β = 1659π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1659`. -/
theorem resNode1659_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1659)
      (fun v ↦ residualKernel.profStage1 v 1659) 1659 resNode1659 = true := by
  decide +kernel

/-- The packed pairings at the node `1660`. -/
def resNode1660 : ℕ := precomputed% 26775 0x19fdfc9d3c090c1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1660)
    (fun v ↦ residualKernel.profStage1 v 1660) 1660)

/-- At `β = 1660π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1660`. -/
theorem resNode1660_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1660)
      (fun v ↦ residualKernel.profStage1 v 1660) 1660 resNode1660 = true := by
  decide +kernel

/-- The packed pairings at the node `1661`. -/
def resNode1661 : ℕ := precomputed% 26775 0x1a3ab1b508c5a5b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1661)
    (fun v ↦ residualKernel.profStage1 v 1661) 1661)

/-- At `β = 1661π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1661`. -/
theorem resNode1661_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1661)
      (fun v ↦ residualKernel.profStage1 v 1661) 1661 resNode1661 = true := by
  decide +kernel

/-- The packed pairings at the node `1662`. -/
def resNode1662 : ℕ := precomputed% 26775 0xcfeb52f12ad0c0f3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1662)
    (fun v ↦ residualKernel.profStage1 v 1662) 1662)

/-- At `β = 1662π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1662`. -/
theorem resNode1662_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1662)
      (fun v ↦ residualKernel.profStage1 v 1662) 1662 resNode1662 = true := by
  decide +kernel

/-- The packed pairings at the node `1663`. -/
def resNode1663 : ℕ := precomputed% 26775 0xe02dcf5e2a343875
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1663)
    (fun v ↦ residualKernel.profStage1 v 1663) 1663)

/-- At `β = 1663π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1663`. -/
theorem resNode1663_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1663)
      (fun v ↦ residualKernel.profStage1 v 1663) 1663 resNode1663 = true := by
  decide +kernel

/-- The packed pairings at the node `1664`. -/
def resNode1664 : ℕ := precomputed% 26775 0x3be2dd056fa0a934
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1664)
    (fun v ↦ residualKernel.profStage1 v 1664) 1664)

/-- At `β = 1664π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1664`. -/
theorem resNode1664_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1664)
      (fun v ↦ residualKernel.profStage1 v 1664) 1664 resNode1664 = true := by
  decide +kernel

/-- The packed pairings at the node `1665`. -/
def resNode1665 : ℕ := precomputed% 26775 0xa7c00d28029e9bd5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1665)
    (fun v ↦ residualKernel.profStage1 v 1665) 1665)

/-- At `β = 1665π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1665`. -/
theorem resNode1665_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1665)
      (fun v ↦ residualKernel.profStage1 v 1665) 1665 resNode1665 = true := by
  decide +kernel

/-- The packed pairings at the node `1666`. -/
def resNode1666 : ℕ := precomputed% 26775 0x4219c76edd12c3ed
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1666)
    (fun v ↦ residualKernel.profStage1 v 1666) 1666)

/-- At `β = 1666π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1666`. -/
theorem resNode1666_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1666)
      (fun v ↦ residualKernel.profStage1 v 1666) 1666 resNode1666 = true := by
  decide +kernel

/-- The packed pairings at the node `1667`. -/
def resNode1667 : ℕ := precomputed% 26775 0xb666d7a0c529720b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1667)
    (fun v ↦ residualKernel.profStage1 v 1667) 1667)

/-- At `β = 1667π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1667`. -/
theorem resNode1667_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1667)
      (fun v ↦ residualKernel.profStage1 v 1667) 1667 resNode1667 = true := by
  decide +kernel

/-- The packed pairings at the node `1668`. -/
def resNode1668 : ℕ := precomputed% 26775 0x6952cfa16e1c959a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1668)
    (fun v ↦ residualKernel.profStage1 v 1668) 1668)

/-- At `β = 1668π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1668`. -/
theorem resNode1668_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1668)
      (fun v ↦ residualKernel.profStage1 v 1668) 1668 resNode1668 = true := by
  decide +kernel

/-- The packed pairings at the node `1669`. -/
def resNode1669 : ℕ := precomputed% 26775 0xede7076e7b9275ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1669)
    (fun v ↦ residualKernel.profStage1 v 1669) 1669)

/-- At `β = 1669π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1669`. -/
theorem resNode1669_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1669)
      (fun v ↦ residualKernel.profStage1 v 1669) 1669 resNode1669 = true := by
  decide +kernel

/-- The packed pairings at the node `1670`. -/
def resNode1670 : ℕ := precomputed% 26775 0x6a884f27c29e5c35
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1670)
    (fun v ↦ residualKernel.profStage1 v 1670) 1670)

/-- At `β = 1670π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1670`. -/
theorem resNode1670_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1670)
      (fun v ↦ residualKernel.profStage1 v 1670) 1670 resNode1670 = true := by
  decide +kernel

/-- The packed pairings at the node `1671`. -/
def resNode1671 : ℕ := precomputed% 26775 0x950749939c3048ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1671)
    (fun v ↦ residualKernel.profStage1 v 1671) 1671)

/-- At `β = 1671π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1671`. -/
theorem resNode1671_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1671)
      (fun v ↦ residualKernel.profStage1 v 1671) 1671 resNode1671 = true := by
  decide +kernel

/-- The packed pairings at the node `1672`. -/
def resNode1672 : ℕ := precomputed% 26775 0x4991b0767687389c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1672)
    (fun v ↦ residualKernel.profStage1 v 1672) 1672)

/-- At `β = 1672π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1672`. -/
theorem resNode1672_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1672)
      (fun v ↦ residualKernel.profStage1 v 1672) 1672 resNode1672 = true := by
  decide +kernel

/-- The packed pairings at the node `1673`. -/
def resNode1673 : ℕ := precomputed% 26775 0xe179810a1cac60e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1673)
    (fun v ↦ residualKernel.profStage1 v 1673) 1673)

/-- At `β = 1673π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1673`. -/
theorem resNode1673_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1673)
      (fun v ↦ residualKernel.profStage1 v 1673) 1673 resNode1673 = true := by
  decide +kernel

/-- The packed pairings at the node `1674`. -/
def resNode1674 : ℕ := precomputed% 26775 0xa4f142a731794f60
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1674)
    (fun v ↦ residualKernel.profStage1 v 1674) 1674)

/-- At `β = 1674π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1674`. -/
theorem resNode1674_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1674)
      (fun v ↦ residualKernel.profStage1 v 1674) 1674 resNode1674 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
