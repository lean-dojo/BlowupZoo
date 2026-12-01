/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1650 to 1674

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1650`. -/
def evNode1650 : ℕ := precomputed% 2280 0x7b82e9f0c65e4bf2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1650)
    (fun v ↦ evenKernel.profStage1 v 1650) 1650)

/-- At `β = 1650π/3612`, the stored values `evNode1650` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1650_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1650)
      (fun v ↦ evenKernel.profStage1 v 1650) 1650 evNode1650 = true := by
  decide +kernel

/-- The packed values at the node `1651`. -/
def evNode1651 : ℕ := precomputed% 2280 0xd522adf6fb190d82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1651)
    (fun v ↦ evenKernel.profStage1 v 1651) 1651)

/-- At `β = 1651π/3612`, the stored values `evNode1651` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1651_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1651)
      (fun v ↦ evenKernel.profStage1 v 1651) 1651 evNode1651 = true := by
  decide +kernel

/-- The packed values at the node `1652`. -/
def evNode1652 : ℕ := precomputed% 2280 0x9419bb3d1a58f9bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1652)
    (fun v ↦ evenKernel.profStage1 v 1652) 1652)

/-- At `β = 1652π/3612`, the stored values `evNode1652` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1652_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1652)
      (fun v ↦ evenKernel.profStage1 v 1652) 1652 evNode1652 = true := by
  decide +kernel

/-- The packed values at the node `1653`. -/
def evNode1653 : ℕ := precomputed% 2280 0x22fedd8567705a96
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1653)
    (fun v ↦ evenKernel.profStage1 v 1653) 1653)

/-- At `β = 1653π/3612`, the stored values `evNode1653` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1653_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1653)
      (fun v ↦ evenKernel.profStage1 v 1653) 1653 evNode1653 = true := by
  decide +kernel

/-- The packed values at the node `1654`. -/
def evNode1654 : ℕ := precomputed% 2280 0x0806cab186ba1c57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1654)
    (fun v ↦ evenKernel.profStage1 v 1654) 1654)

/-- At `β = 1654π/3612`, the stored values `evNode1654` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1654_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1654)
      (fun v ↦ evenKernel.profStage1 v 1654) 1654 evNode1654 = true := by
  decide +kernel

/-- The packed values at the node `1655`. -/
def evNode1655 : ℕ := precomputed% 2280 0x518031ea189ce219
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1655)
    (fun v ↦ evenKernel.profStage1 v 1655) 1655)

/-- At `β = 1655π/3612`, the stored values `evNode1655` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1655_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1655)
      (fun v ↦ evenKernel.profStage1 v 1655) 1655 evNode1655 = true := by
  decide +kernel

/-- The packed values at the node `1656`. -/
def evNode1656 : ℕ := precomputed% 2280 0xb4e59a589625119a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1656)
    (fun v ↦ evenKernel.profStage1 v 1656) 1656)

/-- At `β = 1656π/3612`, the stored values `evNode1656` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1656_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1656)
      (fun v ↦ evenKernel.profStage1 v 1656) 1656 evNode1656 = true := by
  decide +kernel

/-- The packed values at the node `1657`. -/
def evNode1657 : ℕ := precomputed% 2280 0xd43b2356b53d273c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1657)
    (fun v ↦ evenKernel.profStage1 v 1657) 1657)

/-- At `β = 1657π/3612`, the stored values `evNode1657` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1657_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1657)
      (fun v ↦ evenKernel.profStage1 v 1657) 1657 evNode1657 = true := by
  decide +kernel

/-- The packed values at the node `1658`. -/
def evNode1658 : ℕ := precomputed% 2280 0x51b2c5bbafd4fba6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1658)
    (fun v ↦ evenKernel.profStage1 v 1658) 1658)

/-- At `β = 1658π/3612`, the stored values `evNode1658` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1658_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1658)
      (fun v ↦ evenKernel.profStage1 v 1658) 1658 evNode1658 = true := by
  decide +kernel

/-- The packed values at the node `1659`. -/
def evNode1659 : ℕ := precomputed% 2280 0x06ed6007bf74e4b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1659)
    (fun v ↦ evenKernel.profStage1 v 1659) 1659)

/-- At `β = 1659π/3612`, the stored values `evNode1659` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1659_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1659)
      (fun v ↦ evenKernel.profStage1 v 1659) 1659 evNode1659 = true := by
  decide +kernel

/-- The packed values at the node `1660`. -/
def evNode1660 : ℕ := precomputed% 2280 0xaf6e297d8410ac79
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1660)
    (fun v ↦ evenKernel.profStage1 v 1660) 1660)

/-- At `β = 1660π/3612`, the stored values `evNode1660` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1660_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1660)
      (fun v ↦ evenKernel.profStage1 v 1660) 1660 evNode1660 = true := by
  decide +kernel

/-- The packed values at the node `1661`. -/
def evNode1661 : ℕ := precomputed% 2280 0x866baaee868d6934
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1661)
    (fun v ↦ evenKernel.profStage1 v 1661) 1661)

/-- At `β = 1661π/3612`, the stored values `evNode1661` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1661_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1661)
      (fun v ↦ evenKernel.profStage1 v 1661) 1661 evNode1661 = true := by
  decide +kernel

/-- The packed values at the node `1662`. -/
def evNode1662 : ℕ := precomputed% 2280 0xe75aeea4c49099e7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1662)
    (fun v ↦ evenKernel.profStage1 v 1662) 1662)

/-- At `β = 1662π/3612`, the stored values `evNode1662` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1662_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1662)
      (fun v ↦ evenKernel.profStage1 v 1662) 1662 evNode1662 = true := by
  decide +kernel

/-- The packed values at the node `1663`. -/
def evNode1663 : ℕ := precomputed% 2280 0xa7d247ad52e667b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1663)
    (fun v ↦ evenKernel.profStage1 v 1663) 1663)

/-- At `β = 1663π/3612`, the stored values `evNode1663` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1663_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1663)
      (fun v ↦ evenKernel.profStage1 v 1663) 1663 evNode1663 = true := by
  decide +kernel

/-- The packed values at the node `1664`. -/
def evNode1664 : ℕ := precomputed% 2280 0xf7fc271a9a608715
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1664)
    (fun v ↦ evenKernel.profStage1 v 1664) 1664)

/-- At `β = 1664π/3612`, the stored values `evNode1664` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1664_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1664)
      (fun v ↦ evenKernel.profStage1 v 1664) 1664 evNode1664 = true := by
  decide +kernel

/-- The packed values at the node `1665`. -/
def evNode1665 : ℕ := precomputed% 2280 0x19df209be6a4600b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1665)
    (fun v ↦ evenKernel.profStage1 v 1665) 1665)

/-- At `β = 1665π/3612`, the stored values `evNode1665` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1665_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1665)
      (fun v ↦ evenKernel.profStage1 v 1665) 1665 evNode1665 = true := by
  decide +kernel

/-- The packed values at the node `1666`. -/
def evNode1666 : ℕ := precomputed% 2280 0xf0bf70b11c01e902
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1666)
    (fun v ↦ evenKernel.profStage1 v 1666) 1666)

/-- At `β = 1666π/3612`, the stored values `evNode1666` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1666_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1666)
      (fun v ↦ evenKernel.profStage1 v 1666) 1666 evNode1666 = true := by
  decide +kernel

/-- The packed values at the node `1667`. -/
def evNode1667 : ℕ := precomputed% 2280 0xbc5ebf91e2bca786
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1667)
    (fun v ↦ evenKernel.profStage1 v 1667) 1667)

/-- At `β = 1667π/3612`, the stored values `evNode1667` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1667_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1667)
      (fun v ↦ evenKernel.profStage1 v 1667) 1667 evNode1667 = true := by
  decide +kernel

/-- The packed values at the node `1668`. -/
def evNode1668 : ℕ := precomputed% 2280 0xf9e3b7e17dcf7f8a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1668)
    (fun v ↦ evenKernel.profStage1 v 1668) 1668)

/-- At `β = 1668π/3612`, the stored values `evNode1668` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1668_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1668)
      (fun v ↦ evenKernel.profStage1 v 1668) 1668 evNode1668 = true := by
  decide +kernel

/-- The packed values at the node `1669`. -/
def evNode1669 : ℕ := precomputed% 2280 0x5043e40db72d9d62
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1669)
    (fun v ↦ evenKernel.profStage1 v 1669) 1669)

/-- At `β = 1669π/3612`, the stored values `evNode1669` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1669_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1669)
      (fun v ↦ evenKernel.profStage1 v 1669) 1669 evNode1669 = true := by
  decide +kernel

/-- The packed values at the node `1670`. -/
def evNode1670 : ℕ := precomputed% 2280 0x083d3f7a83b632ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1670)
    (fun v ↦ evenKernel.profStage1 v 1670) 1670)

/-- At `β = 1670π/3612`, the stored values `evNode1670` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1670_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1670)
      (fun v ↦ evenKernel.profStage1 v 1670) 1670 evNode1670 = true := by
  decide +kernel

/-- The packed values at the node `1671`. -/
def evNode1671 : ℕ := precomputed% 2280 0x24029eb3eaaaff22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1671)
    (fun v ↦ evenKernel.profStage1 v 1671) 1671)

/-- At `β = 1671π/3612`, the stored values `evNode1671` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1671_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1671)
      (fun v ↦ evenKernel.profStage1 v 1671) 1671 evNode1671 = true := by
  decide +kernel

/-- The packed values at the node `1672`. -/
def evNode1672 : ℕ := precomputed% 2280 0x70762c6cb9b5ccd1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1672)
    (fun v ↦ evenKernel.profStage1 v 1672) 1672)

/-- At `β = 1672π/3612`, the stored values `evNode1672` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1672_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1672)
      (fun v ↦ evenKernel.profStage1 v 1672) 1672 evNode1672 = true := by
  decide +kernel

/-- The packed values at the node `1673`. -/
def evNode1673 : ℕ := precomputed% 2280 0x1e7b68727e43fc7e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1673)
    (fun v ↦ evenKernel.profStage1 v 1673) 1673)

/-- At `β = 1673π/3612`, the stored values `evNode1673` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1673_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1673)
      (fun v ↦ evenKernel.profStage1 v 1673) 1673 evNode1673 = true := by
  decide +kernel

/-- The packed values at the node `1674`. -/
def evNode1674 : ℕ := precomputed% 2280 0xe0f549337dd457e8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1674)
    (fun v ↦ evenKernel.profStage1 v 1674) 1674)

/-- At `β = 1674π/3612`, the stored values `evNode1674` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1674_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1674)
      (fun v ↦ evenKernel.profStage1 v 1674) 1674 evNode1674 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
