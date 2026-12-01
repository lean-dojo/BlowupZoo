/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 1650 to 1679

For every node `j` of this range, `nodeLit1650` to `nodeLit1679` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1650`. -/
def nodeLit1650 : ℕ := precomputed% 26775 0x5f59a03e0b45acd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1650)
    (fun v ↦ residualKernel.profStage1 v 1650) 1650)

/-- The check of the node `1650`. -/
theorem nodeLit1650_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1650)
      (fun v ↦ residualKernel.profStage1 v 1650) 1650 nodeLit1650 = true := by
  decide +kernel

/-- The packed pairings at the node `1651`. -/
def nodeLit1651 : ℕ := precomputed% 26775 0xded792a6fd87e027
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1651)
    (fun v ↦ residualKernel.profStage1 v 1651) 1651)

/-- The check of the node `1651`. -/
theorem nodeLit1651_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1651)
      (fun v ↦ residualKernel.profStage1 v 1651) 1651 nodeLit1651 = true := by
  decide +kernel

/-- The packed pairings at the node `1652`. -/
def nodeLit1652 : ℕ := precomputed% 26775 0x3514942776f991ca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1652)
    (fun v ↦ residualKernel.profStage1 v 1652) 1652)

/-- The check of the node `1652`. -/
theorem nodeLit1652_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1652)
      (fun v ↦ residualKernel.profStage1 v 1652) 1652 nodeLit1652 = true := by
  decide +kernel

/-- The packed pairings at the node `1653`. -/
def nodeLit1653 : ℕ := precomputed% 26775 0x1ee7f993b65f7651
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1653)
    (fun v ↦ residualKernel.profStage1 v 1653) 1653)

/-- The check of the node `1653`. -/
theorem nodeLit1653_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1653)
      (fun v ↦ residualKernel.profStage1 v 1653) 1653 nodeLit1653 = true := by
  decide +kernel

/-- The packed pairings at the node `1654`. -/
def nodeLit1654 : ℕ := precomputed% 26775 0xb6793a3316883079
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1654)
    (fun v ↦ residualKernel.profStage1 v 1654) 1654)

/-- The check of the node `1654`. -/
theorem nodeLit1654_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1654)
      (fun v ↦ residualKernel.profStage1 v 1654) 1654 nodeLit1654 = true := by
  decide +kernel

/-- The packed pairings at the node `1655`. -/
def nodeLit1655 : ℕ := precomputed% 26775 0xc3dc9936de2de67a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1655)
    (fun v ↦ residualKernel.profStage1 v 1655) 1655)

/-- The check of the node `1655`. -/
theorem nodeLit1655_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1655)
      (fun v ↦ residualKernel.profStage1 v 1655) 1655 nodeLit1655 = true := by
  decide +kernel

/-- The packed pairings at the node `1656`. -/
def nodeLit1656 : ℕ := precomputed% 26775 0xac25a85237e9a268
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1656)
    (fun v ↦ residualKernel.profStage1 v 1656) 1656)

/-- The check of the node `1656`. -/
theorem nodeLit1656_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1656)
      (fun v ↦ residualKernel.profStage1 v 1656) 1656 nodeLit1656 = true := by
  decide +kernel

/-- The packed pairings at the node `1657`. -/
def nodeLit1657 : ℕ := precomputed% 26775 0xa53bbb2c7271a716
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1657)
    (fun v ↦ residualKernel.profStage1 v 1657) 1657)

/-- The check of the node `1657`. -/
theorem nodeLit1657_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1657)
      (fun v ↦ residualKernel.profStage1 v 1657) 1657 nodeLit1657 = true := by
  decide +kernel

/-- The packed pairings at the node `1658`. -/
def nodeLit1658 : ℕ := precomputed% 26775 0x3c5614f631d125ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1658)
    (fun v ↦ residualKernel.profStage1 v 1658) 1658)

/-- The check of the node `1658`. -/
theorem nodeLit1658_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1658)
      (fun v ↦ residualKernel.profStage1 v 1658) 1658 nodeLit1658 = true := by
  decide +kernel

/-- The packed pairings at the node `1659`. -/
def nodeLit1659 : ℕ := precomputed% 26775 0xc949d4090566de6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1659)
    (fun v ↦ residualKernel.profStage1 v 1659) 1659)

/-- The check of the node `1659`. -/
theorem nodeLit1659_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1659)
      (fun v ↦ residualKernel.profStage1 v 1659) 1659 nodeLit1659 = true := by
  decide +kernel

/-- The packed pairings at the node `1660`. -/
def nodeLit1660 : ℕ := precomputed% 26775 0x6304f36248dc8633
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1660)
    (fun v ↦ residualKernel.profStage1 v 1660) 1660)

/-- The check of the node `1660`. -/
theorem nodeLit1660_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1660)
      (fun v ↦ residualKernel.profStage1 v 1660) 1660 nodeLit1660 = true := by
  decide +kernel

/-- The packed pairings at the node `1661`. -/
def nodeLit1661 : ℕ := precomputed% 26775 0x62a1757e90225252
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1661)
    (fun v ↦ residualKernel.profStage1 v 1661) 1661)

/-- The check of the node `1661`. -/
theorem nodeLit1661_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1661)
      (fun v ↦ residualKernel.profStage1 v 1661) 1661 nodeLit1661 = true := by
  decide +kernel

/-- The packed pairings at the node `1662`. -/
def nodeLit1662 : ℕ := precomputed% 26775 0xc252a69fbd3d294b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1662)
    (fun v ↦ residualKernel.profStage1 v 1662) 1662)

/-- The check of the node `1662`. -/
theorem nodeLit1662_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1662)
      (fun v ↦ residualKernel.profStage1 v 1662) 1662 nodeLit1662 = true := by
  decide +kernel

/-- The packed pairings at the node `1663`. -/
def nodeLit1663 : ℕ := precomputed% 26775 0x84825d7f7d5710d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1663)
    (fun v ↦ residualKernel.profStage1 v 1663) 1663)

/-- The check of the node `1663`. -/
theorem nodeLit1663_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1663)
      (fun v ↦ residualKernel.profStage1 v 1663) 1663 nodeLit1663 = true := by
  decide +kernel

/-- The packed pairings at the node `1664`. -/
def nodeLit1664 : ℕ := precomputed% 26775 0x7f331e5e692f2c39
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1664)
    (fun v ↦ residualKernel.profStage1 v 1664) 1664)

/-- The check of the node `1664`. -/
theorem nodeLit1664_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1664)
      (fun v ↦ residualKernel.profStage1 v 1664) 1664 nodeLit1664 = true := by
  decide +kernel

/-- The packed pairings at the node `1665`. -/
def nodeLit1665 : ℕ := precomputed% 26775 0xc48345749ed58216
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1665)
    (fun v ↦ residualKernel.profStage1 v 1665) 1665)

/-- The check of the node `1665`. -/
theorem nodeLit1665_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1665)
      (fun v ↦ residualKernel.profStage1 v 1665) 1665 nodeLit1665 = true := by
  decide +kernel

/-- The packed pairings at the node `1666`. -/
def nodeLit1666 : ℕ := precomputed% 26775 0x885a24238cc7937f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1666)
    (fun v ↦ residualKernel.profStage1 v 1666) 1666)

/-- The check of the node `1666`. -/
theorem nodeLit1666_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1666)
      (fun v ↦ residualKernel.profStage1 v 1666) 1666 nodeLit1666 = true := by
  decide +kernel

/-- The packed pairings at the node `1667`. -/
def nodeLit1667 : ℕ := precomputed% 26775 0xfcec6938734a5c7a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1667)
    (fun v ↦ residualKernel.profStage1 v 1667) 1667)

/-- The check of the node `1667`. -/
theorem nodeLit1667_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1667)
      (fun v ↦ residualKernel.profStage1 v 1667) 1667 nodeLit1667 = true := by
  decide +kernel

/-- The packed pairings at the node `1668`. -/
def nodeLit1668 : ℕ := precomputed% 26775 0x356c67babd94b4d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1668)
    (fun v ↦ residualKernel.profStage1 v 1668) 1668)

/-- The check of the node `1668`. -/
theorem nodeLit1668_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1668)
      (fun v ↦ residualKernel.profStage1 v 1668) 1668 nodeLit1668 = true := by
  decide +kernel

/-- The packed pairings at the node `1669`. -/
def nodeLit1669 : ℕ := precomputed% 26775 0x3722b5e42e16d650
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1669)
    (fun v ↦ residualKernel.profStage1 v 1669) 1669)

/-- The check of the node `1669`. -/
theorem nodeLit1669_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1669)
      (fun v ↦ residualKernel.profStage1 v 1669) 1669 nodeLit1669 = true := by
  decide +kernel

/-- The packed pairings at the node `1670`. -/
def nodeLit1670 : ℕ := precomputed% 26775 0x3d5c2a031f8ca2e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1670)
    (fun v ↦ residualKernel.profStage1 v 1670) 1670)

/-- The check of the node `1670`. -/
theorem nodeLit1670_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1670)
      (fun v ↦ residualKernel.profStage1 v 1670) 1670 nodeLit1670 = true := by
  decide +kernel

/-- The packed pairings at the node `1671`. -/
def nodeLit1671 : ℕ := precomputed% 26775 0x29e253db9906de24
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1671)
    (fun v ↦ residualKernel.profStage1 v 1671) 1671)

/-- The check of the node `1671`. -/
theorem nodeLit1671_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1671)
      (fun v ↦ residualKernel.profStage1 v 1671) 1671 nodeLit1671 = true := by
  decide +kernel

/-- The packed pairings at the node `1672`. -/
def nodeLit1672 : ℕ := precomputed% 26775 0xf8fb0e79df269513
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1672)
    (fun v ↦ residualKernel.profStage1 v 1672) 1672)

/-- The check of the node `1672`. -/
theorem nodeLit1672_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1672)
      (fun v ↦ residualKernel.profStage1 v 1672) 1672 nodeLit1672 = true := by
  decide +kernel

/-- The packed pairings at the node `1673`. -/
def nodeLit1673 : ℕ := precomputed% 26775 0xeec2f26ffde8e1ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1673)
    (fun v ↦ residualKernel.profStage1 v 1673) 1673)

/-- The check of the node `1673`. -/
theorem nodeLit1673_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1673)
      (fun v ↦ residualKernel.profStage1 v 1673) 1673 nodeLit1673 = true := by
  decide +kernel

/-- The packed pairings at the node `1674`. -/
def nodeLit1674 : ℕ := precomputed% 26775 0x1777c016b731ab29
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1674)
    (fun v ↦ residualKernel.profStage1 v 1674) 1674)

/-- The check of the node `1674`. -/
theorem nodeLit1674_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1674)
      (fun v ↦ residualKernel.profStage1 v 1674) 1674 nodeLit1674 = true := by
  decide +kernel

/-- The packed pairings at the node `1675`. -/
def nodeLit1675 : ℕ := precomputed% 26775 0x925b3dcc8509ce63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1675)
    (fun v ↦ residualKernel.profStage1 v 1675) 1675)

/-- The check of the node `1675`. -/
theorem nodeLit1675_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1675)
      (fun v ↦ residualKernel.profStage1 v 1675) 1675 nodeLit1675 = true := by
  decide +kernel

/-- The packed pairings at the node `1676`. -/
def nodeLit1676 : ℕ := precomputed% 26775 0x6b2408c14960c636
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1676)
    (fun v ↦ residualKernel.profStage1 v 1676) 1676)

/-- The check of the node `1676`. -/
theorem nodeLit1676_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1676)
      (fun v ↦ residualKernel.profStage1 v 1676) 1676 nodeLit1676 = true := by
  decide +kernel

/-- The packed pairings at the node `1677`. -/
def nodeLit1677 : ℕ := precomputed% 26775 0xbe4bb684474cf315
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1677)
    (fun v ↦ residualKernel.profStage1 v 1677) 1677)

/-- The check of the node `1677`. -/
theorem nodeLit1677_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1677)
      (fun v ↦ residualKernel.profStage1 v 1677) 1677 nodeLit1677 = true := by
  decide +kernel

/-- The packed pairings at the node `1678`. -/
def nodeLit1678 : ℕ := precomputed% 26775 0x45e91a90309b3ba7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1678)
    (fun v ↦ residualKernel.profStage1 v 1678) 1678)

/-- The check of the node `1678`. -/
theorem nodeLit1678_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1678)
      (fun v ↦ residualKernel.profStage1 v 1678) 1678 nodeLit1678 = true := by
  decide +kernel

/-- The packed pairings at the node `1679`. -/
def nodeLit1679 : ℕ := precomputed% 26775 0x1258fab0d8a25182
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1679)
    (fun v ↦ residualKernel.profStage1 v 1679) 1679)

/-- The check of the node `1679`. -/
theorem nodeLit1679_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1679)
      (fun v ↦ residualKernel.profStage1 v 1679) 1679 nodeLit1679 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
