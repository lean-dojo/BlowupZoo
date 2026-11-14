/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 1650 to 1664

For every node `j` of this range, `nodeLit1650` to `nodeLit1664` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1650`. -/
def nodeLit1650 : ℕ := precomputed% 26775 0x21b4a9a95b622d51
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1650)
    (fun v ↦ residualKernel.profStage1 v 1650) 1650)

/-- The check of the node `1650`. -/
theorem nodeLit1650_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1650)
      (fun v ↦ residualKernel.profStage1 v 1650) 1650 nodeLit1650 = true := by
  decide +kernel

/-- The packed pairings at the node `1651`. -/
def nodeLit1651 : ℕ := precomputed% 26775 0x5afae8c1a8c85937
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1651)
    (fun v ↦ residualKernel.profStage1 v 1651) 1651)

/-- The check of the node `1651`. -/
theorem nodeLit1651_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1651)
      (fun v ↦ residualKernel.profStage1 v 1651) 1651 nodeLit1651 = true := by
  decide +kernel

/-- The packed pairings at the node `1652`. -/
def nodeLit1652 : ℕ := precomputed% 26775 0x2c84b73acb88049c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1652)
    (fun v ↦ residualKernel.profStage1 v 1652) 1652)

/-- The check of the node `1652`. -/
theorem nodeLit1652_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1652)
      (fun v ↦ residualKernel.profStage1 v 1652) 1652 nodeLit1652 = true := by
  decide +kernel

/-- The packed pairings at the node `1653`. -/
def nodeLit1653 : ℕ := precomputed% 26775 0x8f91b592a5228bf0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1653)
    (fun v ↦ residualKernel.profStage1 v 1653) 1653)

/-- The check of the node `1653`. -/
theorem nodeLit1653_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1653)
      (fun v ↦ residualKernel.profStage1 v 1653) 1653 nodeLit1653 = true := by
  decide +kernel

/-- The packed pairings at the node `1654`. -/
def nodeLit1654 : ℕ := precomputed% 26775 0x4d07213bd700961f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1654)
    (fun v ↦ residualKernel.profStage1 v 1654) 1654)

/-- The check of the node `1654`. -/
theorem nodeLit1654_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1654)
      (fun v ↦ residualKernel.profStage1 v 1654) 1654 nodeLit1654 = true := by
  decide +kernel

/-- The packed pairings at the node `1655`. -/
def nodeLit1655 : ℕ := precomputed% 26775 0xed35056e681715dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1655)
    (fun v ↦ residualKernel.profStage1 v 1655) 1655)

/-- The check of the node `1655`. -/
theorem nodeLit1655_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1655)
      (fun v ↦ residualKernel.profStage1 v 1655) 1655 nodeLit1655 = true := by
  decide +kernel

/-- The packed pairings at the node `1656`. -/
def nodeLit1656 : ℕ := precomputed% 26775 0xf0bb215f51bd0381
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1656)
    (fun v ↦ residualKernel.profStage1 v 1656) 1656)

/-- The check of the node `1656`. -/
theorem nodeLit1656_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1656)
      (fun v ↦ residualKernel.profStage1 v 1656) 1656 nodeLit1656 = true := by
  decide +kernel

/-- The packed pairings at the node `1657`. -/
def nodeLit1657 : ℕ := precomputed% 26775 0xcfa26247a6cb68d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1657)
    (fun v ↦ residualKernel.profStage1 v 1657) 1657)

/-- The check of the node `1657`. -/
theorem nodeLit1657_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1657)
      (fun v ↦ residualKernel.profStage1 v 1657) 1657 nodeLit1657 = true := by
  decide +kernel

/-- The packed pairings at the node `1658`. -/
def nodeLit1658 : ℕ := precomputed% 26775 0xf886715e1b270cad
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1658)
    (fun v ↦ residualKernel.profStage1 v 1658) 1658)

/-- The check of the node `1658`. -/
theorem nodeLit1658_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1658)
      (fun v ↦ residualKernel.profStage1 v 1658) 1658 nodeLit1658 = true := by
  decide +kernel

/-- The packed pairings at the node `1659`. -/
def nodeLit1659 : ℕ := precomputed% 26775 0x1151c85a1ef4ed8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1659)
    (fun v ↦ residualKernel.profStage1 v 1659) 1659)

/-- The check of the node `1659`. -/
theorem nodeLit1659_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1659)
      (fun v ↦ residualKernel.profStage1 v 1659) 1659 nodeLit1659 = true := by
  decide +kernel

/-- The packed pairings at the node `1660`. -/
def nodeLit1660 : ℕ := precomputed% 26775 0x4600c5e23ad7ead9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1660)
    (fun v ↦ residualKernel.profStage1 v 1660) 1660)

/-- The check of the node `1660`. -/
theorem nodeLit1660_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1660)
      (fun v ↦ residualKernel.profStage1 v 1660) 1660 nodeLit1660 = true := by
  decide +kernel

/-- The packed pairings at the node `1661`. -/
def nodeLit1661 : ℕ := precomputed% 26775 0xdc14e3d03d37c534
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1661)
    (fun v ↦ residualKernel.profStage1 v 1661) 1661)

/-- The check of the node `1661`. -/
theorem nodeLit1661_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1661)
      (fun v ↦ residualKernel.profStage1 v 1661) 1661 nodeLit1661 = true := by
  decide +kernel

/-- The packed pairings at the node `1662`. -/
def nodeLit1662 : ℕ := precomputed% 26775 0xd33355e4901b1360
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1662)
    (fun v ↦ residualKernel.profStage1 v 1662) 1662)

/-- The check of the node `1662`. -/
theorem nodeLit1662_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1662)
      (fun v ↦ residualKernel.profStage1 v 1662) 1662 nodeLit1662 = true := by
  decide +kernel

/-- The packed pairings at the node `1663`. -/
def nodeLit1663 : ℕ := precomputed% 26775 0xececb0e96a003085
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1663)
    (fun v ↦ residualKernel.profStage1 v 1663) 1663)

/-- The check of the node `1663`. -/
theorem nodeLit1663_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1663)
      (fun v ↦ residualKernel.profStage1 v 1663) 1663 nodeLit1663 = true := by
  decide +kernel

/-- The packed pairings at the node `1664`. -/
def nodeLit1664 : ℕ := precomputed% 26775 0x446dce26ee6ab576
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1664)
    (fun v ↦ residualKernel.profStage1 v 1664) 1664)

/-- The check of the node `1664`. -/
theorem nodeLit1664_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1664)
      (fun v ↦ residualKernel.profStage1 v 1664) 1664 nodeLit1664 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
