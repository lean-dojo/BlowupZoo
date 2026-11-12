/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the upper family at the nodes 1740 to 1754

For every node `j` of this range, `nodeLit1740` to `nodeLit1754` store the packed pairings of the 25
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

/-- The packed pairings at the node `1740`. -/
def nodeLit1740 : ℕ := precomputed% 26775 0x8fbb6127f5e79d2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1740)
    (fun v ↦ residualKernel.profStage1 v 1740) 1740)

/-- The check of the node `1740`. -/
theorem nodeLit1740_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1740)
      (fun v ↦ residualKernel.profStage1 v 1740) 1740 nodeLit1740 = true := by
  decide +kernel

/-- The packed pairings at the node `1741`. -/
def nodeLit1741 : ℕ := precomputed% 26775 0xbdc7ac4ddf88d4e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1741)
    (fun v ↦ residualKernel.profStage1 v 1741) 1741)

/-- The check of the node `1741`. -/
theorem nodeLit1741_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1741)
      (fun v ↦ residualKernel.profStage1 v 1741) 1741 nodeLit1741 = true := by
  decide +kernel

/-- The packed pairings at the node `1742`. -/
def nodeLit1742 : ℕ := precomputed% 26775 0x9a521963f474946b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1742)
    (fun v ↦ residualKernel.profStage1 v 1742) 1742)

/-- The check of the node `1742`. -/
theorem nodeLit1742_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1742)
      (fun v ↦ residualKernel.profStage1 v 1742) 1742 nodeLit1742 = true := by
  decide +kernel

/-- The packed pairings at the node `1743`. -/
def nodeLit1743 : ℕ := precomputed% 26775 0x0c8b7f5f3bcd7447
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1743)
    (fun v ↦ residualKernel.profStage1 v 1743) 1743)

/-- The check of the node `1743`. -/
theorem nodeLit1743_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1743)
      (fun v ↦ residualKernel.profStage1 v 1743) 1743 nodeLit1743 = true := by
  decide +kernel

/-- The packed pairings at the node `1744`. -/
def nodeLit1744 : ℕ := precomputed% 26775 0x0ae561cf76e8a7ad
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1744)
    (fun v ↦ residualKernel.profStage1 v 1744) 1744)

/-- The check of the node `1744`. -/
theorem nodeLit1744_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1744)
      (fun v ↦ residualKernel.profStage1 v 1744) 1744 nodeLit1744 = true := by
  decide +kernel

/-- The packed pairings at the node `1745`. -/
def nodeLit1745 : ℕ := precomputed% 26775 0xd08db55cba15cefe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1745)
    (fun v ↦ residualKernel.profStage1 v 1745) 1745)

/-- The check of the node `1745`. -/
theorem nodeLit1745_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1745)
      (fun v ↦ residualKernel.profStage1 v 1745) 1745 nodeLit1745 = true := by
  decide +kernel

/-- The packed pairings at the node `1746`. -/
def nodeLit1746 : ℕ := precomputed% 26775 0xa61f813789711a9d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1746)
    (fun v ↦ residualKernel.profStage1 v 1746) 1746)

/-- The check of the node `1746`. -/
theorem nodeLit1746_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1746)
      (fun v ↦ residualKernel.profStage1 v 1746) 1746 nodeLit1746 = true := by
  decide +kernel

/-- The packed pairings at the node `1747`. -/
def nodeLit1747 : ℕ := precomputed% 26775 0x92ce9a14387032d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1747)
    (fun v ↦ residualKernel.profStage1 v 1747) 1747)

/-- The check of the node `1747`. -/
theorem nodeLit1747_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1747)
      (fun v ↦ residualKernel.profStage1 v 1747) 1747 nodeLit1747 = true := by
  decide +kernel

/-- The packed pairings at the node `1748`. -/
def nodeLit1748 : ℕ := precomputed% 26775 0x03a5a7b60fc60588
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1748)
    (fun v ↦ residualKernel.profStage1 v 1748) 1748)

/-- The check of the node `1748`. -/
theorem nodeLit1748_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1748)
      (fun v ↦ residualKernel.profStage1 v 1748) 1748 nodeLit1748 = true := by
  decide +kernel

/-- The packed pairings at the node `1749`. -/
def nodeLit1749 : ℕ := precomputed% 26775 0x4fe1b1a5e644348e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1749)
    (fun v ↦ residualKernel.profStage1 v 1749) 1749)

/-- The check of the node `1749`. -/
theorem nodeLit1749_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1749)
      (fun v ↦ residualKernel.profStage1 v 1749) 1749 nodeLit1749 = true := by
  decide +kernel

/-- The packed pairings at the node `1750`. -/
def nodeLit1750 : ℕ := precomputed% 26775 0x52e2036b20470793
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1750)
    (fun v ↦ residualKernel.profStage1 v 1750) 1750)

/-- The check of the node `1750`. -/
theorem nodeLit1750_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1750)
      (fun v ↦ residualKernel.profStage1 v 1750) 1750 nodeLit1750 = true := by
  decide +kernel

/-- The packed pairings at the node `1751`. -/
def nodeLit1751 : ℕ := precomputed% 26775 0xdd6aedcbc30223d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1751)
    (fun v ↦ residualKernel.profStage1 v 1751) 1751)

/-- The check of the node `1751`. -/
theorem nodeLit1751_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1751)
      (fun v ↦ residualKernel.profStage1 v 1751) 1751 nodeLit1751 = true := by
  decide +kernel

/-- The packed pairings at the node `1752`. -/
def nodeLit1752 : ℕ := precomputed% 26775 0x8a0554e6a4add4b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1752)
    (fun v ↦ residualKernel.profStage1 v 1752) 1752)

/-- The check of the node `1752`. -/
theorem nodeLit1752_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1752)
      (fun v ↦ residualKernel.profStage1 v 1752) 1752 nodeLit1752 = true := by
  decide +kernel

/-- The packed pairings at the node `1753`. -/
def nodeLit1753 : ℕ := precomputed% 26775 0xf1a6738212d308ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1753)
    (fun v ↦ residualKernel.profStage1 v 1753) 1753)

/-- The check of the node `1753`. -/
theorem nodeLit1753_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1753)
      (fun v ↦ residualKernel.profStage1 v 1753) 1753 nodeLit1753 = true := by
  decide +kernel

/-- The packed pairings at the node `1754`. -/
def nodeLit1754 : ℕ := precomputed% 26775 0xb3ea4b2ed1c51451
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1754)
    (fun v ↦ residualKernel.profStage1 v 1754) 1754)

/-- The check of the node `1754`. -/
theorem nodeLit1754_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1754)
      (fun v ↦ residualKernel.profStage1 v 1754) 1754 nodeLit1754 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
