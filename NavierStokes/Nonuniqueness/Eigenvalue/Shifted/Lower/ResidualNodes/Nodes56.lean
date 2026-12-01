/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the lower family at the nodes 1680 to 1709

For every node `j` of this range, `nodeLit1680` to `nodeLit1709` store the packed pairings of the 25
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

/-- The packed pairings at the node `1680`. -/
def nodeLit1680 : ℕ := precomputed% 26775 0xfaf480028a8f80b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1680)
    (fun v ↦ residualKernel.profStage1 v 1680) 1680)

/-- The check of the node `1680`. -/
theorem nodeLit1680_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1680)
      (fun v ↦ residualKernel.profStage1 v 1680) 1680 nodeLit1680 = true := by
  decide +kernel

/-- The packed pairings at the node `1681`. -/
def nodeLit1681 : ℕ := precomputed% 26775 0x2b94ffc1c0c786a6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1681)
    (fun v ↦ residualKernel.profStage1 v 1681) 1681)

/-- The check of the node `1681`. -/
theorem nodeLit1681_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1681)
      (fun v ↦ residualKernel.profStage1 v 1681) 1681 nodeLit1681 = true := by
  decide +kernel

/-- The packed pairings at the node `1682`. -/
def nodeLit1682 : ℕ := precomputed% 26775 0x61b20053136a5422
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1682)
    (fun v ↦ residualKernel.profStage1 v 1682) 1682)

/-- The check of the node `1682`. -/
theorem nodeLit1682_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1682)
      (fun v ↦ residualKernel.profStage1 v 1682) 1682 nodeLit1682 = true := by
  decide +kernel

/-- The packed pairings at the node `1683`. -/
def nodeLit1683 : ℕ := precomputed% 26775 0x2740a5ac3e450ab1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1683)
    (fun v ↦ residualKernel.profStage1 v 1683) 1683)

/-- The check of the node `1683`. -/
theorem nodeLit1683_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1683)
      (fun v ↦ residualKernel.profStage1 v 1683) 1683 nodeLit1683 = true := by
  decide +kernel

/-- The packed pairings at the node `1684`. -/
def nodeLit1684 : ℕ := precomputed% 26775 0xf7d519534185d809
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1684)
    (fun v ↦ residualKernel.profStage1 v 1684) 1684)

/-- The check of the node `1684`. -/
theorem nodeLit1684_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1684)
      (fun v ↦ residualKernel.profStage1 v 1684) 1684 nodeLit1684 = true := by
  decide +kernel

/-- The packed pairings at the node `1685`. -/
def nodeLit1685 : ℕ := precomputed% 26775 0x15fdee7e3334444c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1685)
    (fun v ↦ residualKernel.profStage1 v 1685) 1685)

/-- The check of the node `1685`. -/
theorem nodeLit1685_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1685)
      (fun v ↦ residualKernel.profStage1 v 1685) 1685 nodeLit1685 = true := by
  decide +kernel

/-- The packed pairings at the node `1686`. -/
def nodeLit1686 : ℕ := precomputed% 26775 0xd9e9a26722a7c9ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1686)
    (fun v ↦ residualKernel.profStage1 v 1686) 1686)

/-- The check of the node `1686`. -/
theorem nodeLit1686_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1686)
      (fun v ↦ residualKernel.profStage1 v 1686) 1686 nodeLit1686 = true := by
  decide +kernel

/-- The packed pairings at the node `1687`. -/
def nodeLit1687 : ℕ := precomputed% 26775 0x32079ff3156655ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1687)
    (fun v ↦ residualKernel.profStage1 v 1687) 1687)

/-- The check of the node `1687`. -/
theorem nodeLit1687_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1687)
      (fun v ↦ residualKernel.profStage1 v 1687) 1687 nodeLit1687 = true := by
  decide +kernel

/-- The packed pairings at the node `1688`. -/
def nodeLit1688 : ℕ := precomputed% 26775 0xd7d52a2b63e8ee14
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1688)
    (fun v ↦ residualKernel.profStage1 v 1688) 1688)

/-- The check of the node `1688`. -/
theorem nodeLit1688_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1688)
      (fun v ↦ residualKernel.profStage1 v 1688) 1688 nodeLit1688 = true := by
  decide +kernel

/-- The packed pairings at the node `1689`. -/
def nodeLit1689 : ℕ := precomputed% 26775 0x75574faa2699d89f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1689)
    (fun v ↦ residualKernel.profStage1 v 1689) 1689)

/-- The check of the node `1689`. -/
theorem nodeLit1689_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1689)
      (fun v ↦ residualKernel.profStage1 v 1689) 1689 nodeLit1689 = true := by
  decide +kernel

/-- The packed pairings at the node `1690`. -/
def nodeLit1690 : ℕ := precomputed% 26775 0xb55563d55473eae8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1690)
    (fun v ↦ residualKernel.profStage1 v 1690) 1690)

/-- The check of the node `1690`. -/
theorem nodeLit1690_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1690)
      (fun v ↦ residualKernel.profStage1 v 1690) 1690 nodeLit1690 = true := by
  decide +kernel

/-- The packed pairings at the node `1691`. -/
def nodeLit1691 : ℕ := precomputed% 26775 0x7450d7f30c5c9d94
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1691)
    (fun v ↦ residualKernel.profStage1 v 1691) 1691)

/-- The check of the node `1691`. -/
theorem nodeLit1691_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1691)
      (fun v ↦ residualKernel.profStage1 v 1691) 1691 nodeLit1691 = true := by
  decide +kernel

/-- The packed pairings at the node `1692`. -/
def nodeLit1692 : ℕ := precomputed% 26775 0x0c5d7c62b753428d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1692)
    (fun v ↦ residualKernel.profStage1 v 1692) 1692)

/-- The check of the node `1692`. -/
theorem nodeLit1692_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1692)
      (fun v ↦ residualKernel.profStage1 v 1692) 1692 nodeLit1692 = true := by
  decide +kernel

/-- The packed pairings at the node `1693`. -/
def nodeLit1693 : ℕ := precomputed% 26775 0x20b14d8b20ba43d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1693)
    (fun v ↦ residualKernel.profStage1 v 1693) 1693)

/-- The check of the node `1693`. -/
theorem nodeLit1693_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1693)
      (fun v ↦ residualKernel.profStage1 v 1693) 1693 nodeLit1693 = true := by
  decide +kernel

/-- The packed pairings at the node `1694`. -/
def nodeLit1694 : ℕ := precomputed% 26775 0xeb685388c74406f3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1694)
    (fun v ↦ residualKernel.profStage1 v 1694) 1694)

/-- The check of the node `1694`. -/
theorem nodeLit1694_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1694)
      (fun v ↦ residualKernel.profStage1 v 1694) 1694 nodeLit1694 = true := by
  decide +kernel

/-- The packed pairings at the node `1695`. -/
def nodeLit1695 : ℕ := precomputed% 26775 0x11d32cd52f643500
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1695)
    (fun v ↦ residualKernel.profStage1 v 1695) 1695)

/-- The check of the node `1695`. -/
theorem nodeLit1695_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1695)
      (fun v ↦ residualKernel.profStage1 v 1695) 1695 nodeLit1695 = true := by
  decide +kernel

/-- The packed pairings at the node `1696`. -/
def nodeLit1696 : ℕ := precomputed% 26775 0xec454688a285586c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1696)
    (fun v ↦ residualKernel.profStage1 v 1696) 1696)

/-- The check of the node `1696`. -/
theorem nodeLit1696_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1696)
      (fun v ↦ residualKernel.profStage1 v 1696) 1696 nodeLit1696 = true := by
  decide +kernel

/-- The packed pairings at the node `1697`. -/
def nodeLit1697 : ℕ := precomputed% 26775 0x40145d0772d08388
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1697)
    (fun v ↦ residualKernel.profStage1 v 1697) 1697)

/-- The check of the node `1697`. -/
theorem nodeLit1697_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1697)
      (fun v ↦ residualKernel.profStage1 v 1697) 1697 nodeLit1697 = true := by
  decide +kernel

/-- The packed pairings at the node `1698`. -/
def nodeLit1698 : ℕ := precomputed% 26775 0xa5ea919191ac40d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1698)
    (fun v ↦ residualKernel.profStage1 v 1698) 1698)

/-- The check of the node `1698`. -/
theorem nodeLit1698_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1698)
      (fun v ↦ residualKernel.profStage1 v 1698) 1698 nodeLit1698 = true := by
  decide +kernel

/-- The packed pairings at the node `1699`. -/
def nodeLit1699 : ℕ := precomputed% 26775 0xad7ad8d919c56f4b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1699)
    (fun v ↦ residualKernel.profStage1 v 1699) 1699)

/-- The check of the node `1699`. -/
theorem nodeLit1699_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1699)
      (fun v ↦ residualKernel.profStage1 v 1699) 1699 nodeLit1699 = true := by
  decide +kernel

/-- The packed pairings at the node `1700`. -/
def nodeLit1700 : ℕ := precomputed% 26775 0xb37083de93879470
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1700)
    (fun v ↦ residualKernel.profStage1 v 1700) 1700)

/-- The check of the node `1700`. -/
theorem nodeLit1700_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1700)
      (fun v ↦ residualKernel.profStage1 v 1700) 1700 nodeLit1700 = true := by
  decide +kernel

/-- The packed pairings at the node `1701`. -/
def nodeLit1701 : ℕ := precomputed% 26775 0xefafdc7c7d7c779d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1701)
    (fun v ↦ residualKernel.profStage1 v 1701) 1701)

/-- The check of the node `1701`. -/
theorem nodeLit1701_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1701)
      (fun v ↦ residualKernel.profStage1 v 1701) 1701 nodeLit1701 = true := by
  decide +kernel

/-- The packed pairings at the node `1702`. -/
def nodeLit1702 : ℕ := precomputed% 26775 0xfaaaa2d1b24f1a5c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1702)
    (fun v ↦ residualKernel.profStage1 v 1702) 1702)

/-- The check of the node `1702`. -/
theorem nodeLit1702_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1702)
      (fun v ↦ residualKernel.profStage1 v 1702) 1702 nodeLit1702 = true := by
  decide +kernel

/-- The packed pairings at the node `1703`. -/
def nodeLit1703 : ℕ := precomputed% 26775 0x5bd860ca745f1943
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1703)
    (fun v ↦ residualKernel.profStage1 v 1703) 1703)

/-- The check of the node `1703`. -/
theorem nodeLit1703_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1703)
      (fun v ↦ residualKernel.profStage1 v 1703) 1703 nodeLit1703 = true := by
  decide +kernel

/-- The packed pairings at the node `1704`. -/
def nodeLit1704 : ℕ := precomputed% 26775 0xd6c48c06e7304365
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1704)
    (fun v ↦ residualKernel.profStage1 v 1704) 1704)

/-- The check of the node `1704`. -/
theorem nodeLit1704_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1704)
      (fun v ↦ residualKernel.profStage1 v 1704) 1704 nodeLit1704 = true := by
  decide +kernel

/-- The packed pairings at the node `1705`. -/
def nodeLit1705 : ℕ := precomputed% 26775 0x518699b2f6994e07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1705)
    (fun v ↦ residualKernel.profStage1 v 1705) 1705)

/-- The check of the node `1705`. -/
theorem nodeLit1705_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1705)
      (fun v ↦ residualKernel.profStage1 v 1705) 1705 nodeLit1705 = true := by
  decide +kernel

/-- The packed pairings at the node `1706`. -/
def nodeLit1706 : ℕ := precomputed% 26775 0xf3a3497bbc4c86b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1706)
    (fun v ↦ residualKernel.profStage1 v 1706) 1706)

/-- The check of the node `1706`. -/
theorem nodeLit1706_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1706)
      (fun v ↦ residualKernel.profStage1 v 1706) 1706 nodeLit1706 = true := by
  decide +kernel

/-- The packed pairings at the node `1707`. -/
def nodeLit1707 : ℕ := precomputed% 26775 0x3f55793522d23f93
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1707)
    (fun v ↦ residualKernel.profStage1 v 1707) 1707)

/-- The check of the node `1707`. -/
theorem nodeLit1707_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1707)
      (fun v ↦ residualKernel.profStage1 v 1707) 1707 nodeLit1707 = true := by
  decide +kernel

/-- The packed pairings at the node `1708`. -/
def nodeLit1708 : ℕ := precomputed% 26775 0xa7f9b1e0bcf29969
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1708)
    (fun v ↦ residualKernel.profStage1 v 1708) 1708)

/-- The check of the node `1708`. -/
theorem nodeLit1708_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1708)
      (fun v ↦ residualKernel.profStage1 v 1708) 1708 nodeLit1708 = true := by
  decide +kernel

/-- The packed pairings at the node `1709`. -/
def nodeLit1709 : ℕ := precomputed% 26775 0xb1172334692a22ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1709)
    (fun v ↦ residualKernel.profStage1 v 1709) 1709)

/-- The check of the node `1709`. -/
theorem nodeLit1709_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1709)
      (fun v ↦ residualKernel.profStage1 v 1709) 1709 nodeLit1709 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
