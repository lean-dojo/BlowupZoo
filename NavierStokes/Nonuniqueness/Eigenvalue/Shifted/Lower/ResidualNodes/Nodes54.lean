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
# The residual pairings of the lower family at the nodes 1620 to 1649

For every node `j` of this range, `nodeLit1620` to `nodeLit1649` store the packed pairings of the 25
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

/-- The packed pairings at the node `1620`. -/
def nodeLit1620 : ℕ := precomputed% 26775 0xcc8096cf134b3af5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1620)
    (fun v ↦ residualKernel.profStage1 v 1620) 1620)

/-- The check of the node `1620`. -/
theorem nodeLit1620_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1620)
      (fun v ↦ residualKernel.profStage1 v 1620) 1620 nodeLit1620 = true := by
  decide +kernel

/-- The packed pairings at the node `1621`. -/
def nodeLit1621 : ℕ := precomputed% 26775 0xe8868f527858f92f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1621)
    (fun v ↦ residualKernel.profStage1 v 1621) 1621)

/-- The check of the node `1621`. -/
theorem nodeLit1621_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1621)
      (fun v ↦ residualKernel.profStage1 v 1621) 1621 nodeLit1621 = true := by
  decide +kernel

/-- The packed pairings at the node `1622`. -/
def nodeLit1622 : ℕ := precomputed% 26775 0x7e4cd1e96cf6d0d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1622)
    (fun v ↦ residualKernel.profStage1 v 1622) 1622)

/-- The check of the node `1622`. -/
theorem nodeLit1622_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1622)
      (fun v ↦ residualKernel.profStage1 v 1622) 1622 nodeLit1622 = true := by
  decide +kernel

/-- The packed pairings at the node `1623`. -/
def nodeLit1623 : ℕ := precomputed% 26775 0x097fb7c13cc6183c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1623)
    (fun v ↦ residualKernel.profStage1 v 1623) 1623)

/-- The check of the node `1623`. -/
theorem nodeLit1623_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1623)
      (fun v ↦ residualKernel.profStage1 v 1623) 1623 nodeLit1623 = true := by
  decide +kernel

/-- The packed pairings at the node `1624`. -/
def nodeLit1624 : ℕ := precomputed% 26775 0x3bb662cfc52878e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1624)
    (fun v ↦ residualKernel.profStage1 v 1624) 1624)

/-- The check of the node `1624`. -/
theorem nodeLit1624_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1624)
      (fun v ↦ residualKernel.profStage1 v 1624) 1624 nodeLit1624 = true := by
  decide +kernel

/-- The packed pairings at the node `1625`. -/
def nodeLit1625 : ℕ := precomputed% 26775 0x316e8fa953f754eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1625)
    (fun v ↦ residualKernel.profStage1 v 1625) 1625)

/-- The check of the node `1625`. -/
theorem nodeLit1625_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1625)
      (fun v ↦ residualKernel.profStage1 v 1625) 1625 nodeLit1625 = true := by
  decide +kernel

/-- The packed pairings at the node `1626`. -/
def nodeLit1626 : ℕ := precomputed% 26775 0x652ec32badc91901
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1626)
    (fun v ↦ residualKernel.profStage1 v 1626) 1626)

/-- The check of the node `1626`. -/
theorem nodeLit1626_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1626)
      (fun v ↦ residualKernel.profStage1 v 1626) 1626 nodeLit1626 = true := by
  decide +kernel

/-- The packed pairings at the node `1627`. -/
def nodeLit1627 : ℕ := precomputed% 26775 0x5c32576ef80c9cbe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1627)
    (fun v ↦ residualKernel.profStage1 v 1627) 1627)

/-- The check of the node `1627`. -/
theorem nodeLit1627_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1627)
      (fun v ↦ residualKernel.profStage1 v 1627) 1627 nodeLit1627 = true := by
  decide +kernel

/-- The packed pairings at the node `1628`. -/
def nodeLit1628 : ℕ := precomputed% 26775 0x1682c93baf8db271
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1628)
    (fun v ↦ residualKernel.profStage1 v 1628) 1628)

/-- The check of the node `1628`. -/
theorem nodeLit1628_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1628)
      (fun v ↦ residualKernel.profStage1 v 1628) 1628 nodeLit1628 = true := by
  decide +kernel

/-- The packed pairings at the node `1629`. -/
def nodeLit1629 : ℕ := precomputed% 26775 0xa940567b48813119
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1629)
    (fun v ↦ residualKernel.profStage1 v 1629) 1629)

/-- The check of the node `1629`. -/
theorem nodeLit1629_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1629)
      (fun v ↦ residualKernel.profStage1 v 1629) 1629 nodeLit1629 = true := by
  decide +kernel

/-- The packed pairings at the node `1630`. -/
def nodeLit1630 : ℕ := precomputed% 26775 0x647533c60848a373
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1630)
    (fun v ↦ residualKernel.profStage1 v 1630) 1630)

/-- The check of the node `1630`. -/
theorem nodeLit1630_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1630)
      (fun v ↦ residualKernel.profStage1 v 1630) 1630 nodeLit1630 = true := by
  decide +kernel

/-- The packed pairings at the node `1631`. -/
def nodeLit1631 : ℕ := precomputed% 26775 0xffef05d21099d4c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1631)
    (fun v ↦ residualKernel.profStage1 v 1631) 1631)

/-- The check of the node `1631`. -/
theorem nodeLit1631_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1631)
      (fun v ↦ residualKernel.profStage1 v 1631) 1631 nodeLit1631 = true := by
  decide +kernel

/-- The packed pairings at the node `1632`. -/
def nodeLit1632 : ℕ := precomputed% 26775 0x8ddd54986a9034fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1632)
    (fun v ↦ residualKernel.profStage1 v 1632) 1632)

/-- The check of the node `1632`. -/
theorem nodeLit1632_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1632)
      (fun v ↦ residualKernel.profStage1 v 1632) 1632 nodeLit1632 = true := by
  decide +kernel

/-- The packed pairings at the node `1633`. -/
def nodeLit1633 : ℕ := precomputed% 26775 0xe649cadc86260fee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1633)
    (fun v ↦ residualKernel.profStage1 v 1633) 1633)

/-- The check of the node `1633`. -/
theorem nodeLit1633_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1633)
      (fun v ↦ residualKernel.profStage1 v 1633) 1633 nodeLit1633 = true := by
  decide +kernel

/-- The packed pairings at the node `1634`. -/
def nodeLit1634 : ℕ := precomputed% 26775 0x5ad7a9055ee2eebd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1634)
    (fun v ↦ residualKernel.profStage1 v 1634) 1634)

/-- The check of the node `1634`. -/
theorem nodeLit1634_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1634)
      (fun v ↦ residualKernel.profStage1 v 1634) 1634 nodeLit1634 = true := by
  decide +kernel

/-- The packed pairings at the node `1635`. -/
def nodeLit1635 : ℕ := precomputed% 26775 0x89278cf29ff7923e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1635)
    (fun v ↦ residualKernel.profStage1 v 1635) 1635)

/-- The check of the node `1635`. -/
theorem nodeLit1635_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1635)
      (fun v ↦ residualKernel.profStage1 v 1635) 1635 nodeLit1635 = true := by
  decide +kernel

/-- The packed pairings at the node `1636`. -/
def nodeLit1636 : ℕ := precomputed% 26775 0xa763b09af9ca664d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1636)
    (fun v ↦ residualKernel.profStage1 v 1636) 1636)

/-- The check of the node `1636`. -/
theorem nodeLit1636_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1636)
      (fun v ↦ residualKernel.profStage1 v 1636) 1636 nodeLit1636 = true := by
  decide +kernel

/-- The packed pairings at the node `1637`. -/
def nodeLit1637 : ℕ := precomputed% 26775 0x85dfea1048ea0457
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1637)
    (fun v ↦ residualKernel.profStage1 v 1637) 1637)

/-- The check of the node `1637`. -/
theorem nodeLit1637_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1637)
      (fun v ↦ residualKernel.profStage1 v 1637) 1637 nodeLit1637 = true := by
  decide +kernel

/-- The packed pairings at the node `1638`. -/
def nodeLit1638 : ℕ := precomputed% 26775 0x035d1530091ed668
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1638)
    (fun v ↦ residualKernel.profStage1 v 1638) 1638)

/-- The check of the node `1638`. -/
theorem nodeLit1638_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1638)
      (fun v ↦ residualKernel.profStage1 v 1638) 1638 nodeLit1638 = true := by
  decide +kernel

/-- The packed pairings at the node `1639`. -/
def nodeLit1639 : ℕ := precomputed% 26775 0xbe0b1e11a291dab2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1639)
    (fun v ↦ residualKernel.profStage1 v 1639) 1639)

/-- The check of the node `1639`. -/
theorem nodeLit1639_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1639)
      (fun v ↦ residualKernel.profStage1 v 1639) 1639 nodeLit1639 = true := by
  decide +kernel

/-- The packed pairings at the node `1640`. -/
def nodeLit1640 : ℕ := precomputed% 26775 0x56e8bc93710dd8c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1640)
    (fun v ↦ residualKernel.profStage1 v 1640) 1640)

/-- The check of the node `1640`. -/
theorem nodeLit1640_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1640)
      (fun v ↦ residualKernel.profStage1 v 1640) 1640 nodeLit1640 = true := by
  decide +kernel

/-- The packed pairings at the node `1641`. -/
def nodeLit1641 : ℕ := precomputed% 26775 0x56c5f0b22fb51fea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1641)
    (fun v ↦ residualKernel.profStage1 v 1641) 1641)

/-- The check of the node `1641`. -/
theorem nodeLit1641_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1641)
      (fun v ↦ residualKernel.profStage1 v 1641) 1641 nodeLit1641 = true := by
  decide +kernel

/-- The packed pairings at the node `1642`. -/
def nodeLit1642 : ℕ := precomputed% 26775 0x22c2faa38d9e9a35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1642)
    (fun v ↦ residualKernel.profStage1 v 1642) 1642)

/-- The check of the node `1642`. -/
theorem nodeLit1642_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1642)
      (fun v ↦ residualKernel.profStage1 v 1642) 1642 nodeLit1642 = true := by
  decide +kernel

/-- The packed pairings at the node `1643`. -/
def nodeLit1643 : ℕ := precomputed% 26775 0x0a082db941dd50c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1643)
    (fun v ↦ residualKernel.profStage1 v 1643) 1643)

/-- The check of the node `1643`. -/
theorem nodeLit1643_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1643)
      (fun v ↦ residualKernel.profStage1 v 1643) 1643 nodeLit1643 = true := by
  decide +kernel

/-- The packed pairings at the node `1644`. -/
def nodeLit1644 : ℕ := precomputed% 26775 0x89b8d222cc82dd0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1644)
    (fun v ↦ residualKernel.profStage1 v 1644) 1644)

/-- The check of the node `1644`. -/
theorem nodeLit1644_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1644)
      (fun v ↦ residualKernel.profStage1 v 1644) 1644 nodeLit1644 = true := by
  decide +kernel

/-- The packed pairings at the node `1645`. -/
def nodeLit1645 : ℕ := precomputed% 26775 0x677ce952c387b550
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1645)
    (fun v ↦ residualKernel.profStage1 v 1645) 1645)

/-- The check of the node `1645`. -/
theorem nodeLit1645_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1645)
      (fun v ↦ residualKernel.profStage1 v 1645) 1645 nodeLit1645 = true := by
  decide +kernel

/-- The packed pairings at the node `1646`. -/
def nodeLit1646 : ℕ := precomputed% 26775 0x6b1662255c9f75dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1646)
    (fun v ↦ residualKernel.profStage1 v 1646) 1646)

/-- The check of the node `1646`. -/
theorem nodeLit1646_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1646)
      (fun v ↦ residualKernel.profStage1 v 1646) 1646 nodeLit1646 = true := by
  decide +kernel

/-- The packed pairings at the node `1647`. -/
def nodeLit1647 : ℕ := precomputed% 26775 0x2f93775b6df74e7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1647)
    (fun v ↦ residualKernel.profStage1 v 1647) 1647)

/-- The check of the node `1647`. -/
theorem nodeLit1647_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1647)
      (fun v ↦ residualKernel.profStage1 v 1647) 1647 nodeLit1647 = true := by
  decide +kernel

/-- The packed pairings at the node `1648`. -/
def nodeLit1648 : ℕ := precomputed% 26775 0x19c30aec8f93ac3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1648)
    (fun v ↦ residualKernel.profStage1 v 1648) 1648)

/-- The check of the node `1648`. -/
theorem nodeLit1648_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1648)
      (fun v ↦ residualKernel.profStage1 v 1648) 1648 nodeLit1648 = true := by
  decide +kernel

/-- The packed pairings at the node `1649`. -/
def nodeLit1649 : ℕ := precomputed% 26775 0x7421c131b95d1fa7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1649)
    (fun v ↦ residualKernel.profStage1 v 1649) 1649)

/-- The check of the node `1649`. -/
theorem nodeLit1649_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1649)
      (fun v ↦ residualKernel.profStage1 v 1649) 1649 nodeLit1649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
