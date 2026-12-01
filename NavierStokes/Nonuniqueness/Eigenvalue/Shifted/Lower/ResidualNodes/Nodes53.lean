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
# The residual pairings of the lower family at the nodes 1590 to 1619

For every node `j` of this range, `nodeLit1590` to `nodeLit1619` store the packed pairings of the 25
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

/-- The packed pairings at the node `1590`. -/
def nodeLit1590 : ℕ := precomputed% 26775 0x73294fb75bcbd9be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1590)
    (fun v ↦ residualKernel.profStage1 v 1590) 1590)

/-- The check of the node `1590`. -/
theorem nodeLit1590_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1590)
      (fun v ↦ residualKernel.profStage1 v 1590) 1590 nodeLit1590 = true := by
  decide +kernel

/-- The packed pairings at the node `1591`. -/
def nodeLit1591 : ℕ := precomputed% 26775 0x8de15e43d19e786d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1591)
    (fun v ↦ residualKernel.profStage1 v 1591) 1591)

/-- The check of the node `1591`. -/
theorem nodeLit1591_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1591)
      (fun v ↦ residualKernel.profStage1 v 1591) 1591 nodeLit1591 = true := by
  decide +kernel

/-- The packed pairings at the node `1592`. -/
def nodeLit1592 : ℕ := precomputed% 26775 0x37cb5b34440d33f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1592)
    (fun v ↦ residualKernel.profStage1 v 1592) 1592)

/-- The check of the node `1592`. -/
theorem nodeLit1592_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1592)
      (fun v ↦ residualKernel.profStage1 v 1592) 1592 nodeLit1592 = true := by
  decide +kernel

/-- The packed pairings at the node `1593`. -/
def nodeLit1593 : ℕ := precomputed% 26775 0x54dca2b3b37ccad0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1593)
    (fun v ↦ residualKernel.profStage1 v 1593) 1593)

/-- The check of the node `1593`. -/
theorem nodeLit1593_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1593)
      (fun v ↦ residualKernel.profStage1 v 1593) 1593 nodeLit1593 = true := by
  decide +kernel

/-- The packed pairings at the node `1594`. -/
def nodeLit1594 : ℕ := precomputed% 26775 0xeae7e9bb72050c56
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1594)
    (fun v ↦ residualKernel.profStage1 v 1594) 1594)

/-- The check of the node `1594`. -/
theorem nodeLit1594_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1594)
      (fun v ↦ residualKernel.profStage1 v 1594) 1594 nodeLit1594 = true := by
  decide +kernel

/-- The packed pairings at the node `1595`. -/
def nodeLit1595 : ℕ := precomputed% 26775 0x69efa1bd4261cf7e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1595)
    (fun v ↦ residualKernel.profStage1 v 1595) 1595)

/-- The check of the node `1595`. -/
theorem nodeLit1595_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1595)
      (fun v ↦ residualKernel.profStage1 v 1595) 1595 nodeLit1595 = true := by
  decide +kernel

/-- The packed pairings at the node `1596`. -/
def nodeLit1596 : ℕ := precomputed% 26775 0x6d4a7ef64beb47cd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1596)
    (fun v ↦ residualKernel.profStage1 v 1596) 1596)

/-- The check of the node `1596`. -/
theorem nodeLit1596_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1596)
      (fun v ↦ residualKernel.profStage1 v 1596) 1596 nodeLit1596 = true := by
  decide +kernel

/-- The packed pairings at the node `1597`. -/
def nodeLit1597 : ℕ := precomputed% 26775 0xa8f4a3ef481be9c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1597)
    (fun v ↦ residualKernel.profStage1 v 1597) 1597)

/-- The check of the node `1597`. -/
theorem nodeLit1597_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1597)
      (fun v ↦ residualKernel.profStage1 v 1597) 1597 nodeLit1597 = true := by
  decide +kernel

/-- The packed pairings at the node `1598`. -/
def nodeLit1598 : ℕ := precomputed% 26775 0xe0c8ed20a96b707d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1598)
    (fun v ↦ residualKernel.profStage1 v 1598) 1598)

/-- The check of the node `1598`. -/
theorem nodeLit1598_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1598)
      (fun v ↦ residualKernel.profStage1 v 1598) 1598 nodeLit1598 = true := by
  decide +kernel

/-- The packed pairings at the node `1599`. -/
def nodeLit1599 : ℕ := precomputed% 26775 0xca8f0fd05ed25245
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1599)
    (fun v ↦ residualKernel.profStage1 v 1599) 1599)

/-- The check of the node `1599`. -/
theorem nodeLit1599_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1599)
      (fun v ↦ residualKernel.profStage1 v 1599) 1599 nodeLit1599 = true := by
  decide +kernel

/-- The packed pairings at the node `1600`. -/
def nodeLit1600 : ℕ := precomputed% 26775 0x94755494b9ce5c95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1600)
    (fun v ↦ residualKernel.profStage1 v 1600) 1600)

/-- The check of the node `1600`. -/
theorem nodeLit1600_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1600)
      (fun v ↦ residualKernel.profStage1 v 1600) 1600 nodeLit1600 = true := by
  decide +kernel

/-- The packed pairings at the node `1601`. -/
def nodeLit1601 : ℕ := precomputed% 26775 0x43112b91c347b532
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1601)
    (fun v ↦ residualKernel.profStage1 v 1601) 1601)

/-- The check of the node `1601`. -/
theorem nodeLit1601_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1601)
      (fun v ↦ residualKernel.profStage1 v 1601) 1601 nodeLit1601 = true := by
  decide +kernel

/-- The packed pairings at the node `1602`. -/
def nodeLit1602 : ℕ := precomputed% 26775 0x0df7481c27fadfe4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1602)
    (fun v ↦ residualKernel.profStage1 v 1602) 1602)

/-- The check of the node `1602`. -/
theorem nodeLit1602_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1602)
      (fun v ↦ residualKernel.profStage1 v 1602) 1602 nodeLit1602 = true := by
  decide +kernel

/-- The packed pairings at the node `1603`. -/
def nodeLit1603 : ℕ := precomputed% 26775 0x232d67509ee1e31f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1603)
    (fun v ↦ residualKernel.profStage1 v 1603) 1603)

/-- The check of the node `1603`. -/
theorem nodeLit1603_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1603)
      (fun v ↦ residualKernel.profStage1 v 1603) 1603 nodeLit1603 = true := by
  decide +kernel

/-- The packed pairings at the node `1604`. -/
def nodeLit1604 : ℕ := precomputed% 26775 0xe33115f5e8494557
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1604)
    (fun v ↦ residualKernel.profStage1 v 1604) 1604)

/-- The check of the node `1604`. -/
theorem nodeLit1604_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1604)
      (fun v ↦ residualKernel.profStage1 v 1604) 1604 nodeLit1604 = true := by
  decide +kernel

/-- The packed pairings at the node `1605`. -/
def nodeLit1605 : ℕ := precomputed% 26775 0xfff7b875fea8f844
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1605)
    (fun v ↦ residualKernel.profStage1 v 1605) 1605)

/-- The check of the node `1605`. -/
theorem nodeLit1605_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1605)
      (fun v ↦ residualKernel.profStage1 v 1605) 1605 nodeLit1605 = true := by
  decide +kernel

/-- The packed pairings at the node `1606`. -/
def nodeLit1606 : ℕ := precomputed% 26775 0xa96264f717ab1b71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1606)
    (fun v ↦ residualKernel.profStage1 v 1606) 1606)

/-- The check of the node `1606`. -/
theorem nodeLit1606_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1606)
      (fun v ↦ residualKernel.profStage1 v 1606) 1606 nodeLit1606 = true := by
  decide +kernel

/-- The packed pairings at the node `1607`. -/
def nodeLit1607 : ℕ := precomputed% 26775 0xf9de5a7ce2adefbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1607)
    (fun v ↦ residualKernel.profStage1 v 1607) 1607)

/-- The check of the node `1607`. -/
theorem nodeLit1607_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1607)
      (fun v ↦ residualKernel.profStage1 v 1607) 1607 nodeLit1607 = true := by
  decide +kernel

/-- The packed pairings at the node `1608`. -/
def nodeLit1608 : ℕ := precomputed% 26775 0xb5775aa169bd45c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1608)
    (fun v ↦ residualKernel.profStage1 v 1608) 1608)

/-- The check of the node `1608`. -/
theorem nodeLit1608_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1608)
      (fun v ↦ residualKernel.profStage1 v 1608) 1608 nodeLit1608 = true := by
  decide +kernel

/-- The packed pairings at the node `1609`. -/
def nodeLit1609 : ℕ := precomputed% 26775 0x6aea802970e2336d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1609)
    (fun v ↦ residualKernel.profStage1 v 1609) 1609)

/-- The check of the node `1609`. -/
theorem nodeLit1609_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1609)
      (fun v ↦ residualKernel.profStage1 v 1609) 1609 nodeLit1609 = true := by
  decide +kernel

/-- The packed pairings at the node `1610`. -/
def nodeLit1610 : ℕ := precomputed% 26775 0xf28d112a886fb393
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1610)
    (fun v ↦ residualKernel.profStage1 v 1610) 1610)

/-- The check of the node `1610`. -/
theorem nodeLit1610_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1610)
      (fun v ↦ residualKernel.profStage1 v 1610) 1610 nodeLit1610 = true := by
  decide +kernel

/-- The packed pairings at the node `1611`. -/
def nodeLit1611 : ℕ := precomputed% 26775 0x3fe10008da89300a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1611)
    (fun v ↦ residualKernel.profStage1 v 1611) 1611)

/-- The check of the node `1611`. -/
theorem nodeLit1611_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1611)
      (fun v ↦ residualKernel.profStage1 v 1611) 1611 nodeLit1611 = true := by
  decide +kernel

/-- The packed pairings at the node `1612`. -/
def nodeLit1612 : ℕ := precomputed% 26775 0xfce73ed5d52c8bdf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1612)
    (fun v ↦ residualKernel.profStage1 v 1612) 1612)

/-- The check of the node `1612`. -/
theorem nodeLit1612_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1612)
      (fun v ↦ residualKernel.profStage1 v 1612) 1612 nodeLit1612 = true := by
  decide +kernel

/-- The packed pairings at the node `1613`. -/
def nodeLit1613 : ℕ := precomputed% 26775 0xfa58831f9a19c46b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1613)
    (fun v ↦ residualKernel.profStage1 v 1613) 1613)

/-- The check of the node `1613`. -/
theorem nodeLit1613_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1613)
      (fun v ↦ residualKernel.profStage1 v 1613) 1613 nodeLit1613 = true := by
  decide +kernel

/-- The packed pairings at the node `1614`. -/
def nodeLit1614 : ℕ := precomputed% 26775 0xccb6faff33181d52
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1614)
    (fun v ↦ residualKernel.profStage1 v 1614) 1614)

/-- The check of the node `1614`. -/
theorem nodeLit1614_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1614)
      (fun v ↦ residualKernel.profStage1 v 1614) 1614 nodeLit1614 = true := by
  decide +kernel

/-- The packed pairings at the node `1615`. -/
def nodeLit1615 : ℕ := precomputed% 26775 0x48635de28b14e36b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1615)
    (fun v ↦ residualKernel.profStage1 v 1615) 1615)

/-- The check of the node `1615`. -/
theorem nodeLit1615_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1615)
      (fun v ↦ residualKernel.profStage1 v 1615) 1615 nodeLit1615 = true := by
  decide +kernel

/-- The packed pairings at the node `1616`. -/
def nodeLit1616 : ℕ := precomputed% 26775 0xe35a67bdd228ba33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1616)
    (fun v ↦ residualKernel.profStage1 v 1616) 1616)

/-- The check of the node `1616`. -/
theorem nodeLit1616_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1616)
      (fun v ↦ residualKernel.profStage1 v 1616) 1616 nodeLit1616 = true := by
  decide +kernel

/-- The packed pairings at the node `1617`. -/
def nodeLit1617 : ℕ := precomputed% 26775 0xba7acc993b85270c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1617)
    (fun v ↦ residualKernel.profStage1 v 1617) 1617)

/-- The check of the node `1617`. -/
theorem nodeLit1617_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1617)
      (fun v ↦ residualKernel.profStage1 v 1617) 1617 nodeLit1617 = true := by
  decide +kernel

/-- The packed pairings at the node `1618`. -/
def nodeLit1618 : ℕ := precomputed% 26775 0x00c0327a59dc7ac0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1618)
    (fun v ↦ residualKernel.profStage1 v 1618) 1618)

/-- The check of the node `1618`. -/
theorem nodeLit1618_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1618)
      (fun v ↦ residualKernel.profStage1 v 1618) 1618 nodeLit1618 = true := by
  decide +kernel

/-- The packed pairings at the node `1619`. -/
def nodeLit1619 : ℕ := precomputed% 26775 0x061849c512400953
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1619)
    (fun v ↦ residualKernel.profStage1 v 1619) 1619)

/-- The check of the node `1619`. -/
theorem nodeLit1619_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1619)
      (fun v ↦ residualKernel.profStage1 v 1619) 1619 nodeLit1619 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
