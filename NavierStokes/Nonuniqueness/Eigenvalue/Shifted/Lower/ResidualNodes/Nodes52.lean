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
# The residual pairings of the lower family at the nodes 1560 to 1589

For every node `j` of this range, `nodeLit1560` to `nodeLit1589` store the packed pairings of the 25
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

/-- The packed pairings at the node `1560`. -/
def nodeLit1560 : ℕ := precomputed% 26775 0x5ac4918267f7758c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1560)
    (fun v ↦ residualKernel.profStage1 v 1560) 1560)

/-- The check of the node `1560`. -/
theorem nodeLit1560_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1560)
      (fun v ↦ residualKernel.profStage1 v 1560) 1560 nodeLit1560 = true := by
  decide +kernel

/-- The packed pairings at the node `1561`. -/
def nodeLit1561 : ℕ := precomputed% 26775 0xab8e2fca877b2029
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1561)
    (fun v ↦ residualKernel.profStage1 v 1561) 1561)

/-- The check of the node `1561`. -/
theorem nodeLit1561_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1561)
      (fun v ↦ residualKernel.profStage1 v 1561) 1561 nodeLit1561 = true := by
  decide +kernel

/-- The packed pairings at the node `1562`. -/
def nodeLit1562 : ℕ := precomputed% 26775 0xa315efef0e99d40d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1562)
    (fun v ↦ residualKernel.profStage1 v 1562) 1562)

/-- The check of the node `1562`. -/
theorem nodeLit1562_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1562)
      (fun v ↦ residualKernel.profStage1 v 1562) 1562 nodeLit1562 = true := by
  decide +kernel

/-- The packed pairings at the node `1563`. -/
def nodeLit1563 : ℕ := precomputed% 26775 0x1330909ad0324c8a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1563)
    (fun v ↦ residualKernel.profStage1 v 1563) 1563)

/-- The check of the node `1563`. -/
theorem nodeLit1563_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1563)
      (fun v ↦ residualKernel.profStage1 v 1563) 1563 nodeLit1563 = true := by
  decide +kernel

/-- The packed pairings at the node `1564`. -/
def nodeLit1564 : ℕ := precomputed% 26775 0x5481735c5aa8efa8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1564)
    (fun v ↦ residualKernel.profStage1 v 1564) 1564)

/-- The check of the node `1564`. -/
theorem nodeLit1564_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1564)
      (fun v ↦ residualKernel.profStage1 v 1564) 1564 nodeLit1564 = true := by
  decide +kernel

/-- The packed pairings at the node `1565`. -/
def nodeLit1565 : ℕ := precomputed% 26775 0x551ce2d0b558c86e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1565)
    (fun v ↦ residualKernel.profStage1 v 1565) 1565)

/-- The check of the node `1565`. -/
theorem nodeLit1565_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1565)
      (fun v ↦ residualKernel.profStage1 v 1565) 1565 nodeLit1565 = true := by
  decide +kernel

/-- The packed pairings at the node `1566`. -/
def nodeLit1566 : ℕ := precomputed% 26775 0xe2ef494f6c90fff4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1566)
    (fun v ↦ residualKernel.profStage1 v 1566) 1566)

/-- The check of the node `1566`. -/
theorem nodeLit1566_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1566)
      (fun v ↦ residualKernel.profStage1 v 1566) 1566 nodeLit1566 = true := by
  decide +kernel

/-- The packed pairings at the node `1567`. -/
def nodeLit1567 : ℕ := precomputed% 26775 0x960a985d44e1f24b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1567)
    (fun v ↦ residualKernel.profStage1 v 1567) 1567)

/-- The check of the node `1567`. -/
theorem nodeLit1567_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1567)
      (fun v ↦ residualKernel.profStage1 v 1567) 1567 nodeLit1567 = true := by
  decide +kernel

/-- The packed pairings at the node `1568`. -/
def nodeLit1568 : ℕ := precomputed% 26775 0x39fddf8da927cf2b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1568)
    (fun v ↦ residualKernel.profStage1 v 1568) 1568)

/-- The check of the node `1568`. -/
theorem nodeLit1568_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1568)
      (fun v ↦ residualKernel.profStage1 v 1568) 1568 nodeLit1568 = true := by
  decide +kernel

/-- The packed pairings at the node `1569`. -/
def nodeLit1569 : ℕ := precomputed% 26775 0x89f8fc922b69acb9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1569)
    (fun v ↦ residualKernel.profStage1 v 1569) 1569)

/-- The check of the node `1569`. -/
theorem nodeLit1569_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1569)
      (fun v ↦ residualKernel.profStage1 v 1569) 1569 nodeLit1569 = true := by
  decide +kernel

/-- The packed pairings at the node `1570`. -/
def nodeLit1570 : ℕ := precomputed% 26775 0x96f3059eeedb0522
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1570)
    (fun v ↦ residualKernel.profStage1 v 1570) 1570)

/-- The check of the node `1570`. -/
theorem nodeLit1570_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1570)
      (fun v ↦ residualKernel.profStage1 v 1570) 1570 nodeLit1570 = true := by
  decide +kernel

/-- The packed pairings at the node `1571`. -/
def nodeLit1571 : ℕ := precomputed% 26775 0xd3d71526cecb02d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1571)
    (fun v ↦ residualKernel.profStage1 v 1571) 1571)

/-- The check of the node `1571`. -/
theorem nodeLit1571_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1571)
      (fun v ↦ residualKernel.profStage1 v 1571) 1571 nodeLit1571 = true := by
  decide +kernel

/-- The packed pairings at the node `1572`. -/
def nodeLit1572 : ℕ := precomputed% 26775 0xfbff654a7fa03a9b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1572)
    (fun v ↦ residualKernel.profStage1 v 1572) 1572)

/-- The check of the node `1572`. -/
theorem nodeLit1572_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1572)
      (fun v ↦ residualKernel.profStage1 v 1572) 1572 nodeLit1572 = true := by
  decide +kernel

/-- The packed pairings at the node `1573`. -/
def nodeLit1573 : ℕ := precomputed% 26775 0xc24d88fc857da00e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1573)
    (fun v ↦ residualKernel.profStage1 v 1573) 1573)

/-- The check of the node `1573`. -/
theorem nodeLit1573_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1573)
      (fun v ↦ residualKernel.profStage1 v 1573) 1573 nodeLit1573 = true := by
  decide +kernel

/-- The packed pairings at the node `1574`. -/
def nodeLit1574 : ℕ := precomputed% 26775 0xa80545e4a82d446f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1574)
    (fun v ↦ residualKernel.profStage1 v 1574) 1574)

/-- The check of the node `1574`. -/
theorem nodeLit1574_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1574)
      (fun v ↦ residualKernel.profStage1 v 1574) 1574 nodeLit1574 = true := by
  decide +kernel

/-- The packed pairings at the node `1575`. -/
def nodeLit1575 : ℕ := precomputed% 26775 0x939d26579c0569d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1575)
    (fun v ↦ residualKernel.profStage1 v 1575) 1575)

/-- The check of the node `1575`. -/
theorem nodeLit1575_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1575)
      (fun v ↦ residualKernel.profStage1 v 1575) 1575 nodeLit1575 = true := by
  decide +kernel

/-- The packed pairings at the node `1576`. -/
def nodeLit1576 : ℕ := precomputed% 26775 0x4403172e0679b830
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1576)
    (fun v ↦ residualKernel.profStage1 v 1576) 1576)

/-- The check of the node `1576`. -/
theorem nodeLit1576_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1576)
      (fun v ↦ residualKernel.profStage1 v 1576) 1576 nodeLit1576 = true := by
  decide +kernel

/-- The packed pairings at the node `1577`. -/
def nodeLit1577 : ℕ := precomputed% 26775 0x922f150379f91fae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1577)
    (fun v ↦ residualKernel.profStage1 v 1577) 1577)

/-- The check of the node `1577`. -/
theorem nodeLit1577_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1577)
      (fun v ↦ residualKernel.profStage1 v 1577) 1577 nodeLit1577 = true := by
  decide +kernel

/-- The packed pairings at the node `1578`. -/
def nodeLit1578 : ℕ := precomputed% 26775 0x2c190f41b499e141
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1578)
    (fun v ↦ residualKernel.profStage1 v 1578) 1578)

/-- The check of the node `1578`. -/
theorem nodeLit1578_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1578)
      (fun v ↦ residualKernel.profStage1 v 1578) 1578 nodeLit1578 = true := by
  decide +kernel

/-- The packed pairings at the node `1579`. -/
def nodeLit1579 : ℕ := precomputed% 26775 0xfa475be0907c9cd5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1579)
    (fun v ↦ residualKernel.profStage1 v 1579) 1579)

/-- The check of the node `1579`. -/
theorem nodeLit1579_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1579)
      (fun v ↦ residualKernel.profStage1 v 1579) 1579 nodeLit1579 = true := by
  decide +kernel

/-- The packed pairings at the node `1580`. -/
def nodeLit1580 : ℕ := precomputed% 26775 0x2dcae2a4e1e3d5eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1580)
    (fun v ↦ residualKernel.profStage1 v 1580) 1580)

/-- The check of the node `1580`. -/
theorem nodeLit1580_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1580)
      (fun v ↦ residualKernel.profStage1 v 1580) 1580 nodeLit1580 = true := by
  decide +kernel

/-- The packed pairings at the node `1581`. -/
def nodeLit1581 : ℕ := precomputed% 26775 0x1035ba61d949937c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1581)
    (fun v ↦ residualKernel.profStage1 v 1581) 1581)

/-- The check of the node `1581`. -/
theorem nodeLit1581_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1581)
      (fun v ↦ residualKernel.profStage1 v 1581) 1581 nodeLit1581 = true := by
  decide +kernel

/-- The packed pairings at the node `1582`. -/
def nodeLit1582 : ℕ := precomputed% 26775 0xd03be40a15b3ffc0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1582)
    (fun v ↦ residualKernel.profStage1 v 1582) 1582)

/-- The check of the node `1582`. -/
theorem nodeLit1582_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1582)
      (fun v ↦ residualKernel.profStage1 v 1582) 1582 nodeLit1582 = true := by
  decide +kernel

/-- The packed pairings at the node `1583`. -/
def nodeLit1583 : ℕ := precomputed% 26775 0xcc01d52d5ace2b8c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1583)
    (fun v ↦ residualKernel.profStage1 v 1583) 1583)

/-- The check of the node `1583`. -/
theorem nodeLit1583_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1583)
      (fun v ↦ residualKernel.profStage1 v 1583) 1583 nodeLit1583 = true := by
  decide +kernel

/-- The packed pairings at the node `1584`. -/
def nodeLit1584 : ℕ := precomputed% 26775 0x96f26c88ec59d4ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1584)
    (fun v ↦ residualKernel.profStage1 v 1584) 1584)

/-- The check of the node `1584`. -/
theorem nodeLit1584_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1584)
      (fun v ↦ residualKernel.profStage1 v 1584) 1584 nodeLit1584 = true := by
  decide +kernel

/-- The packed pairings at the node `1585`. -/
def nodeLit1585 : ℕ := precomputed% 26775 0xb3a6bbcfa6289d04
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1585)
    (fun v ↦ residualKernel.profStage1 v 1585) 1585)

/-- The check of the node `1585`. -/
theorem nodeLit1585_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1585)
      (fun v ↦ residualKernel.profStage1 v 1585) 1585 nodeLit1585 = true := by
  decide +kernel

/-- The packed pairings at the node `1586`. -/
def nodeLit1586 : ℕ := precomputed% 26775 0xdc14a935785f2d6c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1586)
    (fun v ↦ residualKernel.profStage1 v 1586) 1586)

/-- The check of the node `1586`. -/
theorem nodeLit1586_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1586)
      (fun v ↦ residualKernel.profStage1 v 1586) 1586 nodeLit1586 = true := by
  decide +kernel

/-- The packed pairings at the node `1587`. -/
def nodeLit1587 : ℕ := precomputed% 26775 0x48f9dcba46b3c1c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1587)
    (fun v ↦ residualKernel.profStage1 v 1587) 1587)

/-- The check of the node `1587`. -/
theorem nodeLit1587_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1587)
      (fun v ↦ residualKernel.profStage1 v 1587) 1587 nodeLit1587 = true := by
  decide +kernel

/-- The packed pairings at the node `1588`. -/
def nodeLit1588 : ℕ := precomputed% 26775 0xdae5df648e504559
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1588)
    (fun v ↦ residualKernel.profStage1 v 1588) 1588)

/-- The check of the node `1588`. -/
theorem nodeLit1588_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1588)
      (fun v ↦ residualKernel.profStage1 v 1588) 1588 nodeLit1588 = true := by
  decide +kernel

/-- The packed pairings at the node `1589`. -/
def nodeLit1589 : ℕ := precomputed% 26775 0xeff68a1c2bb67f13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1589)
    (fun v ↦ residualKernel.profStage1 v 1589) 1589)

/-- The check of the node `1589`. -/
theorem nodeLit1589_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1589)
      (fun v ↦ residualKernel.profStage1 v 1589) 1589 nodeLit1589 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
