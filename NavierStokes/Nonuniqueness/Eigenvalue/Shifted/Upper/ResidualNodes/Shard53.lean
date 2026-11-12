/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes106
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes107

/-!
# The residual node checks of the upper family, nodes 1590 to 1619

The stored packed pairings of the node `1590 + i` (`nodeLitG53 i`) and the checks of the nodes 1590
to 1619 (`ResidualNodes.Nodes106` to `Nodes107`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1590 + i`. -/
def nodeLitG53 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1590
        else
          if i < 2 then
            nodeLit1591
          else
            nodeLit1592
      else
        if i < 5 then
          if i < 4 then
            nodeLit1593
          else
            nodeLit1594
        else
          if i < 6 then
            nodeLit1595
          else
            nodeLit1596
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1597
          else
            nodeLit1598
        else
          if i < 10 then
            nodeLit1599
          else
            nodeLit1600
      else
        if i < 13 then
          if i < 12 then
            nodeLit1601
          else
            nodeLit1602
        else
          if i < 14 then
            nodeLit1603
          else
            nodeLit1604
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1605
        else
          if i < 17 then
            nodeLit1606
          else
            nodeLit1607
      else
        if i < 20 then
          if i < 19 then
            nodeLit1608
          else
            nodeLit1609
        else
          if i < 21 then
            nodeLit1610
          else
            nodeLit1611
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1612
          else
            nodeLit1613
        else
          if i < 25 then
            nodeLit1614
          else
            nodeLit1615
      else
        if i < 28 then
          if i < 27 then
            nodeLit1616
          else
            nodeLit1617
        else
          if i < 29 then
            nodeLit1618
          else
            nodeLit1619

/-- The checks of the nodes `1590` to `1619`. -/
theorem shard53_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1590 + i))
      (fun v ↦ residualKernel.profStage1 v (1590 + i)) (1590 + i) (nodeLitG53 i) = true := by
  interval_cases i
  · exact nodeLit1590_check
  · exact nodeLit1591_check
  · exact nodeLit1592_check
  · exact nodeLit1593_check
  · exact nodeLit1594_check
  · exact nodeLit1595_check
  · exact nodeLit1596_check
  · exact nodeLit1597_check
  · exact nodeLit1598_check
  · exact nodeLit1599_check
  · exact nodeLit1600_check
  · exact nodeLit1601_check
  · exact nodeLit1602_check
  · exact nodeLit1603_check
  · exact nodeLit1604_check
  · exact nodeLit1605_check
  · exact nodeLit1606_check
  · exact nodeLit1607_check
  · exact nodeLit1608_check
  · exact nodeLit1609_check
  · exact nodeLit1610_check
  · exact nodeLit1611_check
  · exact nodeLit1612_check
  · exact nodeLit1613_check
  · exact nodeLit1614_check
  · exact nodeLit1615_check
  · exact nodeLit1616_check
  · exact nodeLit1617_check
  · exact nodeLit1618_check
  · exact nodeLit1619_check

end NavierStokes.Nonuniqueness.Shifted.Upper
