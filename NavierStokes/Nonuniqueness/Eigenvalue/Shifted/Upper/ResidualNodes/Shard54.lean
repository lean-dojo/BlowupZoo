/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes108
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes109

/-!
# The residual node checks of the upper family, nodes 1620 to 1649

The stored packed pairings of the node `1620 + i` (`nodeLitG54 i`) and the checks of the nodes 1620
to 1649 (`ResidualNodes.Nodes108` to `Nodes109`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1620 + i`. -/
def nodeLitG54 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1620
        else
          if i < 2 then
            nodeLit1621
          else
            nodeLit1622
      else
        if i < 5 then
          if i < 4 then
            nodeLit1623
          else
            nodeLit1624
        else
          if i < 6 then
            nodeLit1625
          else
            nodeLit1626
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1627
          else
            nodeLit1628
        else
          if i < 10 then
            nodeLit1629
          else
            nodeLit1630
      else
        if i < 13 then
          if i < 12 then
            nodeLit1631
          else
            nodeLit1632
        else
          if i < 14 then
            nodeLit1633
          else
            nodeLit1634
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1635
        else
          if i < 17 then
            nodeLit1636
          else
            nodeLit1637
      else
        if i < 20 then
          if i < 19 then
            nodeLit1638
          else
            nodeLit1639
        else
          if i < 21 then
            nodeLit1640
          else
            nodeLit1641
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1642
          else
            nodeLit1643
        else
          if i < 25 then
            nodeLit1644
          else
            nodeLit1645
      else
        if i < 28 then
          if i < 27 then
            nodeLit1646
          else
            nodeLit1647
        else
          if i < 29 then
            nodeLit1648
          else
            nodeLit1649

/-- The checks of the nodes `1620` to `1649`. -/
theorem shard54_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1620 + i))
      (fun v ↦ residualKernel.profStage1 v (1620 + i)) (1620 + i) (nodeLitG54 i) = true := by
  interval_cases i
  · exact nodeLit1620_check
  · exact nodeLit1621_check
  · exact nodeLit1622_check
  · exact nodeLit1623_check
  · exact nodeLit1624_check
  · exact nodeLit1625_check
  · exact nodeLit1626_check
  · exact nodeLit1627_check
  · exact nodeLit1628_check
  · exact nodeLit1629_check
  · exact nodeLit1630_check
  · exact nodeLit1631_check
  · exact nodeLit1632_check
  · exact nodeLit1633_check
  · exact nodeLit1634_check
  · exact nodeLit1635_check
  · exact nodeLit1636_check
  · exact nodeLit1637_check
  · exact nodeLit1638_check
  · exact nodeLit1639_check
  · exact nodeLit1640_check
  · exact nodeLit1641_check
  · exact nodeLit1642_check
  · exact nodeLit1643_check
  · exact nodeLit1644_check
  · exact nodeLit1645_check
  · exact nodeLit1646_check
  · exact nodeLit1647_check
  · exact nodeLit1648_check
  · exact nodeLit1649_check

end NavierStokes.Nonuniqueness.Shifted.Upper
