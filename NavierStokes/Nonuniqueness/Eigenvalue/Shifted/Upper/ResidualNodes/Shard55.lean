/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes110
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes111

/-!
# The residual node checks of the upper family, nodes 1650 to 1679

The stored packed pairings of the node `1650 + i` (`nodeLitG55 i`) and the checks of the nodes 1650
to 1679 (`ResidualNodes.Nodes110` to `Nodes111`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1650 + i`. -/
def nodeLitG55 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1650
        else
          if i < 2 then
            nodeLit1651
          else
            nodeLit1652
      else
        if i < 5 then
          if i < 4 then
            nodeLit1653
          else
            nodeLit1654
        else
          if i < 6 then
            nodeLit1655
          else
            nodeLit1656
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1657
          else
            nodeLit1658
        else
          if i < 10 then
            nodeLit1659
          else
            nodeLit1660
      else
        if i < 13 then
          if i < 12 then
            nodeLit1661
          else
            nodeLit1662
        else
          if i < 14 then
            nodeLit1663
          else
            nodeLit1664
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1665
        else
          if i < 17 then
            nodeLit1666
          else
            nodeLit1667
      else
        if i < 20 then
          if i < 19 then
            nodeLit1668
          else
            nodeLit1669
        else
          if i < 21 then
            nodeLit1670
          else
            nodeLit1671
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1672
          else
            nodeLit1673
        else
          if i < 25 then
            nodeLit1674
          else
            nodeLit1675
      else
        if i < 28 then
          if i < 27 then
            nodeLit1676
          else
            nodeLit1677
        else
          if i < 29 then
            nodeLit1678
          else
            nodeLit1679

/-- The checks of the nodes `1650` to `1679`. -/
theorem shard55_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1650 + i))
      (fun v ↦ residualKernel.profStage1 v (1650 + i)) (1650 + i) (nodeLitG55 i) = true := by
  interval_cases i
  · exact nodeLit1650_check
  · exact nodeLit1651_check
  · exact nodeLit1652_check
  · exact nodeLit1653_check
  · exact nodeLit1654_check
  · exact nodeLit1655_check
  · exact nodeLit1656_check
  · exact nodeLit1657_check
  · exact nodeLit1658_check
  · exact nodeLit1659_check
  · exact nodeLit1660_check
  · exact nodeLit1661_check
  · exact nodeLit1662_check
  · exact nodeLit1663_check
  · exact nodeLit1664_check
  · exact nodeLit1665_check
  · exact nodeLit1666_check
  · exact nodeLit1667_check
  · exact nodeLit1668_check
  · exact nodeLit1669_check
  · exact nodeLit1670_check
  · exact nodeLit1671_check
  · exact nodeLit1672_check
  · exact nodeLit1673_check
  · exact nodeLit1674_check
  · exact nodeLit1675_check
  · exact nodeLit1676_check
  · exact nodeLit1677_check
  · exact nodeLit1678_check
  · exact nodeLit1679_check

end NavierStokes.Nonuniqueness.Shifted.Upper
