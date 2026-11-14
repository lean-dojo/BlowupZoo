/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes112
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes113

/-!
# The residual node checks of the upper family, nodes 1680 to 1709

The stored packed pairings of the node `1680 + i` (`nodeLitG56 i`) and the checks of the nodes 1680
to 1709 (`ResidualNodes.Nodes112` to `Nodes113`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1680 + i`. -/
def nodeLitG56 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1680
        else
          if i < 2 then
            nodeLit1681
          else
            nodeLit1682
      else
        if i < 5 then
          if i < 4 then
            nodeLit1683
          else
            nodeLit1684
        else
          if i < 6 then
            nodeLit1685
          else
            nodeLit1686
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1687
          else
            nodeLit1688
        else
          if i < 10 then
            nodeLit1689
          else
            nodeLit1690
      else
        if i < 13 then
          if i < 12 then
            nodeLit1691
          else
            nodeLit1692
        else
          if i < 14 then
            nodeLit1693
          else
            nodeLit1694
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1695
        else
          if i < 17 then
            nodeLit1696
          else
            nodeLit1697
      else
        if i < 20 then
          if i < 19 then
            nodeLit1698
          else
            nodeLit1699
        else
          if i < 21 then
            nodeLit1700
          else
            nodeLit1701
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1702
          else
            nodeLit1703
        else
          if i < 25 then
            nodeLit1704
          else
            nodeLit1705
      else
        if i < 28 then
          if i < 27 then
            nodeLit1706
          else
            nodeLit1707
        else
          if i < 29 then
            nodeLit1708
          else
            nodeLit1709

/-- The checks of the nodes `1680` to `1709`. -/
theorem shard56_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1680 + i))
      (fun v ↦ residualKernel.profStage1 v (1680 + i)) (1680 + i) (nodeLitG56 i) = true := by
  interval_cases i
  · exact nodeLit1680_check
  · exact nodeLit1681_check
  · exact nodeLit1682_check
  · exact nodeLit1683_check
  · exact nodeLit1684_check
  · exact nodeLit1685_check
  · exact nodeLit1686_check
  · exact nodeLit1687_check
  · exact nodeLit1688_check
  · exact nodeLit1689_check
  · exact nodeLit1690_check
  · exact nodeLit1691_check
  · exact nodeLit1692_check
  · exact nodeLit1693_check
  · exact nodeLit1694_check
  · exact nodeLit1695_check
  · exact nodeLit1696_check
  · exact nodeLit1697_check
  · exact nodeLit1698_check
  · exact nodeLit1699_check
  · exact nodeLit1700_check
  · exact nodeLit1701_check
  · exact nodeLit1702_check
  · exact nodeLit1703_check
  · exact nodeLit1704_check
  · exact nodeLit1705_check
  · exact nodeLit1706_check
  · exact nodeLit1707_check
  · exact nodeLit1708_check
  · exact nodeLit1709_check

end NavierStokes.Nonuniqueness.Shifted.Upper
