/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes114
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes115

/-!
# The residual node checks of the lower family, nodes 1710 to 1739

The stored packed pairings of the node `1710 + i` (`nodeLitG57 i`) and the checks of the nodes 1710
to 1739 (`ResidualNodes.Nodes114` to `Nodes115`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1710 + i`. -/
def nodeLitG57 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1710
        else
          if i < 2 then
            nodeLit1711
          else
            nodeLit1712
      else
        if i < 5 then
          if i < 4 then
            nodeLit1713
          else
            nodeLit1714
        else
          if i < 6 then
            nodeLit1715
          else
            nodeLit1716
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1717
          else
            nodeLit1718
        else
          if i < 10 then
            nodeLit1719
          else
            nodeLit1720
      else
        if i < 13 then
          if i < 12 then
            nodeLit1721
          else
            nodeLit1722
        else
          if i < 14 then
            nodeLit1723
          else
            nodeLit1724
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1725
        else
          if i < 17 then
            nodeLit1726
          else
            nodeLit1727
      else
        if i < 20 then
          if i < 19 then
            nodeLit1728
          else
            nodeLit1729
        else
          if i < 21 then
            nodeLit1730
          else
            nodeLit1731
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1732
          else
            nodeLit1733
        else
          if i < 25 then
            nodeLit1734
          else
            nodeLit1735
      else
        if i < 28 then
          if i < 27 then
            nodeLit1736
          else
            nodeLit1737
        else
          if i < 29 then
            nodeLit1738
          else
            nodeLit1739

/-- The checks of the nodes `1710` to `1739`. -/
theorem shard57_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1710 + i))
      (fun v ↦ residualKernel.profStage1 v (1710 + i)) (1710 + i) (nodeLitG57 i) = true := by
  interval_cases i
  · exact nodeLit1710_check
  · exact nodeLit1711_check
  · exact nodeLit1712_check
  · exact nodeLit1713_check
  · exact nodeLit1714_check
  · exact nodeLit1715_check
  · exact nodeLit1716_check
  · exact nodeLit1717_check
  · exact nodeLit1718_check
  · exact nodeLit1719_check
  · exact nodeLit1720_check
  · exact nodeLit1721_check
  · exact nodeLit1722_check
  · exact nodeLit1723_check
  · exact nodeLit1724_check
  · exact nodeLit1725_check
  · exact nodeLit1726_check
  · exact nodeLit1727_check
  · exact nodeLit1728_check
  · exact nodeLit1729_check
  · exact nodeLit1730_check
  · exact nodeLit1731_check
  · exact nodeLit1732_check
  · exact nodeLit1733_check
  · exact nodeLit1734_check
  · exact nodeLit1735_check
  · exact nodeLit1736_check
  · exact nodeLit1737_check
  · exact nodeLit1738_check
  · exact nodeLit1739_check

end NavierStokes.Nonuniqueness.Shifted.Lower
