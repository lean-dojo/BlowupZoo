/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes116
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes117

/-!
# The residual node checks of the lower family, nodes 1740 to 1769

The stored packed pairings of the node `1740 + i` (`nodeLitG58 i`) and the checks of the nodes 1740
to 1769 (`ResidualNodes.Nodes116` to `Nodes117`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1740 + i`. -/
def nodeLitG58 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1740
        else
          if i < 2 then
            nodeLit1741
          else
            nodeLit1742
      else
        if i < 5 then
          if i < 4 then
            nodeLit1743
          else
            nodeLit1744
        else
          if i < 6 then
            nodeLit1745
          else
            nodeLit1746
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1747
          else
            nodeLit1748
        else
          if i < 10 then
            nodeLit1749
          else
            nodeLit1750
      else
        if i < 13 then
          if i < 12 then
            nodeLit1751
          else
            nodeLit1752
        else
          if i < 14 then
            nodeLit1753
          else
            nodeLit1754
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1755
        else
          if i < 17 then
            nodeLit1756
          else
            nodeLit1757
      else
        if i < 20 then
          if i < 19 then
            nodeLit1758
          else
            nodeLit1759
        else
          if i < 21 then
            nodeLit1760
          else
            nodeLit1761
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1762
          else
            nodeLit1763
        else
          if i < 25 then
            nodeLit1764
          else
            nodeLit1765
      else
        if i < 28 then
          if i < 27 then
            nodeLit1766
          else
            nodeLit1767
        else
          if i < 29 then
            nodeLit1768
          else
            nodeLit1769

/-- The checks of the nodes `1740` to `1769`. -/
theorem shard58_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1740 + i))
      (fun v ↦ residualKernel.profStage1 v (1740 + i)) (1740 + i) (nodeLitG58 i) = true := by
  interval_cases i
  · exact nodeLit1740_check
  · exact nodeLit1741_check
  · exact nodeLit1742_check
  · exact nodeLit1743_check
  · exact nodeLit1744_check
  · exact nodeLit1745_check
  · exact nodeLit1746_check
  · exact nodeLit1747_check
  · exact nodeLit1748_check
  · exact nodeLit1749_check
  · exact nodeLit1750_check
  · exact nodeLit1751_check
  · exact nodeLit1752_check
  · exact nodeLit1753_check
  · exact nodeLit1754_check
  · exact nodeLit1755_check
  · exact nodeLit1756_check
  · exact nodeLit1757_check
  · exact nodeLit1758_check
  · exact nodeLit1759_check
  · exact nodeLit1760_check
  · exact nodeLit1761_check
  · exact nodeLit1762_check
  · exact nodeLit1763_check
  · exact nodeLit1764_check
  · exact nodeLit1765_check
  · exact nodeLit1766_check
  · exact nodeLit1767_check
  · exact nodeLit1768_check
  · exact nodeLit1769_check

end NavierStokes.Nonuniqueness.Shifted.Lower
