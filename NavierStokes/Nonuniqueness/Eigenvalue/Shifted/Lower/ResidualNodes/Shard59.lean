/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes118
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes119

/-!
# The residual node checks of the lower family, nodes 1770 to 1799

The stored packed pairings of the node `1770 + i` (`nodeLitG59 i`) and the checks of the nodes 1770
to 1799 (`ResidualNodes.Nodes118` to `Nodes119`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1770 + i`. -/
def nodeLitG59 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1770
        else
          if i < 2 then
            nodeLit1771
          else
            nodeLit1772
      else
        if i < 5 then
          if i < 4 then
            nodeLit1773
          else
            nodeLit1774
        else
          if i < 6 then
            nodeLit1775
          else
            nodeLit1776
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1777
          else
            nodeLit1778
        else
          if i < 10 then
            nodeLit1779
          else
            nodeLit1780
      else
        if i < 13 then
          if i < 12 then
            nodeLit1781
          else
            nodeLit1782
        else
          if i < 14 then
            nodeLit1783
          else
            nodeLit1784
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1785
        else
          if i < 17 then
            nodeLit1786
          else
            nodeLit1787
      else
        if i < 20 then
          if i < 19 then
            nodeLit1788
          else
            nodeLit1789
        else
          if i < 21 then
            nodeLit1790
          else
            nodeLit1791
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1792
          else
            nodeLit1793
        else
          if i < 25 then
            nodeLit1794
          else
            nodeLit1795
      else
        if i < 28 then
          if i < 27 then
            nodeLit1796
          else
            nodeLit1797
        else
          if i < 29 then
            nodeLit1798
          else
            nodeLit1799

/-- The checks of the nodes `1770` to `1799`. -/
theorem shard59_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1770 + i))
      (fun v ↦ residualKernel.profStage1 v (1770 + i)) (1770 + i) (nodeLitG59 i) = true := by
  interval_cases i
  · exact nodeLit1770_check
  · exact nodeLit1771_check
  · exact nodeLit1772_check
  · exact nodeLit1773_check
  · exact nodeLit1774_check
  · exact nodeLit1775_check
  · exact nodeLit1776_check
  · exact nodeLit1777_check
  · exact nodeLit1778_check
  · exact nodeLit1779_check
  · exact nodeLit1780_check
  · exact nodeLit1781_check
  · exact nodeLit1782_check
  · exact nodeLit1783_check
  · exact nodeLit1784_check
  · exact nodeLit1785_check
  · exact nodeLit1786_check
  · exact nodeLit1787_check
  · exact nodeLit1788_check
  · exact nodeLit1789_check
  · exact nodeLit1790_check
  · exact nodeLit1791_check
  · exact nodeLit1792_check
  · exact nodeLit1793_check
  · exact nodeLit1794_check
  · exact nodeLit1795_check
  · exact nodeLit1796_check
  · exact nodeLit1797_check
  · exact nodeLit1798_check
  · exact nodeLit1799_check

end NavierStokes.Nonuniqueness.Shifted.Lower
