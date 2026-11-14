/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes52
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes53

/-!
# The residual node checks of the lower family, nodes 780 to 809

The stored packed pairings of the node `780 + i` (`nodeLitG26 i`) and the checks of the nodes 780 to
809 (`ResidualNodes.Nodes52` to `Nodes53`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `780 + i`. -/
def nodeLitG26 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit780
        else
          if i < 2 then
            nodeLit781
          else
            nodeLit782
      else
        if i < 5 then
          if i < 4 then
            nodeLit783
          else
            nodeLit784
        else
          if i < 6 then
            nodeLit785
          else
            nodeLit786
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit787
          else
            nodeLit788
        else
          if i < 10 then
            nodeLit789
          else
            nodeLit790
      else
        if i < 13 then
          if i < 12 then
            nodeLit791
          else
            nodeLit792
        else
          if i < 14 then
            nodeLit793
          else
            nodeLit794
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit795
        else
          if i < 17 then
            nodeLit796
          else
            nodeLit797
      else
        if i < 20 then
          if i < 19 then
            nodeLit798
          else
            nodeLit799
        else
          if i < 21 then
            nodeLit800
          else
            nodeLit801
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit802
          else
            nodeLit803
        else
          if i < 25 then
            nodeLit804
          else
            nodeLit805
      else
        if i < 28 then
          if i < 27 then
            nodeLit806
          else
            nodeLit807
        else
          if i < 29 then
            nodeLit808
          else
            nodeLit809

/-- The checks of the nodes `780` to `809`. -/
theorem shard26_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (780 + i))
      (fun v ↦ residualKernel.profStage1 v (780 + i)) (780 + i) (nodeLitG26 i) = true := by
  interval_cases i
  · exact nodeLit780_check
  · exact nodeLit781_check
  · exact nodeLit782_check
  · exact nodeLit783_check
  · exact nodeLit784_check
  · exact nodeLit785_check
  · exact nodeLit786_check
  · exact nodeLit787_check
  · exact nodeLit788_check
  · exact nodeLit789_check
  · exact nodeLit790_check
  · exact nodeLit791_check
  · exact nodeLit792_check
  · exact nodeLit793_check
  · exact nodeLit794_check
  · exact nodeLit795_check
  · exact nodeLit796_check
  · exact nodeLit797_check
  · exact nodeLit798_check
  · exact nodeLit799_check
  · exact nodeLit800_check
  · exact nodeLit801_check
  · exact nodeLit802_check
  · exact nodeLit803_check
  · exact nodeLit804_check
  · exact nodeLit805_check
  · exact nodeLit806_check
  · exact nodeLit807_check
  · exact nodeLit808_check
  · exact nodeLit809_check

end NavierStokes.Nonuniqueness.Shifted.Lower
