/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes46
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes47

/-!
# The residual node checks of the upper family, nodes 690 to 719

The stored packed pairings of the node `690 + i` (`nodeLitG23 i`) and the checks of the nodes 690 to
719 (`ResidualNodes.Nodes46` to `Nodes47`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `690 + i`. -/
def nodeLitG23 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit690
        else
          if i < 2 then
            nodeLit691
          else
            nodeLit692
      else
        if i < 5 then
          if i < 4 then
            nodeLit693
          else
            nodeLit694
        else
          if i < 6 then
            nodeLit695
          else
            nodeLit696
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit697
          else
            nodeLit698
        else
          if i < 10 then
            nodeLit699
          else
            nodeLit700
      else
        if i < 13 then
          if i < 12 then
            nodeLit701
          else
            nodeLit702
        else
          if i < 14 then
            nodeLit703
          else
            nodeLit704
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit705
        else
          if i < 17 then
            nodeLit706
          else
            nodeLit707
      else
        if i < 20 then
          if i < 19 then
            nodeLit708
          else
            nodeLit709
        else
          if i < 21 then
            nodeLit710
          else
            nodeLit711
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit712
          else
            nodeLit713
        else
          if i < 25 then
            nodeLit714
          else
            nodeLit715
      else
        if i < 28 then
          if i < 27 then
            nodeLit716
          else
            nodeLit717
        else
          if i < 29 then
            nodeLit718
          else
            nodeLit719

/-- The checks of the nodes `690` to `719`. -/
theorem shard23_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (690 + i))
      (fun v ↦ residualKernel.profStage1 v (690 + i)) (690 + i) (nodeLitG23 i) = true := by
  interval_cases i
  · exact nodeLit690_check
  · exact nodeLit691_check
  · exact nodeLit692_check
  · exact nodeLit693_check
  · exact nodeLit694_check
  · exact nodeLit695_check
  · exact nodeLit696_check
  · exact nodeLit697_check
  · exact nodeLit698_check
  · exact nodeLit699_check
  · exact nodeLit700_check
  · exact nodeLit701_check
  · exact nodeLit702_check
  · exact nodeLit703_check
  · exact nodeLit704_check
  · exact nodeLit705_check
  · exact nodeLit706_check
  · exact nodeLit707_check
  · exact nodeLit708_check
  · exact nodeLit709_check
  · exact nodeLit710_check
  · exact nodeLit711_check
  · exact nodeLit712_check
  · exact nodeLit713_check
  · exact nodeLit714_check
  · exact nodeLit715_check
  · exact nodeLit716_check
  · exact nodeLit717_check
  · exact nodeLit718_check
  · exact nodeLit719_check

end NavierStokes.Nonuniqueness.Shifted.Upper
