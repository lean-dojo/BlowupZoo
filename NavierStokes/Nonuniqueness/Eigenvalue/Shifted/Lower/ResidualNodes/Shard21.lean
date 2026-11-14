/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes42
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes43

/-!
# The residual node checks of the lower family, nodes 630 to 659

The stored packed pairings of the node `630 + i` (`nodeLitG21 i`) and the checks of the nodes 630 to
659 (`ResidualNodes.Nodes42` to `Nodes43`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `630 + i`. -/
def nodeLitG21 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit630
        else
          if i < 2 then
            nodeLit631
          else
            nodeLit632
      else
        if i < 5 then
          if i < 4 then
            nodeLit633
          else
            nodeLit634
        else
          if i < 6 then
            nodeLit635
          else
            nodeLit636
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit637
          else
            nodeLit638
        else
          if i < 10 then
            nodeLit639
          else
            nodeLit640
      else
        if i < 13 then
          if i < 12 then
            nodeLit641
          else
            nodeLit642
        else
          if i < 14 then
            nodeLit643
          else
            nodeLit644
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit645
        else
          if i < 17 then
            nodeLit646
          else
            nodeLit647
      else
        if i < 20 then
          if i < 19 then
            nodeLit648
          else
            nodeLit649
        else
          if i < 21 then
            nodeLit650
          else
            nodeLit651
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit652
          else
            nodeLit653
        else
          if i < 25 then
            nodeLit654
          else
            nodeLit655
      else
        if i < 28 then
          if i < 27 then
            nodeLit656
          else
            nodeLit657
        else
          if i < 29 then
            nodeLit658
          else
            nodeLit659

/-- The checks of the nodes `630` to `659`. -/
theorem shard21_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (630 + i))
      (fun v ↦ residualKernel.profStage1 v (630 + i)) (630 + i) (nodeLitG21 i) = true := by
  interval_cases i
  · exact nodeLit630_check
  · exact nodeLit631_check
  · exact nodeLit632_check
  · exact nodeLit633_check
  · exact nodeLit634_check
  · exact nodeLit635_check
  · exact nodeLit636_check
  · exact nodeLit637_check
  · exact nodeLit638_check
  · exact nodeLit639_check
  · exact nodeLit640_check
  · exact nodeLit641_check
  · exact nodeLit642_check
  · exact nodeLit643_check
  · exact nodeLit644_check
  · exact nodeLit645_check
  · exact nodeLit646_check
  · exact nodeLit647_check
  · exact nodeLit648_check
  · exact nodeLit649_check
  · exact nodeLit650_check
  · exact nodeLit651_check
  · exact nodeLit652_check
  · exact nodeLit653_check
  · exact nodeLit654_check
  · exact nodeLit655_check
  · exact nodeLit656_check
  · exact nodeLit657_check
  · exact nodeLit658_check
  · exact nodeLit659_check

end NavierStokes.Nonuniqueness.Shifted.Lower
