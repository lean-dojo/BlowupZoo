/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes39

/-!
# The residual node checks of the lower family, nodes 570 to 599

The stored packed pairings of the node `570 + i` (`nodeLitG19 i`) and the checks of the nodes 570 to
599 (`ResidualNodes.Nodes38` to `Nodes39`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `570 + i`. -/
def nodeLitG19 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit570
        else
          if i < 2 then
            nodeLit571
          else
            nodeLit572
      else
        if i < 5 then
          if i < 4 then
            nodeLit573
          else
            nodeLit574
        else
          if i < 6 then
            nodeLit575
          else
            nodeLit576
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit577
          else
            nodeLit578
        else
          if i < 10 then
            nodeLit579
          else
            nodeLit580
      else
        if i < 13 then
          if i < 12 then
            nodeLit581
          else
            nodeLit582
        else
          if i < 14 then
            nodeLit583
          else
            nodeLit584
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit585
        else
          if i < 17 then
            nodeLit586
          else
            nodeLit587
      else
        if i < 20 then
          if i < 19 then
            nodeLit588
          else
            nodeLit589
        else
          if i < 21 then
            nodeLit590
          else
            nodeLit591
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit592
          else
            nodeLit593
        else
          if i < 25 then
            nodeLit594
          else
            nodeLit595
      else
        if i < 28 then
          if i < 27 then
            nodeLit596
          else
            nodeLit597
        else
          if i < 29 then
            nodeLit598
          else
            nodeLit599

/-- The checks of the nodes `570` to `599`. -/
theorem shard19_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (570 + i))
      (fun v ↦ residualKernel.profStage1 v (570 + i)) (570 + i) (nodeLitG19 i) = true := by
  interval_cases i
  · exact nodeLit570_check
  · exact nodeLit571_check
  · exact nodeLit572_check
  · exact nodeLit573_check
  · exact nodeLit574_check
  · exact nodeLit575_check
  · exact nodeLit576_check
  · exact nodeLit577_check
  · exact nodeLit578_check
  · exact nodeLit579_check
  · exact nodeLit580_check
  · exact nodeLit581_check
  · exact nodeLit582_check
  · exact nodeLit583_check
  · exact nodeLit584_check
  · exact nodeLit585_check
  · exact nodeLit586_check
  · exact nodeLit587_check
  · exact nodeLit588_check
  · exact nodeLit589_check
  · exact nodeLit590_check
  · exact nodeLit591_check
  · exact nodeLit592_check
  · exact nodeLit593_check
  · exact nodeLit594_check
  · exact nodeLit595_check
  · exact nodeLit596_check
  · exact nodeLit597_check
  · exact nodeLit598_check
  · exact nodeLit599_check

end NavierStokes.Nonuniqueness.Shifted.Lower
