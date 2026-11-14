/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes40
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes41

/-!
# The residual node checks of the lower family, nodes 600 to 629

The stored packed pairings of the node `600 + i` (`nodeLitG20 i`) and the checks of the nodes 600 to
629 (`ResidualNodes.Nodes40` to `Nodes41`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `600 + i`. -/
def nodeLitG20 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit600
        else
          if i < 2 then
            nodeLit601
          else
            nodeLit602
      else
        if i < 5 then
          if i < 4 then
            nodeLit603
          else
            nodeLit604
        else
          if i < 6 then
            nodeLit605
          else
            nodeLit606
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit607
          else
            nodeLit608
        else
          if i < 10 then
            nodeLit609
          else
            nodeLit610
      else
        if i < 13 then
          if i < 12 then
            nodeLit611
          else
            nodeLit612
        else
          if i < 14 then
            nodeLit613
          else
            nodeLit614
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit615
        else
          if i < 17 then
            nodeLit616
          else
            nodeLit617
      else
        if i < 20 then
          if i < 19 then
            nodeLit618
          else
            nodeLit619
        else
          if i < 21 then
            nodeLit620
          else
            nodeLit621
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit622
          else
            nodeLit623
        else
          if i < 25 then
            nodeLit624
          else
            nodeLit625
      else
        if i < 28 then
          if i < 27 then
            nodeLit626
          else
            nodeLit627
        else
          if i < 29 then
            nodeLit628
          else
            nodeLit629

/-- The checks of the nodes `600` to `629`. -/
theorem shard20_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (600 + i))
      (fun v ↦ residualKernel.profStage1 v (600 + i)) (600 + i) (nodeLitG20 i) = true := by
  interval_cases i
  · exact nodeLit600_check
  · exact nodeLit601_check
  · exact nodeLit602_check
  · exact nodeLit603_check
  · exact nodeLit604_check
  · exact nodeLit605_check
  · exact nodeLit606_check
  · exact nodeLit607_check
  · exact nodeLit608_check
  · exact nodeLit609_check
  · exact nodeLit610_check
  · exact nodeLit611_check
  · exact nodeLit612_check
  · exact nodeLit613_check
  · exact nodeLit614_check
  · exact nodeLit615_check
  · exact nodeLit616_check
  · exact nodeLit617_check
  · exact nodeLit618_check
  · exact nodeLit619_check
  · exact nodeLit620_check
  · exact nodeLit621_check
  · exact nodeLit622_check
  · exact nodeLit623_check
  · exact nodeLit624_check
  · exact nodeLit625_check
  · exact nodeLit626_check
  · exact nodeLit627_check
  · exact nodeLit628_check
  · exact nodeLit629_check

end NavierStokes.Nonuniqueness.Shifted.Lower
