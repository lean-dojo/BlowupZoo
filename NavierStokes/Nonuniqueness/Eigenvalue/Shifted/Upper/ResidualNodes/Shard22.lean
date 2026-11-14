/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes44
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes45

/-!
# The residual node checks of the upper family, nodes 660 to 689

The stored packed pairings of the node `660 + i` (`nodeLitG22 i`) and the checks of the nodes 660 to
689 (`ResidualNodes.Nodes44` to `Nodes45`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `660 + i`. -/
def nodeLitG22 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit660
        else
          if i < 2 then
            nodeLit661
          else
            nodeLit662
      else
        if i < 5 then
          if i < 4 then
            nodeLit663
          else
            nodeLit664
        else
          if i < 6 then
            nodeLit665
          else
            nodeLit666
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit667
          else
            nodeLit668
        else
          if i < 10 then
            nodeLit669
          else
            nodeLit670
      else
        if i < 13 then
          if i < 12 then
            nodeLit671
          else
            nodeLit672
        else
          if i < 14 then
            nodeLit673
          else
            nodeLit674
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit675
        else
          if i < 17 then
            nodeLit676
          else
            nodeLit677
      else
        if i < 20 then
          if i < 19 then
            nodeLit678
          else
            nodeLit679
        else
          if i < 21 then
            nodeLit680
          else
            nodeLit681
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit682
          else
            nodeLit683
        else
          if i < 25 then
            nodeLit684
          else
            nodeLit685
      else
        if i < 28 then
          if i < 27 then
            nodeLit686
          else
            nodeLit687
        else
          if i < 29 then
            nodeLit688
          else
            nodeLit689

/-- The checks of the nodes `660` to `689`. -/
theorem shard22_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (660 + i))
      (fun v ↦ residualKernel.profStage1 v (660 + i)) (660 + i) (nodeLitG22 i) = true := by
  interval_cases i
  · exact nodeLit660_check
  · exact nodeLit661_check
  · exact nodeLit662_check
  · exact nodeLit663_check
  · exact nodeLit664_check
  · exact nodeLit665_check
  · exact nodeLit666_check
  · exact nodeLit667_check
  · exact nodeLit668_check
  · exact nodeLit669_check
  · exact nodeLit670_check
  · exact nodeLit671_check
  · exact nodeLit672_check
  · exact nodeLit673_check
  · exact nodeLit674_check
  · exact nodeLit675_check
  · exact nodeLit676_check
  · exact nodeLit677_check
  · exact nodeLit678_check
  · exact nodeLit679_check
  · exact nodeLit680_check
  · exact nodeLit681_check
  · exact nodeLit682_check
  · exact nodeLit683_check
  · exact nodeLit684_check
  · exact nodeLit685_check
  · exact nodeLit686_check
  · exact nodeLit687_check
  · exact nodeLit688_check
  · exact nodeLit689_check

end NavierStokes.Nonuniqueness.Shifted.Upper
