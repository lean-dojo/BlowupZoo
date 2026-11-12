/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes56
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes57

/-!
# The residual node checks of the lower family, nodes 840 to 869

The stored packed pairings of the node `840 + i` (`nodeLitG28 i`) and the checks of the nodes 840 to
869 (`ResidualNodes.Nodes56` to `Nodes57`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `840 + i`. -/
def nodeLitG28 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit840
        else
          if i < 2 then
            nodeLit841
          else
            nodeLit842
      else
        if i < 5 then
          if i < 4 then
            nodeLit843
          else
            nodeLit844
        else
          if i < 6 then
            nodeLit845
          else
            nodeLit846
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit847
          else
            nodeLit848
        else
          if i < 10 then
            nodeLit849
          else
            nodeLit850
      else
        if i < 13 then
          if i < 12 then
            nodeLit851
          else
            nodeLit852
        else
          if i < 14 then
            nodeLit853
          else
            nodeLit854
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit855
        else
          if i < 17 then
            nodeLit856
          else
            nodeLit857
      else
        if i < 20 then
          if i < 19 then
            nodeLit858
          else
            nodeLit859
        else
          if i < 21 then
            nodeLit860
          else
            nodeLit861
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit862
          else
            nodeLit863
        else
          if i < 25 then
            nodeLit864
          else
            nodeLit865
      else
        if i < 28 then
          if i < 27 then
            nodeLit866
          else
            nodeLit867
        else
          if i < 29 then
            nodeLit868
          else
            nodeLit869

/-- The checks of the nodes `840` to `869`. -/
theorem shard28_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (840 + i))
      (fun v ↦ residualKernel.profStage1 v (840 + i)) (840 + i) (nodeLitG28 i) = true := by
  interval_cases i
  · exact nodeLit840_check
  · exact nodeLit841_check
  · exact nodeLit842_check
  · exact nodeLit843_check
  · exact nodeLit844_check
  · exact nodeLit845_check
  · exact nodeLit846_check
  · exact nodeLit847_check
  · exact nodeLit848_check
  · exact nodeLit849_check
  · exact nodeLit850_check
  · exact nodeLit851_check
  · exact nodeLit852_check
  · exact nodeLit853_check
  · exact nodeLit854_check
  · exact nodeLit855_check
  · exact nodeLit856_check
  · exact nodeLit857_check
  · exact nodeLit858_check
  · exact nodeLit859_check
  · exact nodeLit860_check
  · exact nodeLit861_check
  · exact nodeLit862_check
  · exact nodeLit863_check
  · exact nodeLit864_check
  · exact nodeLit865_check
  · exact nodeLit866_check
  · exact nodeLit867_check
  · exact nodeLit868_check
  · exact nodeLit869_check

end NavierStokes.Nonuniqueness.Shifted.Lower
