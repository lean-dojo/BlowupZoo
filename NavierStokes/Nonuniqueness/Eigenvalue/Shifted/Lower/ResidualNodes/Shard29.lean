/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes58
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes59

/-!
# The residual node checks of the lower family, nodes 870 to 899

The stored packed pairings of the node `870 + i` (`nodeLitG29 i`) and the checks of the nodes 870 to
899 (`ResidualNodes.Nodes58` to `Nodes59`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `870 + i`. -/
def nodeLitG29 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit870
        else
          if i < 2 then
            nodeLit871
          else
            nodeLit872
      else
        if i < 5 then
          if i < 4 then
            nodeLit873
          else
            nodeLit874
        else
          if i < 6 then
            nodeLit875
          else
            nodeLit876
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit877
          else
            nodeLit878
        else
          if i < 10 then
            nodeLit879
          else
            nodeLit880
      else
        if i < 13 then
          if i < 12 then
            nodeLit881
          else
            nodeLit882
        else
          if i < 14 then
            nodeLit883
          else
            nodeLit884
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit885
        else
          if i < 17 then
            nodeLit886
          else
            nodeLit887
      else
        if i < 20 then
          if i < 19 then
            nodeLit888
          else
            nodeLit889
        else
          if i < 21 then
            nodeLit890
          else
            nodeLit891
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit892
          else
            nodeLit893
        else
          if i < 25 then
            nodeLit894
          else
            nodeLit895
      else
        if i < 28 then
          if i < 27 then
            nodeLit896
          else
            nodeLit897
        else
          if i < 29 then
            nodeLit898
          else
            nodeLit899

/-- The checks of the nodes `870` to `899`. -/
theorem shard29_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (870 + i))
      (fun v ↦ residualKernel.profStage1 v (870 + i)) (870 + i) (nodeLitG29 i) = true := by
  interval_cases i
  · exact nodeLit870_check
  · exact nodeLit871_check
  · exact nodeLit872_check
  · exact nodeLit873_check
  · exact nodeLit874_check
  · exact nodeLit875_check
  · exact nodeLit876_check
  · exact nodeLit877_check
  · exact nodeLit878_check
  · exact nodeLit879_check
  · exact nodeLit880_check
  · exact nodeLit881_check
  · exact nodeLit882_check
  · exact nodeLit883_check
  · exact nodeLit884_check
  · exact nodeLit885_check
  · exact nodeLit886_check
  · exact nodeLit887_check
  · exact nodeLit888_check
  · exact nodeLit889_check
  · exact nodeLit890_check
  · exact nodeLit891_check
  · exact nodeLit892_check
  · exact nodeLit893_check
  · exact nodeLit894_check
  · exact nodeLit895_check
  · exact nodeLit896_check
  · exact nodeLit897_check
  · exact nodeLit898_check
  · exact nodeLit899_check

end NavierStokes.Nonuniqueness.Shifted.Lower
