/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes60
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes61

/-!
# The residual node checks of the lower family, nodes 900 to 929

The stored packed pairings of the node `900 + i` (`nodeLitG30 i`) and the checks of the nodes 900 to
929 (`ResidualNodes.Nodes60` to `Nodes61`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `900 + i`. -/
def nodeLitG30 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit900
        else
          if i < 2 then
            nodeLit901
          else
            nodeLit902
      else
        if i < 5 then
          if i < 4 then
            nodeLit903
          else
            nodeLit904
        else
          if i < 6 then
            nodeLit905
          else
            nodeLit906
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit907
          else
            nodeLit908
        else
          if i < 10 then
            nodeLit909
          else
            nodeLit910
      else
        if i < 13 then
          if i < 12 then
            nodeLit911
          else
            nodeLit912
        else
          if i < 14 then
            nodeLit913
          else
            nodeLit914
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit915
        else
          if i < 17 then
            nodeLit916
          else
            nodeLit917
      else
        if i < 20 then
          if i < 19 then
            nodeLit918
          else
            nodeLit919
        else
          if i < 21 then
            nodeLit920
          else
            nodeLit921
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit922
          else
            nodeLit923
        else
          if i < 25 then
            nodeLit924
          else
            nodeLit925
      else
        if i < 28 then
          if i < 27 then
            nodeLit926
          else
            nodeLit927
        else
          if i < 29 then
            nodeLit928
          else
            nodeLit929

/-- The checks of the nodes `900` to `929`. -/
theorem shard30_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (900 + i))
      (fun v ↦ residualKernel.profStage1 v (900 + i)) (900 + i) (nodeLitG30 i) = true := by
  interval_cases i
  · exact nodeLit900_check
  · exact nodeLit901_check
  · exact nodeLit902_check
  · exact nodeLit903_check
  · exact nodeLit904_check
  · exact nodeLit905_check
  · exact nodeLit906_check
  · exact nodeLit907_check
  · exact nodeLit908_check
  · exact nodeLit909_check
  · exact nodeLit910_check
  · exact nodeLit911_check
  · exact nodeLit912_check
  · exact nodeLit913_check
  · exact nodeLit914_check
  · exact nodeLit915_check
  · exact nodeLit916_check
  · exact nodeLit917_check
  · exact nodeLit918_check
  · exact nodeLit919_check
  · exact nodeLit920_check
  · exact nodeLit921_check
  · exact nodeLit922_check
  · exact nodeLit923_check
  · exact nodeLit924_check
  · exact nodeLit925_check
  · exact nodeLit926_check
  · exact nodeLit927_check
  · exact nodeLit928_check
  · exact nodeLit929_check

end NavierStokes.Nonuniqueness.Shifted.Lower
