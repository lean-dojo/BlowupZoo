/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes62
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes63

/-!
# The residual node checks of the upper family, nodes 930 to 959

The stored packed pairings of the node `930 + i` (`nodeLitG31 i`) and the checks of the nodes 930 to
959 (`ResidualNodes.Nodes62` to `Nodes63`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `930 + i`. -/
def nodeLitG31 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit930
        else
          if i < 2 then
            nodeLit931
          else
            nodeLit932
      else
        if i < 5 then
          if i < 4 then
            nodeLit933
          else
            nodeLit934
        else
          if i < 6 then
            nodeLit935
          else
            nodeLit936
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit937
          else
            nodeLit938
        else
          if i < 10 then
            nodeLit939
          else
            nodeLit940
      else
        if i < 13 then
          if i < 12 then
            nodeLit941
          else
            nodeLit942
        else
          if i < 14 then
            nodeLit943
          else
            nodeLit944
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit945
        else
          if i < 17 then
            nodeLit946
          else
            nodeLit947
      else
        if i < 20 then
          if i < 19 then
            nodeLit948
          else
            nodeLit949
        else
          if i < 21 then
            nodeLit950
          else
            nodeLit951
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit952
          else
            nodeLit953
        else
          if i < 25 then
            nodeLit954
          else
            nodeLit955
      else
        if i < 28 then
          if i < 27 then
            nodeLit956
          else
            nodeLit957
        else
          if i < 29 then
            nodeLit958
          else
            nodeLit959

/-- The checks of the nodes `930` to `959`. -/
theorem shard31_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (930 + i))
      (fun v ↦ residualKernel.profStage1 v (930 + i)) (930 + i) (nodeLitG31 i) = true := by
  interval_cases i
  · exact nodeLit930_check
  · exact nodeLit931_check
  · exact nodeLit932_check
  · exact nodeLit933_check
  · exact nodeLit934_check
  · exact nodeLit935_check
  · exact nodeLit936_check
  · exact nodeLit937_check
  · exact nodeLit938_check
  · exact nodeLit939_check
  · exact nodeLit940_check
  · exact nodeLit941_check
  · exact nodeLit942_check
  · exact nodeLit943_check
  · exact nodeLit944_check
  · exact nodeLit945_check
  · exact nodeLit946_check
  · exact nodeLit947_check
  · exact nodeLit948_check
  · exact nodeLit949_check
  · exact nodeLit950_check
  · exact nodeLit951_check
  · exact nodeLit952_check
  · exact nodeLit953_check
  · exact nodeLit954_check
  · exact nodeLit955_check
  · exact nodeLit956_check
  · exact nodeLit957_check
  · exact nodeLit958_check
  · exact nodeLit959_check

end NavierStokes.Nonuniqueness.Shifted.Upper
