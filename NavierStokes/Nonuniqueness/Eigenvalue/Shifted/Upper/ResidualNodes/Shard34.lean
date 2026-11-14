/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes68
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes69

/-!
# The residual node checks of the upper family, nodes 1020 to 1049

The stored packed pairings of the node `1020 + i` (`nodeLitG34 i`) and the checks of the nodes 1020
to 1049 (`ResidualNodes.Nodes68` to `Nodes69`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1020 + i`. -/
def nodeLitG34 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1020
        else
          if i < 2 then
            nodeLit1021
          else
            nodeLit1022
      else
        if i < 5 then
          if i < 4 then
            nodeLit1023
          else
            nodeLit1024
        else
          if i < 6 then
            nodeLit1025
          else
            nodeLit1026
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1027
          else
            nodeLit1028
        else
          if i < 10 then
            nodeLit1029
          else
            nodeLit1030
      else
        if i < 13 then
          if i < 12 then
            nodeLit1031
          else
            nodeLit1032
        else
          if i < 14 then
            nodeLit1033
          else
            nodeLit1034
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1035
        else
          if i < 17 then
            nodeLit1036
          else
            nodeLit1037
      else
        if i < 20 then
          if i < 19 then
            nodeLit1038
          else
            nodeLit1039
        else
          if i < 21 then
            nodeLit1040
          else
            nodeLit1041
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1042
          else
            nodeLit1043
        else
          if i < 25 then
            nodeLit1044
          else
            nodeLit1045
      else
        if i < 28 then
          if i < 27 then
            nodeLit1046
          else
            nodeLit1047
        else
          if i < 29 then
            nodeLit1048
          else
            nodeLit1049

/-- The checks of the nodes `1020` to `1049`. -/
theorem shard34_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1020 + i))
      (fun v ↦ residualKernel.profStage1 v (1020 + i)) (1020 + i) (nodeLitG34 i) = true := by
  interval_cases i
  · exact nodeLit1020_check
  · exact nodeLit1021_check
  · exact nodeLit1022_check
  · exact nodeLit1023_check
  · exact nodeLit1024_check
  · exact nodeLit1025_check
  · exact nodeLit1026_check
  · exact nodeLit1027_check
  · exact nodeLit1028_check
  · exact nodeLit1029_check
  · exact nodeLit1030_check
  · exact nodeLit1031_check
  · exact nodeLit1032_check
  · exact nodeLit1033_check
  · exact nodeLit1034_check
  · exact nodeLit1035_check
  · exact nodeLit1036_check
  · exact nodeLit1037_check
  · exact nodeLit1038_check
  · exact nodeLit1039_check
  · exact nodeLit1040_check
  · exact nodeLit1041_check
  · exact nodeLit1042_check
  · exact nodeLit1043_check
  · exact nodeLit1044_check
  · exact nodeLit1045_check
  · exact nodeLit1046_check
  · exact nodeLit1047_check
  · exact nodeLit1048_check
  · exact nodeLit1049_check

end NavierStokes.Nonuniqueness.Shifted.Upper
