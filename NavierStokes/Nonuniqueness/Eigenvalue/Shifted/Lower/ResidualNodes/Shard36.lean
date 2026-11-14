/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes72
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes73

/-!
# The residual node checks of the lower family, nodes 1080 to 1109

The stored packed pairings of the node `1080 + i` (`nodeLitG36 i`) and the checks of the nodes 1080
to 1109 (`ResidualNodes.Nodes72` to `Nodes73`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1080 + i`. -/
def nodeLitG36 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1080
        else
          if i < 2 then
            nodeLit1081
          else
            nodeLit1082
      else
        if i < 5 then
          if i < 4 then
            nodeLit1083
          else
            nodeLit1084
        else
          if i < 6 then
            nodeLit1085
          else
            nodeLit1086
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1087
          else
            nodeLit1088
        else
          if i < 10 then
            nodeLit1089
          else
            nodeLit1090
      else
        if i < 13 then
          if i < 12 then
            nodeLit1091
          else
            nodeLit1092
        else
          if i < 14 then
            nodeLit1093
          else
            nodeLit1094
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1095
        else
          if i < 17 then
            nodeLit1096
          else
            nodeLit1097
      else
        if i < 20 then
          if i < 19 then
            nodeLit1098
          else
            nodeLit1099
        else
          if i < 21 then
            nodeLit1100
          else
            nodeLit1101
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1102
          else
            nodeLit1103
        else
          if i < 25 then
            nodeLit1104
          else
            nodeLit1105
      else
        if i < 28 then
          if i < 27 then
            nodeLit1106
          else
            nodeLit1107
        else
          if i < 29 then
            nodeLit1108
          else
            nodeLit1109

/-- The checks of the nodes `1080` to `1109`. -/
theorem shard36_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1080 + i))
      (fun v ↦ residualKernel.profStage1 v (1080 + i)) (1080 + i) (nodeLitG36 i) = true := by
  interval_cases i
  · exact nodeLit1080_check
  · exact nodeLit1081_check
  · exact nodeLit1082_check
  · exact nodeLit1083_check
  · exact nodeLit1084_check
  · exact nodeLit1085_check
  · exact nodeLit1086_check
  · exact nodeLit1087_check
  · exact nodeLit1088_check
  · exact nodeLit1089_check
  · exact nodeLit1090_check
  · exact nodeLit1091_check
  · exact nodeLit1092_check
  · exact nodeLit1093_check
  · exact nodeLit1094_check
  · exact nodeLit1095_check
  · exact nodeLit1096_check
  · exact nodeLit1097_check
  · exact nodeLit1098_check
  · exact nodeLit1099_check
  · exact nodeLit1100_check
  · exact nodeLit1101_check
  · exact nodeLit1102_check
  · exact nodeLit1103_check
  · exact nodeLit1104_check
  · exact nodeLit1105_check
  · exact nodeLit1106_check
  · exact nodeLit1107_check
  · exact nodeLit1108_check
  · exact nodeLit1109_check

end NavierStokes.Nonuniqueness.Shifted.Lower
