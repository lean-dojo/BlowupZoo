/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes74
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes75

/-!
# The residual node checks of the lower family, nodes 1110 to 1139

The stored packed pairings of the node `1110 + i` (`nodeLitG37 i`) and the checks of the nodes 1110
to 1139 (`ResidualNodes.Nodes74` to `Nodes75`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1110 + i`. -/
def nodeLitG37 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1110
        else
          if i < 2 then
            nodeLit1111
          else
            nodeLit1112
      else
        if i < 5 then
          if i < 4 then
            nodeLit1113
          else
            nodeLit1114
        else
          if i < 6 then
            nodeLit1115
          else
            nodeLit1116
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1117
          else
            nodeLit1118
        else
          if i < 10 then
            nodeLit1119
          else
            nodeLit1120
      else
        if i < 13 then
          if i < 12 then
            nodeLit1121
          else
            nodeLit1122
        else
          if i < 14 then
            nodeLit1123
          else
            nodeLit1124
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1125
        else
          if i < 17 then
            nodeLit1126
          else
            nodeLit1127
      else
        if i < 20 then
          if i < 19 then
            nodeLit1128
          else
            nodeLit1129
        else
          if i < 21 then
            nodeLit1130
          else
            nodeLit1131
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1132
          else
            nodeLit1133
        else
          if i < 25 then
            nodeLit1134
          else
            nodeLit1135
      else
        if i < 28 then
          if i < 27 then
            nodeLit1136
          else
            nodeLit1137
        else
          if i < 29 then
            nodeLit1138
          else
            nodeLit1139

/-- The checks of the nodes `1110` to `1139`. -/
theorem shard37_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1110 + i))
      (fun v ↦ residualKernel.profStage1 v (1110 + i)) (1110 + i) (nodeLitG37 i) = true := by
  interval_cases i
  · exact nodeLit1110_check
  · exact nodeLit1111_check
  · exact nodeLit1112_check
  · exact nodeLit1113_check
  · exact nodeLit1114_check
  · exact nodeLit1115_check
  · exact nodeLit1116_check
  · exact nodeLit1117_check
  · exact nodeLit1118_check
  · exact nodeLit1119_check
  · exact nodeLit1120_check
  · exact nodeLit1121_check
  · exact nodeLit1122_check
  · exact nodeLit1123_check
  · exact nodeLit1124_check
  · exact nodeLit1125_check
  · exact nodeLit1126_check
  · exact nodeLit1127_check
  · exact nodeLit1128_check
  · exact nodeLit1129_check
  · exact nodeLit1130_check
  · exact nodeLit1131_check
  · exact nodeLit1132_check
  · exact nodeLit1133_check
  · exact nodeLit1134_check
  · exact nodeLit1135_check
  · exact nodeLit1136_check
  · exact nodeLit1137_check
  · exact nodeLit1138_check
  · exact nodeLit1139_check

end NavierStokes.Nonuniqueness.Shifted.Lower
