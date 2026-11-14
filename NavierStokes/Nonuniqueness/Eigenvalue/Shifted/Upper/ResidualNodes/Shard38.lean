/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes76
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes77

/-!
# The residual node checks of the upper family, nodes 1140 to 1169

The stored packed pairings of the node `1140 + i` (`nodeLitG38 i`) and the checks of the nodes 1140
to 1169 (`ResidualNodes.Nodes76` to `Nodes77`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1140 + i`. -/
def nodeLitG38 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1140
        else
          if i < 2 then
            nodeLit1141
          else
            nodeLit1142
      else
        if i < 5 then
          if i < 4 then
            nodeLit1143
          else
            nodeLit1144
        else
          if i < 6 then
            nodeLit1145
          else
            nodeLit1146
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1147
          else
            nodeLit1148
        else
          if i < 10 then
            nodeLit1149
          else
            nodeLit1150
      else
        if i < 13 then
          if i < 12 then
            nodeLit1151
          else
            nodeLit1152
        else
          if i < 14 then
            nodeLit1153
          else
            nodeLit1154
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1155
        else
          if i < 17 then
            nodeLit1156
          else
            nodeLit1157
      else
        if i < 20 then
          if i < 19 then
            nodeLit1158
          else
            nodeLit1159
        else
          if i < 21 then
            nodeLit1160
          else
            nodeLit1161
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1162
          else
            nodeLit1163
        else
          if i < 25 then
            nodeLit1164
          else
            nodeLit1165
      else
        if i < 28 then
          if i < 27 then
            nodeLit1166
          else
            nodeLit1167
        else
          if i < 29 then
            nodeLit1168
          else
            nodeLit1169

/-- The checks of the nodes `1140` to `1169`. -/
theorem shard38_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1140 + i))
      (fun v ↦ residualKernel.profStage1 v (1140 + i)) (1140 + i) (nodeLitG38 i) = true := by
  interval_cases i
  · exact nodeLit1140_check
  · exact nodeLit1141_check
  · exact nodeLit1142_check
  · exact nodeLit1143_check
  · exact nodeLit1144_check
  · exact nodeLit1145_check
  · exact nodeLit1146_check
  · exact nodeLit1147_check
  · exact nodeLit1148_check
  · exact nodeLit1149_check
  · exact nodeLit1150_check
  · exact nodeLit1151_check
  · exact nodeLit1152_check
  · exact nodeLit1153_check
  · exact nodeLit1154_check
  · exact nodeLit1155_check
  · exact nodeLit1156_check
  · exact nodeLit1157_check
  · exact nodeLit1158_check
  · exact nodeLit1159_check
  · exact nodeLit1160_check
  · exact nodeLit1161_check
  · exact nodeLit1162_check
  · exact nodeLit1163_check
  · exact nodeLit1164_check
  · exact nodeLit1165_check
  · exact nodeLit1166_check
  · exact nodeLit1167_check
  · exact nodeLit1168_check
  · exact nodeLit1169_check

end NavierStokes.Nonuniqueness.Shifted.Upper
