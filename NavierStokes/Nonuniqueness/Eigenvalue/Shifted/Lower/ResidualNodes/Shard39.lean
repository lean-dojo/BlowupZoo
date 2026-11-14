/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes78
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes79

/-!
# The residual node checks of the lower family, nodes 1170 to 1199

The stored packed pairings of the node `1170 + i` (`nodeLitG39 i`) and the checks of the nodes 1170
to 1199 (`ResidualNodes.Nodes78` to `Nodes79`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1170 + i`. -/
def nodeLitG39 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1170
        else
          if i < 2 then
            nodeLit1171
          else
            nodeLit1172
      else
        if i < 5 then
          if i < 4 then
            nodeLit1173
          else
            nodeLit1174
        else
          if i < 6 then
            nodeLit1175
          else
            nodeLit1176
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1177
          else
            nodeLit1178
        else
          if i < 10 then
            nodeLit1179
          else
            nodeLit1180
      else
        if i < 13 then
          if i < 12 then
            nodeLit1181
          else
            nodeLit1182
        else
          if i < 14 then
            nodeLit1183
          else
            nodeLit1184
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1185
        else
          if i < 17 then
            nodeLit1186
          else
            nodeLit1187
      else
        if i < 20 then
          if i < 19 then
            nodeLit1188
          else
            nodeLit1189
        else
          if i < 21 then
            nodeLit1190
          else
            nodeLit1191
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1192
          else
            nodeLit1193
        else
          if i < 25 then
            nodeLit1194
          else
            nodeLit1195
      else
        if i < 28 then
          if i < 27 then
            nodeLit1196
          else
            nodeLit1197
        else
          if i < 29 then
            nodeLit1198
          else
            nodeLit1199

/-- The checks of the nodes `1170` to `1199`. -/
theorem shard39_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1170 + i))
      (fun v ↦ residualKernel.profStage1 v (1170 + i)) (1170 + i) (nodeLitG39 i) = true := by
  interval_cases i
  · exact nodeLit1170_check
  · exact nodeLit1171_check
  · exact nodeLit1172_check
  · exact nodeLit1173_check
  · exact nodeLit1174_check
  · exact nodeLit1175_check
  · exact nodeLit1176_check
  · exact nodeLit1177_check
  · exact nodeLit1178_check
  · exact nodeLit1179_check
  · exact nodeLit1180_check
  · exact nodeLit1181_check
  · exact nodeLit1182_check
  · exact nodeLit1183_check
  · exact nodeLit1184_check
  · exact nodeLit1185_check
  · exact nodeLit1186_check
  · exact nodeLit1187_check
  · exact nodeLit1188_check
  · exact nodeLit1189_check
  · exact nodeLit1190_check
  · exact nodeLit1191_check
  · exact nodeLit1192_check
  · exact nodeLit1193_check
  · exact nodeLit1194_check
  · exact nodeLit1195_check
  · exact nodeLit1196_check
  · exact nodeLit1197_check
  · exact nodeLit1198_check
  · exact nodeLit1199_check

end NavierStokes.Nonuniqueness.Shifted.Lower
